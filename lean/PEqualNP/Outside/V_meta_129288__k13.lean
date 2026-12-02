import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129288__k13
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


def wBank : List (List Nat) := [[0x3333333300000000,0xfcfcfcfcfcfcfcfc,0xf0f0f0f000000000,0x3030303030303030,0xfcfcfcfccccccccc,0xff000000ff00,0xff000000ff000000,0xf0f0f0f00000000,0xa8a8a8a8a8a8a8a8,0xc0c0c0c0f0f0f0f0,0xfcfcfcfc00000000,0xffffffffcccccccc,0xf3f3f3f3f0f0f0f0,0x3030303000000000,0x5454545454545454,0xf000f000f000f00],[0x3333000033330000,0x303030300000000,0xa0a0a0a0a0a0a0a0,0xff00ff0000000000,0xf0f0000ffff0000,0x5500550055005500,0xf000f000f000f000,0xff00ff00,0xf0f0f0f0,0xffffccccffffcccc,0x5050505050505050,0xfffffffff0f0f0f0,0xa0a0a0a0a0a0a0a,0xcfcfcfcfcccccccc,0xafaaafaaafaaafaa,0xaa00aa00aa00aa00],[0xfafafafafafafafa,0xecececececececec,0xffccccccffcccccc,0x5f005f005f005f00,0xa0aaa0aaa0aaa0aa,0xcfcccfcccfcccfcc,0xccccffccccccffcc,0xffaaaaaaffaaaaaa,0xccccccccffccffcc,0x3333333330303030,0xf0f0f0ff0f0f0f0,0xf0f0f0f0c0c0c0c0,0xccccccccfcfcfcfc,0xfcfcfcfcccfcccfc,0xf0f0f0f000f000f0,0xffccffccffccffcc],[0xfffff0f0ffff0000,0xffff000000000000,0x2222222222222222,0xf0f00000f0f0000,0xf0f00000f0f00000,0xf000f000f000f0,0xfff0fff0fff0fff0,0xffa8ffa8ffa8ffa8,0xfcfcfcfcecececec,0xfffffcfcffffcccc,0xaaaaaa00aaaaaa,0xeeeeeeeeeeeeeeee,0xf3f300f3f0f000f0,0xf0f0fff00000ff00,0xaa00aaaaaaaaaa,0x3232323232323232],[0xffaaffaaaaaaaaaa,0xaaaaaaaa00000000,0x303030330303030,0xcfcfccccffffcccc,0xfc00fc00ff00ff00,0x5700570057005700,0x5a5a5a5a5a5a5a5a,0xf0f0f0f0c0c0c0c,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0fff0fff0,0xff00ff00f000f000,0xfc00fc00fc00fc00,0xcfcfcfcf00000000,0xcc00cc00ff00ff00,0xf000f00ff00ff00,0x5555555500000000],[0x3030000ffff0000,0xffffa8a8ffffa8a8,0xf3f30000f0f00000,0xfcfcfcfc,0xff00ff000f000f00,0xaaaaaaaa,0xffff0000,0xfcccfcccfcccfccc,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0a0f0a,0xffffffffaaaaaaaa,0xfca8fca8a8a8a8a8,0xff000f00ff00,0xfcfcfffcccccffcc,0xffff00fff0f000f0,0xfcfcfcfc00fc00fc],[0xff00ff00ff00,0x30f030f000f000f0,0xf000ff000000ff00,0xff00ff000000ff00,0xffff0000f0f00000,0xf000f000ff00ff00,0xaa00aa00aa00aa,0x3300330033003300,0xf0f0f0f050505050,0x8888888888888888,0xaaaa0000aaaa0000,0xc3c3c3c3f0f0f0f0,0x303000033330000,0xc8c8c8c8fafafafa,0xeecceecceecceecc,0xf0c0f0c0f0c0f0c],[0xffa0ffa0ffa0ffa0,0xff00ff00ff00ff0,0x3f333f330f000f00,0xbbbbbbbbaaaaaaaa,0xf00ff000f00ff00,0x3030303fcfcfcfc,0xfffffcfcffff0000,0xa8a8a8a888888888,0xfcfcfcfca8a8a8a8,0x3f003f000f000f00,0xfffffffffcfcfcfc,0xa0a0a0aaaaaaaaa,0xf0c0c0c0f0c0c0c,0x3322332233223322,0xf300f300f000f000,0xf333f333f000f000],[0x3033303300000000,0xfcf0fcf0fff0fff0,0xff00cc00ff00cc00,0x300030003000300,0xdcdcdcdcdcdcdcdc,0xffaaffaaffaaffaa,0x5f5f00005f5f0000,0x5555000055550000,0xcfcfcfcffcfcfcfc,0xfca8a8a8fca8a8a8,0xc00ff000f00ff00,0xf0f00005f5f0000,0xf0f0000ff0f0000,0xf0f0c0cffffcccc,0xfefefefeeeeeeeee,0xcfcf0000ffff0000],[0xfffff0f0ffff00f0,0xfcfcfffc0000ff00,0xffffffffa8a8a8a8,0xf0f0f0f0ff00ff00,0x202020222222222,0xf0a0f0affaaffaa,0xf0c0f0cffccffcc,0x7373737350505050,0xb3b3b3b3a0a0a0a0,0xffffffff30303030,0x3b3b3b3b0a0a0a0a,0xb0b0b0b0a0a0a0a0,0xa2a2a2a2a0a0a0a0,0xf0c0c0c0f0c0c0c0,0xffffccccfcfccccc,0x5757575700000000],[0xabababab00000000,0xccccccccffffcccc,0xcececececececece,0x30303030,0xf000f0f0f0f0f0,0xf0c0f0c0f0c0f0c0,0xf0f0f0f0a0a0a0a,0xcf00cf00cf00cf00,0xffff000055550000,0xa0a0a0a0f0f0f0f0,0xf0f0f0f0fafafafa,0xfff0fff0f0f0f0f0,0x88888888aaaaaaaa,0xf000ff00f000ff00,0xff00ff00cc00cc00,0xcc00cc00cc00cc],[0x4444444444444444,0xcc00cc00cc00cc00,0xfc00ff00cc00ff00,0x3030303f0f0f0f0,0xccccffcccfccffcc,0x3333003330300030,0x5454545444444444,0xcecececeeeeeeeee,0x3030303000300030,0xccccffccffccffcc,0xfcfcfcfc54545454,0xfcfcfcfcdcdcdcdc,0xcccccccceeeeeeee,0x5757000057570000,0xfff0fff0ff00ff00,0xfcccfcccffccffcc],[0xf0f0fff0c0c0ffc0,0xfcfcfcfcfffcfffc,0xcfcccfccffccffcc,0xfff0f0f000000000,0xffffff00000000,0x202020202020202,0xf0f00003f3f0000,0xcc00ff00cc00ff00,0x8a8a8a8a8a8a8a8a,0xbabababababababa,0xfafafafaaaaaaaaa,0xf0fff0ff00000000,0xf5f5f5f500000000,0xfafafafa00000000,0xfcfcccccfcfccccc,0x3300330000000000],[0xf5f5f5f5f0f0f0f0,0x50505050f0f0f0f0,0xf0f0f0f0fffff0f0,0xfffff0f0f0f0f0f0,0xffccffcccccccccc,0xffffcccccccccccc,0xfefefefefefefefe,0xfff0f0f0fff0f0f0,0x7777000077770000,0x3030000ffffa8a8,0xcccccfcfccccfcfc,0xf0f0000f0f0,0x2aa02aa22aa22aa,0x300570003005700,0x303000013130000,0x303000033030000],[0xf003f000f003f00,0x1212121212121212,0x3333303033330030,0x4f4f00005f5f0000,0x5700570077007700,0xcf0f0000ff0f0000,0xffffccfffcfcccfc,0xfcfcccfcccfcccfc,0xff00fc00ff00cc00,0xffff30f0ffff00f0,0xfffffcfcffffccfc,0xfeaafeaaeeaaeeaa,0xfc00ff000000ff00,0xffff00fffcfc00fc,0xff54ff5454545454,0xffa8a8a8ffa8a8a8],[0xffa8ffa8a8a8a8a8,0xf0f0f0f0cccccccc,0xf0f0f0fcccccccc,0x300030033003300,0x3000300ff00ff00,0x303ffff00000000,0x3ff03ff00000000,0xc0c0c0cfcfcfcfc,0xf0a0f0a00000000,0x20aa20aa20aa20aa,0xff00ff0030003000,0xefaaefaaefaaefaa,0x3030303032323232,0x3030ff300000ff00,0x3232323222222222,0x3300ff000000ff00],[0x3a3a3a3a0a0a0a0a,0x5353535350505050,0x80aa80aaa0aaa0aa,0xa3a3a3a3a0a0a0a0,0xcacacacafafafafa,0xf0f000f000f000f0,0xfc00fc00cc00cc00,0xffffccccddddcccc,0xbfaabfaaafaaafaa,0xffffffff54545454,0xfdfdfdfd00000000,0xfc00fc0000000000,0xfcfcffff00000000,0xfcfffcff00000000,0xfefefefe00000000,0xa8aaa8aaa8aaa8aa],[0xcc00ff00ff00ff00,0xfcccffccccccffcc,0xfcfcfcfcffccffcc,0xffffccccf0f0c0c0,0xff00ff00fc00fc00,0xabaaabaaabaaabaa,0xffaaaaaa,0xf0f0f0f0f0f0,0xf3f30000f0f0,0x303000003030000,0x333033300000000,0xb0b0b0b0a0a0a0a,0xe0e0e0e0e0e0e0e,0xf0a0a0a0f0a0a0a,0xf0f5f0f500000000,0xf0fffff00000000],[0xfff0fff00000000,0x1010101010101010,0x2020202020202020,0x2a2a2a2a0a0a0a0a,0x3333333322222222,0xcf00cf00ff00ff00,0x3333000000000000,0x5151515150505050,0x7070707050505050,0xa8a8a8a8aaaaaaaa,0xeaeaeaeafafafafa,0xc0f0c0f0f0f0f0f0,0xf0f0f0f00000f0f0,0xf3f0f3f0f0f0f0f0,0xf8f8f8f8fafafafa,0xfafafafaf0f0f0f0],[0xddddccccddddcccc,0xddddddddcccccccc,0xeeeeeeeecccccccc,0xababababaaaaaaaa,0x5f5f5f5f00000000,0xfcfc0000fcfc0000,0xafafafaf00000000,0xcccc0000ffff0000,0xf000f00000000000,0xf0a0a0a0f0a0a0a0,0xf2f2f2f2f2f2f2f2,0xffff0000cccc0000,0xfffff0f0ffffc0c0,0xf0f0ffff00000000,0xffaaaaaa00000000,0xcfcfcccccfcfcccc],[0xf0f0f000f0f0f0,0x3000300030003000,0xffaaffaa00000000,0xfff0fff000000000,0xaaa0aaa0aaa0aaa,0xaaa0aaa0aaa0aaa0,0xb0b0b0b0b0b0b0b0,0xaaaa0000aaaa,0xffffff00ffffff00,0xeeee0000eeee0000,0xcfdfccccdfdfcccc,0x30300003030,0x3030000f0f0,0x3030000fcfc,0xc3c30000f0f0,0x300030057005700],[0x357000057570000,0xc0c0f0fc0c0f0f0,0xf0f000ff0f000f0,0x3f3f3f3f0f0c0c0c,0xf3f3f3f3f0c0c0c0,0x5454555444445544,0x5656565666666666,0xa8a8aaa88888aa88,0xfffffcfcf0f0c0c0,0xfffffcfcfcfccccc,0xcfcfccccdfdfcccc,0xcfcfccccffcfcccc,0xff000300ff00,0xff00cf00ff00,0x303000057570000,0x3030000ff030000],[0xf0c0000ffcc0000,0xf0c0c0cffcccccc,0xf0f0000f0f00000,0xf0f0c0cff0fcc0c,0xff00ff000000000,0xf00ff00f00000000,0x2222222232323232,0x3000ff000000ff00,0xffff00ff30300030,0x3030333000003300,0x30f000f000f000f0,0xffccffcccfcccfcc,0xc0f000f0f0f000f0,0xccccccccffcccccc,0xeeeeeeeeecececec,0x3333333310101010],[0x5757575754545454,0x5656565656565656,0x5a5a5a5a00000000,0xa5a5a5a500000000,0xdededededededede,0x9a9a9a9a9a9a9a9a,0xababababa8a8a8a8,0xf3c0f3c0f0f0f0f0,0xf3f3c0c0f0f0f0f0,0xffc0ffc0f0f0f0f0,0xcfcfcfcf30303030,0xcfcfcfcff0f0f0f0,0xf0c0ffcc0000ffcc,0xf3f3f0f033f300f0,0xf0f0fff000f0fff0,0xfcf0fff0cc00ff00],[0xfcfc00fc00fc00fc,0xfffffcfcffff00fc,0xfcfcfcfcffffcccc,0xfffcfcfcffcccccc,0xfc54fc5454545454,0xfff0f0f0,0x333300003030,0xaa00aa22aa22aa,0xaa22aa00aa22aa,0xfc00fcfcfcfcfc,0xffffff00f0f0f0,0x300ff000300ff00,0x303030302020202,0xc000c000f000f00,0xc0c0c0c0f0c0f0c,0xc0c0c0c0f0f0c0c],[0xe0e0e0eeeeeeeee,0xf0ccf0ccf0ccf0cc,0xf0c0f0c0c0c0c0c,0xf0f3f0f300000000,0xf0cffcc0f0cffcc,0xf0f0c0c0c0c0c0c,0x2323232322222222,0xececececeeeeeeee,0xf5f0f5f00000000,0x1f001f001f001f00,0x3030303000003030,0x3030303010101010,0x3030303020202020,0x30ff30ff00000000,0x7575757500000000,0xbabababa00000000],[0xcf00ff00cf00ff00,0xdf00df00df00df00,0xdfdf0000dfdf0000,0xff00ff00cf00cf00,0xffff000030300000,0x3030303033303330,0x3030303033333030,0x30303030babababa,0x30303030ff30ff30,0x30303030ffff3030,0x3030f0f00000f0f0,0x3131313130303030,0x3232323230303030,0x3330333030303030,0x3333000030300000,0x3333303030303030],[0x7777000055550000,0x88aa88aaaaaaaaaa,0xc000c000f000f000,0xc0c0f0f0f0f0f0f0,0xd0d0d0d0f0f0f0f0,0xe0e0e0e0f0f0f0f0,0xf1f1f1f1f0f0f0f0,0xf2f2f2f2f0f0f0f0,0xf3f3f0f0f0f0f0f0,0xfcfcf0f0fffff0f0,0xbbaabbaaaaaaaaaa,0x54545454fcfcfcfc,0x5555555554545454,0x5f5f4c4c5f5f4c4c,0xa8a8a8a8fcfcfcfc,0xa8a8aaaaa8a8aaaa],[0xaaaaaaaaa8a8a8a8,0xc0c0c0c0f0c0f0c0,0xc0c0c0c0f0f0c0c0,0xccccfcfcfcfcfcfc,0xccfcccfcfcfcfcfc,0xcfcccfcccccccccc,0xcfccffcccfccffcc,0xcfcfcfcf8a8a8a8a,0xcfcfcfcfcececece,0xdcdcdcdcfcfcfcfc,0xdfdfccccdfdfcccc,0xececececfcfcfcfc,0xf0a0f0a000000000,0xf0a0f0a0ffaaffaa,0xf0c0f0c0c0c0c0c0,0xf0c0f0c0ffccffcc],[0xf0c0ffccf0c0ffcc,0xf0f0c0c0c0c0c0c0,0xf2f2f2f222222222,0xf0f0fff0fff0fff0,0xfc00ff00fc00ff00,0xfcccfccc00000000,0xfcccfccccccccccc,0xfcccffccfcccffcc,0xfcfcfcfc0000fcfc,0xfcfcfcfcccccfcfc,0xff00ff0003000300,0xffff0000fcfc0000,0xfcfcfcfcfefefefe,0xfcfcfcfcfffffcfc,0xfff0f0f0ff000000,0xffffcccc55554444],[0xababaaaaababaaaa,0xffaaeeaaffaaeeaa,0xffaaffaaeeaaeeaa,0xffaaffaa,0xfff0fff0,0xf000f0000000000,0xa0a0a0a0aaaaaaaa,0xafafafafaaaaaaaa,0xff0fff0fff00ff00,0xf0f0f0f0f000f00,0x1111111100000000,0x2222222200000000,0x3030000030300000,0xcfcf0000cfcf0000,0x3300000033000000,0x50f050f050f050f0],[0x5555555544444444,0x55ff55ff00000000,0xa0a0f0f0a0a0f0f0,0xaa00aa00ff00ff00,0xaa00ff00aa00ff00,0xaaaaaaaa88888888,0xaaaaffff00000000,0xaf00af00af00af00,0xd0d0d0d0d0d0d0d0,0xdddddddd00000000,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee00,0xeeeeeeee00000000,0xf000f000f0f0f0f0,0xf000f0f0f000f0f0,0xf050f050f050f050],[0xf0f0f0f0f000f000,0xf0faf0faf0faf0fa,0xf0fff0f0f0fff0f0,0xf0fff0fff0f0f0f0,0xf5f5f0f0f5f5f0f0,0xfa00fa00fa00fa00,0xfaf0faf0faf0faf0,0xffffffffff000000,0xff000000ffff0000,0xff00ff00aa00aa00,0xff00ffff00000000,0xff0f0000ff0f0000,0xff0fff0f00000000,0xff550000ff550000,0xff55ff5500000000,0xffaa0000ffaa0000],[0xffcc0000ffcc0000,0xffccffcc00000000,0xfff00000fff00000,0xffff0000ff000000,0xff000000ff0000,0xff00ff00000000,0xffffffffff00ff00]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x2828282828282828
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x20]
def n1_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2c2c2c2c2c2c2c2c
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,0x20]
def n2_QM : List Nat := [1,2,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x3e3e3e3e3e3e3e3e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x10,0x20]
def n3_QM : List Nat := [1,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 7 5 3 8 0x1249 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x8282828282828282
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,0x80]
def n4_QM : List Nat := [1,4,8,0x10,0x20,0x40]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 63 2 6 64 0x41 0xfff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x9898989898989898
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,0x10,0x80]
def n5_QM : List Nat := [1,2,4,0x20,0x40]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 31 3 5 32 0x421 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x9a9a9a9a9a9a9a9a
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x10,0x80]
def n6_QM : List Nat := [1,4,0x20,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x2e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x20,0x80]
def n7_QM : List Nat := [1,2,0x10,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d2_0 := decStates n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 := lowSearch n7_B n7_l2 (by decide +kernel)

def n8_T : Nat := 0xac00ac00ac00ac
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d3_0 := decStates n8_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x2ea02ea02ea02ea
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,0x20,0x40,0x80,0x200]
def n9_QM : List Nat := [1,4,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d4_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0x8a008a008a008a0
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n10_B n1_B n1_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [0x20,0x80,0x800]
def n10_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x7e0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n12_T : Nat := 0xaa20aa20aa20aa2
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n12_B n1_B n1_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[2]],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,0x20,0x80,0x200,0x800]
def n12_QM : List Nat := [1,4,8,0x10,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d4_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x7e0]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 := lowSearch n12_B n12_l4 (by decide +kernel)

def n13_T : Nat := 0xae00ae00ae00ae0
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n13_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 2) n13_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n13_B n0_B n0_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [0x20,0x40,0x80,0x200,0x800]
def n13_QM : List Nat := [1,2,4,8,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0,2,1,3,4,5,6]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 10 3 [0x51479441e03c3523,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxHeartbeats 0 in
theorem n13_len3 : 3 = n13_d3.length := by decide +kernel
def n13_d4_0 := decStates n13_I wBank 10 4 [0x7c161f03c7c351f,0x1b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 3) (nx := n13_x3) (decHints n13_P 14 [0x20150241302320]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxHeartbeats 0 in
theorem n13_len4 : 4 = n13_d4.length := by decide +kernel
def n13_d5_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 4) (nx := n13_x4) (decHints n13_P 21 [0x20022e05e1000200,0x4365000]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n14_T : Nat := 0xaf40af40af40af4
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[3,2,0],true),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n14_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n14_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n14_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n14_B n0_B n0_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,4,5,6,7,9,11],[0,1,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,0x10,0x20,0x40,0x80,0x200,0x800]
def n14_QM : List Nat := [1,2,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0,2,3,1]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d5_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 21 [0x3001e23e1000300,0x1e100032e]) n14_cfg (LevelN_nil true n14_T 4) rfl rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 := lowSearch n14_B n14_l5 (by decide +kernel)

def n15_T : Nat := 0xafc0afc0afc0afc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n15_B n2_B n2_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n15_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x5e0]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0xee00ee00ee00ee0
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n16_B n1_B n1_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[0],[0,2],[2]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [0x20,0x40,0x80,0x200,0x400,0x800]
def n16_QM : List Nat := [1,2,4,8,0x10,0x100,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d4_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0x2e0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 := lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0xeea0eea0eea0eea
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n17_B n3_B n3_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[2]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800]
def n17_QM : List Nat := [1,4,0x10,0x100,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d4_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 2 [0]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 := lowSearch n17_B n17_l4 (by decide +kernel)

def n18_T : Nat := 0xff20ff20ff20ff2
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n18_B n3_B n3_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[2]],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800]
def n18_QM : List Nat := [1,4,8,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d4_0 := decStates n18_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 2 [0xae0]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 := lowSearch n18_B n18_l4 (by decide +kernel)

def n19_T : Nat := 0x82aa82aa82aa82aa
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,3,11)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n19_B n4_B n4_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[1]],[1,3,5,7,9,15],[0,2,4,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,0x20,0x80,0x200,0x8000]
def n19_QM : List Nat := [1,4,0x10,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d4_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0x7e0]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0x9890989098909890
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xf000f000f000f0,3,[0,1],true),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 4) n20_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n20_B n5_B n5_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[0]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [0x10,0x80,0x800,0x1000,0x8000]
def n20_QM : List Nat := [1,2,4,8,0x20,0x40,0x100,0x200,0x400,0x2000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0,1,2,5,3,4]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d3_0 := decStates n20_I wBank 10 2 [0x1461b0ec692c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 0 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxHeartbeats 0 in
theorem n20_len3 : 2 = n20_d3.length := by decide +kernel
def n20_d4_0 := decStates n20_I wBank 10 3 [0x3b1f1a47c321f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 2) (nx := n20_x3) (decHints n20_P 10 [0x1022100130]) n20_cfg n20_l3 n20_len3 rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxHeartbeats 0 in
theorem n20_len4 : 3 = n20_d4.length := by decide +kernel
def n20_d5_0 := decStates n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 := levelStep_fast (nl := 3) (nx := n20_x4) (decHints n20_P 12 [0x4e016e015e03254]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 := lowSearch n20_B n20_l5 (by decide +kernel)

def n21_T : Nat := 0x98a898a898a898a8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0x3333333333333333,4,[2,0,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n21_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 4) n21_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 8) n21_B n5_B n5_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[3,5,7,11,12,15],[0,1,2,4,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,0x20,0x80,0x800,0x1000,0x8000]
def n21_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0,1,2]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d5_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 10 [0x3e19e01e21e11e0]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 := lowSearch n21_B n21_l5 (by decide +kernel)

def n23_T : Nat := 0x98b898b898b898b8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n23_B n5_B n5_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x1000,0x8000]
def n23_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d4_0 := decStates n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 2 [0x5e0]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 := lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0xa8aca8aca8aca8ac
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,0x20,0x80,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d3_0 := decStates n24_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 0 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 := lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xa8eca8eca8eca8ec
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n25_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d3_0 := decStates n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 := lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0xacccacccacccaccc
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n26_B n7_B n7_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[2]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d3_0 := decStates n26_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 1 [0]) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 := lowSearch n26_B n26_l3 (by decide +kernel)

def n30_T : Nat := 0xa8fc4400a8fc44
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,3,11),(4,2,18)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0x3333333333333333,5,[2,0,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xc0c0c0c0c0c0c0c,4,[4,3,0],true),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff,6,[0,4,1,2],false),(0xf000f000f000f,4,[1,0,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xffff0000ffff,4,[3,1,2,0],false),(0x2222222222222222,4,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n30_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 1) n30_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 2) n30_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n30_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 1) n30_B n1_B n1_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(4,[(2,0,1)]),(8,[]),(4,[(0,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,6,10,11,12,13,14,15,19,21,23],[0,1,3,4,5,7,8,9,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def n30_QM : List Nat := [1,2,8,0x10,0x20,0x80,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 11 11 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[2,0,1,4,3,5,6,7,8,9,10,13,11,12]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d6_0 := decStates n30_I wBank 10 3 [0x350fc031da8e3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 67 [0x2238830440100127,0xe01011e069222782,0x1e55e11e63e51e15,0x2237a30440100127,0x692722a229]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
def n30_x6 := toC16 n30_d6
set_option maxHeartbeats 0 in
theorem n30_len6 : 3 = n30_d6.length := by decide +kernel
def n30_d7_0 := decStates n30_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l7_0 : LevelN true n30_T 7 n30_d7_0 := levelStep_fast (nl := 3) (nx := n30_x6) (decHints n30_P 42 [0xb23332324201021,0x101012b0140121b2,0x1e340404040010]) n30_cfg n30_l6 n30_len6 rfl (by decide +kernel)
def n30_d7 : List (List Nat) := n30_d7_0
theorem n30_l7 : LevelN true n30_T 7 n30_d7 := n30_l7_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 8 := lowSearch n30_B n30_l7 (by decide +kernel)

def n32_T : Nat := 0xacfccc00acfccc
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,8,12),(3,4,12),(4,5,21)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x3333333333333333,5,[2,0,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xff000000ff0000,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 4) n32_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n32_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n7_B n7_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,18,19,21,23],[0,1,4,5,8,9,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000]
def n32_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 7 7 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d6_0 := decStates n32_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 18 [0x9e035e23223e11e0,0x64545e1]) n32_cfg (LevelN_nil true n32_T 5) rfl rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 := lowSearch n32_B n32_l6 (by decide +kernel)

def n33_T : Nat := 0xeeee0a00eeee0a
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xff00ff00ff00ff,4,[4,0,1,2],false),(0x505050505050505,4,[1,3,4],false),(0xffff0000ffff,4,[3,0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n33_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[3]],[1,3,9,10,11,13,14,15,17,18,19,21,22,23],[0,2,4,5,6,7,8,12,16,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def n33_QM : List Nat := [1,4,0x10,0x20,0x40,0x80,0x100,0x1000,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 7 7 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0,2,5,4,3,1,7,6]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d5_0 := decStates n33_I wBank 10 1 [0x2903f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 5 [0x31450]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
def n33_d6_0 := decStates n33_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 := levelStep_fast (nl := 1) (nx := n33_x5) (decHints n33_P 31 [0x23223141e1000500,0x311142e14119e01e,0x736]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := n33_d6_0
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := n33_l6_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 7 := lowSearch n33_B n33_l6 (by decide +kernel)

def n34_T : Nat := 0x9890b8f09890b8f0
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,5,21)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[4,3,1,0],true),(0xff00ff00ff00ff,5,[2,0,1,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xf000f000f000f000,4,[4,1,0],true),(0xf000f000f000f0,4,[4,0,1],true),(0xcccc0000cccc,3,[0,2,3],false),(0xff000000ff0000,4,[2,0,1],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 4) n34_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 12) n34_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n25_B n25_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,0,4)]),(3,[(0,0,1)]),(0,[(0,2,3),(2,0,4)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[4,5,6,7,11,12,13,15,20,23,27,28,31],[0,1,2,3,8,9,10,14,16,17,18,19,21,22,24,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [0x10,0x20,0x40,0x80,0x800,0x1000,0x2000,0x8000,0x100000,0x800000,0x8000000,0x10000000,0x80000000]
def n34_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 17 17 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[4,1,2,0,7,3,6,8,9,10,5,11,18,17,12,19],[22,20,21,13,16,14,15,23]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d5_0 := decStates n34_I wBank 10 7 [0x5c692bcae5815e57,0x5e349b04f2c4b02,0xa48bcb11a4ae6c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 14 [0x42e0471e49b45047,0xab]) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 7 = n34_d5.length := by decide +kernel
def n34_d6_0 := decStates n34_I wBank 10 6 [0x7e580fc321f95e37,0x763f2c46e348]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 7) (nx := n34_x5) (decHints n34_P 183 [0xa2b001b5e21111e2,0x40704060a4774a66,0x13b33000906a76a,0x3b08004550110222,0x10b33898003b4000,0x4480b08084554122,0x933988000b0b2b4b,0x87b46b555bb41221,0x1991b5b994499800,0x111e71e64b005b1e,0x7070776060669e12,0x338b2e0800083e6,0x5505cb4012202110,0x8b40]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxHeartbeats 0 in
theorem n34_len6 : 6 = n34_d6.length := by decide +kernel
def n34_d7_0 := decStates n34_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := levelStep_fast (nl := 6) (nx := n34_x6) (decHints n34_P 28 [0x512211e34b1b5b6b,0x1e512b227b11e31e,0x21217e3]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 := lowSearch n34_B n34_l7 (by decide +kernel)

def n37_T : Nat := 0x3c283f280f081f08
def n37_R : List Nat := [0,1,2,3,4,5]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,12,28),(5,5,37)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0x3333333333333333,8,[5,2,3,0,4],false),(0xffff0000ffff0000,8,[5,3,0,1,2],false),(0xff000000ff,5,[0,5,1,2],false),(0xffff0000ffff,7,[5,3,0,1,2],false),(0xaaaa0000aaaa0000,6,[5,3,1,2],false),(0x5500000000000000,3,[1,2],false),(0x5500550055005500,6,[2,1,4,5],true),(0x3300330033003300,6,[4,0,2,5],true),(0xff00000000,4,[0,1,2],false),(0xffffffff00000000,7,[3,0,4,2,1],false),(0x3333000033330000,6,[2,5,3,0],false),(0xffff,5,[3,1,0,2],false),(0x303000003030,3,[5,3,0],false),(0xaa000000000000,3,[1,2],false),(0x5500000055000000,4,[2,1,5],true),(0xf0f00000f0f0000,4,[1,3,0,5],false),(0x1100110011001100,4,[4,2,5],true),(0x2200220022002200,4,[4,2,5],true),(0x333300003333,4,[5,3,0,2],false),(0x1111000011110000,4,[3,2,5],false),(0x1100000011000000,3,[2,5],true),(0xf0f0f0f00000000,4,[1,3,0,4],false),(0x3333333300000000,4,[2,3,0,4],false),(0xaa00aa0000000000,4,[1,2,4],true),(0x2222000022220000,4,[5,2,3],false),(0xaaaa00000000,4,[3,1,2],false),(0xaaaa0000aaaa,5,[5,3,1,2],false),(0xaa00000000,3,[1,2],false),(0x222200002222,3,[5,3,2],false),(0xaa000000aa000000,4,[2,1,5],true)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n37_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 17) n37_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 56) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 32) n37_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 32) n37_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 49) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 24) n37_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 9) n37_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 24) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 32) n37_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 32) n37_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 41) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 17) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 33) n37_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 33) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 25) n37_B n6_B n6_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(1,[(0,0,4)]),(10,[(0,0,1)]),(15,[]),(16,[]),(17,[]),(18,[]),(7,[(0,2,3)]),(10,[(3,0,1)]),(19,[]),(20,[]),(0,[(0,0,1)]),(1,[(2,0,4)]),(10,[(1,0,1)]),(7,[(0,2,3),(2,0,4)]),(7,[(3,2,3)]),(21,[]),(22,[]),(9,[(1,3,4)]),(7,[(2,2,3)]),(7,[(3,2,3),(2,2,3)]),(7,[(1,2,3)]),(23,[]),(24,[]),(10,[(2,0,1)]),(10,[(2,0,1),(2,2,4)]),(1,[(3,1,2)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(25,[]),(0,[(3,0,1)]),(0,[(0,0,1),(2,1,3)]),(0,[(2,1,3),(3,0,1)]),(0,[(0,0,1),(0,1,3)]),(0,[(0,1,3),(3,0,1)]),(0,[(1,0,1),(0,4,5)]),(7,[(1,2,3),(0,0,4)]),(0,[(0,0,1),(2,4,5)]),(26,[]),(27,[]),(28,[]),(10,[(0,0,1),(1,0,1)]),(29,[]),(0,[(2,1,3)]),(0,[(0,1,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[3,8,9,10,11,12,19,24,25,26,27,35,37,40,41,42,43,44,45,51,53,58,59,60,61],[0,1,2,4,5,6,7,13,14,15,16,17,18,20,21,22,23,28,29,30,31,32,33,34,36,38,39,46,47,48,49,50,52,54,55,56,57,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,0x100,0x200,0x400,0x800,0x1000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000,0x800000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x8000000000000,0x20000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n37_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x4000000000,0x8000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x4000000000000000,0x8000000000000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 59 59 549755813887 25 39 549755813888 0x1000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[8,7,14,4,19,2,5,12,18,11,0,21,13,1,20,17],[10,9,25,31,3,6,30,29,23,16,33,24,44,32,41,27],[52,15,43,51,42,26,28,37,22,38,36,35,58,47,57,45],[62,60,59,61,50,78,68,89,93,97,69,75,103,72,113,122],[100,117,63,77,70,163,66,71,80,146,95,101,115,123,90,84],[96,87,73,116,153,165,156,79,88,91,65,138,99,102,98,126],[134,67,83,82,365,251,232,107,106,74,76,104,133,141,81,86],[151,148,92,168,94,64,121,109,112,114,132,147,127,136,142,143],[173,159,145,197,431,277,244,273,228,245,341,432,49,53,354,105],[164,111,129,144,157,154,85,149,118,108,139,130,140,137,174,238],[439,440,366,295,350,506,263,218,276,190,243,219,296,320,326,224],[234,233,382,420,418,367,392,401,266,471,470,162,110,150,155,158],[161,125,135,119,120,124,170,171,172,160,237,361,199,195,189,193],[241,265,345,425,274,388,421,267,348,280,215,212,250,270,194,216],[278,287,222,220,221,230,229,231,246,257,258,259,409,339,282,308],[410,412,333,346,347,351,352,356,395,362,131,128,169,152,429,200],[430,184,419,451,493,424,415,239,240,235,236]]
def n37_d4_0 := decStates xRoots6 wBank 10 5 [0x13684223437364a6,0x859050628423593,0x5b528ac0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 0 []) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxHeartbeats 0 in
theorem n37_len4 : 5 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 5) (nx := n37_x4) hs n37_cfg n37_l4 n37_len4 rfl
def n37_d5_0 := decStates xRoots6 wBank 10 48 [0x5098183343c0608f,0x2e668085902e6383,0x23c4252c8f010430,0x6478eaa691e59a98,0x148f1ad4e23c4236,0x291e5980a478840,0x4e601029014cd1d4,0x20120298e2201002,0x80148f1ac0523c4,0xa668082200a639,0x70101d014cd0742c,0x38020b8478122e11,0x16d4f2d804000dc3,0x26e96c031126e9cc,0x7ccd0e000378cd22,0x20503619a168006,0x503980811450398,0x9b2041b25706e04,0x510dc11398210241,0x722111e18084478,0x716d502b8761d48f,0xa152a2478124511,0x8b33422000e03,0x6685a0011866870,0x1028050cd0840005,0x1411a66854a911e0,0xda0a88f008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := n37_g5 (decHints n37_P 12 [0xd830df5d0c6d6d5d,0x6d6670f8d7]) (by decide +kernel)
def n37_d5_1 := decStates xRoots6 wBank 10 48 [0x6000e1370260a88f,0x1a478181181a6988,0x3641d0980d3343c0,0x5a006568181081a,0x5c0100d2416c032f,0x7115a0116a478a21,0xcd08953000cd0b4,0x21c8001aa1c1c600,0x3700408c003540,0x11c3b8006e008120,0x5000cd0e008000dc,0x1a1091e0019a169c,0xf00033452084003,0x668161e000669cc,0x180c000cd0895400,0x2000669ce0013a7,0xcd3a004000cd174,0x5a0019a7485a00,0x370ea0b4003349,0x42368006e0080f0,0x60a4cd3ac04000dc,0x1a180081499a0104,0x2440e2b839010293,0x669aac3f0baaa95c,0x386b0489b0300208,0x761220415c760105,0x45d55cae02843020,0x45a11e1e01247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_1 : LevelN true n37_T 5 n37_d5_1 := n37_g5 (decHints n37_P 10 [0x8d996664428d]) (by decide +kernel)
def n37_d5_2 := decStates xRoots6 wBank 10 20 [0x71780a23c3c0088f,0x1e2f008479da0511,0x335590108f560042,0x4218506683244058,0x20cd0c0040a0cd00,0x103a1319a1c8081,0x45f56cad1e15a2b4,0x8da5e0720203a66,0x6f028ae3b80a2782,0x6e051ac780144f1,0x510dc0a39892]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_2 : LevelN true n37_T 5 n37_d5_2 := n37_g5 (decHints n37_P 5 [0x7d2099]) (by decide +kernel)
def n37_d5 : List (List Nat) := (n37_d5_0 ++ (n37_d5_1 ++ n37_d5_2))
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := (LevelN_append n37_l5_0 (LevelN_append n37_l5_1 n37_l5_2))
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 116 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 116) (nx := n37_x5) hs n37_cfg n37_l5 n37_len5 rfl
def n37_d6_0 := decStates xRoots6 wBank 10 48 [0x5060cf04405060cf,0x1e0600a0c19e0e80,0x145333c2601c183,0x6678083602e67822,0x88d05ccf0101405,0xb9bc0501c0b9bc0,0x40210c1733c0a020,0x682e4787a0102e67,0x1733c300101733c3,0x1dc151b647872020,0x44053b80e04405,0xa678120880a6781,0xa807014cf010110,0x60299e1600e0299e,0x3c0401c0533cf101,0x2380a678042380a6,0x48f008f2014cf0ac,0x783a0680a6785402,0x30152c0300d014c,0x100180a96002070,0x7024790000541c01,0x2a1a3c8000298,0x11000014c702c090,0x299a2a0000298e,0x2c0c000054341d00,0x299e020000299a0,0x10a4053b4020a4,0x400a770140700a77,0x4f03009014cf0280,0x40299e0103a029,0x490080533c93]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := n37_g6 (decHints n37_P 123 [0x2f7d16d00f80f0fd,0xf8d5d61f090f6dc,0xbc5d08f45f5d1,0x955f9a0fbcbc06,0xb1b46b0fbb006d2f,0x2f1ad71fe2f20f21,0xf01e1ad100f80f0f,0x65fbd00f000c2f03,0xb1e0123e2f18f1ad,0x71f92e0cb0196e0f,0x5f09911776e0fb00,0x81f11990b9eb13f7,0xf385f62bc0fbd23f,0x11ada1f191f228]) (by decide +kernel)
def n37_d6_1 := decStates xRoots6 wBank 10 48 [0x4014e703002014cf,0x1e0d8140299e0088,0x100533c7a028053,0x2768a80080a73836,0x3c01570af0041d01,0x478002e11e018b85,0x4af0045c2bc02170,0x13e048c04f806ae,0x4c004030f8fc0106,0xd84a15e110001d1,0x6250be01000250dd,0x799ba021b85f16,0x378af020f42f8040,0x6361da169be57870,0x78af1dc6c2bc0400,0x281dc2fabe578f0a,0xee020502bc0a038,0x38102815c0501028,0x44dd08c00044d,0x1ec37000089ba108,0x7114112dc0811411,0x12090226d8460896,0x44f614408044ee0,0x61c8080899e1b810,0x7c021089f0a84227,0x598be210be020844,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_1 : LevelN true n37_T 6 n37_d6_1 := n37_g6 (decHints n37_P 187 [0xdb1f091b20ffd38f,0x6bdc0f48f90f95ff,0x930f09651b62b1b,0x90a5f06c1f92e09d,0x651b6009d0f06000,0x405e827770930f09,0x44097793b843b04,0x3b663b04403b600,0xb905233fe0f63b04,0xf2b4bb5f72b4b27e,0x72b6a0df05bc3543,0x53f5bc5332b7a0df,0xe7d1fcdc5f3e7cc2,0x484e1f1b84bb841,0x20dfe1f63f24241b,0x9683f73ffc73f1b2,0xf7bb7dd0b0f7bb60,0x7bd77770f77bb793,0xfd777a3f77]) (by decide +kernel)
def n37_d6_2 := decStates xRoots6 wBank 10 48 [0x52f87517c0a1d49f,0x386e8107b17c041e,0x33c431ecaf010000,0x6001144781800114,0x74143dcaf0308a2b,0x111c0538080001e6,0x4072549f254f827c,0x10003e19a4b2c057,0x6b5846f09c7c2b82,0x284b15e01028379,0x22caf1200022ccf,0x4619e152c44787,0x508f0b48c2bc2e0,0x770240002867854,0x3c08050ae0080805,0x5b82857804140286,0x470050a7084142bc,0x684c0180e76ac637,0x1cd70087d01cd,0x19e10800039ba118,0x10100733c0209807,0xe768321600e6687,0x27c100a88f074260,0x44780c1511e02054,0x10b70c02a23c190a,0xe2b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_2 : LevelN true n37_T 6 n37_d6_2 := n37_g6 (decHints n37_P 224 [0x90f777f1f1e7f0f7,0xed92e09d9d0ed4c0,0x54c2b9d009d01b90,0xb640f02f4b3b099d,0x32012f03b0025220,0x83b43b93bd5f02b3,0x663b63b3b011063b,0x3e25563b3b60e3b6,0xe3b1e51e21e3b63b,0xf652b4b50f62b560,0xf600776600076050,0x76001f52b4b01,0x6620bc3b22f01b77,0x534b10f08f72e677,0x1e6bc666bc4b22f6,0x1b4bb434c3b3b1e5,0x758f9683f2ba1f4b,0x732f0a1f100661e0,0x60770677bb00607,0xddbb1e0677700060,0x966600]) (by decide +kernel)
def n37_d6_3 := decStates xRoots6 wBank 10 48 [0x6078712d9651c4b7,0x3a069f25f08c7097,0x16723c09001663,0x69ae0007e069ba,0x74240000d3782300,0x1a6e84a0001a6,0x4de1b800034dd084,0x592e0693e0f00006,0x24034be03012034d,0x2c069b64c01a4f8,0x70349f1f80d27c0c,0x140693e7d01a4f8f,0x3ec0d2f81e034be1,0x4019f80c8505c1da,0x408114034d00803,0x19f80088a019ea0,0xa020033f04b020,0x1a68288020400696,0x6800caf0dc010200,0x58019da2f00657a,0x33b4130b00337406,0x3213006768981300,0xcbd06c2600ced2,0x66e80c0200676972,0x100cfc04c0400,0x47ad2378007e13a2,0x80378fd1bc003f4,0x4800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_3 : LevelN true n37_T 6 n37_d6_3 := n37_g6 (decHints n37_P 122 [0xbc52e5f40544452,0xf06b3f71b607092e,0x484701b670640fc3,0xb02f0604d3f42f60,0xdfc3fd3f63f77c01,0xb5653531e752730,0x4b11f211f27228b1,0x3f32b765cb2b04b0,0x4b55eb4b888b700e,0xebebbcbcebeb4b,0xeb554bebbc999eb9,0x60bc99]) (by decide +kernel)
def n37_d6_4 := decStates xRoots6 wBank 10 48 [0x200de09400200dd,0x4267800b513e0f00,0x3a400184cf394001,0x7f17a16800309ba,0x7cdd024000fcdd01,0x5e8141f97a010001,0xae024ff27c040fc,0x28de1496a5788c08,0x9f0b8e22bcb,0x6f0344d0006f2,0x609472000dd09072,0x460019e0f0e4001b,0x27c04068003749b3,0x20216c001ba80800,0x5400374250540035,0x4f0080a8006e83a0,0xd7118002f846000,0x1046001ae0484600,0x3780c08c0035c0,0x11e0900067812810,0x2000dd14812000cf,0x3c36824001bc0202,0x900037809090003,0x6784a120006e004,0x75030009f1489c00,0xf8006e8083b8006,0xdd0101f000dd074,0x2812001ba1c13600,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_4 : LevelN true n37_T 6 n37_d6_4 := n37_g6 (decHints n37_P 132 [0xf01af3f01b0001b0,0x8f78fa0678f63b68,0x1e43377a771b46a6,0x81f4c0551e04c02b,0xf600a1e05b60f550,0xf446119eb6083b88,0x6b3f04f48461e4e5,0xbc01b3b42f60c3f0,0xb44609d04c3b14f0,0x40f744f5f9ebb3f0,0x463b7c0008080006,0x4621f9eb98f0ba1b,0x788fcca1e]) (by decide +kernel)
def n37_d6_5 := decStates xRoots6 wBank 10 48 [0x1000dd08409000dd,0x3a110120019a3701,0x5b00027d6b024003,0x2268006ea080013e,0x140027c620008f0b,0x11e4805c0019e8,0x8f0303c000cf0f4,0x11e1e0005787800,0x5d0896d000cd1780,0x42001ba0104a001,0x3740c0840037402,0x18b70006e8183700,0xcd01016000dd0,0x21685c001ba1113a,0x3000334381200037,0x6e93c06000668440,0x106000dd01020000,0x19a47008001ba02,0x1d0b400274390100,0x11a8380046870001,0x60241e000de27800,0x3c001b80103c001b,0x3f0211cc00370250,0x2840006f04239800,0xfc08021000dc02,0x1104e00198100420,0x2933c010396f3f0,0x49ba130525686001,0x40082]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_5 : LevelN true n37_T 6 n37_d6_5 := n37_g6 (decHints n37_P 422 [0xfb97979778484e1f,0x63b01100b9484877,0x90018b6a10a673b0,0x4f01af3f07000bc0,0xebeb00990005b2,0xf18f4c75f0fbf91f,0x5f0004c4c00cf091,0x66004c1e04b4b007,0xb3b843b3b6007700,0x3b600011073b73,0xd3f22f648401b610,0x6f067c8760614f84,0x3b83b843b43b3b90,0x2f03b1113b063b66,0x1f24f0e3b63b3b1,0x7484879777950fcc,0x977793b603b01107,0x603b0660771b6767,0x1f9eb33f16f60b3b,0x665b5b66eb966992,0x26f118b8beb52f99,0xa8f008b8b0b0b43f,0x7791e844b5fcc444,0x8801e83b60008809,0xb663b08803b883b0,0x66097791e63b0803,0x63b06601e63b6000,0x603b663b06603b6,0x404440001b02f43b,0x4884474484800400,0x2e488844848f5f44,0x3e40440977981cf,0xb663b1e404403b60,0x3b443b3b04040403,0x55112b2b34f9dd68,0x734f023f04c]) (by decide +kernel)
def n37_d6_6 := decStates xRoots6 wBank 10 48 [0x22f9001fc040a49d,0xa071ec808fe0d13,0x38be27c0e2f8011,0x46f0021181c7b2e0,0x180a038ee028a003,0x71bc09814071bc0,0x760280e3b909028,0x71740717c2f81c5f,0x7c4280e2f8bb038b,0x4a0a9ea00978071,0x2020453d9711f801,0x87216e0508a5b81,0x27cde028082f4ee0,0x45f08cb917c05010,0x189e5d0462f97311,0x1196e060465b8162,0x9727c0408cb7028,0x5aea3f0128117c01,0x6d048be03002048d,0x141217c048485f0,0x71489c2bc04090be,0x105f11c3b97c818f,0x20be5d8082f8a00,0x4041dc220105f216,0x602]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_6 : LevelN true n37_T 6 n37_d6_6 := n37_g6 (decHints n37_P 90 [0x622b52c0f7744f77,0x75c4b8f70c5c3237,0x8f52d1f23e482737,0x4f4464442720529,0x7c0052b3f4252425,0x41cf730df04f3e48,0x21f4e0f305240f52,0xf20f722471b1bfc7,0x72c8]) (by decide +kernel)
def n37_d6_7 := decStates xRoots6 wBank 10 48 [0x2020de04c0a020de,0x5c28814041dc4901,0x28083d876028083,0x417c2f8105f06e,0x30082f838020be1e,0x70105f21a0417c8,0x4022609f0290f2f9,0x7a200493e358124f,0xf5dc0927c7e0249,0x13ebc0124f8a4049,0x127c630249f11009,0x1247af20493e2501,0x249b1240926c640,0x4fa083f8d62f902,0x3c300082833c880b,0x2a04c538360104c6,0x5f008b927cb41bc,0x31b6440bebd8bebd,0x2f0106527c0c0081,0x14e008c457808311,0x41bc36188a72f862,0x4678324980467af,0x27c7f0089f02c3d0,0x5f804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_7 : LevelN true n37_T 6 n37_d6_7 := n37_g6 (decHints n37_P 148 [0x4731f236f54f2d8f,0x472472cd254f36f2,0x9002e75272772a8f,0x77771f779ed5e7,0x20df3e78bc1f3e79,0xe763f220df5e78b2,0x58f2ce2f2e762f1,0x1e5c2f81f23f6a0f,0x556720df0fb04b4b,0xa5f559d05530f9d5,0x74b2e74b74b3e760,0xb900f7bb777bb74b,0x5560900bc1b602be,0xc055065565705706,0x5655b]) (by decide +kernel)
def n37_d6_8 := decStates xRoots6 wBank 10 48 [0x74480227d11008af,0x1e2f004478ba0115,0x2bc9e0088f44c022,0x6059801599ebe85c,0x3c040f4af0109327,0x478ba1e95e0087a5,0x6f02c3d23c130f4,0x78166011e600debf,0x4427c3c1bc0c0f0a,0x164578027615e020,0x1fd7f1bd111bc04,0x3e250144f9ce3fb0,0x1e876028cf4500a2,0x6890084fb022f95e,0x3c5d010af6080427,0x1c8260219e740085,0x44a0109f18c0427c,0x78c80211ec180857,0x39010cf06c30010c,0x5a579201695e0d8,0x6004af244012bcea,0x5e488de76802578b,0x5d1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_8 : LevelN true n37_T 6 n37_d6_8 := n37_g6 (decHints n37_P 208 [0xf04b48f5b5bc5beb,0x6000677004b00081,0xbb0500761e077007,0x1b64b1b602beb94b,0xebeb0006bcbc004b,0x4beb1e570772e09,0xb4e00eeb005500eb,0x7d38f4c4c007d4c2,0xc2beb91bc5ff2f55,0x7bc01e54b4b8d05b,0x55900eb4beb555,0x59f0f7752bf3f52b,0x52feb2b13f4b79bb,0x7776599776905252,0x4f9d0f77e8f00779,0xf64f93f44f99dd3,0x8f526f60f52b24f6,0x1b60b1f1b64b85f2,0xbc9559eb4beb095f,0x55ebeb1e4b74f2cf,0xbcbc]) (by decide +kernel)
def n37_d6_9 := decStates xRoots6 wBank 10 34 [0x4008283741d0b09d,0x504e832010506680,0x27419304283b4040,0x45e83a1315a02142,0x14bd010b72f40428,0x6117a0204a5e8141,0x4ad0040a10ced010,0x693a008865680821,0x1e2f80a454be0101,0x3c5f0140f17c048,0x1610be025082f804,0x7c448fc031125700,0x1f81316cbe0045b2,0x40097c758085f0b6,0x40012f8ef004ae3b,0x9cc4906e009ec7,0x30c27238510dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_9 : LevelN true n37_T 6 n37_d6_9 := n37_g6 (decHints n37_P 224 [0xb88610fa0f80f700,0x5f61100068b8b0bc,0xb61f55f008b8b004,0xeb1e76610b7480b0,0x5fcb55112b2beb77,0x3fa4b5a5aa6da1f6,0x5d978c773b777555,0x783f3b3b553b3b77,0x2405302f53453ad7,0x472220c771e47444,0x71e474440c74772f,0xe3fcc7447cc41f47,0xfcc82f2e4e3f4223,0x8f280535416f4451,0xc8222e87878886b,0xc0cdb8766c8f722,0xf88844654f6d8f34,0x22db8228e811f811,0xbdb1e873f6636fdb,0x665e292e65e21e7d,0xbe200]) (by decide +kernel)
def n37_d6 : List (List Nat) := (((n37_d6_0 ++ n37_d6_1) ++ (n37_d6_2 ++ (n37_d6_3 ++ n37_d6_4))) ++ ((n37_d6_5 ++ n37_d6_6) ++ (n37_d6_7 ++ (n37_d6_8 ++ n37_d6_9))))
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := (LevelN_append (LevelN_append (LevelN_append n37_l6_0 n37_l6_1) (LevelN_append n37_l6_2 (LevelN_append n37_l6_3 n37_l6_4))) (LevelN_append (LevelN_append n37_l6_5 n37_l6_6) (LevelN_append n37_l6_7 (LevelN_append n37_l6_8 n37_l6_9))))
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 466 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 466) (nx := n37_x6) hs n37_cfg n37_l6 n37_len6 rfl
def n37_d7_0 := decStates xRoots6 wBank 10 48 [0x328cdf0180328cef,0x2a7f0985193e0980,0x1c05060cf0040e1,0x20c1de0000a0c19e,0x60cf0441827c0101,0x300e0c19e0800e0,0x4183bc1901c1833c,0x7826018306f80c01,0xe060fe01800060c,0x15e008100c1fc008,0x27c4c0609f09818,0x30778180c13e0e83,0x4c01060df018010,0x22993e0080a299de,0x4cfe0040e14cfe04,0x3002299de008102,0x41733c130045337c,0x78040a02e6780402,0x20401733c0d05c9,0x2e7f0020702e7f0,0x737c0905c9f00408,0x20102e6f8080102,0x5ccf0180205ccf0,0x6180040b99e0c804,0x281727c010281737,0x322c478080b93e0,0x18523c2701916338,0x20ac4f8122b13e03,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := n37_g7 (decHints n37_P 741 [0xb46f0b700bf8f0b,0x2e74b3cf74b74b06,0xf8784c61df4b73e0,0xd0f43fc1f027cc09,0x7d6d0005d1e0900,0xb010fb180404c6e,0xe0fb00f0f0011100,0x1b6d3f10b007d8d2,0xe7977a5f72c7d04b,0x784f707d7771e04,0x9f700062e0770070,0x7600065e07770071,0xe077766629f764cf,0x701f8f0b112e0661,0xb18040700646f0b0,0x77000112e00b010f,0x20df64d1e06063e0,0x3276030df1b2d77e,0xb05b0ec010fb123,0xb1e0aa1df5011105,0xd00ec000fb0004b4,0x2e795cf74b770005,0x77be1df7bb4b73e0,0x73e04e797794f7bb,0x1e70077a7979776d,0xb1b60b8d70700700,0xb60b06fb1b60b70f,0xe07e7b1f72c70f01,0x1b2d7764d70f7771,0x61b60b701b60b76,0xb000d2f45f000b00,0xb221e0c0f90f000,0x6cf0011000b0b0,0x1f6600600fd00079,0xb9770b0b9cb1e09f,0xb99118b90b922770,0xb1e079000b001e0,0x1b11000b0b220009,0x6761b62f2861df77,0xb1718b16bd4091df,0x2277998b77cf70e8,0xbfb2e8b118b0b900,0x90cb1df8cfce1dff,0xb8b1b60706f1f20f,0xe0b00222e079000,0xf0b6001102226000,0x60b66756f60b0b9c,0xb0f6111e00b0b226,0xf222e6bb966acf00,0xbd771e0220096920,0xb99cb770b0b062f,0xb9911001e0b2277,0x70b0bee1df0b2c0b,0x70b90b0b9d1dfcb7,0xb0b90bbb0b227,0x22e30b0ba3f71f11,0x9e31e202e24e0400,0x6e202e21e4322e32,0x2e24e04003331e20,0xe202e21e43031e20,0x325e31e202e21e31,0x8fe24e00c002e23e,0x5b4b7ce202e21e70,0x4b79002277bcf6e7,0xf1df774b5e72b2b,0xed1df777ad1df2e7,0xeb77007797772277,0xeb770e2b]) (by decide +kernel)
def n37_d7_1 := decStates xRoots6 wBank 10 48 [0x70011727c29618af,0x188c15e060008c19,0x14ef00011014cf0,0x2778220295e00822,0x7014cf00c0701,0x299e0e80e029de0,0x40101c053bc0201c,0x380a578160380a67,0x533c0b11c0533c4,0x1de0680a57800068,0x100c053bc4c00c05,0xa768360180a7793,0x2400014cf004030,0x299e04800029de,0x3c0c0000533c0200,0xa678180000a7,0x4af02c00014cd06c,0x70020700a7705202,0x9014af00408014e,0x980295e1600a578,0x4008053bc1d014af,0xa678020100a7780,0x2c02014cf04c020,0x40295e0d8040299e,0x2c0533c2b014af0b,0x295e2480a578161,0x4af0040a014ef030,0x200a5781402]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_1 : LevelN true n37_T 7 n37_d7_1 := n37_g7 (decHints n37_P 1301 [0x1e70023322e0500,0x6776660605b67022,0x8448767667706066,0x660011000a67a,0x78b74c91e7660076,0x67771b67678b7779,0x3274c52e7661b1e7,0x1b7792e767677732,0x90dc076765b97722,0x89444980b977cbcb,0x9111904c951fcb98,0xf8480f999cb993f0,0x900ff2fe5f104c30,0x77cbcb92bdc2b70f,0x954c9cb922933392,0xf7d99cb0b9559111,0x7cbcb90dc0094c39,0xb9184480b9111997,0x90001100019951fc,0x903f1994c0df4b99,0x3f77994b49f94b90,0xf00982f1e02b0090,0xcb2e091b61901130,0x1cbcb18448000,0xb02b04b09033f011,0x19cb12332000cb02,0xb072f11100511500,0xcb4e072f00cb0cbc,0x1cbcb18448000,0x1f0000ecb041f011,0x5b908f0df9eb1e04,0x448990b90b0b9eb9,0xb90110fb932f0b98,0x94b2b0b0b99d1f90,0x90b0b92b92b9f0df,0x54b90b9233294b0b,0xb0b94b0b0b99511,0xbecf4bdcf4b90ccf,0xcb04bfcf4b59f904,0x1cd31f2b2e174b4b,0xcfbfbec0ec0ecec1,0xf9fbdd10f4c99ece,0xb14848fbfb80f910,0xe1f111fb00b910f,0x101994cfbfb73f,0x9eb00b0b9eb99dd1,0xb000b995b90531df,0x99c2f919910b10,0xb0b132f90b14848,0xc5b4c01e4c011000,0x77731df631df4c04,0xffb10f9d1f94ced,0x994c1014c4c48481,0xed4b99831df00110,0x1e05b2e04c100199,0x80fb4b4b00931df,0x9e01010094c10140,0xdd9ed984481e0101,0x1e11e01e148484e1,0xf02b02b02b1e11e0,0x1e079f4c069f801d,0xc5115194c1002332,0xe04c50f661000114,0x7cc3cc344012f4c3,0xf5e4cd4cd4442844,0x2db21e800f1b1b01,0x831f4848834487db,0x6622f8228448831f,0xe4bfb4b2b4b2bf2f,0x9100132324b4b990,0x4b1554b1114b50b,0x4b9fbfb4bfb114b0,0x2b000fb0fbfb94b,0xb4b003232662e02b,0x51150b114bfb3e04,0xcb00d0f011fb0001,0x132327792bdc2bcb,0x9511510019cb91cb,0xcb1f1dfcbdc4b90b,0x323277dc2bdc2bcb,0x51f9cbcb9cb30f99,0x1f111cb951151001,0xfeb4c1df6d03f0b6,0xf9082f1990b0db1d,0xb90fb1b65b5c1d,0xb00223e07c1df90,0x110b01110b0000e,0x6f0000b0000b0006,0xb148485e08c1df6,0xb5f0111e00b0b1,0xdf4e04b089f0072f,0x4b0012f04b65feb1,0x4b52b50b000943f0,0x2322e52b52b9c1df,0x5115550b00b10b13,0x4b02b00b00550110,0x2322e02b02bac1df,0x15000b00e0b10b13,0x4b3e04b1110051,0xbc1df2c1df0000b,0xe01e0b10b148485e,0xb0041f3e041f0111,0x5632325552b52b5c,0xd2f1e5cb0cb1cb1,0x5011010d2f511500,0xc2b4c2b4c2b1e4c0,0x23277dc1dfcc1df4,0xf994c4c01014c4c3,0xd0114c511598d9c2,0x1f22f5b6e1df108,0xdf9eb2b0b0b918f0,0x29eb0b992b92b9e1,0xf10100e0b10b1323,0xb2b1e0b9951159c3,0xbeb2bae1dfbd1dfe,0xb3232ebeb0b9eb2,0x1032f90e0b90b4b,0x10b0b511582f65f1,0xb0b9ad11]) (by decide +kernel)
def n37_d7_2 := decStates xRoots6 wBank 10 48 [0x1014ef06c01014ef,0x38378a80294e3d00,0x6027c03180bf1,0x6008c05f8043013e,0x20662f80201c6637,0x187c7f016c393c2,0x3e2b8030f8be04c,0x87c7f0001f13c08,0x3e278010f8be04c0,0x310570321f15c058,0x22f80600c3a3b882,0x3c030001d19c0187,0x18010e8ee0003a2,0x603074670021d17c,0x2c3a278220e8ae02,0x1a96e0f01e1a9ec0,0x352bc740d4b7138,0x1484f8205215e0a,0x1624bf004a42fc0,0x17cc50de13988570,0x42fc0a314bf038c5,0x7c0082a419ee0212,0x2fc0a20cbf020832,0x65f8027a17e021e6,0x162]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_2 : LevelN true n37_T 7 n37_d7_2 := n37_g7 (decHints n37_P 1117 [0x50f14c1b67e1df5b,0x68e1df5b91010c3f,0xe59018fcb50f481b,0xe55e601fe5aa1df3,0x1e54bfbd3f4b1e03,0xf7e51e01e5f0f2e0,0x5556555e6be5ba1d,0x1e511f9dd5f9d1e0,0x1e060f01e581f2e0,0x1a2f0df4b57502e5,0xca8040911070925,0x1011e0331df070a0,0x6060698f9002201,0x90ca1df009006006,0x69b3f0606224e070,0xf575009006006000,0xb70925251b213d1d,0x34403331e4374b71,0x2e02201e35533400,0x44e083e01e848843,0x9fe081e083e0848,0x40f8882820956654,0x4900952255225448,0x2825528524e8440f,0xe52220202e282824,0xe0522584843e5223,0x84425251e0522582,0x888004401e848848,0x66004401e900080,0x4080488004408484,0x41b2080080066004,0x2df828282095665,0x840f840f484881b0,0x900952255225441e,0x4e083e01e8488488,0x9fe081e083e08484,0x4252e2848404fe20,0x4fe260065e288080,0x2e283b83b3e22e30,0x31e05e282e052e25,0x3b3b87448286e233,0xb73b700952255225,0x3b87848282872e83,0x3b7009533552253b,0x41e83b883b8e83b7,0x66097791e044044,0xf683b083b83b0440,0x66003b408083b21,0x83b883b2e8900440,0x900080844004401e,0x3b83b06600440977,0x40803b83b003b408,0x8282080080066004,0x87873b83b441b782,0x9522552253b3b1e,0xb841b78282828770,0x253b3b1e87873b83,0x883b887009533552,0x83b83b6e0401e83b,0x3de206fe085e0800,0x3b254e283b83b4e2,0x65e221f6880808,0xe83b883b6e231e26,0xe083b83b4e043e01,0xdf5409fe081e083,0x422542254551e4cc,0x50b550e0b650b405,0x22520b050b551100,0x225110251e25220c,0x1e51b56525520c05,0xe056553b6bc3b1e6,0x323e565bc05554b1,0x1511555a6fba23,0x8167100559055651,0x60011000a6fba844,0xb1b60b6600960006,0xe202e2022fc65484,0xe21e0c55e2322231,0x4fe21e05e292e05,0x2fe22b2222b5e20,0xe01e20c2e01e21e7,0x3384e4876f481e21,0xb2d3e4b61df81b87,0x68f42f233f1df721,0xe48851192f88a8f2,0xdf66772278744871,0x1df3e874841e8491,0xb7764f1df691dfbf,0xcf0b7eb916f1df51,0x5b70b115051b0b50,0xc15b112b0b51b75f,0x751b0c51b0]) (by decide +kernel)
def n37_d7_3 := decStates xRoots6 wBank 10 48 [0x70106c2bc08464be,0x22815e00814281d,0x44df06800044df0,0x609000089be0a800,0x1137c1f0001137,0x897e0d0225f82c0,0x4112fc0e044be038,0x40225f8240897e0a,0x1f044bf020112f80,0x2c0897e048224f8,0x70101127c4b044bf,0x346f8027a97ec60f,0x2fc57468bf058004,0x6010280e1de009ec,0xd070df0501c2b,0x80387701a0e17e0,0xde00810070ef068,0x50000e1fc0d0000e,0x1c37c090001c37c1,0x160d0386f004000,0x70281c2fc09070bf,0x7c420385f0080e17,0x507b2bc020ec1c3,0x41d8f67f0083d97e,0x11b2fc0046c9f00,0xc693e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_3 : LevelN true n37_T 7 n37_d7_3 := n37_g7 (decHints n37_P 604 [0x667770c222e73db7,0xdbdb9e70edb391df,0x2beb98f1df8c9997,0xa8f5c13f770d1df9,0x9998c999f3f8c5c,0x8c95bcbc5773b07,0xf5b7f1dfa3f97700,0x779f1df1e7024f02,0x5f726ffc1df77575,0x2e73b73b5c75c77f,0x99f70095bc753b3b,0x1dfa4f840880bb84,0xfcb723fe0fbb8452,0x4f86f8404407dc16,0x3862396f0dbb8473,0x1b442e76161df783,0x22300f4e74d77337,0x7dc74fcb23a9f233,0xf77dc85fcb24421b,0x981df222e71b781d,0x4f44f63f2d77227,0xf777232442f2f7e7,0x7e91df2e7b9f891d,0x220df3e79777e0f7,0x6f1e76840d2480f7,0x2e7ec1df7a0b777a,0x33342ad77c5f1e79,0x2b2b551154447227,0x702b3e4740b2275,0x1091e08b0095c95f,0x67531b091b48f170,0x65665763b673b665,0x7671e67667767600,0x73d9f77664fc9f66,0x433443344b6f3887,0x1df7db1b4423344,0x1e463e4711df488c,0xdf6e9f2d51df1e48,0xf487664f741b7031,0x4448444683e4771d,0xb21ba746a1df446,0xf0b21ba0b2f1df73,0x3344481e48447364,0x3422444344743344,0xdf3b665695731b2d,0x6566506703b69b0,0x667c69669e8f6960,0xb3f1df669692e64b,0xb8389291b20b23a0,0x4a472e40b8877c21,0x741b0660011044a4,0x740b2876e47448b,0x44008b01b8b70b0,0xe070aa006b70a880,0x707770090005b2,0]) (by decide +kernel)
def n37_d7_4 := decStates xRoots6 wBank 10 48 [0x23dcbf63c7f6387f,0x4c817e012385f80,0x340f37c7103cb70,0x6079ee0681e5f800,0x54002000f37c1500,0x39000079be3e81e5,0xf378150000f35c,0x38120001e6f84800,0x3cdf0580003cd,0x1bc12800079ba010,0x10540f3dc1e0000f,0x300796e0481e5f80,0x2940f2dc5803cb31,0x60101e7bb220796e,0x280f2fc5703cb70b,0xf01e7b0080797e0,0x4e27c03138bf0bc,0x717e17804271ee00,0x4e2dc01138bf0104,0xe84f8063a17e178,0x71d0b7004742fc00,0xc8e9dc0323a5785,0x164bb164f82ec270,0x42c976010b25f80e,0x78592ed1e164bf00,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_4 : LevelN true n37_T 7 n37_d7_4 := n37_g7 (decHints n37_P 984 [0xaa577a75557a2332,0xa7007a5570e2b755,0xa23320d7778b6e7a,0xaaa3b5511573ba55,0xe3baa3b003ba553b,0x5fec0b00a4c3b773,0x52117c1b37731b75,0x253e1ab255cc0df4,0xf77fb7e144050552,0xba1f0b0af3d0dff9,0x277c6f1e0dffb701,0xcf0df008b1825815,0x21e101b00ba2f1af,0x1b221b1111b241b4,0x2242202fe11b661b,0x61b1b221b4242e24,0xf01df0b0026261b6,0x800108b2afd01df,0x2e101e1d6f1042e,0xaf0d01df01144800,0x8400321df8004401,0x8080808485e040,0x21dfe41df7700080,0x1110008ba21df0b1,0xdf003e188041011a,0x60bb31df221dff41,0xa2f02af001ba1f71,0x321df800051df400,0x101883e01011a11,0xcf0df0f01df02e10,0x4400051df400840,0x400040404445e04,0x1df422581192f800,0x1b1b1770b081dfcf,0x221b9e14242552e1,0x1b241b421b661b1b,0x11b661b1b221b4e1,0xbde14242e242421e,0x726261b661b1b221,0x74b7e1224411a117,0x26fc5e122443e155,0x17144882e15554b5,0xdf181dfdf1df3e15,0xdf52770b16a0b4f1,0xa0b5f1df281dfef1,0x21520a1f0b770b16,0x5055225452245452,0x5454740545544420,0xb1100b54b70b11,0x1e00b110a00ba804,0xb00b0b1e05b0009,0xb560b91000b000b0,0xb90b51a0b6f1df94,0xb11590560b590b7e,0x11aa540b51b65b70,0xb050b5560b550b5,0x14b112b000b50b4b,0xca8040909075225,0xe011011e05b110a0,0xc001b00c01b1b091,0xb2121150090001b0,0x252511aa22752251,0x225224b0c0522522,0x1441322e32520225,0x322360062112e233,0x3b331e244424421e,0x6376e2527333b44,0x2271e24443424460,0x3372663326322e37,0x6336611617712263,0x7676766771e670b7,0x2700667306303666,0x3661161771226337,0x66767676670b763,0x6661b767361b6076,0x10b132320b0b0607,0x67c333660b115e0b,0x66701b661e0b675c,0x676661b73763630b,0xb10b132320b0b66,0x5c67c333660b115e,0x661e0b67]) (by decide +kernel)
def n37_d7_5 := decStates xRoots6 wBank 10 48 [0x42bc951fc02254bf,0x783f8443e15e030f,0x2fc071bcbb6487f1,0x65f80437976010de,0x587f008962fd931b,0x5b8101997cca0fe4,0xcf0acc62bc700cc,0x78166311e0585663,0x6f0b88c2bc4822ca,0x640a15e010640a1,0x70001423c03050af,0x201028778240a15,0x50ef0bc02050ef0,0x6058040a19e1b004,0x10142bc1b0081433,0x17828578020a15e0,0x436050af2f8142bc,0x695eca8fe0582847,0x2a01c9f2346f0088,0xe5f8041900e6f8,0x72f40219c0737d96,0x3e09020039de3e80,0x737c1a000073,0x240000e6f82a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_5 : LevelN true n37_T 7 n37_d7_5 := n37_g7 (decHints n37_P 1187 [0x283f7c6607600b03,0x330b306a0b0ba233,0x2b2b62b557c51150,0xe0b330b367a0df5,0xe0b83f6663e0b1b6,0x111e215512332661,0x1e26003b211223b1,0xe21e3b23b3b22c8f,0x11222153b11e23b3,0x3b3b1e26003b23b2,0x23bb8f60e3b23b22,0xa222a55a23323b3e,0x26003b23baaa222a,0x3b1e21e3b23b3b1e,0xb55aa566a55a2332,0x76770b7aaa6652b2,0x2700610101666776,0x667676660b711772,0xb220607667672076,0xb6754f6113e0b60,0xb0172710b670661e,0x55a233236f607600,0x2b551cf5aa50110a,0xb60b0b11652b2b6,0x2b112ba55a23323e,0xe022b2b22b252aa2,0x2e2522520c052221,0x71e21e6273e24774,0x4b11e263e2776727,0x21e624b2112221db,0xc65e24b22db6db22,0xb1b61b61e02b6008,0x5008c08c8c93b93,0x8c0073e072e050,0xb8c3b1b61b61e066,0xe073e074e00e8c93,0x6763b61b3bee08c5,0x92e073b73b5e01b,0xb04e3002b3304bae,0xfa0df04b3b0b0df3,0x2b6554b5e0500533,0xb3b0df3b1b61b655,0x51e03e52b0df04b3,0x565c96630df63005,0xb63b3b668c8c654b,0x3b600656654b6761,0x1e75758c3e673b66,0x6653b3b7761b764b,0x907773b73b70095,0x703b908c3b090909,0x1e9231df0009070,0x8c8c3b0990977900,0xbc7c07c775b0df3b,0xc7003b8c073b73b0,0x65c4b6335331b50b,0x51b63b6ab0df3b1e,0x660065566bb0df66,0xb4b665b0df2e6767,0xb027055f7c6b0df5,0x954f4b36f669564,0x66008c0906c04b2,0x993b8c3b1b61b61e,0x1e060070070074e0,0xdf0900707766009,0x998f1df8c900074b,0x2b1df995952beb65,0xc9994b8c1b61b677,0x95665773b0709998,0x1df77f1f9770008c,0x763b1df77565779f,0xb73b5c71b677b0df,0x700956653b3b2e73,0x1e6566b1df66e58c,0x664b568c05553b55,0xb1df2e0bc1e03b57,0x2e6066c60505054,0x50506090bc3b63b,0xf2e5705059061e06,0x52e6566c63e55b1d,0x661e56557073b63b,0xb61b3bee08c8e090,0x73b73b5e01b6763,0x3ba55a2332ae092e,0x3b53baaa3b551156,0x6765e3b663baaa3b,0x77002b66093b663b,0x98c93b8c3b1b61b6,0xf97667771b661b66,0xb9b3b3b63b1b3bb0,0x3b653b73b63b3b53,0x3b61b3b93b63b51b,0x3b73b73b5e61b676,0xb8c93b8c63b1b3b6,0x1b6001e676697661,0x706600660001e767,0x7ac1f777bb779007,0x1cb4b7a0074bb2a4,0x3366116662332cb1,0xf1b66cb6cb0be6f6,0xb640cb0dc1b2e6e6,0x4bbb1b4a4f08801b,0x7dcfb0dfcb70c0df]) (by decide +kernel)
def n37_d7_6 := decStates xRoots6 wBank 10 48 [0x1cdf07c0001cdf,0xe6f81c0397c0b00,0x2f82301cb7008150,0x66f8100397c1200e,0x3c0901c9f0081f01,0x578580393e6380e5,0x4bf210072fc2601c,0x39becb80e5f84203,0x3b160072ec020ec0,0x10a0100e6f94a039,0x201ccf0bc0201cdf,0xe4f8560393e0c80,0x1cbf15c072fcf10,0x40399e0200e4f97e,0x1caf208072bc0b01,0x397c3800e5b8440,0xa627c10298af078,0x108e4f80c5315e00,0x611caf0ac4727c0,0x1e44f8160308e678,0x70a85f0082a27c02,0x6e2c3305d8028f97,0x480bf1c477058712,0xcc8ee642425f002]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_6 : LevelN true n37_T 7 n37_d7_6 := n37_g7 (decHints n37_P 1033 [0x36bb17fc86f04401,0x71b447774774371b,0x531b71b4e71b7733,0x474fbb42442522,0xb0df0062e04b5225,0x477426620004bf,0x606060752255225,0x66477426622e0770,0x77673e6762266226,0x7bb2e75cf4b732e6,0x24b74b3e790774b7,0x950019cb15005244,0xcb000ac09550111,0x777be1df77000990,0x71b3e07794f7a1df,0xf1e7629f67007700,0xdfcb4c0df12332d0,0xbdcdc5b11cbcb1f1,0xcb000b49f5115005,0xd049f00cbcb0039f,0x1ba4bb7476a4bb05,0x73a8bb060c0df647,0x61cbcb12332a0668,0xcb60b4b633661166,0xb22660604b1b6cb6,0xb6cb60b4b1166cbc,0x9e6f7bb73660076c,0x74bbb7a4b774b83f,0xe71b766a0b6774b7,0x3e0a00774b779663,0x774b70074b003e7,0x33f77bb02e73e0a0,0x671acbbb6176a1bb,0x1e7a6f7776ab1df,0x792e71b1df777a0b,0x1844882f773af077,0x70600070114e0177,0x5001771233200070,0x60600075115522,0x500177124422e077,0x61e00b73b223b511,0xb124420006079676,0x4b62266116661cbc,0x74e64b66cb6cb60b,0x3355225004774633,0x52e0770070776075,0x511533a44a1e3500,0x71e0403300330200,0x11000a44a1e40b88,0x4001e48b70006600,0x1552253314411e34,0xe040040333022051,0x3e73e0a0077331,0xe0a007772f7007bb,0x241f7007bb003e73,0x1155225001771233,0x7006770007111005,0xe0177184482e0700,0x7067700070114,0xe71e070a00772e07,0xe053fbbb5f779001,0xb61b604b90900791,0x600094b976c0df71,0xdf0969c0df69006,0x4fbb761b1b64b94b,0x6609700791f28f9,0x61b60e2f661b0df0,0xe7066006601b6767,0x84f064cf6006601,0x43f0019f00660066,0xb12332091b607090,0x4b63366116661cbc,0x2e64b1b6cb6cb60b,0x552257e152423e1,0xdf52255e1244205,0x42421e1bc0df00ac,0x4b5225de14202e2,0x4091b61701252570,0x5e41e38444d71df8,0x1e548481e406fe5,0x82e055585584841e,0x1e51e01e5]) (by decide +kernel)
def n37_d7_7 := decStates xRoots6 wBank 10 48 [0x600cf92f8c9488be,0x4191fc65004191f,0x2fc090012337c200,0x603006069de04a46,0xd37c1300c0d37,0x6f82a0001a6f8340,0x400034df04800034,0x69be0b000069be0f,0x3f0540d2fc200000,0x17e0f81a5f990069,0x52fc4d0349f3240d,0x1a4f94e0697e1601,0x34bf0300d27c1d0,0x60693e4c81a4f840,0x7c282e0bf6687f06,0x5fb383fb363f9703,0x4fd490032f59d00c,0x81c019f80081c01,0x33f4a7054033dc0,0x2278067e8020a8,0x7218032bc2300cb7,0x7a120065f33c0197,0x20033f001020033,0x67e8020f8067e802,0x7d9f00cbf0044100,0x928065]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_7 : LevelN true n37_T 7 n37_d7_7 := n37_g7 (decHints n37_P 564 [0xe28881e48d71df48,0x544871e842823e43,0x4700ec0df5225522,0x7364d5c32464e847,0xcfbf6f084b238b84,0x884771fbb4f07770,0x8094af7c1bc4f844,0xf84844806015af08,0xd0df907fd11df66a,0xb2d0df0b0b5d0df9,0x6d0df0617f04409e,0xaf01b01011027f0b,0x71b031df37f8af97,0xb535132231d0df0b,0xb988736532442721,0x70b0b99118b90b9c,0x706a2c3e0b770b97,0xe0df51b60b79bb4b,0x70ba6f7977ec0df2,0x961f777bb7e7979a,0x79d0df79b9f79797,0x797779af7778af6e,0xb74b736a1dfd1f77,0x4b4e73cf74b74b74,0x97979779777fd0df,0x7747f4b4e75cf797,0x153b3b7723327797,0xb2b0b5572b2b7551,0xb5672c4b74b7e72,0x320b8b4bbb3e0df1,0xb551154b4b0b4b23,0xb7110b554b0e2b4,0x551158884b23323e,0xe84b887330b52b2b,0x154444b23324b4b6,0x20b554b0e2b4b551,0x474b701010b5e472,0x4400330044337333,0x7d4f31e4d4f36e47,0x25225338185cd744,0x4b52254484b244,0x32232e844b41e8bb,0x952253b3b872332,0x40b8883b73b1e870,0x5225448724827630,0x4741e8700c6f5225,0xe8d4f74baaf124e8,0x767fbaf57f7d4f21,0x31f77b2f777caf88,0xb510b15772080b33,0x4b70]) (by decide +kernel)
def n37_d7_8 := decStates xRoots6 wBank 10 48 [0x723c032bda000cbf,0x5ed100657b420196,0x80337c06008033,0x197e658065f826,0xc032fccd00cbf33,0x7d0065f8a80197e3,0x44a00cbf68c032fc,0x79500195ed200657,0x3d0b0032f46400ca,0x17a1300656850019,0x33f42100cbd21003,0x7a2b8065e8022580,0x40a00cfd338032,0x400806768080197a,0xcbe04c0100cfd01,0x19dc7d8065f03c0,0x4004c033f827018,0x78800197c138065f,0x7f6987f6947f3f07,0x13ed48fed40fed38,0x137c25200bf001aa,0x7e000c24f89a000c,0x6ac7f1847f000612,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_8 : LevelN true n37_T 7 n37_d7_8 := n37_g7 (decHints n37_P 989 [0x4b7151b4b514b12b,0x753b3b57757774b7,0xe73b73b77700954b,0x44522584b24424b1,0x44b488bb004b5225,0xb3b52258728824e8,0x3b73b88700952253,0xc1f6f701010b2e8,0x1010b1b4f0600b7,0x8080b764040b74b7,0x1571095252566576,0xdf5651614b846516,0xb846516154b70fd0,0x764b7047f5651614,0x66556653b3b7761b,0xe73b73b700709975,0x253b3b87233288f5,0x83b73b7009522552,0x6653b3b7761b764e,0x73b7007099756655,0xaa01b1b11f5e73b,0xa4b700766004b4ba,0x46f4bf8f771c7a8b,0x661e1557754477bb,0x178b78b8800bb0bb,0x2b4b84481e1bbbb1,0xdcf4b6e12b5b4b5b,0x1e148484848ccf4b,0xb1e14b1e5b4b4848,0x39f4b59f4b1e11e5,0x74e4a3aa373341e1,0x2aa2287244a4a444,0xa4a1e8788bb4b44a,0x11a1aa1e1caf11e8,0xa53b3b11711aa117,0x73baa3b795775a5a,0xb74bb2f0b4b74b2e,0xb9777ba0baa7b0b0,0xf77bf3f4b770baa7,0x2b1e177bbb4f4bf6,0x3240fe4f117111e7,0xdf53355225444743,0x4477e472e47001e0,0xdf5335544544433,0x3b479e474447002e,0x345225557222753b,0x774e43b73b700943,0x8095665440c74847,0x75433452253b3b47,0x43b73b7009557333,0x444e4fcc73e4774e,0x9009533543345225,0x22a8723329e4e4f4,0x7000b52b2b55115a,0x7233288dafbb3e87,0x752b2b55115a55a7,0x72332cb7e711710b,0x752b2b55115a55a7,0xa2332dc7e700700b,0x2b2b55115a22aa88,0x7a23324e877330b5,0x52b2b55115a55aa7,0x2332cb5e711710b7,0xb2b55115a55aa77a,0xc7e72b2b72b0b752,0xa77a84487670bd,0x7970090766700110,0x51b00eb70770779,0xb1131df710b07a2f,0xa84487110b008b01,0xb0ba41df0b001df,0xb6ff0df0011000aa,0xb8b8b0090ef0df65,0x6a2c7110e0b000b0,0xa233204b8b7110b0,0x2b1b5511555a0b0b,0x50b050b01105550e,0x5115a33a4623321e,0x4e4744800852b2b5]) (by decide +kernel)
def n37_d7_9 := decStates xRoots6 wBank 10 48 [0x72b5ac1fc023f8bf,0x7e5e8001f93a0807,0xfcbd0083f2fc000,0x43396c0499e4f802,0x87d2f4003fc9f07,0x578129313ed68fe0,0xef08c1029c296b8,0x24081dc0102408,0x24040ae2a4102bc2,0x205783601020678,0x40af1a0102bc2e,0x120815e550205789,0x2ac102bcd0040af1,0x40f0205704a0815a,0x9f6bc7f100102b,0x4f8123c8006f9340,0xde1c80027c79000,0x6034001fc5603400,0x37c090680037ca,0x180d0006f8040d0,0x449c0037cd10009f,0x6f8120a8006f81,0x3015000df008150,0x6118005b8460012e,0x2180023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_9 : LevelN true n37_T 7 n37_d7_9 := n37_g7 (decHints n37_P 1329 [0x23325c34eafa240b,0x52b2b55115a22a87,0x32b32b334e874004,0xb73e41e71e39e42e,0x71b77c1e49e3db71,0x771d0df03fe405e4,0x7de471b1b71e4faf,0x4044303033e41e,0x70bf3e4774477334,0x640b1b71b73e471b,0x4a730bf7c4501dfa,0xf772e4337aa33aa4,0x9b91df999447401d,0xb90088778b977fb,0xe543e5fb990efb11,0x4551e41e01e59e4b,0x1e51e01e542e0555,0xf070a06a80401091,0x66011011e0f21d,0x701b1b009601df9,0xb10b10b0090001b,0xb0b66326231b321e,0xc333661b0b1b1110,0xf6661b0b6e6f5c67,0x5a662332661e0be6,0x2b2b62b5575115a5,0x7666776610601175,0xf2e7d91df7666776,0xb6779007ec66771b,0x6602b60ec4e768,0x50053b7770061b76,0x773e077662e0907,0x25e51e2552552255,0x5252525252552252,0x4840202424242422,0x25cdb0eb1e082e08,0x733388239000b323,0x383484b6f38331e4,0x4336365952332443,0x2511533a44a1e34,0xe255852661e43380,0x28242823e5223e51,0x5848402025228224,0x251e0522582e0522,0x70770094e096025,0xf550b5000784f090,0xba32323e55b1c1d,0x1105115550b00ba,0x32322e0505220055,0x511522808a8a0022,0x55bcc05332e0330,0x33404a4a04e30005,0x505222e02005115,0x22808a8a32322200,0x23e5650330511500,0x71e5707a7a323,0x5653301101075115,0x4433444a4a3e3447,0x65e5652008511566,0x71e5707a6a32325b,0xe510001161515000,0x1e53e11e52b552b3,0x11e052e148484848,0xe31e11e01e11e05e,0x54551e400fe3be54,0x31e51e01e542e055,0xe51e41e51e37e533,0xe01e31e542e01e31,0x6623323e31e51e31,0x2b62b5575115a55a,0x7666772e60609675,0x877861e82e676776,0x9440ba80a8448778,0xc01df88806600110,0x1c11df2bf8b791e8,0x8b1e1f8b08be21df,0xa8800440008b0001,0x1b3e09110aa00660,0x73f1e0fb001b0fb0,0xa84481e0771e0,0x1109110baa8b8b,0x64494fbfb1e8b066,0x1e4844484dbdb444,0x8b694392e4884487,0x8449b71df8484849,0x521df7c1bc4f8480,0x8681b1b4741b7c84,0x88a88a84401b1b88,0xb7c744e806600110,0xaf80801018480801,0x8088060808006015,0xb11df2d0df000844,0x8400660911df16f,0x800808040408088,0x8484084048481e4,0x4425225066080488,0x54b74f871df4b002,0xe040840086e04522,0x662e0fb0df003bf2,0x88097790001e80,0x60603b8083b0808,0x801e83b883b80008,0x88003b8083b83b08,0]) (by decide +kernel)
def n37_d7_10 := decStates xRoots6 wBank 10 48 [0x74a0002fd280009f,0x3cd80004792e0013,0x2412000df6c4002,0x4001be01024001be,0x7873048003780c04,0x90006f0e6090007,0x9f08012000fe080,0x17c120004f15200,0x1e0309c000df0900,0x120f8006fa52001,0x7000df0081f000df,0x5f9360013e0603,0x9f2600027c9b0,0x6fa54048006fb64,0x9000df0580900,0x1ba030120019e1,0x9f6cc0027c0b024,0x1be368004fa5600,0x1f4400027c811340,0x13e4780047a4a001,0x37db50009f6d000,0x7e0b0006f8040b00,0x9f03016000df1,0x4001be568004f8ca,0x9f4b00027c2000,0x13e340004f85c0,0x120]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_10 : LevelN true n37_T 7 n37_d7_10 := n37_g7 (decHints n37_P 1236 [0xbdb888b8b864740b,0x11088a88a8448d,0xb4b8b3740b5e8066,0x8b4af41b1e467000,0x778a40a1e48b7c44,0x5b68b6908b01108,0x7790001e806603e4,0xdf863b0808008809,0x80606083b80c41,0xb08801e83b883b80,0x44088003b8083b83,0x66004401e900088,0x888004401e84884,0x804880044084848,0x98b0800800660044,0xfb8bb21df4848e0f,0x9791df849ec911df,0xb40480bc31df77f4,0xdf66af849eb3bf0,0x99f7d31df9d0df5b,0x11df8474cb11df0d,0x51df48484648986e,0x985e474448885e41,0x1df4466984251df2,0xdf481e4451df4802,0xe481e48448884711,0x868e9ff4ff71df32,0x4a44a40444664687,0x1e85e4066001104,0x40121df773d0df00,0x4044884884066004,0x4084848088808048,0x660044080488004,0x7c6f002882080080,0x452255225081df7,0xdf2e040880080808,0x47f31df7e0700221,0x779862e86421df87,0x66712fe876671e89,0x48bc21df40403e87,0xf0617f40400bfc18,0x8780b6040407e31d,0x921dfa5e48b8b41b,0x11044aa44b41df4,0xe490011df65b6cc0,0xb06a2c4b8b2780b3,0x8b07f861e81b7000,0x74aa88006a884848,0x8b1e80660011047,0x3e00b0a08ba0841e,0xfc0df8b848b0001b,0xaf8bc9f01011098b,0x8fb9777979fb977f,0x6600b910fb199484,0x9d21df90efb01100,0x88b1e98b98b9fb99,0xa066001107b9484,0x9009776dd98b8ba0,0x11000a67a48487,0x9171ec7001e7066,0x1000a6fba4848990,0xb91e090efb066001,0x3e477447741b1e4f,0x9a001b4aa44021df,0xb1e4066001100b88,0x1910660b0010b8,0x1b084001b901bf9,0xdf0df070a00ca01b,0xc001b00c011011e0,0xb010b12e09001b00,0xb0a0ba00b08400,0xb00091e00b11000b,0x991e01e9000b005,0x3b8c8c3b09909779,0x7c07c77d11df0990,0xb73b903b8c3b00bc,0x90707003b8c073,0x486890bc700d0df0,0xa884848998899947,0x488066001104e8a8,0xa4a3e499987841b9,0x49944066001104e4,0x1027f05f199b1df4,0x8af1b090001b0110,0x40bb91910001b0cb,0xe0107101b0acba08,0x84001b090993e073,0x107101b0a0ca01b0,0x9001b007011011e0,0x71b60bf0b37f400,0x7a484897979770b0,0x76670011000777a,0xb1710b00eb707709,0xf241df0ba48488b8,0x110001e0baa41d,0x902b0df65b64bf,0x8b8b4740b000b0b,0x888a8a1e848481e,0x80b0088066001100,0x341df4a5e48b8b87,0x110001e4ab41df,0x40090fa0df65b6cc,4]) (by decide +kernel)
def n37_d7_11 := decStates xRoots6 wBank 10 48 [0x71240027caa0009f,0x3edb0004f9a40013,0x307e000df6dc002,0x63f8004f8fc0013e,0x3052000cf4b40027,0x5c0004f8a40011e0,0x27c060300033d,0x70005fa5c0013e68,0x440009f4bc0027d2,0x1020017e408004f8,0x30180033db90009f,0x280013e318004f83,0x2ac0027c4a0009f1,0x632000479500011e,0x74250009d34c0027,0x4e83a0013a128005,0x9d4c40027530000,0x13a108005e84200,0x375320009d1b80,0x13a670004e816060,0x508806000cd01000,0x440011a0580c0019,0x88002b4220009d0,0x6a8004e9a80013a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_11 : LevelN true n37_T 7 n37_d7_11 := n37_g7 (decHints n37_P 1944 [0x4848884740b8b700,0x1100088daf78a88a,0xcf78b77008806600,0xa7a48481717170b7,0xcb706600112e0777,0x85b797770b797700,0x112e0777a7a484,0x498787941bdc7066,0x600110774e4a4a5e,0x4888947479864406,0x6001102e8a8a8848,0x1b0074c715bf8806,0x8b018b15bf9af00,0x7017101b0a6a0840,0xb7af2e05b00092e0,0x10e8ba0a48481e08,0xb68b6908b0110717,0x71717779000d0d05,0x777a6a774848791,0xd705b6769070114e,0x21df6bf797779790,0xb77541df1e77c774,0xd7058f75b2e73b03,0x6bf977990001e909,0x15f15f3b09900990,0x9907c77e11df3b,0xf3b073b73b025f7c,0xb15f09093b7bf915,0x9009d70077003,0x967979779790008f,0x7a6a7774c4848797,0x6907011007070077,0x48797779794c7067,0x441df7771011e748,0x7011000c676902e7,0x4a4404449868464c,0x8644066001104e4a,0x488872e84740b8b7,0x1e8daf78a8a8a748,0x30b8b78806600110,0x74867000b6bba847,0x102e8a8a40488894,0xe91df90088066001,0xb0acba0840901910,0x93f8e07017101b0c,0x17170b87f78b7700,0x12e02e7a7a484817,0x710b8b7cb7066001,0x70b7977007110b01,0x777a7a48485b7976,0x700dc706600112e0,0x100606400800097,0x10100c1e092e0771,0x60060161bcf90022,0x60660060a6a0840,0x11e0900011012e06,0xa060808404006016,0x601610060600a606,0xa1df47f00f0f7e0,0x60a6a0840060161,0xe05b00092e060161,0x6a48486916161772,0x6906661012e0767a,0x97790001e805b66,0x1e83b883b0660088,0x8083b83b08800880,0x83bc41df683b003b,0x800800660088080,0x7f9779900061b1b6,0x3b61b3b066006609,0x73b066006601b676,0xf615f3b003b6073b,0x66006609063b7b,0x969767700081f009,0x7a6a764848666966,0x6960101066000607,0x6b7a2f0008448660,0x1b01e1a21df770af,0x6f2e14848484801b,0x1e107705e10840d,0x51177550053e1077,0xa2f2e07400801115,0xe91e03e1700b31df,0x973e97979a79a971,0x6fbb77bb7bbbb779,0xcb3e7997a4fcbcb8,0x993e7cb7bb1e7bb7,0x943b40001e4751f9,0x43b0666900440977,0xb01e4004401e43b4,0x3b43b003b4043b43,0x40906660044040,0x41e9a44a4462e404,0x3e41e60efe41e61e,0xf88801e84151df48,0x21df23fd31df5d0d,0x48488db66db8448b,0x84844488451df488,0x45e8448448848484,0xf2488488db66db84,0x44b4b2200228251d,0x1e84841e8f4f884,0xc0df66c31df8080,0x40001e41e6484888,0xf34fe31df6d0df84,0xe41e106601e1c21d,0x1e11e4044044e11,0xb483e106601e1044,0x84481e9a44a1e841,0x2e484848481b661b,0xb8443e8442e84848,0x8b9994884881b661,0x8b8b994848778b9,0xa00a0668b6009011,0x93b90009772e9ed9,0xb7c77db01e900990,0x9900db7c03bdb7c3,0x5b7000c703b773b0,0x3b5b3b003b0c0907,0xe97b1e905b009090,0x90b0b9a0b9a7b7b2,0xdfc4f64f37f6af2e,0x311df68f841df621,0xb7b1e95af0b0b17f,0x9a1f0b0b27f0b2c7,0x990cf0b0b741df1e,0xb32f90b2e9941df,0x1901e69097798448,0x480484893b60001e,0x14021f688651df64,0x1901e6903b843b1e,0x4485e1613b663b1e,0xe048484e11e01e98,0x1011e01e15e01e13,0x441df984481e13e0,0x31df6691e1d21df9,0xf1e148481e14848a,0x84481e1b8f66141d,0x9093b60001e19779,0x843b1e14848901e6,0x63b1e1408844803b,0x802fe1901e6903b6,0x16660503e11e9844,0x8848481e1484811,0x606092e61e144804,0x448666060669e196,0x60a11a1192e11e98,0x84048481e1484806,0x607e106601e61e10,0x660066097791e606,0x6601e6a3b6a00906,0x6603b663b6066600,0x603b663b0666900,0x3b6063b03b060060]) (by decide +kernel)
def n37_d7_12 := decStates xRoots6 wBank 10 48 [0x607800279330009e,0x1cdd0004f03c0017,0x9c0027827018003,0x6010524f8800013c,0x7c010a4bd018292b,0x390fe048f25f9343,0x1a2fc010201a3f8,0x20345f8140d17e06,0xc49cbf004d12fc0,0x24071fc0216c5f8,0x62f8010200e3f801,0x7e00882071fc0401,0x4a0038fe0280e2,0x4071fc0082c071fc,0x38fe0080e2f80100,0x814071fc008960,0x1038ee0280e2f8,0x71fc09802071fc03,0x3f0180e2b9090040,0x16e0482a5f802dd9,0x52fc4c054bf09415,0x2a5f8180a97e0e82,0x13cfe010152fc0a0,0x27b002de17c00810,0x1114b70040811]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_12 : LevelN true n37_T 7 n37_d7_12 := n37_g7 (decHints n37_P 986 [0x1b71e4977941b2e4,0x7e41e710fe471b,0x440e41df77f9f0,0x44004407e401b1b,0x4044404044401e4,0x3340400400770044,0x5cf1df771e0df004,0x4400444045335522,0x700f41df2e04040,0x4401e90003e47e,0x44004405e401b1b,0x44040444004401e4,0x91e04004001b1b00,0x3e40440096690977,0x651df643b043b43b,0x43b43b03b404043b,0x901e404409060c60,0x977900040404844,0xb43b0966903e4044,0x3b043b43b03b4043,0xcc601e40440403b4,0xe400400404040906,0x603e404401e91e01,0x44401e404401e406,0x4006601e4044040,0x7770004400400404,0x607907007791f53f,0x77661e79bf8bf76,0x233212f77851df0,0x1155226255017710,0x677006610001175,0xaa77a000775e06,0x7662e766761e7aa,0xba00a233250f707,0xaa852b2b55115933,0x63e8d51df888a282,0xc71dfff1df661e87,0x23328b4bfb4b5791,0x2b551159110ba00a,0x1b08ba505aa8b52b,0xa9f44383e0708b00,0x5c392c8383435c23,0x45c3c4f3292c8383,0x9eb2435c73281b28,0x45c3311df42f390b,0xccabf447cc35f442,0x424822442844d4f7,0x3681df4647224422,0x881b482e43443344,0x44bbf81b85c78333,0x3831b87823e4d4f4,0x681df5c3383892c2,0xf6421b361df1b778,0x1b831b3777cce20d,0x4d1b7c1b4d44d41b,0x7c3331b71b440e1b,0x71e1b71b1b7775c7,0xf3777cc1b2d74487,0xd4361df661df8309,0x1b7741b41b2e4d44,0x24f333761df71b44,0x561df01fcbf775c7,0x47471e472847762f,0x771b7cbf1e41e73e,0xdf7fc71b4702df24,0x61df751df461b561,0x27e3cc778709f1b6,0x1b1e41e702fe48e3,0x2e41b71b733371b7,0x2111512323231b82,0x111551e192f511e,0xa4f2323232311d6f,0x5351232313523231,0x64153515af322323,0x4744428434343364,0x2c033004403e47,0xbabf888282888447,0xdb3e8baf8baf2e81,0x258844f66a7fdb22,0x41babf4242828825,0x25441e8aaf8aaf48,0x85f00071df52]) (by decide +kernel)
def n37_d7_13 := decStates xRoots6 wBank 10 48 [0x12f4af004082f4ee,0x3e5f8020413e7f00,0x8232dc461f8012,0x6058464b8021196e,0x3c01218af0642329,0x1a17ede8de0590c4,0x40c048bf25c7f005,0x70080917e050245f,0x12a4bf02c20048d,0x41217c128485f0,0x602c2427801090be,0x7e061385f8321215,0x3f80a020bf010772,0x41a0105f0020b010,0x8082f801008083f,0x417c00896041fc0,0x83f935020be12c,0x41dc050105f00205,0x13004083f8060040,0x107f124008107f0,0x614401020ee16801,0x2c0417c1b802041e,0x5be2fc014a4be3,0x600a1e5f002df97c,0x241f2f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_13 : LevelN true n37_T 7 n37_d7_13 := n37_g7 (decHints n37_P 1091 [0xe85c788827278887,0x6271df8222e87872,0x8282882525888776,0xb887873b83b5c782,0xf6764700952253b3,0xbf2470386371dfbb,0x34dc0df671df469b,0x471df1e31b221b1e,0x342247474571df66,0xe9f4771df64b6f2e,0x64b1e37221b711df,0x1e326261e3ab376,0x1df442421e025250,0x265003bf0064b4a7,0x88004b1e04b55022,0xb35f424282882525,0x25441e84b84b4841,0x6fe074f00971df52,0x84847e048481e40,0x8416fe2ae081e080,0x61e288080425284,0x282883535881e260,0xb887873b83b37323,0x83e0700952253b3,0x3b5e01e83b883bee,0xe21e3ae082e083b8,0xb83bde37e21e3251,0x1e2883b883b1e283,0x2691b247041e21e6,0xb51152772a00a233,0x3aa452b2b1b2b558,0x1e41bb71df5e4a34,0x4c871df0d96f1b1b,0xb4242435c77f237,0x425c392c9eb971df,0x292c9eba71df0b42,0x71df482e45c36af3,0xe46444862e488847,0x5558588242884361,0x1df0800555855587,0xe052255225822432,0xdf46006064262551,0x221df006c6f4281,0xe075502226552250,0x1e8444282823e071,0x55225441e8787484,0x88488700181df522,0x44e082e080044884,0x9fe081e083e0848,0x4252e2848406fe2,0x73be260065e28808,0x171df0b382381df2,0x21df2581df90b9eb,0x71df0b3242813f26,0x426f2424292c9eb0,0x276727774745e244,0xb262272221e6273e,0x64262767db030df1,0x662d62d62d42d43e,0xf66b0df222666226,0xcaf43e671e677b0d,0xaf4841e842827824,0x7877842824e8282c,0xdb28848f66b7f722,0x22e72722e70edb42,0xf667770c22777428,0xdb6b2f4ddb7db795,0x7ff81df42c7f2777,0xc81df271dfd81dfa,0x2d42d4b2f2d371df,0x75f22b7f7746862e,0xf5f702f222e81df7,0x7bddbf22fa81df77,0x841e8802df783447,0x2287227441e87874,0x2df487766a81df8,0xdf1b6dbf766b7f89,0x3746c7f6c81dfa02,0x2df883cc8744c7f4,0x67f867f8887888b0,0x81dfdb22db8224e8,0x4888dbdb8804f66d,0xdf88b02dfdb8881e,0xe857f857f4848a02,0xfdb22db822888443,0x76f42e863f66f81d,0x2274224483e48884,0x2828244464591df4,0x78224e87872e8348,0x2824638887669722,0x87873b83b8834828,0x9522552253b3b1e,0x41e8344282828870,0x255225441e878748,0x424288700691df52,0x123]) (by decide +kernel)
def n37_d7_14 := decStates xRoots6 wBank 10 48 [0x70741f2fc4c07cbf,0x7e0503e5f8180f97,0x2fc01700be0101f2,0x3f8029b17e00940,0x249f7087f7047f26,0x497e9b8124f89a0,0x92fc0c0249f4a8,0x18124f80c0495e10,0x1b0249f0c40927c1,0x9a4f8da3fa563f8,0x60b0af008c72bc02,0x621613e098584f80,0x304282fc020a09f0,0x457b863f8045093e,0x647f06c262bc0209,0x5f8045117ee20fe5,0x252fdc51fc022dc,0x79843f8046117e01,0x431bc0210caf7187,0x15e0103a4fb8e3f8,0x7207f0181d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_14 : LevelN true n37_T 7 n37_d7_14 := n37_g7 (decHints n37_P 1264 [0x4242186f42424242,0xf324242534242135,0x8883482828215317,0x2c022002203e8787,0x87023681df488700,0x83232698708361b9,0xb551153773a00a1e,0xdf1e8a282aa852b2,0x4ba55a3232886791,0x2b2b554baaa4b50b,0x4b4b8baa4b004ba5,0x3b324bfb8b4b0e8b,0xba3b5553ba323b23,0xa3b5553b1113b573,0x3baa3b003ba53baa,0x4b3b4b3b3b73e3b7,0x18b0b90071118b88,0x77998b787f71e8b1,0x65b78b66fbfb3e8b,0x1df5e7668b79007,0x979774234bec6e76,0x776bf7775bf5e7a7,0x19932324d9f10f7,0x71511552250b910,0x97799fb90efb1190,0xb9009922fb9774b9,0x90efb119661a1df0,0xb22fb9778b9779fb,0x4b2b77664b790074,0x900774b798f8e72b,0x770a1df4b6e7a797,0x55a66a32327797f7,0xfb100152b2b55115,0x3255001e59051b4b,0xa00a444f71df4432,0xa52b2b551150b229,0x771e4771e4aa4334,0xe0b2e07009000b88,0x420001b110000b00,0x5052d1df90500b42,0xb000b0b10b12e0,0x32660091e0951150,0x5e0606f8ffb1e032,0x1511552250b119fb,0x22663e07011fb000,0x61e060646ffb1e0,0x4e061100060b9006,0x606007700062266,0xb62b1e0677006060,0x880b1b3e060062,0xe0bee1dfce1df0b,0xcb0b0b9cf60b00bb,0x78b78b0b0bcb1df,0x480b0b6cfacf113e,0xb70b78b2cfe1dfbb,0xe70f1df97001e610,0x1e79790770661,0x2eb1e765b6900077,0xaa57671e67766323,0x6600652b2b551155,0xb0b0b10b10032326,0xdb1dfeb5b0b0b004,0xb00eb5beb5bae1df,0x9fac49f511500ebe,0x32320b0b49f008,0xc101014c00059f4c,0x4c005b05b0079f04,0x5150ac00089f69f0,0xc550656563232001,0xc055656552f0df0,0xb62b555aa54b774b,0xca1df65011052b2,0xb663fc3232625055,0x1155aa5fb6fb64b4,0x1df66100152b2b55,0x3f1df720b41ba42f,0x32329b0df20b83a8,0x9070055575557755,0x52b2b55aa5a66a,0x15f1df550707aaa,0x1b070b0b16ab31df,0x4b0b0b1a0b6f1df5,0x50b323251b07600b,0xa50b114b0b050b2e,0x11052b2b1b2b1e5a,0x51b2e51b3232550,0x2b555aa54b114b0c,0x1e51b1e052b2b1b,0xdf98c3b009e8f5c9,0x98c8c4b98c93b8f1,0x70096c93b2b64b3b,0xd970077759bc5007,0xb4b4b3b3b8c8c3bf,0x95bc5c54b774b3,0x8c3b9f1df73b5559,0x8c908c03b53b8c57,0x3b553b4b5573b73b,0x505700954b75900,0x15a33a2e4a4a3232,0x7440b22752b2b551,0x7077a04e7a6f977,0xe7323203f779791e,0x7511552251001998,0x3232cb7770b71117,0xb55115a33a2e4774,0x440b00752b2]) (by decide +kernel)
def n37_d7_15 := decStates xRoots6 wBank 10 48 [0x21bdc91fc02210bf,0x7ee58fe010425fb9,0x2fc0c058bf005382,0x24f8080b17e0502c,0x14b7004652fc0219,0x310de010c45786c3,0x4362b4b7004ad2fc,0x58b0e61760327257,0x1d2bdcd1fc02160b,0x13a3f8444e95e031,0x71fc02294bb7387f,0x7e380685bba03fb9,0x24c0227dd11fd051,0x6690044f8920113e,0x7dd2008bf0f4022b,0x5f8180113e9d0045,0x41b0100237c57008,0x804778720200477,0x6f04c01008df0180,0xc0119e18002011,0x22bc1b0180233c0b,0x3e0c8260119e4100,0x18c022]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_15 : LevelN true n37_T 7 n37_d7_15 := n37_g7 (decHints n37_P 1138 [0x2885c3902484831b,0x3e84b81b831b3238,0x452b2b551152aa2,0x2503fe21b1b1e840,0x880803b1e283b83b,0x42461e2600600fe2,0x290063848c31df4b,0xb4644323262ab0df,0xb2b551153aa31e44,0xbfb1b68444800852,0x2c151512505fcb75,0x92c151527f0b529,0xb91b1df0ab1df152,0x701b094e070901,0x5657540915711b60,0x906650755651170,0xdf90bb1df1b61b60,0xb056c905909bc2b1,0x55004b1df0954e02,0x1b61b60091e04b09,0x51e01e51b61b61e5,0x3b1df4b5551d1df5,0x5231df2e01e54bbc,0x1e51e05555b1dfae,0x71e2725112b711b2,0x2252525251170525,0x3233323e3252e252,0x3344424441412323,0x6521b1112221b2e2,0x322633221b222600,0x62e0b10b1326231b,0x661b0b1b1110b0b6,0x61b0b64b5c64b333,0x621b32661e0b4b66,0x3063033e0b10b132,0xb110b0b4b0061b0b,0xb5c64b333661b0b1,0xacba3232661e0b64,0x53060336cb6cb6cb,0x3630bbb52b2b5511,0x233b322e6bb1b663,0xb23b3b51511e2322,0x112223b1111e20e3,0x23b2226003b523b1,0x13b13e243b2223b2,0xf60e3b23b223b3b5,0xdf23b1111e2141d,0x23b2226003b23b6a,0xa22322233b3223b2,0xa1e20e3b23b3b5a5,0x3b23baaa2223baa,0x234b3223b223b260,0xb5663e0b5a5a326,0x554b0e2b6554baaa,0x220b0b64baaa0b0b,0x64b0b101013e0b,0xb64b4b64b110b4b,0x6cb65a5a3232661e,0x52b2b55aa51001cb,0x3232666bb766110b,0x2b2b10c0525a5a22,0x22b2b22b252aa21,0xe244b2251e25521e,0x222db6db24b1db11,0xe24b2e21e624b211,0x4ba4d1dfa3232261,0x65511555331df056,0x321e501105550e2b,0x5511564e3b5a5a32,0xaaa3b3b553baaa3b,0xbcb1df98cf63b63b,0xf92e07993e0956fb,0x75e07bb11e03e745,0x5e0792b1e03e7d2f,0xb4c1df91b61b64b7,0x1e0966f4bdb1df9e,0xc009004b9906602b,0x726630df6290f996,0x5f797977702e777f,0x9070077705f7779a,0x1b518b110bc2f707,0xf72e1df8bf9900b5,0xc5b2e953f0066c0d,0x70cfb1b69603af8,0x67ec1b6061fb1b67,0xb0b10b10048489,0x70112e06061e00b,0x906007006775e070,0x32321e092e0719f0,0xb000b00b0b10b100,0x7511555022265000,0x1e0b66223e071e0,0x961b110b71110b1e,0x1df2200660b67666,0x60606060006069ed,0x96e06060]) (by decide +kernel)
def n37_d7_16 := decStates xRoots6 wBank 10 48 [0x71280227cae0089f,0x3e6a0044f8440115,0x27c640088f2ac022,0x4679a60113e6a804,0x2c30008cf06c1900,0x116e0d8600119e0,0x42e2fc2d0b8bf1c0,0x485c5780c1715e00,0x3b1a0bf2402e2bc1,0x623413e008d05f9,0x70e0482fc191a0af,0x5e03090578022417,0x2c060accf0182b2,0x6570564f8261593e,0x3d3b0ac9f0c42b27,0x5a781599e9e0565,0x406124af064aa2bc,0x18fe1e8de0c89257,0x132cbf0053d2fdd,0xfe3f8fe060fc5f8,0x6030af030522bd2d,0x26697e009985f80,0x28202fc04328bf0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_16 : LevelN true n37_T 7 n37_d7_16 := n37_g7 (decHints n37_P 1268 [0xb00b00e0b0088,0x6060110b01110b0,0x60647ffd1df4e,0x1e092e0606060606,0xe0b1e00b10b14242,0x922263b511500960,0xb0b00700667d8f3b,0xb0b1e00b0b88660,0x69671110b9110b00,0x767677000b0b007,0xb606906663e0762e,0x601b6761b61b6761,0x9971e1df97066006,0x60c1df6006601e7,0x6609069600661e09,0x1e6060f009006600,0xe676661e09076077,0x6660600066766771,0x7000760076761e7,0x776096000660006,0x674cf64b7600760,0xbeb93e6fb1df1e60,0x691e066000699695,0x9692e1df1e600bb6,0x9c0df691e0851df6,0x244b426691e60069,0x10b662e0b10b1426,0xbb0df64b222660b1,0x1e0b4b6660b0b64b,0xe1dfa241df4b0b66,0x75b8b1b6563b0df4,0x50b0b10b1553232,0x5111e522265550b,0xba3232550055011,0xb5115550b0b550ba,0xbcb0df3b4b0e2b63,0x4b32325500556110,0xbf6d7f64b5b4e1df,0x5562261e5225554,0xa1b2a4b81b266550,0x2202064bdb5e284b,0x2e20002b2b22b033,0x8208a8a1e2323220,0x30b22b2b22112228,0x41df4b4363e20063,0x5b436030b0dfcca3,0x3400441410304e37,0x2205115550222653,0xb10b1003232332e0,0x5022265000b001e0,0x73e071110051155,0x1e0b10b10048483e,0x70112e06061e00b0,0x2e0b00223e073e0,0x110b01110b0000b,0xb02e0b00888e0606,0x10b01110b0000b00,0x61e706228e060601,0x2b2b60060600060,0x6663e0600060600,0x6006060006061e7,0x32323e060006062e,0x6eb64beb4b5beb4b,0x6066500022000eb,0xb5e6004b0060064b,0x6ebeb60eeb5beb5,0xb006006bb1e06600,0x8a8a3232221e600b,0xb2b2211200228820,0x1553232226330b22,0x2500071e57056717,0x2550110107511552,0x71e576557a7a323,0xb73b2b2b3b511506,0xb61b61b655611610,0x606601b61b61b61,0xf4b4beb5c1df4b60,0xdf4bebae1df6c1d,0xf908c1df0906607f,0x90660006c6c531d,0x1df0900950665090,0x565632320c0f007c,0x150762e570567a7a,0x10752b2b62b5551,0x2b00b1b65055011,0x75b0110b1b670657,0x3200d1b5574c7170,0x71718b001b0a0a32,0xb2b550511509b1df,0xe0a505aa8b52b2b1,0x570576a6a7732321,0xb72b1e511500073e,0x1df55100011752b2,0x703b03b1e75c7738,0x9d75a0f72b1e792e,0xe732323b00709975,0x725577794e701011,0xc710701175115522,0x80b36766340b1b24,0x30b9eaf0b36761b2,0x630b401df0b493a2,0x73a]) (by decide +kernel)
def n37_d7_17 := decStates xRoots6 wBank 10 48 [0x70050b2fc04080bf,0x7e050965f8088317,0x2fc01750bf004442,0x65f8feeb0fe2bbaa,0x40a3bc811fdd71f,0x77826008146f80c0,0x4d6028bf1d801028,0x78f40513e0d8144f,0x5f1fc0117cbf7607,0x17e5d0fe009745f8,0x6010bf1e07f00478,0x260213e030085791,0x6c0427c310109f0,0x61c808578600215e,0x7cbb1fc2d1fdd91f,0x97e860025f8703,0x12fd0a004bf434,0x50025f8c60097e87,0x4a004bf150012fdd,0x1500095e8a0025f8,0x776c012bc64004af,0xee0f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_17 : LevelN true n37_T 7 n37_d7_17 := n37_g7 (decHints n37_P 1012 [0x3a630b37f501df0b,0x2df75b61bb7f8447,0xb9eb1741df14f60,0x192c1515051b50b9,0x715711b981df51b5,0x112b711b0ce5f095,0x32329051b071b557,0x900b0050b1e54b0b,0xe2b1b55aa5a6a0b,0x32325509aaa00555,0x171cb051b1e5bbcb,0x2b55aa50ab1df577,0x51b323255011052b,0x1710c051b1e54b4b,0x1b2b555aa51b5577,0x323250551e052b2b,0x5071e57057577a7a,0x11010752b2b5511,0x7770c0cbfa81df55,0x81df7710561dfdbf,0xdf4d9e7f76761dfe,0x797977004e736401,0x97775d1dfc3f7a5f,0xf738f7e7f77007e7,0x2779777f7f18f7b1,0x577a5a52e7a7a323,0x2b0b5572b2b75511,0xdf091dfeb7eb772b,0xb0b323275b5bb861,0x115a5a52e0ba0bab,0x5578f0e2b8d1df55,0xba09f840b0b7110b,0x2c888309f3238224,0xb55115a2a22e8a8a,0xdbdb1e87330b52b2,0x2c7f275b3bb4c7f8,0x4a4abb442c444323,0xe2bcc55115a3a32e,0x1df447220b5552f0,0x45c32841dfeaf358,0xb90bf6f0b993232,0xe1df5771010992e,0x110b0b5115559222,0x99220b0b770b9771,0x77001e0b90bb4f0b,0xb99dd1df1171110b,0x791e7eb220b0b770,0xbeb7666eb1e7001e,0x792e7eb7b3f772b2,0x773e1df77009bf3e,0xd1df65f791f72cf7,0xb3232771e1df777f,0x999eb1e9eb9994b4,0x22092e1df5b05b6,0x60eb95090e2beb9,0xb32329920f9eb999,0x941df9ebeb3e94b4,0x1b3af3e1df5b65b6,0xc5f666eb95991b22,0x71fdd1dfebcd1df9,0x55e737323272ebeb,0x72b2b75511577a5a,0x232eb7eb77000b55,0xf2c2e0b4b0b4b0b3,0x1df55115a5a5a41d,0x7110b55fbf0e2b5e,0x8883ebf323820b0b,0x5115a2a21e84b84b,0xdb1e87000b52b2b5,0xb1e43232291df2db,0xa3b41df2c2e44b44,0x6f0e2bcc55115a3,0x5c391df447000b55,0x91df770eb52b000b,0xdf275b701010b1b4,0x3591df763040bb61,0x5256651b2772080b,0x6651615841b67109,0x1b6d3f651615841b,0x1b65b705d1df5161,0x2825b70f7f565161,0x1e87873b83b37323,0x7009522552253b3b,0xb73b1b71b6767688,0x655665773b3b4e73,0x76d5f77007099756,0x4e73b73b1b71b676,0x9756655665773b3b,0x323282e3f7700709,0x2b2b551153e87837,0x887330b5]) (by decide +kernel)
def n37_d7_18 := decStates xRoots6 wBank 10 43 [0x60188f7747f3047f,0x5e618be6180c47a7,0x1bddf1bc5e1bdde1,0x5e93c37a2637a0e,0x20ad0642c2b4012f,0x5117a009425e8321,0x53f2f401094bd004,0xa2a5f0020e97a00,0x14ccbe005e02f80,0x40f17c1283c5f0,0x60181e2b801078be,0x7c1783c5b0160f13,0x9c064e4ee080212,0x6009fc1380c009dc,0x4be09c012f84004,0x6704e9f00c670800,0x40018ae02c27018,0x70441395cf090457,0x1e02c27278d709ca,0x5bc44f016201]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_18 : LevelN true n37_T 7 n37_d7_18 := n37_g7 (decHints n37_P 1430 [0x551159e737323272,0xcb7711710b752b2b,0x73b3b3e737323272,0x2b0b752b2b551157,0x6e329e3dc772b2b7,0x23e41e242e21e432,0x2df02fe23331e65e,0x61e292e21e79e2c0,0x64e200665e29292e,0x292e61e21e709fe2,0x1fe29200661e292e,0x696e21e0c02fe260,0x22b260065e296060,0xdf4c9e05e6ae22b2,0xe069f6e0fcf4c7e1,0xe0eb1df6e0931df2,0x83b02fe36e050052,0xe2880803b56e283b,0x2fe21e37e260065,0x8083b252e283b83b,0x60065e2c41df6880,0x6601e63b663bbe2,0x73b73b60063b663b,0x3b50063b3b03b60,0x3b663b066015f606,0xb506506600fb1df6,0x63b663b6003b1e03,0x60063b663b56651e,0x63b1e53b6573b73b,0xb56657bf615f6060,0x566000c1df63b663,0x26003b05053b5565,0xb8884488c61df228,0x224484884b22824,0x606605e6dbdb1e80,0x6604b8b1c4b6002e,0x601c606065006660,0x60029f60602e606,0x4866006606006060,0x8848481e1484848,0xe0df8bfe1df8b480,0x2e67e15556661e13,0x7660069e166009cf,0x57573b73bdbdb766,0x775661e73b3b2e75,0x825b7775b7070755,0x78844a2aa2a8a472,0x11a1aa1a1a192f17,0x771174f1df551117,0x77a5aa5a3ba3b74b,0x74b4b75757773b3b,0x7794e7a7aa7a7a1e,0x74443434328430f7,0x1df533554453e474,0xb3434328444700bf,0x453b3b1e47473b43,0x3284447009533554,0x3377e47474443434,0x54443232e471b797,0x40055541e5454755,0x5242454424051df0,0x1b3255451e053355,0xdf4ef1df401b1b63,0xf41df001b0fc1e0,0x75503331b552250,0x34343884443e071e,0x33552255e4747444,0x32be344700df1df5,0x524255524251e46e,0x1e05225522542e05,0xe07e425252525333,0x41e042e04001e49,0x4221e42221e409fe,0x2421e52e40045225,0x5225422444040445,0x52024242242700fc,0xf4f4e48447422252,0xe2884484833451df,0x434424443b43b441,0x21b2e2521b2e2334,0x33221b1e26006375,0xb43b332326323373,0x275773b3b1e47473,0x102df47522555722,0xc74847700943343,0xb8094402df566544,0x773b3b1e47473b43,0x43343202df475225,0x73e4700955733375,0x53e4e4f4e4f444cc,0x43502df4302df522,0xe25e490095335433,0x1b2e21e33e41e242,0x231e2624e31e61e2,0x43b43b302e31e23,0x4043b43b4e040,0x4ce046e01e44e06,0x352255524251e41e,0xe35225522542e01e,0x51e3252525e31e01,0x52e243b43b3e3252,0x252e242e03e352e2,0x252321e31e03e31e,0x3b43b3e31e21e31e,0xf64404043b25ae24,0xe26006c8fae2651d,0xe71e2600fe232232,0xae20c606060cae21,0xfe232232e2600625,0x3b43b2e2c02df601,0x1e040043b43b1e04,0x407fe06001e42e04,0x3e41e01e47e0400,0x9fe01e42e041e040,0x4001e42e020040,0xe42e041e04003e40,0x5e0409fe01]) (by decide +kernel)
def n37_d7 : List (List Nat) := ((((n37_d7_0 ++ n37_d7_1) ++ (n37_d7_2 ++ n37_d7_3)) ++ ((n37_d7_4 ++ n37_d7_5) ++ (n37_d7_6 ++ (n37_d7_7 ++ n37_d7_8)))) ++ (((n37_d7_9 ++ n37_d7_10) ++ (n37_d7_11 ++ (n37_d7_12 ++ n37_d7_13))) ++ ((n37_d7_14 ++ n37_d7_15) ++ (n37_d7_16 ++ (n37_d7_17 ++ n37_d7_18)))))
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n37_l7_0 n37_l7_1) (LevelN_append n37_l7_2 n37_l7_3)) (LevelN_append (LevelN_append n37_l7_4 n37_l7_5) (LevelN_append n37_l7_6 (LevelN_append n37_l7_7 n37_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n37_l7_9 n37_l7_10) (LevelN_append n37_l7_11 (LevelN_append n37_l7_12 n37_l7_13))) (LevelN_append (LevelN_append n37_l7_14 n37_l7_15) (LevelN_append n37_l7_16 (LevelN_append n37_l7_17 n37_l7_18)))))
def n37_x7 := toC16 n37_d7
set_option maxHeartbeats 0 in
theorem n37_len7 : 907 = n37_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 907) (nx := n37_x7) hs n37_cfg n37_l7 n37_len7 rfl
def n37_d8_0 := decStates xRoots6 wBank 10 48 [0x700c552fc0328cbf,0x7e000aa4f8202a95,0x2bc311549f004552,0x4f80a0c15e0c8aa,0x60af00c182fc0706,0xc17e000304f8200,0x41827c06060af004,0x4830578620c13e09,0x505caf004532fc1,0x200b95e0182e5f8,0x70081727c0005c9f,0x5e0302e578020b97,0x7905f78c5f064172,0x6000ac4f8062b17e,0x7c021589f1045627,0x295e8b8fe008ac5,0x4052bc07014af03c,0xa578000291e01,0x2014af058052bc0,0x260295e0080a578,0x706c052bc0b014af,0x4c5f8c03f8160291,0x71]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_0 : LevelN true n37_T 8 n37_d8_0 := n37_g8 (decHints n37_P 3462 [0xdf1c4b84487b7b4b,0x1df114b7b7b4bcc1,0x61b1b67774b4b77c,0x66006604b4b1c4b,0x8b4b4b8dbb70074b,0x6d4b7d770e1c4b4b,0x821e1df7828277bb,0x878a88a88acf4b82,0xf7885b4b8881184b,0x448bb233244ac1d,0x4488890090330022,0x52dbdb6e84bb4bb,0xa28029b500025b00,0x2202df002a00280,0x3352121252002df0,0x5e0223e033323323,0x230203232323232,0x83e0220848401e3,0x88844420024e022,0xb42df880a48088a,0x80101080942df88,0x62df980805b5b808,0x8b98b90008343485,0x481e400661e04400,0x8484084008484048,0x6004408048800440,0x3df88a8808008006,0x82d43df878aa886a,0x73df8282a93df782,0x5b5b888118083dff,0x32328244793df788,0x8bb4842c4488835d,0x903300220441e8bb,0xb22323dbdb1e8900,0xb3e31e2e43df5e2d,0xbae329e3232b32b2,0x2e30006001e21ed,0x233e21e3031e01e2,0xa22282a2323302e3,0xf43df222b53df222,0x32b2b1e322121222,0xe32ce32a3df3232b,0x43031e284842e323,0x360061e31e288080,0x2e02b03e33e21e32,0xf5f010203030202b,0x101100506c001000,0x6de000f6e095f500,0xe04bfbf1f4b5e05e,0xb6b4e070f6e0a3f6,0x6060381df251df6,0xe099976b0561df6b,0x7b0f780f77671b65,0x61b600661e0662e0,0xe7066006601b6767,0x6062f06fd6006601,0x70f00bd0066006,0x87b7b9aa0aa4b04b,0xb4bcc1df1c4ba844,0x5c1df114b7b4baa4,0x4b61b1b67774b4b7,0x79066006604b4b1c,0x4b8b4b4bf2f97000,0xb90fbb774b0e1c4b,0x52e05077bbc0f4,0xa0001c0a0803030,0x66e0501010507b0,0xe01b61b61b61b6de,0xe01c6e01c8b1c8b5,0x6809c6b8b4e062f6,0x8b1c01c8ba086404,0x2df010106b07b99a,0xb1b6905b05b09026,0x8bb0f9ad8b900061,0xb61b600661e06600,0xb066006601b61b61,0x61c6006601c8b1c8,0x20f0066006601c0,0xca1c1ca84480a3f0,0x3df112c7b7b2c7b2,0xb6e2f67775b5b749,0xb1c4b8b1b71f1b61,0x72c8b8b1e1c0e4b8,0x79066006602c7,0x2cd0ff1fc1fb0f97,0x2df0102030302077,0x20205090010003f,0x5e6000501010505,0x60090ffbc1ffbbe,0x2ee0bdae020f9e,0x2e092e04f2df0020,0xffbbe05e62e0101,0x2e066e0600c0ffbd,0x2df002000209fe06,0x2b002b7e092e05f,0x3e01e700067e05e6,0xee064e066e062e06,0x3df1c66a02630362,0x10607b66aa66607a,0x60662b02b6606010,0x1c4b6002e606607e,0xc606061e06604b8b,0x6fd6603e606601,0x6600660600606006,0x7baa1ca1c1ca8448,0x7393df112c7b7b2c,0xb61b641f67775b5b,0x1cbb8b1c8b1b72f1,0x660778b8b1e1cbb,0xf82f2c70072c0660,0x52b2772c43f33fb5,0x5e1223535222b21e,0xe15104f55528f555,0x5215152523e11e21,0x252e142421e15525,0xe061f000fe102202,0x1df7bb54b52e1511,0x487a1df4bbb5752e,0xbaa11dc1df1bba84,0x1174b4b71bb4b774,0x9bb52254e1bb2442,0x3e1bb188900bb0cd,0x538e5111bb11bbbb,0x2df555a2e1a1853,0xe51e151ff1df5553,0x1e11e53e11e51511,0xfe11e0801e14848,0x4805e1511e031f00,0x6b6b0a2e1a188404,0x1842df6b6b0c42df,0x4428905b05b09019,0x1dd8b98bcd910128,0x1e148481e106603e,0x3e1066000fe10840,0xb6b06f2df6b06060,0x3df6b0923df6b6b0,0x9000909906b6b0a2,0x61b261b260b61b0b,0xb066000b0b01b61b,0xf0bcd90b01f93f0,0xbed6000b0b0bb0bf,0x10b10b1e031f00,0xb0b0d1f0632f6,0x448061f0051f0066,0xc5843df772ca11a8,0xf2c575b93df72c52,0xb5b712ce73dfd73d,0xbe1f424673f21175,0xf3e1bb1bb111881,0xf912f52251e12cf,0x221112c119002c05,0x53df5555e1223535,0xb22b255943df555c,0x252242425e151552,0x2fe10220221e125,0x511e051f01e15225,0x34222e1512252251,0xe18a3df161a12235,0xdf665d53df665aa1,0x662b22b265161a43,0x2203e21e142424e1,0xed662267e157e14,0xe320262e164e1660,0xfe31e16b06b03e11,0x312e32e12e35e102,0x16b06b03e120421e,0x1e142421e102201e,0x53e1022000fe11e2,0x9f775753e1df7757,0xdf112e7a77a8448b,0x3b7723324b7774c1,0x75570e2b7552253b,0x3b73bdbdb7007099,0x6809995b7775b7e7,0xa3b905b3ba086404,0x742df790d42df790,0x6990162df0101090,0xf97799000261b1b2,0x2b962b690066045,0x6601b6763b61b3b,0x3b6073b73b0660,0x5b600660903b5b3b,0xb606e305b0090906,0x233633e26060660d,0xb331e21b5e21b223,0xe31e21edbee32b32,0x601e32392e31e292,0x9997908f2df7060,0xdf00090790b23df7,0x61b26761b6990a33,0x66006601b6761b2,0x6601e7997d2f97,0xb9600661e09066c6,0x6c600660902b62b2,0x7a844806c0090906,0x5751e7aa779a3df7,0x73df77575c93df77,0x725b777293df117c,0x73b73bdbdb373236,0xb7552251e73b3b4e,0xb7700709975570e2,0xa6263636265b7775,0x6162e5a6669f2df6,0x2b6552b62b61e51,0x566556655e62b61e,0x5666556651e76006,0x555665e5f606069b,0x5655656600665566,0x2b2552b205050505,0x515525523e11e255,0x2523533552252521,0x105550555159e1ab,0x20252e14224221e,0x1e1511e02e15ee1,0x6060ac92b0acac2b,0xac0acac0661dfac0,0x1b31b261e0990ac0,0xb30f923f81f19263,0x60f950161651e01c,0x601b61b61b61b66c,0xe3fcbd5fcb600606,0x6011f9088f090660,0xb2e070f00060f906,0x85b4b2b4b5b4b2b4,0x1e1ec1df15b11844,0x5b4b5b4b15b11e4b,0xb9e114f128343428,0x6fa8f04b068f21f4,0x148481e148481e11,0xf4b42f4bee114f11,0x3e184481e5b1e1e3,0x52f1844815b11e5b,0x5e10cf65ffbf40f1,0xb05b5b2b0de14848,0xb05b03e180405b92,0x5b05b05b05b01915,0xf21f910128343428,0x102f75f30f953ff3,0x48040881e14848ce,0x6f94e152f09e14,0xe25e111f9a3f013f,0x52552b2552b23e11,0x221e152521515525,0x21e1422422352235,0x5505551508fe1020,0x60601e11e053e105,0x2b00b6c0af2df6c0,0xb0e53dfc23df6c6c,0x906c06c06c92b6c2,0xb61b0b6c006c009,0x1b61b631b2631b26,0x34f10b600600b0b0,0xb44f0b21f910ba5f,0x74f00b00b0b04b0,0x5010b10b51e006f9,0xe0f000b0b0ac60f9,0x61f0085f060f9000,0x5b2b2e5b3e184480,0x1e5b15b15b5b2b0e,0x34ab26f2848481e1,0x148481e1324f3428,0x44fee114f1114f3e,0xf2cf5e1d5ff1f38f,0x30fd3f033f0b1f91,0x2b252523e11e21e1,0x552552151552b255,0x52235352242421e1,0xfe10220221e135ab,0xf052e15565655504,0x1e01155e1511e085,0x2b6e01011e03e1,0x1e148481e1002b0,0xce13020302042e08,0xe074f01e101152f0,0xe198f2e063f088f2,0x2bce0bf2df3e001f,0x1a3df0002b0002b0,0xf4c30203026e05e6,0x1013f6e042f4c38,0x3e0e0f2e078f0100,0x41e010501053e0ac,0x15b15b05b03e180,0x40081e148481e11e,0x3f00c5f1e152f7e1,0xf5a5223535221e1b,0xf53df555a555cf2d,0x522b23e5723df555,0x2b515122b2552b2b,0x2252262262626262,0xc08f0c0220225226,0xe0552625522564f0,0xf05622555225e8f2,0x5525229b5521e058,0xb616125502502525,0x61b6001b761611b1,0x66ac660661b6767,0xb12263331b260069,0xf53355115001cbc,0x6606601b661b0ba,0x66060a0fcb6cb60]) (by decide +kernel)
def n37_d8_1 := decStates xRoots6 wBank 10 48 [0x6008662fc1a198be,0x7c0987c5f0b43317,0xe87e0183a2b83e1,0x61986a5f81e1a96e,0x7c340d4bf01c352f,0x2015e520fe0106a5,0x406310af5007f019,0x197e0098a5f9883f,0x1464bf20c7f0048,0x20897e000224f8,0x42fc33070bf0447f,0x38578060e17e0383,0x70bf0001c27c100,0xe17e0d0385f000,0x41c2fc02070bf0d,0xc838578160e13e0,0x4021ecbf0ec1c2f8,0x381e5fbca3fa383f,0x6703cb700c0f2fc0,0x793e0801e578,0x60540f2dc0003cbf,0x480797]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_1 : LevelN true n37_T 8 n37_d8_1 := n37_g8 (decHints n37_P 3415 [0x4421b42442442343,0x322e3433424245e3,0x4222e433305e352e,0x661b1e34225e42e3,0x1e324241e3431b,0xb11b1b0b10b11e0b,0x1b0b1b0b1b1b0b10,0x900b0b6c60b00b0b,0xb0b960b06b00b0b,0x60b01b6326231b32,0x5002e0b10b100660,0xf25f525f33365511,0x2661e0ba0f0066a0,0x200205e34242424,0xe02e302201e43430,0x1e01e3022042e343,0x320201e302e355f3,0x656262828232ce35,0x802202252263e235,0x58565556a0df8b8f,0x592e055262552255,0x522552255565655,0x51e2551e22e51e09,0x2252522550222522,0x22ab3e21b21b2828,0x7a0df8c8f86202ab,0x883f5254f255225,0x522552251cf90d8f,0x25252ab22ab29009,0xb21b21b282822525,0x83b0df86202e29ba,0x9b526b0df25fa0df,0xdf905b0df085225,0xb29009522552251b,0x2828225252525ab9,0xb23ab3222331b21b,0xb0df84b0df862029,0x9b53820df3552250,0x252b0df907b0df08,0xb339b29009533552,0x1df11353525252a,0xe158e11b11781df0,0x2254e1ab256cf427,0x2e242421e105055,0x257004b5225de142,0x3b20c223321b5225,0x2025220e2b1e252,0x25211222154b11e2,0x525220c052220505,0x76cb2e600053e2,0x260069066ac66066,0x55115001cbcb1244,0x760cb6cb60b4b522,0x20c22332660604b0,0x22b2b12b2b21213b,0x25220e2b1e25255,0x20c052510c11e202,0x525ab0df251111e,0x60b252251e252205,0xb4b0b10b11e0b60b,0xb00b0b005051016,0x6b00b0b900b0b6c6,0xe0b10b14242960b0,0xb0df54b1110b5002,0x4bbb0df54b222659,0x1e0b4b00604b0b06,0x2df6a62636362666,0x1e516162e5a666df,0x6161e016552b62b6,0x4b6006566556655e,0x5666556654bfbe6f,0x65539f60606cb0df,0x5656600665665556,0x2322205050505565,0x252212220c212223,0x202222b212122b1e,0x9b2e21e704fe2622,0x29b2e20c606061e2,0x3238e261e260064e,0xb2522a2220c2a222,0xb22b22122b212122,0xfe26222022211222,0xc606069b6e21e702,0x268e2600629b9e20,0x212220212223234e,0x12122b1e20222022,0xe20c0df9e25222b2,0x92e01e202e21e0c9,0x36e206e21e05e202,0x222a22202a22232,0x122b212122b20222,0xe252211222b22b22,0xe293e06e21e0c04f,0x82000fe21e01e202,0x1832e4aa3df881d8,0x2093df82c8787881,0xe87874843af74428,0x6629f72278228441,0xdf874ea3df478887,0x7173e1ba3df179d2,0xc0df78f83df72c2e,0x1711184f11b74846,0x9f57751e15173e17,0x5535335525117001,0x52b555152e151ab2,0x8481e1055502e52b,0x506fe11e02e52e14,0xdf4781e57e11e01e,0x3df778d2df874fa3,0x3df1172b775b77ca,0x7dbe83df72c77707,0xb75b5c75c77bc0df,0xc75773b3b4e73b73,0xb770095b77755750,0x2df499877b9975b5,0x3c97b22df89947b7,0x91719979c97a62df,0xc4e97979797c52df,0x9971e98af9997993,0xdf771d0df73c3c77,0xd0dfcbcb2d0dffc0,0x3c77cb7cb3e79970,0x993e7cb73d0df977,0x8740b3df478765f9,0x9c77da3df776d2df,0x7b2e7f63df117077,0x5d0df77c6f79d0df,0x7cb77afbe76d0df7,0x7d3f782f2c77993e,0x3c97ab2993733992,0xb757591719579c97,0x73c3c77b99572b72,0xfcbcb07f0af774af,0xb7cb2e71e97997f9,0xf9973c979773c77c,0x7b0f97992e7cb79a,0x397971e9730f9997,0x323332b2b32b2b1e,0xe2b331e2333b272,0x7742322e36202532,0xe32231e6371e2334,0x3323337227673772,0x6663732023732626,0x660660066076767,0x742263337296606b,0x6767633662266647,0x4442e6766767671e,0x7878811844a88a88,0x33732282c1df8bb8,0xb2f7337822844872,0x26e8474744888766,0x288a288258825b85,0x8252121252333a48,0x1e73332332980208,0x82832db667882288,0x232323267f1e3823,0x1e84884422484843,0x88282876657f8822,0x8a48889888a02df8,0x2e8141488444a41e,0xcaf868844898885b,0x84476678448f8f77,0x481e4ecf1e488484,0x41e84882e4848448,0x2824884887667884,0x88998282582df8b8,0xe80860011044a88a,0x8623329688086b01,0x63368228dcf77b2f,0x884848fcf4488844,0x8876646f88846684,0xfa2df3ab31e64848,0x3242422333442842,0x322e3f6f3362621e,0x67f2e3422474749e,0x221becffcf4ccf64,0x61e3ab37664b1e37,0x2e33b272321e3262,0x323620232b2b31e2,0x767377747433321e,0x7333221e6371e233,0xb6ef2df0b663632,0x6000b0b01b61b1b6,0x6632326b4f600606,0x7f6b2f42f0df44b6,0x3336662266646f65,0x83e673e67aaf6baf,0x244aa88aa3df88a8,0x88118aa3282343aa,0x4888763df82c8787,0x7874843732328274,0xf7337822888441e8,0x4a41e8a42e876659,0x8868080814140844,0x4848446808088808,0x848481e4ccf1e488,0x1e84882e48484484,0x4884885e68844886,0x2282a23231e64848,0x33322121222333a2,0x362226222332b32b,0x1e28484ee323321e,0x63e33e2884884383,0x8a21e31e21e3231e,0x121223331d383a42,0x4848432382821e32,0x38388488482e3422,0x66b4f1e3882288de,0xb661e328281e3837,0x1b031b60b6ff2df0,0x6066000b0b04b6,0xb6996626267f0df6,0x66969698daf81e64,0x69e4f69222666226,0xa433a3a3333e691e,0x8141458333a42888,0x80888332b32b3335,0xe488488404fe3980,0x88441e8488482e31,0xe38371b7ef0df3e3,0x353355251e348481,0x555003df5a5ab255,0x1e52b52b3e5655a,0x1e05e51b676761b6,0x592e05551b3e51e7,0x517150ce51e0905e,0x971df1b0016150,0x6b6e0607070bbf6,0x1750017712442900,0x1b6607522555011,0x2e07070070070777,0xdf8748d1df478111,0xbb2e71711a11a4b1,0x17111724421c1df7,0x88700faf52252e15,0x1aa5e176e1710bf1,0xa11e53f1df41e51a,0x51e15e5111a11151,0x848811b02fe152e1,0xe01e5de11e01e548,0xf85535702df3de51,0xe1602df151a1df1d,0x5550555151e1aa1,0x11e53e11e51511e5,0x11e052e14884881e,0xdf901e11e02e15ee,0x1df1af0d02df601,0xc72df4d01df48094,0xa1822df8801df840,0xa1e1862df1c01df1,0x5b05b0901d7f1e1a,0x9f77eaf101844890,0x4881e101b1b01e16,0xee10840b6f2e1488,0x5053e107702e1d7f,0x990505782df8b0,0xa922df800d72df4,0xe01011aa11962df1,0x4429006b006b0093,0x1e1f01df77faf102,0xe140080188115225,0x1700c9f111011003,0x25522ab25251e03e,0x551a2df512525552,0x5ab21e12e52251e1,0x251e2ab225225515,0x2e2422422124125,0x511b210bf12af102,0x1e05225b6f010015,0xb2df55531b552525,0xe51e22e52228555e,0xb227228282055502,0x25221b225221b221,0x25552ab257878020,0x255801df2e05521b,0x22521e052252ab22,0x2525252525]) (by decide +kernel)
def n37_d8_2 := decStates xRoots6 wBank 10 48 [0x70580f2dc2503cbf,0x5e0081e5f8040797,0x3c9f03c7f0180f2,0x20796e0c81e57816,0x780f2f82f03cb721,0x3f89c3f8042717e0,0x47f1647b1647f1d0,0x18665f8641997e37,0x120ccbf0003327c0,0x5e1997e008665f8,0x702c3327c360ccbf,0xe5f828378040a15,0x1cbf00c072fc320,0x393e0800e578ce,0x54072fc1a01cbf00,0x7300e5f8240397e0,0x5e701cbf07c072fd,0x78760397e0e80e5f,0x1f194072fc1601cb,0x17e1000e5f804039,0x72fc0601caf00407,0x10a0397ef400]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_2 : LevelN true n37_T 8 n37_d8_2 := n37_g8 (decHints n37_P 3313 [0xeb2df8551b3df455,0xe51511a111515111,0x1751518842420502,0x1df01115511152e,0x151e052255156e1c,0x5111a1e15513e52e,0xb5551b5511b1b15e,0x11e01e51b1b771b1,0x11b517171551a4f5,0x9e5111d7f0100155,0x2b3df1b001e51e0,0xb0103df0fb2df60,0x6b00095e00b0660,0x1711df101b664242,0xf001b0d6f0b0bfaf,0x21b21b5511500c9,0x83e071e04b000755,0xa0c2df8743b3df47,0xaa111aa11ba3df17,0x3df72c2e717aa4e1,0xf11b7424ab728816,0x711175e17171112a,0x17005af52252e151,0x252354b3df355221,0x1552b22b2558e1ab,0x4221e10555055515,0x20252e1252522422,0x2e15151e2504fe10,0x5221e125251511e0,0xa2e1a1ab25235335,0x2e52b22b255151e1,0xe14224221e105550,0xe1505fe10202e252,0x25257e11e052252,0xc2df81e05b3df41e,0x1de0101e1a2e1a11,0xe16e02e14884881e,0x7e17e02e101000f,0xf21b235331b4221e,0x11b1e1a2e1a12c2d,0x1b51b72b22b21b5,0x14224221e11b0656,0xe159e14202e21b2e,0x17001b72272e11b4,0x21b251b42220267e,0x505522511b7e1ab,0x1511b4224ab223e1,0xe140200221b21b22,0xf1011dfae1501df9,0x11b001b52252e1c4,0xb3df4e9f4225259e,0xf1e1a111a1ab2456,0x1e1050552251311d,0x202e21b2e1422422,0x52251e199f02fe14,0xb5525257e1700d6f,0x545551b3df555ab1,0x55502e53533e545,0x1b5541b741b1b1e4,0x5e9f5574741e04e5,0x5d01df2e05551b2e,0xb0be51e02e56cf2e,0x10b00b0203df0601,0x6c00091e04b00b0,0xb1b61b606b000900,0x11df90bc11df0b01,0x9090550009001b0b,0x4b00955001b01b5,0x3535251e091e0900,0x55a555303df5a525,0x52b59b3e56b51515,0xb0b051512e52b2b5,0xe51b551b61b60b61,0x1df0bd11df0b1e04,0x551b2e5e11df5591,0x59b0df1e53bf2e05,0x35221e508e51e02e,0xa555403df5a52235,0x2b23e52b515122b2,0xb2055502e52b2b52,0x221b221b21b21b21,0xc121df0c0202e25,0xb25552221df256af,0x2255021df2e05521,0x1e05521b255ab0df,0x25255525229b552,0xe1a13ab6e3025255,0x2b32b3335e1333a2,0xe39921df06069733,0xe101fe3abab33311,0x17f86f5e3ce12e3b,0xe11e313621df71e6,0x21df1e35e1ab6e31,0x1ae311e3a21df665,0x1e11e3134e12e33e,0x2e1a1223434221e3,0xb22b25711a1a3e1a,0x1e194bf060697572,0x242e2ab2e1422422,0xf231df72270afe14,0x67e1131df766331d,0x3222525424b1e262,0x5c211233a5b5ba1e,0x1e24b27233321e63,0xe3262025320e2b33,0x5c5b65b322332321,0xa84485b776332333,0x74b7774b11777a77,0x52253b3b7723324b,0xb700952b2b72b557,0x74b4b7e73b73b74,0x894049809990999,0x905b97a3b905b3ba,0x3e90542df01010,0xb909990099097790,0x7c07c77db3b5b5b3,0x73b73b9095b900db,0x903b5b3b003b5b0,0x9095b7979000c7,0xe2334db4b44e305b,0x33b2db2321e634b1,0xb335222931df2223,0x32333262025320e2,0x22db6db3db4b3323,0x77a844863323334b,0x2baa577aa77ca3df,0x3df117aa2b5752b7,0xf72063df72c77791,0xb73b75b37323831d,0x752251e73b3b4e73,0xb7700952b2b72b55,0x1222a55ba1e275b5,0x3df2511211252521,0x2232322205052552,0x24b525b052252225,0x22b2b22b56e2572,0x11e215711e252202,0xb12b525a13df2511,0x20505252b22b1122,0x527223b522232322,0x22b56e2525222570,0x522002290222b2b,0xa0005b0a08000400,0x1b3bae0101000600,0x4e05b3e01b6763b6,0x91e05b3e073b73b,0xdf9090904fe05b7e,0x9090902b2e90503,0xc8c090090713df00,0x4f95c9998cf31df7,0xf7c04bbaf7c4b99e,0xc9941df1e9009025,0xf04b8c441df8c998,0x90741df0908c541d,0x95099c41df951e09,0x841df004b37f099,0x59b50d1f00909900,0x59b9b5603df9b59b,0x813df5559b59b56c,0x1df8c27f5c8c0505,0x525f5c55caaf5c34,0x1df8ca41df8c9009,0x1df0958cb41df514,0xdf7bf5241df90e4,0xbb226050590095bb,0xc3ca233222644744,0x62bf6336611666a3,0x6600660bb6761b1e,0xc63c3e6771e60060,0xa84489c772e62bf3,0x67b2e7bb11777a77,0x7066006601e761b7,0xe3f7bb9e76b07099,0x44255011711cb550,0x225511500acbcba2,0xb07060601b00f4f5,0xb662e0ac00091e0c,0x4f07cb001b070001,0x7398750979753e0f,0x51e0a7973c7a7893,0x9790907b99501719,0xe0cbf000907070ac,0x7c77751df73c3c71,0xcb01e790090cbcb0,0x990cb709903c0707,0x7aa99972e062f000,0x7a7894749877b99a,0xc97a9797a62df3c9,0x797442df91719979,0x99797993c4e97979,0xc3c779971e9361df,0xb9bf851df778bf73,0xb7cb3e799779fcbc,0xe7cb7d9f9773c77c,0x42332666711f9993,0x1b1b221b6640afbb,0x761df7771b4b1b33,0x1b066006606671b,0xb7c0e1b7676771b0,0x1b1b61b64b851df1,0x2332330226226330,0x5115001f9f3a2df1,0x60606060096f5335,0x679f00606069e060,0x23321b61b2e096f0,0x33662266644afbb4,0x1b676861df1e64b6,0x60abf066871df660,0x6767660069066ac6,0x64b668bf6751df2e,0xbb89676226361b2e,0x1e69622662266689,0x6006601b0767609f,0xe677660069066ac6,0x740bb2202e699693,0xfcd2df1233222040,0x35f5335511500107,0x7e0bb07070fc0600,0x2e035f9bf0060006,0x649bb42666337967,0x1b91b331b1b441b6,0x7451df1b71e1b3e7,0x1b066006601b706,0x1b61b6991b91b1b0,0x77977977bb7bb71b,0xdf92e7bb7cb777a7,0x7707997e761b6803,0x9703c07706600660,0x3ca233281f797779,0x8bb337331b887a3c,0xf1b331b1b111b668,0x661b1b2e76761beb,0x601b77bb3c1b3c1b,0x6ebf1b001b066006,0xafbb124421b1b61b,0xb522551150060619,0x7271df066061b004,0xe060d9f001bcbcb0,0x61b1b62e04b00077,0x7055000106cb9bb9,0x1b0413df09500590,0x9001b07371df006,0x97974e09077e0607,0x7a7b99797803df77,0x797413df979976b9,0x4b1e972bfebf7977,0x96fa0f92f35f4b77,0xe7997471df977997,0x977a7f77f4f776f2,0x74b9799971e96b99,0x3372760f9993e74b,0x30226664774ab273,0x3371b2276b773373,0x66e71b7676771b77,0x1b70660066067676,0x7a84481b776b0709,0xaa777aa77da3df7,0x513df117aa797707,0x1b67161df767b2e7,0x6602cce7d51df7,0xd5f776b070997066,0x3df717263731b26,0x50262651e017979,0x6761b69995016165,0x606600969601b67,0x906771df601e760,0x660990571df07066,0xc900bd0009906600,0x70019cb124425e0a,0xb90220500011690,0x769696cb6671e6,0xac666904e6060976,0xb12263331b260060,0x3369675115001cbc,0xf5335e13df6bb336,0x6061b661b0b92,0x6cb663c671b60066,0xbb1b6cb6cb6651df,0xf621df6766b61df6,0xac666902e606092,0x66b060966]) (by decide +kernel)
def n37_d8_3 := decStates xRoots6 wBank 10 48 [0x70d8072fc2f01cbf,0xe578160393e038f,0x27c471fca61fc190,0x68f8fef48fe0588e,0x289f00d212fd201f,0x7593e01a445f800f,0x322fc340c8bf001,0x1a825f8401917c01,0x3f00dec2fd411fc0,0xfe0001a4f806069,0x500cbf068032fc0d,0x1e0197e438065f82,0x48032fcc800cbf1,0x6350065f83e0197e,0x7cc900cbf104032f,0x5fbda0197e538065,0x4bf058032fc4c00c,0x197e010065f86801,0x32bc0600cbf0800,0x65f8260197e030,0x200cbf264032fc31,0xd8065f8b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_3 : LevelN true n37_T 8 n37_d8_3 := n37_g8 (decHints n37_P 3278 [0x511500acbcba2442,0x23df6bb116116967,0x6073e60b76f52254,0xdf6bb76cb6cb6000,0x76f131df6766c61,0x60ac666902e606,0x1116500177124426,0x116110550613df57,0x774e60b752256b67,0x6070006077676766,0x9660ac666902e60,0xa7263731b2666b06,0x161651e0a7973c7,0x67b99502b62b6505,0x66006601b676761b,0xac6006601e760060,0x6006609903c07906,0xac009006b0009906,0xc7a7864741b866e0,0x1e016162e0a73c73,0xb67b171df6b001e6,0x66006601b676761,0x63c6006601e76006,0x6b066006609993c0,0x571df076b00071df,0x63731b266e088f00,0xb7666a73c73c7a72,0x62b6ac71b1b16161,0x761b67ba7f9ac72b,0x71b662e79e61b676,0x77661b3c963c6799,0xdf66fd666a7f9766,0x7a45e36e6ac66671,0x50333a447f7a03df,0x332b32b333501414,0x404fe37b6b200097,0x4a71df2e30440747,0x4400b71df6b06b0,0xc71df371e06b1e30,0x3731b261e31e01e3,0x651e0a7973c7a726,0x7502b62b65050161,0xbd71df6ba0aa3c09,0x6601b676761b67,0x3c773c776006066,0x3c073c063c60066,0x6b06600066003c3c,0x1df0706b000d71df,0x741b866e098f00f7,0x2e0a73c73c7a7864,0x7f6b001e61e01616,0x6601b676761b67b7,0xc773c77600606600,0xb0e3c063c6006603,0x77f6b06600066006,0x3f00081df006b000,0xe1a1223434226e0b,0x7502b22b2508e1a2,0x24221e17b6b50009,0xafe14202e21e142,0x207e171e06b0220,0x9000a0203030202,0x10552b090002b0a,0x1b62e52b02b01e51,0x550051b61b61b6,0x5bbdca9fdc1e05,0x5500593e050ac055,0x55055051e090500,0x2030302005505505,0x10900010a09000a0,0x52b02b01e5101055,0x51b61b61b61b62e,0xcbb7fcb1e0500550,0x93e0501b055005bb,0x5051e09050055005,0x2840505055055505,0x44114884fc1df1e4,0x473344bb4bb4744b,0x4b334b4e44b981df,0xb4447444bb1b1b4b,0x444c62df3e487e44,0x444042df444e42df,0x492e4944492e4141,0x91b1b91e41e941b4,0x835e491b1b910fe4,0x8111884440d1df1e,0xf7885b4b88db1df8,0x4dbf47bb8bb8eb1d,0x224b82284484b228,0xb4888788bb664b4b,0x72df3e84444e844,0xf32df888f42df888,0x94988892e8141488,0x844881e986888444,0x2e48481e49966998,0x884882e484844848,0x3248848896698448,0x272551e245c1e233,0x2620232b2b31e24b,0x5ba5ba23233225e3,0x5c2112335b65b322,0xb0b36325c3331e63,0x624d23df42621b60,0xb04b6e23df64942,0xb660b6006066000b,0x1df32623d81df320,0x6667ba7ba0b0b6e8,0x333666116667b67b,0xf1e62bf27f6f31df,0x34424ab23333e62b,0x2e42421e31e23d34,0x42e34422443a33a3,0x81df1e342243234e,0x41e347e311e3766e,0x14b84481111e3242,0x74b4b7171112d1df,0xe14b8448bb4bbb4b,0xbb004b51b1b55174,0x53535251174e14b1,0x2b52b555152e1512,0x148481e1055502e5,0x2e507fe11e01e51e,0x4482b771e57e11e0,0xf1175b773d1df778,0xb74bbb7bb777bb1d,0xb7754b753b3b7774,0xe73b73b700955775,0xb4b844800e4b74b5,0x114b1c4b4b5d1df7,0x4b4b5b4b4b7ab1df,0xf4b6bf4b77cb1df7,0xb0b4b0b0b7b4b5b,0xb7cfbb794b4b9bcf,0x772e7b0b4b0b9974,0xe977bb291df4bc7f,0x2df7b97b89494981,0xf910b10b991c9937,0x32df2e95b2e9d32d,0x1a1df997b97b1e9e,0x3e9d91df90b0b3e9,0x1df591df0b7b7b0b,0xb691df391dfcaf89,0xb7b0b1e9491df0b0,0xb7b0b7b7b2e0b7b0,0x3e9eaf0b0b791df7,0x293939290b40f90b,0xb10b591c997b97b,0x992b92b2b9959591,0x4b0b7b7b0b9999b5,0xb0bb91df4bb2f97f,0xb7b0b7b0b5e91bf0,0xb0b7b7b0b7b7b2e0,0xf0b0b4b7b7b0b7b7,0xb2e987f97b1e9fa,0x90bcd90b990b21f9,0x42a3a228a4a3343e,0xb4221e44bab27333,0x44a44bb664b4b334,0x4411484aa44fc1df,0x4472e4bb4bb4744b,0x34228228336e44b4,0x515cf5e194f23323,0x112a2df001bf5335,0x848484148484a11a,0x10bf6e194f1e1484,0x3323342272273341,0xe2b7552253b3b472,0x74a44a4470095570,0x44db4db484411474,0xb744772e43b73b74,0x32334644b6473345,0x330022044405f23,0x44b474a44a449009,0x4bb44484744b4411,0x1df47422837e405f,0xbf72278228448798,0x18a84aa88a887665,0x83b1df8bb8787881,0x34a3a225e8474788,0x484b22833372a2a3,0xb664b4b334b82284,0x4aa880d1df88a88b,0xb881b1df88111884,0xb8bb82b1df7885b4,0x7e844b488487488b,0x156f23322283e422,0x2df00b91df53354e,0x48144848a11a11bd,0xe156f14111484848,0x3322283373372285,0x2b2b552253b3b872,0x87878a88a8870095,0xb4874cc8cc844811,0x84b1b87225e83b73,0x44866f23322281b,0x88a8890090330022,0x4784b881184b878a,0xdb6e8466f448bb44,0x472484334dbf47db,0x1e471b76bf73374e,0x474114a84aa44a47,0x5e4744bb49b1df47,0x751e15173e178448,0x9d1df748700bcf57,0x1a1a5cf14c81df78,0xbb2e717a11a5e171,0x74b74b1117aa1df7,0x55754b753b3b2b2e,0x74b484870095b777,0xa77a2e73b73b7a7a,0x7774b74b7774b117,0x7702e7bb7bb74b4b,0x8dbb77993e7cb7bb,0x17a77a6e7a7a4848,0x42a8f7777b2e7bb1,0xa1a111a1a1e14b24,0xbb004b52255174e1,0xa2d1df4b1a884848,0x4b4b7176e14b11a1,0x2117111bb4bbb4b7,0xb2b7a2ba55777233,0x2b7552253b3ba5a2,0x77a484870095570e,0xe73b73b7a7a3d1df,0xe7bb7bb7776af115,0x7b4b61b1b64b74b2,0xba0ba004ba7ba1e,0x77b066000b0b00b,0xf4b7ba484899706b,0xb4b0b7ba7ba5d1d,0x7911df110e4b2e7b,0x141df74b4b5b4b4b,0xf4bfb1df74bbb777,0x3343ab2777bb0c1d,0x7337422484844472,0x4472e4744476697f,0x47474114482e4a4a,0x1172332444bb48cf,0x1e15572272275571,0x5572b2b72b2b7557,0xdf78cd1df7487009,0x1a1a1171484840b0,0x110c7bb71116e74e,0x434285b75b715b71,0x2727571e1f7f1283,0x9707d079c7f5e157,0xf8ad1df4848481e1,0xf11148481e14fa0d,0x1df1e11e701fe1f7,0xc70c715b1790f7fb,0x4b111e7f24421e10,0x51e1557664b66755,0x9006d099291df522,0xdf8dd1dfbd1df48,0x11e7f18847a0df6a,0xc1df74b74b2e1a1a,0x3e174b4b71bbc0f0,0x2253b3b7723321bb,0x5575576676675575,0x7007099752b2b72b,0x3b73bdbdb75b4848,0x75b7164f1be7a7a7,0xe761b76775b74b77,0x77cfbb7066006601,0xa7a5e74848977700,0x6c1df68f77a7a777,0xb5b1e79c1df77171,0x220444bb233274,0x33489f44b9009033,0x4bb444703df47334,0xdf44a4a4a3e4bb2e,0x471414447444bba1,0x6601e761b76484b4,0x77007087f9706600,0xb77a7a5e748483c7,0x71718c1df42f2e7b,0x74b5b1e7bc1df7]) (by decide +kernel)
def n37_d8_4 := decStates xRoots6 wBank 10 48 [0x61bc3f1fc0100cbd,0x6e678fe0019e4fbd,0x1f40219cbf054672,0x40815e0024c4f8fa,0x3c102bc15040af06,0xf820578240815e2,0x416040af104102bc,0x78400815e0102057,0x2f168102bc13040a,0x17e0d0004f836081,0x2fc150009f06800,0x4f90e0013e0a80,0xbf2b00027c4f0,0x40017e090004f958,0x7c002fc1f0009f04,0x208004f8d40013e0,0x473000bf1cc0027c,0x78120017e048004f,0x1f134002fc4d0009,0x17e0b0004fa6e001,0x27c340009f05800,0x5f8180013e0100,0xc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_4 : LevelN true n37_T 8 n37_d8_4 := n37_g8 (decHints n37_P 3812 [0x2e7114b4ea74b74b,0xb1df4b774b74b74b,0x3cfca1df776b1df5,0x6f74b4b794f1156f,0x7114baaa05fbbbb6,0x7111d1df74b74b2e,0x1f7f77bb74d1df2e,0x4b71bb1e7f114f4b,0x44a4333a2e3a34b7,0xb33354141454a424,0xe344040494332b32,0x3e36e41f1df4404f,0x1dffe1df4e49cf34,0x1b70f1df1e31e4ee,0x9b451e31e41e3437,0xb19b59b519b19b85,0x1e148481e1050519,0x4e1900900fe14008,0xf89840e72df49480,0xf990972df191f12d,0x191932df990352d,0x1018844889090909,0xb1b093e12f1df2e9,0x8401e148481e101,0x253e101b1b000fe1,0x55151ab255353355,0x51fe2df555463df5,0x484e1552b52b5551,0xfe11e0801e51e148,0x1e59e11e0901e506,0x15ae121a121a1a11,0xe255825a11121ace,0xe24242121e125252,0x251e05225de10202,0xb15050b00b00b025,0xb00b010b150510,0xb00090006c00091e,0xa0ba00b424260b06,0x5000b000b00b000b,0x21b21b55501110b,0xe0f4f1e00b0f4f55,0x33e11e3135e11e33,0x1df1e3501df2e1de,0xe11e313651df665f,0xb894049809991e31,0x52df790a72df5b93,0x101090832df7906,0x99000db4e90c32df,0x2e909907f1df977,0x7c77db3b5b5b3b9,0xb73b9095b900db7c,0x3b5b3b003b5b073,0x9005b779000c709,0x5c4e3535b33305b0,0x5c3e4db5cdb5c333,0xa33343a1e3db1b1b,0x3033353331333833,0x341e367f7e343933,0x47c1b1b7c00fe42e,0xe11e56e35353331e,0x33a33313a1e31e53,0x3330333133833383,0xe0503fe11e31be30,0x3394e35393331e11,0xe31e040004090903,0x402df333a33343a1,0x53331333cf1df333,0x4401e4000fe3833,0xe090090440440404,0x829b8585b85b8521,0x881edb333823db32,0x8a2882db66db8822,0x12118252333a4828,0x980208829f1df582,0x382bf1df33832382,0x4848432323828323,0x6f88221e84884422,0x2e522828751df66a,0x53e11e5333233252,0x524552a2e1a1e11e,0x1310552055233345,0x3232331113332323,0x98521e11e000fe1,0x9090333823932825,0x2002090090802280,0xc8827c882a48288a,0x3232333521212527,0x4330203332323232,0x2208808040220848,0x511e528028090090,0x5551e11e53e19e51,0xe01e148848835853,0x551502fe1a111a11,0x1e11e053e1055505,0x5b999507b97b9090,0x909090999b950,0xb7b0b0900902f2df,0x7ca6f398939890b7,0xb900900b0b07c57f,0xb0b7b7ba0b7b7ba0,0x7b00b00b0b07b0b7,0x10b10b51e07b7b0,0xef1df000b0b09995,0x4e3031f009099000,0x1b73e45b2e3531e7,0x3bf1df33341e3db7,0x343a333a3a31e4ce,0xb77c1e43837e49cf,0x333933313335371,0xe19e51511e51e433,0x5355548481e11e53,0x1e13583f585802df,0x9e1a111a2e11e080,0x55cb0df5502df555,0x1155e1511e0901e1,0x9e302e353be04e3,0xa346e01e44e30333,0x3102df35e043a333,0x12e3531e0a71df2e,0x9b05ce063e0303,0xb676761b65b00050,0xe01e730003086e01,0xf2e09c0a000a09c6,0x501053e093e0ef1d,0x494d12df44400010,0x391df41b4e02df4e,0x4012dffc0df212df,0xe4a1e47c1b1b7c1e,0x5b2e4141444844a2,0xc0afe4ecf9e49444,0xf48b334e47c1b1b7,0xf333423349498b2d,0x982df4b46ab2f02d,0x41b331b42244b0af,0x460011084a44a1e,0x2e491b44046b01e4,0x112df441b67e4fcf,0x1e1b3e4851df1b1b,0x1df1012e40848440,0x12df0d0df712df49,0xa2e1a1e106601e15,0x804014184408440,0x402e1411e41e1804,0xe10660b6f03fe104,0x3323302282283303,0xdff9f4a2df1bf102,0x11a1e153351e10a2,0x80043e0108080a,0x3e1400411108004,0x179f00612df01110,0x2e40949442e03e,0x4096690044097790,0xb40b62df443ba044,0x40db440db440aa43,0x43b443b840401010,0x3b43b92e4004401e,0x40403b43b003b404,0x40400409065b6004,0x91e424a4284a4a44,0xe496691e41e94642,0x44a1e4c62df444a1,0x44722df444852df4,0xfe4944492e41414,0x849444886e496691,0xb98844888b98b986,0xa41e8a4888db966d,0xb12df888952df888,0x1e85b5b3e8141488,0x8488484844e12df9,0x4848484844e02df4,0x8448884882e48484,0x2283444884889669,0x82288b98b9869494,0x2df8a08a88446226,0xb6800110c12df8a5,0xa8808404aa490885,0x64842e8f02df888a,0x8889669846684889,0x98132df8881e6484,0xf868884322df4888,0xdf1d0df222df591d,0x888db66db8448022,0xaa8488d62df888a4,0xdf88814118488444,0xdf91e85b5b1e8812,0x522df44844484a12,0x484484848481e488,0xdb88441e84882e48,0x88b228488488db66,0x22df22289893e2df,0x9b2df4b862283334,0x844633682284b4af,0x44aa88e62df88a8,0x5b680912df081118,0x9688086b01e89088,0x48488848622df488,0x6122df8884668488,0x4801e64848888bf6,0xf691df1011e4801e,0xe1c22df2d0dfe22d,0x62df141a1e106601,0x4144804480aa1e1f,0x11e41e1408040801,0x66000fe1044043e,0x22204044042203e1,0xfdd2dfb91df10233,0xe153351e1ad2df07,0x104040aa11fc10a1,0x11140080040083e0,0x22df11001e140040,0x89882e03e19bf00d,0x4097790008448809,0x8083ba0888066004,0x80cc880cc880a3b,0x483b443b44080101,0x83b4088944044048,0x803b83b003b4083b,0x8808008006600440,0x8343948a4344a3a8,0x6998844881e98688,0x72df888a4888996,0x888b52df888a8488,0x892e8141488312df,0x48482e48481e4988,0x8448884882e48484,0x83e4944884889669,0xb91e48b98b941b44,0xace4322df7e491b1,0xdf444f22df4a2e4,0xb44494441412e48f,0x93e491b1b902fe45,0xb98b946248433494,0x2df3e41b331b1e48,0xfa40a2e491b1e442,0x11049f0df4032d,0x4aa4804404aa4064,0x3e491b1b9441b61e,0xdf9c8b8b98b91e1b,0x8b991c732df8b9e2,0x2f1df98af999e2df,0x7f1df96e2df8b98b,0x332df88b7e2df999,0x1c1c8b48b8f81df4,0xff8f532df022df8b,0x2dffbfbc22df012d,0xb1c8ba8b9ecec951,0x32df8b7b99a8b1c8,0x2dfb02df18b1fb2,0xc8b995b8b5bec99c,0xc8b1c8b1c1c8b1c1,0x432df1c98b1c1c91,0xdf99ecec969ffbfb,0xb98b990cfecfb632,0xe98b9998b99c8b98,0x8b948483e98b98b1,0x1107b9a08ba98b,0x1c08b9c08baa9066,0x32df98b990e8baa9,0x75f1e98b8b1e98b7,0xe18844882e98b8b9,0xdf8b98bd91df9101,0x8001b1b02e1916e2,0x1e148481e1408844,0x232df0a2e1a10840,0xdf1af0d52dfb32df,0x5b0901917e1df6e1,0x1b1b002fe1905b0,0x98b91011184483e1,0x401150051e15108b,0xe52df0a11a400808,0xe1aa11e0108e1df0,0x11900911003e1aa4,0x99db2e91e02e1901,0x907e2df977990009,0x3b408949803e9009,0xb7c07c77db3b5b5b,0x3b905b3ba009900d,0xe1df790f52df790a,0x9904f1df01010904,0xb3b003b5b073b73b,0x75b7000c70903b5,0x101844805b00909,0x2e0df252df242df9,0x42df791df232df09,0xb01e1432df3d0df3,0x8408844801e101b1,0x11a108401e148848,0x5b0901d7f02fe1a1,0x1b1b0d7f3e1905b0,0x8b5501024423e10,0x3df4b550909363df,0x1152251e14b9af11,0x2e1a1a4008880840,0x6b0093e0101e100,0x142df01119006b0,0x1e01e91e03e1d9f0,0xe9009909779902e9,0x8949803b5b5b3b01,0x900db7c07c77db40,0x3b272df95b3ba009,0x3b5b073b73b90a9a,0x905b97903b5b3b00,0xc70990021df01010,0x5b0090909795b700,0x9a7ba1e7b97b1e90,0xe9f23df997ba0b99,0xb3e91f2df90b0b3,0xdf498949890b7b7b,0x112df46f642df122,0xe9612df0b0bd22df,0xb372df97b7ba0b1,0xe0b7b0b7b0b0e7ba,0x91c997b7b0b7b7b2,0x5b2e93bf910b10b9,0xb0b142df241df2e9,0x90b06f90b3e9c9f0,0x999c172df8b8b98b,0x8b9e2df8b971a1df,0x9978b98b99e2df1c,0xdf77222df79c9c77,0x2df87478a22df212,0x12df0d0de22df441,0x79c779c7774c4c77,0x79c79c79c7a79c7a,0x7342df9979c779c7,0x7152df052df2e70d,0xf9452df71af710d1,0x75b5bc3f75b7552d,0x97fbf4c4c752df79,0x98b971e98b98b98b,0x7779978b98b91c8b,0xa8b8b98b8b94848,0x7172df98b798b8ba,0x90901109978b73e9,0x8b9c07aa905b68b6,0x98b8b9f3f9aa71c0,0x9797]) (by decide +kernel)
def n37_d8_5 := decStates xRoots6 wBank 10 48 [0x7080002fc200009f,0x5e030004f80c0011,0x27c130009f018002,0x4f8b40013e18800,0x107f02c002741b00,0x5f8040d17e148fe9,0x9f0181a2bc01068,0x7bde3f9a23f8160d,0x7e0040e2f801038b,0x2a5f8040a97e070,0x121cbf02c1527c01,0x22797e0590e4f80,0x2c4f27c0613caf0,0x63bbe23f816f813e,0x48bf4d07f2186f08,0x917e010245f8680,0x4122bc0b0489f004,0x79523f8400917c0c,0x1020bf0907e7c87,0x17e040fc008105f0,0x107cbf0081f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_5 : LevelN true n37_T 8 n37_d8_5 := n37_g8 (decHints n37_P 3716 [0x2df77891df41b2e4,0x71e4a32df2e49453,0xfe4522df5e471b1b,0xe1df444a444a4a02,0x414441e72e488e4e,0x3325e45b44494441,0x949ae2df7797f462,0x240f2df48b334334,0xe4622df2e4733742,0x1e4fe1df44a4a4a5,0x71b7642df48441b6,0x440491b406400110,0x84481b71b76e46b0,0xdf9752df91572df1,0xf4848485e11e9632,0xdf8e141b0df8f72d,0xc0c95e1672df472,0x79101844815b2e19,0x6901e19096969097,0x448048481e190969,0x402b0df988082df9,0x1a2e1408844801e1,0x90be1a1a1772df61,0x5b6901e1900c60c6,0x8115b96e191905b6,0x3df9991012834342,0x262650be2df99966,0x10989404848ce150,0xdf64e1448040881e,0x111572df09e1872,0xf0062df0991e1066,0x1909090901919920,0xdf2e91012844285e,0x4e1a1e1a1a111ce2,0x448048481e106609,0xe1401cf988182df9,0x72df611a2e108401,0xf6462df690ae1a19,0x9019106601e19039,0x61b1b263e1909090,0x60de2df977990002,0xa02b96a2ba69006,0x3b61b3b902b62b96,0x86468006601b676,0x6073b73b9065b604,0xba72df65b3ba003b,0x60903b5b3b0906a3,0x90e5f6762df69006,0xe8f0109005b6690,0x4442499005b00901,0x6004408b98b90002,0x44001e406e48406,0xa440444004404e4,0xdf40660044044a04,0x40b71df44040a42,0x409010401040040,0x7f900061b1b65b04,0x600660ee2df8b778,0x676761b66b1c8b06,0x804086066006601b,0xc069c6006601e746,0x6609c7a09c0a79,0x3f00062df0997066,0x106b010362df001,0x5b0905b0662df6b9,0x172df961b1b65b6b,0xaa06600110732df9,0x6066001101b61b6a,0xb006b06600110600,0x10152f01572df06,0x9f4333a2e3a31e01,0x1414504447f4448,0xaa44332b32b3335,0x2e48e34be3a42400,0x445e3004400ba1df,0x1e3044044006b040,0xe31e01e3436b006b,0x7a70002631b37261,0xf050161650a7979c,0x2bc2f62b69b58f1d,0x6b000aa9c8b502b,0x601b6767661b66a7,0x82df776006066006,0x69c6001e6079c74,0x9c8b006b09c079c,0x282df6b0660066,0xe078f00382df076b,0xb1bb03df0b1b1b6,0x2623036b4b1b31b3,0x1b1b066000b0b066,0xb321b4d91b1b06b0,0x1b4b61b63ab4b231,0xb7c1b4b4b82df41b,0xe1b221b66112df1,0x61b1b4b5c1b4b333,0x484a44a443e1b4b6,0xf42c4745b4411488,0xab882df272e42e2d,0x4e44b44b2e434323,0x66a82df5c335c422,0x233133343e3440af,0x5333133353332333,0xab7e3431b3330333,0x22e42e342e31b1e3,0x1b221b4e42244424,0x6263331b661b4224,0x844a2e4a1e424242,0x444640404141404,0x4ccf9e41b4040444,0x1b1e41b02fe41b8e,0x1e67e41b661b1b66,0xdf1ba82231b31b22,0x251b222a81b1bc03,0xb2b22b251b51b121,0x828231b060631b51,0xf86266e21b221b22,0x21b2882284b8c82d,0x312df1b81b687c1b,0x660e1b221b1b221b,0x21b621b221b21b1b,0x341221b621b621b6,0x235222a2e4a41234,0x4552b22b25535121,0x4224224242941e04,0x2252e4203e242422,0x2554404044524255,0x242bb004b5225552,0x44a4425252525242,0x45b441142848aa4a,0x2df1e41e2df42c47,0x192df092df4474f8,0x4cc471e43af74343,0xca1df1e45d4292df,0xf5c335c7e4ca1df4,0x4e45d0df1b1b392d,0x92df092dff82df47,0x2df474cc2e4ab1d1,0xf7443d44492df4d9,0x743d72e43cf3d73c,0xf4443d3d43d3d43d,0xf7692df2e744592d,0x1b71e41b892df771,0xf992df5c737375c7,0xdf71b72f1b7a92d,0xf424fcc4b92df76d,0x3cc7cc74e1f4c92d,0x2e31e43d43d402fe,0x441b3d3d43d1b43d,0xdf1b1b792df1e31b,0xb41b1e3e92df3d51,0x3030b0600b01e341,0x7e06060262303262,0xf16a2df106003232,0x6500612df006061b,0x6f55033365550111,0x1a113e096f1e0609,0x23432823438484a1,0x3282848484841428,0x194f194f3e143432,0x3355184f2e12af6e,0x1a3e1f9f005a2df5,0xe010180008000a2e,0x17e02e1011e41e1d,0xe07e16e02e1000fe,0x723437474a44a441,0xdb48441142723432,0xb744434323272db4,0x773b3b1e47473b43,0x95570e2b755225,0x40a04005b7447,0x10100060006000a,0x46e01e43b443bae,0x41e043e043b43b2e,0x4a44a4405fe064e0,0x343674343db2df47,0x745b4411467d2df4,0x443432367a2df284,0x3e405f405f4442c4,0xe344900903300220,0x3363336333133343,0x3353331333533323,0x24201e408e369e32,0x220440404022040,0x202033360060220,0x6444a2e4a4000202,0x4641e01414006444,0x44004405e4844004,0x44004402e4200240,0x606600440644404,0xa2e4a49e04004060,0xe014140064446444,0xe464e48440044641,0x440644400044001,0x444004401e40400,0x6006066004406444,0x123030126e040040,0x400040a04000a0,0x2b22b25535121235,0x7e242424241e255,0x5242552251e4022,0x21e05225522543e,0x2225252552552022,0xb225252525ab22ab,0xb2828225252ab22a,0x1b2df86202e21b21,0xf523b2df251b1df8,0x12df02b2df089f1d,0xb2df5225812df9,0xdf2523322525abf0,0x229b2253329b5d03,0x2323232322525ab2,0xdf84b2df83232323,0x905b2df0852252b1,0x52590095225a12df,0x89666a8223636222,0x612125636960636a,0x281e2562b22b2565,0x2df862267e262628,0x89626288228bb87b,0x6966226622696866,0x262626262622621e,0x32b2b1e33b2db232,0x2623df2222e32b2b,0x62025320e2b33522,0xdb42332333223e32,0x233db6db3db4b4b4,0x24b333221e634b1e,0x20b6e03df0b66363,0x1b631b320234b326,0x2df060b643df0b60,0x6b06690666c6600b,0x326234b322d69660,0x64b4bb2df41e64b6,0x6622666122df6a6f,0xe64b341df64b3336,0x82e4a88a883e64b3,0xb5b881b2df881118,0x2df82c84b2df7885,0xdf3232824874887b,0xe84b84b484883f82,0xfdb33db822888441,0xe8a42e84af66ab2d,0x8814118408444a41,0x1e85b688082b2df0,0x84680808885b2df0,0x1e488cb2df448444,0x8464848848484848,0x448861e84882e484,0x648484884885e688,0x333a22282a23231e,0x33b2df22212111e2,0xb2df3232b32b2b1e,0x325e323622262226,0x3831e284848e323e,0x31e63e33e2884884,0xb3df821e31e21e32,0xfa2df3ab1e34ab27,0x262ab2e3ab22ab22,0xe342241e38374746,0xdf4cb2df64bf1df2,0x7221b323522df622,0xb7e321e37664b1e3,0xdf6a49e326261e3a,0x141456333a466f03,0x626332b32b33356,0x4db2df404fe36606,0x664cf1df2e31e44b,0x1e3664466722df64,0xb4e346461e3633e6,0x3a222db2a2332b32,0x32b1e32212122233,0x3622202229b3232b,0x9b2e31e2747404fe,0x39b3e33e2db60604,0xe3631e21e3236006,0x2ab221b21b282821,0x86202ab22ab22ab2,0x552254b1df80c2df,0xf08df1df522c2df2,0x5822df922df01c2d,0xbf00fb2df5225522,0x52525252ab22ab2b,0x883444aa8a88a882,0x5b5b88aa2df88111,0xa2df82c8ca2df788,0x2df74882df872e8e,0x192df092df42825d,0xdf82d2df878db2e8,0xb1df85b1df4847a2,0xdb22db8228441e85,0x74e89d0df665c2df,0x192df092df882df8,0xa2df884d2df8833d,0xba2df783d2dfdb89,0x1d88da2df81d2df8,0x6b1df1d76b1df788,0x81d1d81d781d72e8,0xe7886c2df8881d1d,0xac2df7e2f78c2df2,0x76c0df72828bc2df,0xfbc0df72727cc2df,0x7641f67ec2dfdc2d,0x826fdb8fc2df7c6f,0xdb7db7873f80d2df,0x22ab22ab2ab28282,0xd86262ab22ab22ab,0xddb21d2882281d81,0xab22ab1d1d81d681,0xc2df831df227c2df,0x2ab22ab2161df669,0xb0fc00b026262626,0xc04902024fc02020,0x1000632327e04b0f,0xdf006b91df1fd2df,0x5033365511500d22,0xa113e035f1e035f5,0x2824442824848a11,0x32824848484811e4,0xf156f11141113432,0xed2df53357e156,0x1107f]) (by decide +kernel)
def n37_d8_6 := decStates xRoots6 wBank 10 48 [0x70641f2bc0b07c9f,0x23517efa0fef98f,0x4412fc0b1a89f0,0x6058824f8622093e,0x7c0b7d49f064412b,0x3fa6c3fbee3fbec3,0x7f31c6f1347f024,0x8fe140fe160fe5e,0x271fca21fc261bca,0x983fa7e3f84a3f9,0x72107f7e07f0747f,0x7e988fefc8fe980f,0x1fdfb1fc211fdfa1,0x65fa643fbf83f8dc,0x607f0183b2bc020e,0x2b82c5f8040b17e9,0x406058af004162fc,0x582c4f82c3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_6 : LevelN true n37_T 8 n37_d8_6 := n37_g8 (decHints n37_P 3807 [0x40004000a2e1a1e1,0x3e11e41e1de0101,0x7e15e01e10de18e,0x24222a2e1a13131e,0x222332b32b3e3422,0x35e17e319e342224,0xe31360061e37e131,0x5a55545a59e31e11,0x32b32b3e34555455,0xe406fe3051512223,0x22542e052e352251,0x52551e3531e01e35,0x42a2332b32b4e302,0x21e342224222a222,0x222332b2b332b33,0x31e21e406fe30222,0xe052e31e242e052e,0xe3531e22e39b3231,0x732827878a88a881,0xcc84481183732823,0xb487437323282cc8,0x253b3b1e87873b83,0x88700952b2b552,0x1b000a00080a08,0x443bae01010001b0,0x83b6e042e048483b,0x9fe081e083e083b,0x82c82df878a88a88,0x1bf92df82821b782,0x2328244785b88118,0xf484482c43292df3,0x220441e866f866,0x23dbdb1e89009033,0x3331e21b5e21b223,0x32b32b2e32b32b2b,0x1e21edb5e32ee32,0x6601e292e390666,0x362e3233e21e393,0x881b888a41e8a400,0x88681e01414001b8,0x840044048484e400,0x44084843403080,0x660044068880488,0x800800800806006,0x22282a2323060060,0x212221b2221b222a,0x7fe32b32b333221,0x8843831e28484332,0xe3231e61e31e2884,0x41e8a40003e33e21,0x414001b8881b888a,0x8482e40088681e01,0x400044001b484884,0x848444000400886,0x440688804880044,0x8008008060060660,0x32b3330600600800,0x22202a204fe32b33,0x212122202220222a,0x4db42e32b32b3332,0x31e293e02e31e2db,0xbe33e21e3231e01e,0xa55545a57e35ee35,0x2b32b3e345151222,0x4251e40555055533,0x4225542e052e3552,0x25251e3531e01e35,0x26a490e1ba410fe3,0x1b141450e1b91b06,0x2df42e32b32b3335,0x1b6492e31e4bb42e,0x91b1e31b441b91b4,0x41b61e31b31b1b66,0x38e2df24b3e341b6,0xb1c1c8b34b2091df,0x2df4bdcfae2df4b8,0x4b4b90a2dffbfbad,0x4b1c8ba4b98b8b99,0x4b1fb54b7b99a8b0,0xb4b2b4b595682df1,0x4b0ee2df8ba9592,0xc4b8b1c1c4baa1c9,0x4b1c4b91c8b1c8b1,0xb4b1c98b1c8b91c9,0x9994b4b9f01df4bf,0x9361df94bee2df8b,0xf9902f4b4bbe2df9,0xe2df99dd8b8bce2d,0x135253525945f99d,0xe0801e51e148481e,0x5573df555a2e1a11,0x52b5551519e1df55,0x8fe1aa4e1a1552b,0x54e11e01f2df01e5,0x48481e15842e53e1,0x512b12b1140081e1,0xfe1050519b15b55b,0x21e1cbf002f2df02,0x242a422a42242242,0x22442403e2828224,0x1e208846a3df842,0xe8006b0804802820,0x1250acf888a93df2,0x2b22b2b82505012,0xaa8830340a49b58,0x2826b006b0220022,0xdb02db0280280282,0x31b261b1b61b1b62,0x6601b61b631b26,0x1c1c8b0006006066,0x6600cc1df1c8b,0x8b1c0667a3df61c6,0x1c8b1c8b006b01c0,0x6507be91dfa8ba1c,0xb502b62b65050161,0x60aa1c8b0006b0a8,0xdf6b06b06b066006,0xf5f003f2df0561,0x5f2df006b004f2df,0x34281111b1106b00,0x858451e148483428,0xdc1df2e151148008,0x16b04e18a3df66e1,0xdf7f2df4e2df8b1e,0x1df6a1dfa2f8bb93,0x62b65511a1a1117a,0x651e1aa4e1a1552b,0x16b6b006f2df6b56,0xb3b661b63b05059e,0x51b67633b2631b23,0x56db00db65665566,0x575b3b9a3df73b55,0xb53b5b3b55563b66,0xb9006b05b03b9b59,0x3bc93df75e2df3b5,0x13b1655b9f7cf0df,0x59b5a3baa5b3b1e5,0xaa5b92b02b5b0a3b,0x2df99b565b655665,0x555b559b576b008f,0x15b9b059b09b5050,0x8313138383838313,0x1ec1df2e10e2b383,0x1e11e5b3e11e5b9e,0x1df00fbf2dfaf2df,0x2a4224224221e166,0x2224246e24242a42,0x244224884aa3df84,0x3834a48848848828,0x22b25858121258a8,0x822898080888582b,0x2282766ef2df7227,0x5251e12626282828,0xe1484835ab525353,0xfe1a111a11e02e52,0x52b555151a2e1a07,0x51e151055502e52b,0x281e11e57e11e01e,0x2df2e14848342834,0xf11511400858451a,0x4e1602df5de1ba3d,0xa2e1a1862df962df,0x2b72b75511a1a111,0x1e195e1df1e09755,0x57e1700103df5775,0x4b23b3b5b5b3b050,0x5c54b774b33b24b3,0x99b59b5b9b55db,0x5b3bca3df73b5559,0x53b5b3b5553b5b57,0x3b5b905b03b9b59b,0xb14b55a72b3b2b7a,0xb5a3baa5b3b1e513,0x554b75991e093b59,0x559b5700955b779b,0x709b55b05050555b,0x7bb3729392773c3c,0xa2dfcbcbbd2dfbb7,0x7a73c7a71e979972,0x9773c77cb7cb2e79,0x7a79707a79973c97,0x72b72b7575917195,0x7992e7cb7bb7b995,0x1e9716f99977f2f9,0xb3bb2773c3c79797,0xbcd2dfbb77bb372b,0xb97dcdc73a2dfcbc,0xc7da3df779979bbb,0x3c773c77cb7cb773,0xa62df93c973c3c97,0x171cb57a73c707a7,0xc97572b72b7575bb,0xb7b0a1df9a7aa3c3,0xbb7803df92e7cb7b,0x3fdccb903df7780f,0x244297979bbcb972,0x42234a4a2434a244,0x243e2424224ab224,0x44224e434a434a44,0x41212542225e4242,0x40444542b22b2545,0x64b4b224b4224940,0x6262424242242bb6,0xf5e3a3334a4e3432,0xc1df2e49e342e3f6,0x424a4a7e42e33e4f,0x32b32b3335414145,0xf1e31e4940404443,0x343761df1b1bb03d,0xb3a32b3a8e31e41e,0x33e243b43b03fe32,0xf64404043b9b343e,0x1212e2422242b62d,0x2242323a3aa1e322,0x2360069b2e33e202,0x242421e3631e21e3,0x247e2424234a234a,0x4222e434a434a442,0x1254644468e42424,0x22542b22b2545412,0x422422e622642242,0x333a4e3262624242,0x65e42e37e405fe3a,0x45464446444c62df,0x4332b32b33354141,0x61e31e4244a4aa1e,0xe382e31e41e3431e,0x3e382e3a3833a3a4,0x488428a488a46e38,0x388488482e31e488,0x1df5881411845833,0xb3832b32b2b1e3a8,0x3884488980808889,0x81e383bb1b1b4b3e,0x22842248221e3484,0xb3df428a422a4ab8,0x24243e2828224827,0x42240d1df8488422,0x2df8848884882824,0x834a4a838d62dfe6,0x22b2b82585812125,0x8980808889b5882b,0x66e03dfdb22db822,0x62828282282861df,0xe3a3133a3a6e3262,0xe39e1a111a17e316,0xb3e3455545554e12,0xe105550555332b32,0x31e11e3131e01e31,0x42a111a1e121e11e,0x12114202e244e142,0x44484f62dffc05fe,0x2b25531a1a131448,0x51e1441e084552b2,0x25257e1fc00fc522,0x8a400fe3a333a4e3,0x82e31e4848428a48,0x581b8881b2e84884,0xe32b32b333581414,0x831b661b1e384482,0x24223e34884881e3,0xe24242a422a42242,0x2248484222442446,0x1b88488848828244,0x81b8881b888072df,0x82b22b2585812125,0x8228344a4aa88385,0x22821b661b1b221b,0x21b621b628828828,0xdf231b320e0b60b6,0x660b0bb4f1b387f0,0x987b1b7b1b7ba7ba,0x31b38ff0df831b38,0xb0b01bef0df1b4b,0x11b661b001b06600,0xbf5c1b7c3330e1b1,0x333e1bebf661b1be,0x3e312e382e388e31,0x33383338302fe131,0x3331333133323335,0x1e11b221b3303338,0x1e126263331b661b,0x5253535250b61b0b,0x1e05e51b61b635ab,0xdf0b55a5273df5a5,0x5551b3e54b0b013,0x2b52b2b4e565592e,0xe51e05e50559b555,0x3df0664242061b0b,0xb4b1313df100b03,0xb1505142df001b0b,0xb6e00b010b150514,0x5501114b50090006,0x4b04b55021b21b5,0x2428858453e04b3e,0x5a7e1514b1552e14,0xe154e10502e5a4f1,0x884848111e052251,0x592df424ab6c2df2,0x6e14b14b1e1a1a1b,0xc2c013df75b5b717,0xf52251e172e1b7f2,0x35223e19af00213d,0x2525224224223522,0xb2550dfe102021e1,0x5550555151552b22,0x1511e053e151e250,0x2352235225e12525,0xa10202e21e142242,0x2b2551508fe1a111,0x553e1055502e52b2,0x1e125257e11e0522,0xe148848800804000,0xfe1a111a15e01,0xe18e03e1de0101e1,0x1e07]) (by decide +kernel)
def n37_d8_7 := decStates xRoots6 wBank 10 48 [0x70d8162dc19058af,0x7eff0fe328fefe8f,0x1ec581fdff1fcad1,0x6008685f94a3f8b0,0x7c360d0bf0bc342f,0x5f9940117e058684,0xbf010022fc20008,0x113e030045780201,0x22fc85008bf04c0,0x45f97c0117e178,0x70087f0c40227c36,0x5e0d8044f8160113,0x1fc30008af064022,0x3f8d03f85c3fa58,0x7c0b0ac9f0ac7f12,0x3f8923f9543fc003,0x7f8047f4f47f348,0x50ff018fe658ff01,0x2041fc0c1fd3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_7 : LevelN true n37_T 8 n37_d8_7 := n37_g8 (decHints n37_P 4042 [0x22422352234221e1,0xa111a14202e21e14,0x2b21b511b7e159e1,0xb065601b51b1b2b2,0x1b1b221b1b3e11,0x24421e120267e11b,0x14202e21e1424245,0x5781df1681df0cfe,0x4b52251510505522,0x221e125259e1700,0xe21e142242230223,0xffe1a111a10202,0xe13e050502b22b25,0xb620209e14e02203,0x61b6352535251b61,0x373df5a51e05e51b,0x5bbcb513dfcb55a5,0x5442df2e05551b3e,0x2b52b3e515556b51,0x5613df55051512e5,0x508e51e0413df04e,0x422342234221e11e,0x11a14202e21e1422,0x55112b12b0afe1a1,0x71e01b1b552b22b2,0x7001b5522553e11b,0x5221b21b225257e1,0x1b3e21b21b235223,0x5473df5a50202522,0x254b0c913df4b55a,0x42df2e05521b2552,0xb23e5122b22b5155,0x5055502e52b2b522,0x51b221e52a13df2,0x2525525229b5521e,0x42234221e1255025,0x4242e21e14224223,0x113130afe1a111a1,0x1b1b51b2b22b251b,0xb221b3e11b1b0606,0xe326267e11b661b1,0x12e3be1a111a10ef,0x331011df6e13334e,0xb060694b332b32b3,0xe3c4f1011df5e19b,0x1dfbb1e6d13df4b5,0x106fe31e11e313b6,0xdf1e3c4f9e12e35e,0x11e313581df66c13,0x342234221e11e31e,0x14242e21e1422422,0xf1a1aa0dfe1a111a,0xb54b2b22b254b199,0xb99f4e19bb060694,0xbb66323df4b4b224,0x484826267e1c61df,0x7a7a373237c2df72,0x1df1175b8e73b73b,0x73b3ba9f72c77712,0x95570e2b7552251e,0xa3234e25b75b7700,0x25b0522522255a5b,0x2525221df251111e,0x525731df2511211,0x3e252227224b5205,0xe25202022b2b22b5,0x27223b5251713235,0x5251b25211222705,0x53e251e252225050,0x2002290222b2b22b,0x8040003b61b3b25,0xa05b0aae01b6760,0x91e05b3e073b73b0,0xb00fe01010006000,0x996d81df1b07fe05,0x63df44e1b4b31b36,0x1bbe1df0b1b0b949,0xe1b441b21e691b9,0x1b4b1b95c1b9333,0x66000b0b09661b6,0x232e81df5e1b001b,0x4b63df40e1b64b63,0x1b0f1df0b1b0b97f,0x221b2e6642df1b7c,0x6775c77c3331b71b,0xb066000b0b076676,0xf963df9772e1b001,0xb7b7b0b1b61b69da,0x2e7b97b4b7b997b0,0xf0b0b9a0b0b2c999,0xf999883df999c11d,0x7b7b471df99941d,0xb0b0999133df0b,0xb7b90966c6233df0,0x993f934f1e907b07,0x9c2df8c2df648489,0xa792df692df1b61b,0xb7b4b0b7b0b7ba7b,0x1cdf0df1c2c1e7b4,0xf7d11df11013df1c,0xdf7441df0e5b533d,0x72c2c70b0b77a41,0x6b077b066000b0b,0x433df44f333df997,0x1b260b61b0b77f0f,0x69601b61b631b263,0x910b600600b0b009,0x33df0b9910b483df,0xbd33df60fb1df0b3,0x33df00b00b0b0900,0xa3df29651e09906,0x10b10b509b59026,0xf000b0b006609995,0x906c9099000733d,0x61b0b051f0090090,0x1b61b61b261b260b,0x66000b0b0096960,0xdf0b990b583df90b,0x33df600c1df0b433,0x3df6000b0b0900be,0x10b11961e0900b93,0x69609010b190b090,0xb090666f33df6090,0x906b90066000b0,0x320b0b085f009090,0xb061b6326231b,0xb7b2e0b10b100660,0xb5001e0b5f1df1e0,0x30b90b91b51b1110,0x21df0bb21df330b3,0xb692f5c57c33365c,0xb0bd13df0b4b1b0,0xb92f00617f0b86f,0x960b06c60b0b904e,0xb4242660b6b00b0,0xb0ba0ba60b0b66,0x110b5001e0b0000b,0x90b9e11df5b11df1,0xf0b531df110b110b,0xf5541df22265631d,0xb4bd6f0b676fb41d,0xb231df0b0b323df0,0x4e0b76f006331df0,0xb0960b06c60b0b90,0x660b4242660b6b00,0x9008e0b10b160b0b,0x9222605000110b90,0xb4b0b4b69c41df0,0xe0b962e0b900600,0xb0960b06c60b0b90,0x660b4242660b6b00,0x5008e0b10b160b0b,0xf537f22265000511,0x70060000b04b677b,0xb06c60b0b904e0b,0x61b6660b6b00b096,0x601b6761b261b267,0xf979066c60066006,0x6006601e7997683d,0x9066c60906143df,0x2b62b2b9600661e,0x660902b62b9609,0xc669090666243df6,0x6c0090058f009006,0x31b260b61b0b9900,0xb0b01b61b631b26,0x7b7ba0b600606600,0x7b0b7b0b7b7ba0b,0xb7b00b7b6000b0b,0xb10b51e07b7b07b0,0x2b62b2b96505010,0x66000b0b09999b59,0x6c0090990006b00,0xb0b09009006b0090,0xb641b8641b860b61,0x6066000b0b01b61,0x7b7ba0b7b7ba0b60,0x6000b0b07b0b7b0b,0x10b2e090e7b00b7b,0x65b6443df61e010b,0xf6be41df0741df06,0x66000b0b03c181d,0xdf0d71df6b06b07b,0xb33df0074f00633,0x6761b609009006b0,0x6006601b6761b61b,0x83df133df7600606,0xf6006601e787f977,0x6b07ef1df06343d,0xdf600661e0282df7,0x81df6b841df06543,0x6600660381df6b2,0xe0f00733df0997,0xdf6b9006b00c33df,0xb61b0b6b0900043,0x1b61b631b2631b26,0xb7b7ba0b6e60b0b6,0xb7b0b7b0b7b7ba0,0x7b0b7b60b97b7b1e,0xb10b10b1b1b6667b,0x2b62b2b6c66c91b1,0xf9151df6c051df6c,0x666c1b0b0b1baca7,0x6a7f9666343df66c,0x3df60b6c60b833df,0x6c666c60bed60b93,0x1b2631b261b61b66,0x3df9999e61b61b63,0xeb533df4b995b988,0x99966c691b661b4b,0x1b1b666996443df6,0x9999b9991b1b2626,0x543df696691b661b,0x669666c669699666,0x6761b6696696632f,0x6651b67631b26372,0x83df7a7600656655,0x6556651e7b9f7a7a,0x42df906b079b566c,0x2b6c61e516162e57,0x2b07b99b59b52b6,0xb566c6555665972b,0x556c559b571e0959,0x61b0b6c0509b5050,0x61b631b2631b260b,0x6006566550b0b51b,0xa0bb83df743dfa0b,0xb843df0b7a1df4b,0xba43df6550b0b54b,0xf6b06b00bff1df50,0x1e510b10b2e5842d,0xdf52b62b2bb43df6,0x6b10107b4b9b5e31,0x4b5665550b0b559,0x504f55943df56b1e,0x1b22828205050505,0x221b221b2231b223,0x3dfa86203e2ab2ab,0xf8acf4ba8c83dfc4,0x3df2002204b8d43d,0x6b06b08002df02f4,0x50121250222942df,0x307b4b502b22b250,0x4b0220022096b30,0x2ab02ab22ab26b1e,0x326b02e43df026b0,0x53dfa46e355f04fe,0xdf489f4ba4d83df0,0x2df2e304404b4153,0x33a42df6b06b0410,0x2b2b1e3501414503,0x7b4b9b3d31df32b3,0x1e300440096b2000,0x1e3253df36b1e04b,0xb260b61b0b1e31e0,0xb01b61b631b2631,0x7ba0b6006066000b,0xb7b7b0b7b7ba0b7b,0xb7b6000b0b07b7b0,0xe07b7b07b00b7b00,0x3df6505010b10b51,0x5a31df02b62b2b95,0xf6ba0aa7b07b7b9b,0x660000b0b009071d,0x71df6b0006b07b0,0x3df0063f00353df0,0xb00753df006b0055,0x8641b860b61b0b06,0xb0b01b61b641b,0xb7b7ba0b6006066,0xb7b0b7b7b0b7b7ba,0x7b00b7b6000b0b07,0x1e010b10b2e06b0e,0x31df0665b6a53df6,0x3c77f6bc31df0b,0x6b00660000b0b,0xc5f00453df077f6b,0x3df006b00653df00,0x2234221e106b0085,0x202e21e142242234,0xb25011fe1a111a14,0x6b50007b4b502b22,0x16b1e04b02203e19,0xb22722828220209e,0x6206e231b2237221,0xf7a8a93df7a87878,0x2b53df200220ed1d,0x2df6b06b08202df0,0x6b02200220222b4,0x2b2505012125071e,0x29730307b6b502b2,0x6202020202ab22ab,0xb2637261b676761b,0xe760065665566531,0xfd1df7a7b93df7a2,0x2df56d53df655665,0xe5c42df6b06b0730,0xa23df6b566555662,0x1e5161655706b000,0xba23df6b552b62b6,0xc53df597116b0107,0xb605050505528f55,0x1b2637261b676761,0x2e76006566556653,0x50e1df7a7c93df7a,0x6b079b56ac65566,0x66555661e5d42df9,0x5706b000b23df955,0x552b62b61e516165,0x2bac02b07bb23df9,0x5055ac559b5972b,0x1b61b61b61b60505,0x6c05500530203020,0x4beb063df4b2e050,0x6c05500590a000a0,0xb0002b07b093e050,0x92e056c000550052,0x2b02b001e5101055,0x55505501e59b505,0x223e100550055055,0x34ab1b221b4224ab,0x242e21b2e11b3422,0x2709fe1a111a2e14,0x7113131117661b72,0x6061b1b572b22b25,0x221e126267e11b70,0x21e1342234224224,0xfe1a111a2e14202e,0x1117001b55225509,0x52b22b255112b12b,0x257e11b71e01b1b5,0x1b61b60b61b0b25,0x500550053020302,0x1c1df0b163df0b1e,0x1b05500590a000a0,0x51000107b093e050,0x105592e05005500,0x5052b02b2b001e51,0x55055505501e59b,0x24224221e1055055,0x202e21e13022302,0x22009fe1a111a2e1,0x502b22b2505e14e0,0x2424220207e154e0,0x6e234a234a242242,0x422434a434a5e424,0x2742242225e42424,0x121254766e23df72,0x494542b22b25454,0x2624242422424404,0xf779b2df79c9c726,0xdf273723c2df982d,0x2df0d0ddd2df3d82,0x7798b8b974c4c74a,0x79c7a707a79c779c,0x8b79c779c779c79c,0xd7113df9979c979c,0xad8b79f23df92e70,0x75710d175263df97,0xb18f72b79b5563df,0xad8b07aa9c9572b2,0x53f4c4c663df7a70,0x2bae3979798b8b97,0x22a274749e32b333,0x6049b2e31e2db2a2,0x63e33e2333db60,0xb32b333221212226,0x1e32322022262332,0x1e31e2]) (by decide +kernel)
def n37_d8_8 := decStates xRoots6 wBank 10 48 [0x78147f3407f3307f,0x7e978fe668ff030f,0x27c06080af004202,0x63f8022597e05840,0x7c014d4bf15c7f12,0x50fe008145f99c3,0x4bf358012fc041fc,0x97e030025780c00,0x12fc31004bf04c0,0x25f8360097e2d0,0x7018af04c062bc7a,0x2e0315e1100c5784,0x2bc061bc0b0189f3,0x4578160315e2d00c,0x188f81c062bc1b01,0x3f90437c10378160,0x4132bc0b04c9f04c,0x48fe2a0fe318fe0c,0x7f02cae27cae1fe0,0x1050fe250]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_8 : LevelN true n37_T 8 n37_d8_8 := n37_g8 (decHints n37_P 3436 [0x3622362262628282,0xdf8763df862267e2,0x8822896a866a82c1,0x367b696866896262,0x693e622662263606,0x62b22b2565612125,0x6266266262261e25,0xa474740cfe326626,0x2e31e4ae1df6a466,0x3852df64664402df,0x454e61e366446633,0x6332b32b33356141,0x46461e3632606066,0x55a545a51e412fe3,0x451542e052e35225,0x1e01e35524252212,0x550555332b32b3e3,0x421e325251e35305,0x3412341242242242,0x4a3e4202e2422422,0x4452425522544a44,0x2555225522244040,0x535121235700fc52,0x441e094552b22b25,0xe325252525242242,0xba48cf4863df40cf,0x492e31e491ba41b1,0x61b1b7b1b91b41b6,0xb61b1e31b441b260,0x351b141451b91b61,0x61e31b3e32b32b33,0x2282823e341b641b,0xe231b2237221b227,0x7a81b7a878786266,0xc721b288228ce1df,0x222b52df1b81b687,0x7661b1b72277221b,0x2b25757121251b1b,0xb237060631b572b2,0x442626262621b221,0x4434323ab721e474,0x741f1df44a4a4a74,0x3282343aa1e481e4,0x4863df47474114aa,0xa63df7337422442c,0xe3ab33341e344766,0x442e3131e46e31b8,0x273234e422444242,0x333537661b422472,0x331b333133353332,0x5e4242426262e303,0x4a444a06fe4cb2df,0x61b76672e4841bbe,0x6444040414140476,0x81e69e404041b404,0x84bc2dfac2df8484,0x1d1df1111b892df4,0xa1a4e11d1df11a1a,0xf75b5b7171117111,0x171e1d4f2c2cc63d,0xaf00e63df51b1b55,0x3525352548483e17,0x111a2e11e01e51e1,0xe52e1a111a05fe1a,0x52b52b5551511e02,0x1e11e57e1055502e,0x51e1342834284848,0x12d1df2e14008584,0xf2e1a111a03fe151,0xf00033df51b1b5a4,0x1b5511a1a111271d,0xe09173df552b1b2b,0x4805057e193e0df1,0xc75c77cc2df7db48,0xa7a5e7a7a73b73b5,0xc0df1172b1e73b3b,0xc751e0df72c777a,0x5b7700955775b775,0xc77db3b5b5b3b5b7,0x5c533b2db35c23b5,0xb3b900959b9b55db,0xb5b1e53d1df73b75,0x9b59b53b5b3b5553,0x272df95b905b093b,0xc75a3b2b7a72b3b,0xc5570099b575b755,0x3baa5b3b1e513b10,0x9b5991e093b59b5a,0xb0509b5050555b55,0xfdc2df5c2df48485,0x92df29f973dfec2d,0xb7b0ba92df992df3,0xdf7b7ba7ba4d1df0,0x70b0ba1ca2e7b4d1,0xdf11c63df01c2c7,0xc0df0e5b873df79c,0xbe63df77ec0df7d,0xdf2c79ebeb919f0b,0x2cf673df9972cb73,0x7b7b0b7712f773df,0xf59fa63dfab2df0b,0xd2df39293929a82d,0xb0b5e95a2df0b0be,0xba0b7b7ba0b7b0b7,0xb7b0b7b7b2e0b7b7,0x9a2e7b0b7b7b0b7,0x95af0b0b213dfa0b,0xb51e9a73df97b1e,0xb92b2b99595910b1,0xb91f90b2e99b5992,0xb3e90b50f90b990,0xb63dfbb2df0b7b7b,0x24c2dfb82df2f0df,0x82df24c0df3383df,0x6a2df0b0bfd2df3e,0x7b0b92c2c99ebeb9,0x97b7b5d1df7b0b7b,0xb7b7b0b7b7b2e0b,0x372df97b7b0b0e7b,0x313dfa0b02ca0e7b,0xb9ebeb9711df0b0b,0x471df92c783df2c7,0x54cf10b10b5d63df,0xbeb2b2b983dfeb59,0xaa1e7b9b5cc0df92,0x483df99fd0df9a0b,0xb583df90ba5feb0b,0x99683df90b01f2c0,0x434345d2df749d2f,0x1f1df447474443d4,0x73371e42488483e4,0x747411471b7973df,0x32724442c4193df4,0xdf78bb3df7483732,0x1a717111484844b0,0x7227227556e76e1a,0x2b72b2b75571e155,0xc7111770095572b,0x5b75b715b71110c7,0xabfc2df2848481e1,0xe92dfb92df342834,0xe143b0df89b3df48,0xf7f11f7f3e148481,0x333df1e11e701fe1,0x5e1572727577c1f7,0xb1970b5f079673df,0xd2df21e10c70c715,0xdf481bc92df42460,0x4c8fb8f8cb3dfab3,0x1a1ae7f1e7f11188,0x33df7e6f7013df4e,0xdf66755c63dfd0f4,0xf52251e155766fb0,0x12c90043f099773d,0x367212c3e175b5b7,0xbdbdb75b48483732,0xb3b2e7a7a7773b73,0x6766755752255e73,0x752b2b72b5575576,0x5b7108f177007099,0x2d2df2775b75b777,0xbb4e42c444343236,0x53df444a4a1e4bb4,0x9009033002207441,0x34334283df4183df,0xb44714144447f473,0x8481b71b67676485,0xf77a7a7a5e79c774,0x6601e72c777482d,0x70070a73df970660,0x38f7977a0a007a7a,0x7893df77171593df,0xb71b6767671c5b1e,0xa2df74840e2df781,0x603c3e7482df9e78,0x7b73df2c7066006,0x71693dfb1f797770,0x71c5b1e7993df771,0x52225252242421e1,0xe135ab522fb3df53,0x52250afe10220221,0x51e0901e1556561e,0x52251512b2552b25,0x2333231155e15122,0xb23321e323332333,0x33323e323332333a,0x3131e242e21e4332,0xe21b2e244040442e,0x6321df2e3b13df31,0x2b31e262321e3600,0x3df6331e2132b333,0xe21e13322f01e3d9,0x226b0df2221c3df6,0xe11e2322232221e1,0x72df64e125e19b28,0x3df21e19b2e29b24,0x216006d21df2e2f1,0x112b1226222621e1,0xfbe20222623e12b1,0x71e2322238e22c3d,0x2122212e29b2e21e,0x59e29b20c606060c,0x2122b2267e260062,0x1e2e93df63e2122b,0x48481e12203f0,0x7b0df0803c3df04,0x2e13e08040001e10,0x6061e0de1a111a,0xe1013e06060001e1,0x5e03e15b02e15e01,0x39b29b3232323131,0x22502fe132323131,0x25250e2b90091e15,0x3033302e309e31e1,0xe02200024201e44e,0x220022042e31343,0xc71df2e3253df32e,0x2022e3532020333,0x8481e132312e3532,0x2042e0801e13e04,0x572df003fe130203,0xe0633df01e12e011,0xf2e0353df0571df2,0x502056e0101f71d,0x302ce05e601fe12,0x62df9e06001e7302,0x6e0382df01000100,0x9b056e093e0733df,0x1052e049f0205020,0x222307fe20001050,0x92e01e202e21e0c3,0x1e202e292122212,0xbbe202e292e2921e,0x481e1252122b2122,0x5b0df8eb3df4048,0x572dfde140081e1,0x1df00453df1e1066,0x42425e11e015b108,0x502fe142021e11e2,0x1112b190091e1522,0x32323132e125252b,0x3131336f20c3df32,0x1e1522504fe13232,0xe2b671df00833df,0x5352242425e12525,0x203e21e135ab5223,0x500fe1a111a2e102,0x9052251e15565655,0x552b22b2551511e0,0x8481e12525115ae1,0x8f0804c3df040004,0xe1020022e01e100d,0x6061e0be1a111a2,0x11e0553df2e01e10,0x421e11e0ce15e010,0x3554f62236342242,0x11a2e142203e21e1,0x51e61b53e155e1a1,0x933df662261e11b,0x662b22b265161660,0x6262622026116ae1,0x2207e23522352262,0x54c1df0c293df0c0,0x52625522555a565a,0x5656555162df2e05,0xdf05526255526255,0x2b522b23e51e0a33,0x52122b22b515552b,0x55255025525229b5,0x5253535255e60252,0xffb1e04e565535ab,0x565a55c1dffb493d,0xf2e055562e561e5a,0x61e515651555262d,0x552b52b3e51e02e5,0x5595f4e515550515,0x9e354e35de34e505,0x3522555a545a51e4,0x55545455542e052e,0xb32b3e31e01e3522,0x1e35312220515332,0x48481e11e3255025,0x1e135ab525353525,0xa111a2e11e0801e5,0x1e15565655502fe1,0x51511e0b33df01e5,0xa1aa1e1552b52b55,0x48481e11e5115be1,0xa1f0805c3df04000,0xa2e11e082e01e100,0x1006061e0de1a111,0x1011e0653df2e01e,0x55e61e0110ae15e0,0xf0d1e05e53525352,0x565a58c1df0d593d,0x362df2e055565e5a,0xdf04e561e5156515,0x552b59b3e51e0c33,0xe515550515552b2b,0x21e142421e14e505,0xe102203e23022302,0xe01b000fe1a111a6,0xb1111e09052251b2,0xb22b2559e12b1112,0x255255111552]) (by decide +kernel)
def n37_d8_9 := decStates xRoots6 wBank 10 31 [0x78346f8307f82c6f,0x7ea10bf078df070f,0x1bc221fe101bd421,0x4379a83fc223f844,0xc7f50c5f35c7f84,0x378161893e558fea,0x4641bc0b4ec9f2a0,0x79a63f9aa3fc2637,0x1e1f8701dc1b064a,0x800997c1380c570,0x1007e09c7e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_9 : LevelN true n37_T 8 n37_d8_9 := n37_g8 (decHints n37_P 1838 [0x4202e21e142421e1,0x2b19009522506fe1,0x421e125252e12b11,0x3e2342234221e142,0xfe1a111a6e14220,0x960220966600500,0x2b22b25002fe1660,0x2323131202011150,0x23239b29b3231313,0xb19009522506fe13,0x1e125251e132b312,0xb622030221e14242,0xa6e14022003e234a,0xb2e61b600fe1a111,0x1311166009602201,0x502b22b2509e1311,0x35e104fe32020111,0x32b390091e38e12e,0xe3ab02fe31e132b3,0xe396692e12e3be12,0xae300afe3131e11,0xe311a111a6e133ab,0x961e392e696ae12,0x5e11e3135e196606,0x421e1ae32b32b333,0x6fe14202e21e142,0x12b112b190095225,0x21e11e21e125252e,0xe129e19e23222322,0x1e1772df64e19b26,0xb2f21df2e2123df2,0x1a12b160069b2e29,0x11a11aa00fe1a12b,0x2622262220222621,0x242e21e142421e12,0xdf872df4e19b9e14,0x1df22023df1e1672,0xb1771df66d33dfe2,0x21e126262e12b112,0xe2342234221e1424,0xfe1a111a6e142203,0x96022092e69600,0x2509e1a111a11166,0xe12020111502b22b,0x342834281e148481,0xe159e14800885845,0x223df61e1972df6a,0x3df65665031df2e6,0xe1a111a1116600e3,0xaa1e1552b62b6559,0x42421e10505111a1,0x2506fe14202e21e1,0x2e12b112b1900952,0xe77e232223de2525,0xb2e20c2a222a2e21,0x9b2254e20c606069,0x22b2122b260063e2,0x2122b222b2119e21,0x3e26b01e2f93df62,0x42421e142421e126,0x9229966906fe11e2,0xe142421e162267e1,0x22403e2342234221,0x602fe1a111a6e144,0x609602205000667b,0xb22b25004fe19660,0xe622602260111502,0x6653626362656655,0x66a656651e760065,0x2df566656f1df6a6,0x6655462df6060650,0x6006f33df65663e5,0x5655651655165566,0x2b662b69b5650505,0x516060001166552b,0x44e01e63b663b050,0x3b020021e061e080,0x61e0a060a2e073b7,0x63e06065e091e0,0xfe0100014e0753df,0x23232322b1e02b00,0xdf83232323232323,0xf255225ac1df8793,0xdf906b089b523a3d,0x2900952255225562,0xb332525252ab229b,0xe08044e01e63b663,0x73b73b1e061e061,0x91e061e0a060a2e,0x853df0063e06065e,0x1b605fe0100014e0,0x66556651b61b61b6,0x15f893df15f60065,0x5a3df655665bc1df,0x5662df906b099b56,0xb00043df95665566,0x50505548f559b596,0x2e21e142421e1050,0x9009522506fe1420,0x3b25252e12b112b1,0x5666556651e63b66,0x6006633b263623b6,0x3b5553b6573b73b6,0x63b5559b59b53b6,0x55665a72df65b606,0x1e6823df3b56669b,0x600143df6f41df3b,0x13b5516555655656,0x3b655a6a3b550505,0xa602b3b60656605a,0x6556655e62b66a0a,0x6006362636266566,0xa69b5666556651e7,0xf60606902df6a666,0x566659b55665762d,0x65666006243df62e,0x505165516555655,0x562b6552b69b655,0x6060002b2b660656,0x66002e606605e62b,0x1e06601e73620302,0x9c6a060a69c60606,0xe606343df2e60660,0x1062e06006006ac1,0x4a3df1e60061060,0x1e16602b62b6602b,0xfe14242e21e14242,0xdf931df22623df08,0x6269e1871df66643,0x1df43b3df404fe32,0x3f1df546b3df458d,0x5b3df04702df2e3,0xe35445c72dfd72df,0xdf3971df002b3df1,0xdf41e305051e34b3,0x1c3df25ad1df49b3,0xdf04433452259b52,0xc3df25f72df90eb3,0x338b3df52259b522,0xb9b23339009421df,0x23320c0df2529b5a,0x310f03db3df62525,0x6555bd1df4ab3df4,0xe05556551e43e545,0x564463e565655592,0x555ab62e51e0901e,0x605e509e501e5353,0x1df4bb3df41e51e0,0x3df049b6e35225cd,0x6e35225082df903c,0x251e39b2e390099b,0xcb3df41e39bae325,0x2df6e35445dd1df4,0x182df904c3df0480,0xdf2e390095e35445,0xbe305051e3fb3]) (by decide +kernel)
def n37_d8 : List (List Nat) := (((n37_d8_0 ++ n37_d8_1) ++ (n37_d8_2 ++ (n37_d8_3 ++ n37_d8_4))) ++ ((n37_d8_5 ++ n37_d8_6) ++ (n37_d8_7 ++ (n37_d8_8 ++ n37_d8_9))))
theorem n37_l8 : LevelN true n37_T 8 n37_d8 := (LevelN_append (LevelN_append (LevelN_append n37_l8_0 n37_l8_1) (LevelN_append n37_l8_2 (LevelN_append n37_l8_3 n37_l8_4))) (LevelN_append (LevelN_append n37_l8_5 n37_l8_6) (LevelN_append n37_l8_7 (LevelN_append n37_l8_8 n37_l8_9))))
def n37_x8 := toC16 n37_d8
set_option maxHeartbeats 0 in
theorem n37_len8 : 463 = n37_d8.length := by decide +kernel
def n37_d9_0 := decStates xRoots6 wBank 10 47 [0x705c7f0607f1547f,0x7e330fe028de2b0f,0x1fe151fe141fc351,0x63f8663f81e3f838,0x1c7f00c7f0c87f01,0xbe080de080fe3,0x4151fc1a1fc001fc,0x78243f89e3f90e3f,0x7f1047f1a87f07c7,0xfe1a0fe0b0fe1d8,0x61fc011fc201fc02,0xa3f8263f80c3780,0xc47f0d87f0bc7f2,0x60d8fe058fe2d0fe,0x191bc0b17e161f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l9_0 : LevelN true n37_T 9 n37_d9_0 := levelStep_fast (nl := 463) (nx := n37_x8) (decHints n37_P 3999 [0x6b2c61df8a2ab6b2,0xf6b6b205f6b6b2a8,0xb2ab212126b2ba1d,0x9b6b22b32b2b6b39,0x32323232333df1df,0x1e36b22e3ab2ab32,0xf3002206d870f86b,0x5d6b06b088d03f1,0xab26b006b0330022,0x3f026b02ab02ab33,0xab630366b036b03a,0xb6ba1c6b092f6ba0,0xe1df010106b087f6,0x6b09b02b02b09b05,0x601b61b61b61b66b,0xcc0f1c6006066006,0xfd0600f600660bd1,0x66090f6b06b01c,0xb62f6b6b06b6b066,0x71f00b0f0020f06,0x6b506b00e2f006b0,0xb576f6ba1ab63536,0x6b51b1df6b6b5a16,0x51e1df6b5aa1df6b,0x1b1e19b52b52b59b,0x566551151b61b616,0x1ad182f166b00ab6,0x16b01c1f5141f62e,0xf6b56655115d0f6b,0xf5172f56b6b0033,0xb505056b1e16b518,0xb5a7f9ba5ab61e39,0xb52b1df9b9b5a9b9,0xdf515159b589f9b9,0x636361e2b9b2b4e1,0x3cd61e2b3635363,0x66561f5be1f5b36b,0xd1f906b099b2e2b5,0x31f99b2e2b5665,0xb05051e2b9b2b96b,0x6e2b071df8e2b9b2,0xab3ab311e2b9d1df,0x13ab3ab313ab3ab3,0x3f22f2e1f0f150f,0x12fdd1132f51fed1,0x80f101f93fb0f10f,0xdf111a2e1a1ab111,0x1311333c7f1114b1,0x119cf9b112b32b2b,0x11131ee1df1116b1,0x11e311c2f323ab23,0xc3f323ab3820df33,0x25f9e13136e13ab2,0x311d2f66e5f25f33,0xb131311136363e13,0xe1981df11a2e1a1a,0xe1df9b112b12b2b4,0xe1ce1df1116b111b,0xe14242e21e142421,0xf11f2260f1e3f07f,0x1126267e181f66d5,0xf111a2e1a1ab11e3,0x1e2bf81df1115b1d,0x1116b1119d1df2b1,0x13132323131ae1df,0x2e2b5e132321e2b3,0x2b12b90091e2b8e1,0x13131111e2b1e12e,0x1156f111a2e1a1ab,0x2b12b2b4e1d81df1,0x1e1df11fd1df9b11,0x4202e21e142421e1,0x9e19009022006fe1,0xdf8a2abab220206b,0x12ab2333a8ab2171,0xb22b32b39b2ab212,0xbb1df66b26b6ab29,0xf1e3ab23ab244f32,0x16f832322e323226,0xdb334f38822813f8,0xb78f24f823f6852f,0xbf3302fabab22aba,0xab33ab2f3f66f5ff,0x1f1bab5363626262,0xaba5f1b35502df3a,0x2f5371df38fa1f4f,0x5981dfb1f5111a14,0xe0f59b52b52b59b,0xab1b16b1df06b56b,0xf151babab1babab1,0x1b51b1b591f51a0,0x55f1163f148f11b0,0x28f5108f1b1c5f11,0xb1f553f2cf158f01,0x95f51b1b51e3f111,0x151dd5164f504f00,0xab9b1e39b5050515,0xba9b9b5471df9ba5,0x91df515159b50e2,0x9b56b09b52b9b2b,0xa0df3d8f35b3b1df,0x2e2b325f353fbf3f,0xf5b0b0df5b30399b,0xb2e2b55b1b0df554,0xdf536f903b0df099,0x92e2b9b2b511f2b0,0xb05051e2b9b2b900,0x30c0dfab92b9b1e2,0x71df49fa9abe6f39,0xe0f90e6ba3c06f96,0x1df4c0df1919c0df,0xf99b92b92b99b9e8,0xc6b0df3af3c87f84,0xb0dff3f6c0df39f3,0xdfd2fac0dffb0dfb,0xc96b6b99acac9cb0,0xdf3c7b0df3c19f3,0xcfc0dfac96cf3cbc,0xcec0df6b99b0df9a,0xfcc0df29fab0df93,0xb84f99acac904f81,0xacac4cf96b62f0e6,0x31ea2e96b6b9993f,0x71df4ab266f4ab2a,0x2b39b2ab21e1ab27,0x46b26b4ab29b22b3,0xaf32aaa3aaaa71df,0x2322e3111323ab28,0xfab11ab9eaab6ea3,0xb0df6607fd8f33c6,0x63616161ab33ab26,0x36d0df3fcfab4af3,0xf9af1eaa2faabcaf,0xdf271dff8f1e17a,0xb46f2b5b2b5b9bfd,0x6b8f0df2e0df47f9,0xf1ea571dfccf6b7d,0x67f3e0df13ff6fb2,0xfbaf5b5b57fd4f11,0xfaaaaaf6d9f0dfec,0xf63f11dcf01feaa2,0xaf2f0df54f5b5b59,0xb1e4fb4f7b0dfbd1,0xf0df1ad1daf1f0f5,0x13131ab15b61f5b7,0x1142f1117af1a1a1,0x12b1df0df9b11aaa,0x111ff0df1112b2b1,0xe14848aab1ea116b,0xea40085845001df2,0x1b1b5c5f2e1cea14,0x5057e16cf00eaf5,0xb5a2ba5b9b1e39b5,0x19b55b9b9b55b9b9,0xb55b09b5aaa5b51e,0x1353db3db1ea5b09,0xa30399b2e2b9b2b3,0xb2b51156ea2b2b9e,0xb9b2b90099b2e2b9,0xe2b9b2b151512e2,0xba5b9b5b9b2b2b9b,0xf0df9b5b9b5b9ba2,0x9b5b9bb61df5b11d,0x52fc01dfb6f1ea5b,0x1df11801df401df,0xea601df8d2af69f5,0x1dfc9f28f11d7fb,0x1f1d01df9b0dffdf,0xff9fe11df9d0df1c,0x21df1e0dfa4bfa5a,0x11ef0df021df0cf9,0x21df5b5b0bf221df,0xf78fb21dfe9f1ea4,0x11df99f113bf011d,0x521dfbead6f5b5bc,0xf36f5b5b86f53f11,0x151f5b1d21dfe21d,0xab711df3936afab9,0xfa21df2e0df9a6ba,0x9f121df06f99b1d,0xbf321df1e1ff0df9,0x4ea9b92b92b99b9e,0xc4f24fc21df911df,0xb5b9311df11b11df,0xb231df6bd11df995,0xbf6b00feaa4f95d6,0xb92cf11621dfaaa4,0xb331df6b17f995b5,0xf21df9ab0df990f6,0x6b11031df91ed5b1,0xf95b9131df911d0f,0x3871df3a1e35b9d1,0xdf3331333ab33a33,0x6b2e32b32b333761,0x6f7e33d3861df333,0x831df46e3c2f1e32,0x1df2e31e43e0df4,0x1dfc4f4a31df1b44,0x731df1e31b441b01,0x3931df3bb0df1b1b,0x3ab3a5e341b41b1e,0xb33ab333ab333a33,0x336b2e32b32b333a,0x141df15e31be3ab3,0x3001df11ab11d4f1,0xf1241df01501df2e,0x91f51ab1599f311d,0xab3cb0df0027f1e3,0xa30e2b1e315151e3,0x1df333a333971df3,0x331333451df333ab,0x336b3332b32b96f3,0x2e2b32b9e3661df3,0x225baf4341df41e3,0x90441df049b2e2b5,0x99b2e2b5225d6f,0xb2b25251e2b9b2b9,0x3b71df3a1e31e2b9,0xbf333cb1df333a33,0x333d51df33313332,0xb04fe3ab1e32b32b,0xe31e4aaf4541df46,0xf94741df64601df2,0x396691e31b441ba4,0xab21e346461e337f,0x3a8ab2d71df8a2ab,0x12402df1ab2ab233,0xab39b2a41dfabab2,0x41df9bab22b32b2b,0xc41df66b26b6ab2b,0x2251df331d323ab2,0x322e3ab2ab3233ab,0x8228b2f8f41df832,0xf68b6fdb3151df38,0xbabe9f911df8051d,0xa0df337bfabab22a,0x33ab239f66e41dff,0x4a1e1363626262ab,0xdf4ab2a1ab2f71df,0x2333c31df4ab2eb1,0xb0ab29b22b32b39b,0x323231941df06b26,0xf132323e31113332,0xf53d9f32e167f18b,0xfb11df19bf01801d,0xf0079f533551153b,0x15151ab33ab2fb0d,0x39b333a30e2b3535,0x339b3339b3339b3a,0xb3339b32b32b3313,0x8abf82e33e2bbe39,0xf089b2e2b522557f,0xe2b5225c11df90bb,0x5251e2b9b2b90091,0x1df8a26b6b21e2b2,0xc1df1bab2a8ab218,0x12ab2b31df1bab20,0xb22b32b39b2ab212,0x3232323232323339,0x8161df8336b26b4e,0x9f93cbf388228ecf,0xbd11df98361df686,0xab2966993391b221,0x5f62ab62ab62ab33,0x1e32ea31ea3cd633,0xfea3aa6e312e344f,0x3374f333c71df302,0x2b32b2e3133377f3,0xb336b333081df333,0xb1b281df1e31b111,0x11b1e3381df33af1,0xbab51ab1b11e311b,0xab1babab35ab1b31,0x1b51b1b551151bab,0x6c1df681dfa11b00,0xdcf1781df17af5a1,0xf01d7f51dbf1b2e1,0x1521df621df1a81d,0x52b59b5e8fb1f511,0x6b56b0a9f59b52b,0xf5111c81df15d0df,0xf00581df51b1b5b1,0x1515132f51b7f529,0x339b53c6f35b0505,0x35302f37bf33ab9b,0x9ba530391e2b325f,0x1df5b9b5a9b8c1df,0x55b691df559f5b59,0xf90891df099b2e2b,0x3f515159b50e2b86,0x9b56b09b52b9b2b8,0x2b560f791df50af0,0x1e2b9b2b90099b3e,0xdf7b1e2b9b2b0505,0xf31bfab97b07f281,0x5f5bfe41df39ab85,0xfe5fbcf79f731dff,0x7b96b6b996c6c927,0xf9a7bbc1dfb91dfa,0x2f0df7b6bf7b2e0d,0x6c7beaf7b0a1df7b,0xf6b7bc9f97b7a1df,0xa9f90e6b17f97bb9,0xdf6a0df1911a1df,0x2b92b2bacf99b97a,0x4f95b0df9b4b0df9,0x5f97f581dfdc0df8,0xa1df6b96c6c995fd,0xcd91df984f90e6b6,0xb6be91df9912f6c6,0x3931f997cf9933f6,0xfe3251df3338af1e,0x33a3f6f41c1df401,0xdf2e31e4cf0df3a3,0xfc21df48cf1b4c01,0xe31b441b3ab3b21d,0xdf36c0df1b1b5bf1,0x32b32b2e31333db1,0xf3336b333fb1df33,0x1e341b41b1e32c1d,0x16f1c1dff41df1ea,0x51dfab651df831df,0xba8f3cc1df851df7,0x31dfe31df3d31dfa,0x5babf141df118bff,0xd1df161df341df5b,0xaa2f3ea541df70f1,0x11781df01feaa2fa,0xb0df5b5b591df48f,0xf19fc0f2d1df6bf0,0xf68f1e15c1df4c1d,0xb5b2b5b9b7c1df42,0xac1df9c1df9b14f2,0xf75f6bf2f6b3d1df,0xf5b1ec1dfdc1df06,0x1df182f1fc1df150,0x23232315be1f5b0d,0xab2802df9b339b23,0xb9b2b31323330f9b,0x1dc1df132329b2e2,0x9b5a13f1df2a1b4f,0xdf019b2e2b12b1e1,0xdf29b5e21df918d1,0x2b51159b5b3f28f1,0x1e2b90099b2e2b9b,0x21f29b56b29b52b1,0xe2b9b2b151515e2b,0x1ab381df12b2b9b0,0x9b931dfab2c1dfab,0xbd3fab602df5d1df,0xabad1dfabab11ab9,0x7f1e4f1ec1df137f,0xe1df0df9b14f1dff,0x21df1ed1dfbd1df2,0x9b98fe7f9bd21dff,0x1dfd91df64f11b7f,0xdf9b0e2b4cf20fcd,0x2f14d1df40f9bdd1,0xab51b61b6161b117,0xfab6902df702df36,0x6566551153565f18,0xaf1fc1df16ab00ab,0xf0df5a16f1df6a1d,0x1df513e1df62e1f,0x5031df912e1df01d,0xf588f6bf1df6a9f,0xe91df956655115e,0x2b59b56b6b5971f0,0x14d1df51119b52b5,0x5116b56b11101f5,0xe313e3ab3311e305,0x3a333a3a37e13abe,0xf3a0f9e12e3faf31,0x1cf2e3391df3291d,0xc0df66bcf1e3b8f3,0xf3331e11e313313a,0x1e32b2b332b3fe1d,0xf6b1e30f1df1f1df,0xb2e142421ea3e3b5,0x4242e2311131ab1a,0x55f2e19ea1aa17ea,0x91dfc8f2e1491df1,0xf660a1df1b0df226,0xf1df9b9e1aaabc0d,0x1df1112b2b112b12,0x1e12626116b1115f,0x1131ab1ab2e14242,0xa111a8e14242e231,0xf1e8f3e1c81dfce1,0x6697f2b0df22791d,0x17f1df9bce1cc0df,0xdfa6f1e12b2b112b,0x6261143f6b1e19f1,0x9b53635363636362,0x5f69b2e2b33ab633,0x5b0d1df5b3a3f033,0x2df6a556657f0df,0xdf099b2e2b9b5a61,0xb55665131df90cf1,0x2b9b573f6202df69,0x9e2f007cf91e2b9b,0xb9b2b1545f5159b5,0xb5e2b9b2b05051e2,0x6b4e3c3f9e32b2b9,0x9f0df41d1df44e3,0x6b06b042af2e3044,0x31df3a333a3231df,0xf36b006b1e304405,0x1df30d0df2e3ca1d,0xe36e1df31e01e3ad,0x36b32b3332b4e312,0x66001101b61b61ea,0xdf66b06b0361df60,0xfea366b030ab6741,0x1106baa4bf6b03,0x6b6b06b0b9f6b066,0x6b06b03cf6bec0df,0xf01bd1df01d0df6b,0x116b0112e1df0122,0xdf0116b0117e1df0,0x9b05b06b05b0cf1,0xb61b6aaa2b09b02b,0x6066006601b61b61,0xf9c366b030ab6600,0xf6006601af9c2d1d,0x6b09cf01df06302d,0xa06b0a9c331df6b0,0xb06600660631df6b,0xdf1e6b06b6a1df6,0x10f00cd1df06bdc,0xe0106b0109e1df3e,0x9b02b0ff1df6b9b2,0x21e16b6b02b6b2b0,0x1ab14202e21e1424,0x1a111a03fe131113,0x94f16b006b02203e,0x4e16b5e13d0df2e1,0x2b1002df19b12020,0xf1ea16b12b12b111,0xfa31df23f8cf051d,0x5b5bbbf241df119b,0xdf6b6b561df441df,0x11a81df4bfdea841,0xb0df5b5b891df58f,0x1df2d0df6b6b5cf3,0xdf103f5b1ed1df8d,0x6b5bef1df16b18e1,0xf334f3151df1ea5b,0xf1f3cbf1e2b313d9,0x8f11dbf3ea2b7ea3,0xf302df7a1df1e2b0,0x2b0e1df2bfc0df00,0x1e2b141f13e1df1e]) n37_cfg n37_l8 n37_len8 rfl (by decide +kernel)
def n37_d9 : List (List Nat) := n37_d9_0
theorem n37_l9 : LevelN true n37_T 9 n37_d9 := n37_l9_0
def n37_x9 := toC16 n37_d9
set_option maxHeartbeats 0 in
theorem n37_len9 : 47 = n37_d9.length := by decide +kernel
def n37_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l10_0 : LevelN true n37_T 10 n37_d10_0 := levelStep_fast (nl := 47) (nx := n37_x9) (decHints n37_P 66 [0xbde1f72fa20f61fa,0xfd0fa3f51f41fc1f,0xd50f43f33f2b2bb5,0xaeda71fa73fa82f7,0xf2f00fa45f2bae2f,0xd1f80fada03f01fa,0xf2b2bcdfdf1f32f,0x3fddc0f6d22f31f9,0xff0fb0f70f2b2b9,0x2b5d2b12f62f8d1]) n37_cfg n37_l9 n37_len9 rfl (by decide +kernel)
def n37_d10 : List (List Nat) := n37_d10_0
theorem n37_l10 : LevelN true n37_T 10 n37_d10 := n37_l10_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 11 := lowSearch n37_B n37_l10 (by decide +kernel)

def raw : Nat := 14111959991082017015
def wit : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n37_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 13) (p3 := 45)
    (by decide +kernel) (by decide +kernel) n37_B n37_L h hlt

end PEqualNP.Outside.V_meta_129288__k13

theorem PEqualNP.Outside.V_meta_129288__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14111959991082017015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14111959991082017015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129288__k13.upper, PEqualNP.Outside.V_meta_129288__k13.lower⟩
