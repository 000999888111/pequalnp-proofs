import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129917__k13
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false
def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n
theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]
theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩
def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)
def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b
theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs
theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss
abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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
def suffEx : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, kw) :: ws => match suffEx ws with
    | [] => [(kw, 0)]
    | (so, sd) :: sfs => (Nat.lor kw so, Nat.lor sd (Nat.land kw so)) :: (so, sd) :: sfs
def hasTwoPair1 (only uw kw : Nat) : Bool :=
  let own := Nat.land only kw
  let yes := Nat.land own uw
  !(Nat.beq yes 0) && !(Nat.beq own yes)
def hasTwoPairWI (only : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, uw, _, kw) :: ws =>
    let own := Nat.land only kw
    let yes := Nat.land own uw
    if !(Nat.beq yes 0) && !(Nat.beq own yes) then true
    else hasTwoPairWI only ws
def fastAuto (u : Bool) (k rlen o oR dR o0 kz uz ua kaM ub kbM : Nat) (ja jb : Bool)
    (prefWI bsWI : List (Nat × Nat × Nat × Nat)) : Bool :=
  if !u || !(Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))) then false else
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  let d := bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
  let only := Nat.xor o d
  hasTwoPair1 only uz kz ||
  (ja && hasTwoPair1 only ua kaM) ||
  (jb && hasTwoPair1 only ub kbM) ||
  hasTwoPairWI only prefWI ||
  hasTwoPairWI only bsWI
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat))
    (a b z uz kz ua kaM ub kbM oR dR o0 o : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  if !(Nat.beq o allM) then some hs
  else if fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ka kb prefWI bsWI then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a ua kaM b ub kbM z uz kz oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k rlen then some hs else
  let o0 := Nat.lor oR kz
  if Nat.blt k (Nat.add rlen 1) then
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs
  else
    let oA := Nat.lor o0 kaM
    match (if Nat.blt k (Nat.add rlen 2) then some hs
      else chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else
        let uz0 := Nat.land ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else
        let uz1 := Nat.lor ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else
        let uz2 := Nat.sub ua (Nat.land ua ub)
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else
      let uz3 := Nat.sub ub (Nat.land ub ua)
      chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z3 uz3 (Nat.xor uz3 (Nat.sub vb (Nat.land vb va))) oR dR prefWs bsWs prefWI bsWI hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefO, prefD, hs =>
    let sf := match sfs with | x :: _ => x | [] => (0, 0)
    let oR := Nat.lor prefO sf.1
    let dR := Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) ((b, ub, vb, kbM) :: prefWI) bs bsWs sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
  | _, _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefO, prefD, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI as asWs sfs prefO prefD hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) ((a, ua, va, kaM) :: prefWI) as asWs sfs (Nat.lor prefO kaM) (Nat.lor prefD (Nat.land prefO kaM)) hs'
  | _, _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (suffEx winfo) 0 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
def ExCov (u : Bool) (P Q : List Nat) (o d : Nat) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ l, WInv u P Q x) ∧
  o < 2 ^ (P.length * Q.length) ∧
  d < 2 ^ (P.length * Q.length) ∧
  (∀ e < P.length * Q.length,
    (o.testBit e = false → ∀ x ∈ l, x.2.2.2.testBit e = false) ∧
    (o.testBit e = true → d.testBit e = false →
      ∀ x ∈ l, ∀ y ∈ l, x.2.2.2.testBit e = true → y.2.2.2.testBit e = true → x.1 = y.1))
theorem exCov_nil (u : Bool) (P Q : List Nat) : ExCov u P Q 0 0 [] :=
  ⟨fun _ h => (by cases h), Nat.two_pow_pos _, Nat.two_pow_pos _,
   fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
theorem exCov_single {u P Q x} (hx : WInv u P Q x) : ExCov u P Q x.2.2.2 0 [x] := by
  refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, hx.2.2.1, Nat.two_pow_pos _, fun e _ => ⟨?_, ?_⟩⟩
  · intro ho y hy; rw [List.mem_singleton.mp hy]; exact ho
  · intro _ _ y hy z hz _ _; rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
theorem exCov_merge {u P Q o1 d1 o2 d2 l1 l2}
    (h1 : ExCov u P Q o1 d1 l1) (h2 : ExCov u P Q o2 d2 l2) :
    ExCov u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1 ++ l2) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
    Nat.or_lt_two_pow h1.2.1 h2.2.1,
    Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
    fun e he => ⟨?_, ?_⟩⟩
  · intro ho x hx
    rw [tb_lor, Bool.or_eq_false_iff] at ho
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.2.2.2 e he).1 ho.1 x hx
    · exact (h2.2.2.2 e he).1 ho.2 x hx
  · intro ho hd x hx y hy hxb hyb
    rw [tb_lor, Bool.or_eq_true] at ho
    rw [tb_lor, tb_lor, tb_land, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hdisj⟩ := hd
    rcases ho with ho1 | ho2
    · have ho2f : o2.testBit e = false := hdisj.resolve_left (by rw [ho1]; decide)
      have hx1 : x ∈ l1 := (List.mem_append.mp hx).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f x h).symm.trans hxb)
      have hy1 : y ∈ l1 := (List.mem_append.mp hy).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f y h).symm.trans hyb)
      exact (h1.2.2.2 e he).2 ho1 hd1 x hx1 y hy1 hxb hyb
    · have ho1f : o1.testBit e = false := hdisj.resolve_right (by rw [ho2]; decide)
      have hx2 : x ∈ l2 := (List.mem_append.mp hx).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f x h).symm.trans hxb)
      have hy2 : y ∈ l2 := (List.mem_append.mp hy).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f y h).symm.trans hyb)
      exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem exCov_snoc {u P Q o d l x} (hl : ExCov u P Q o d l) (hx : WInv u P Q x) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l ++ [x]) := by
  have hm := exCov_merge hl (exCov_single hx)
  have hd0 : Nat.lor d 0 = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
  rwa [hd0] at hm
theorem exCov_cons {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l) := by
  have hm := exCov_merge (exCov_single hx) hl
  have hd0 : Nat.lor 0 d = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.false_or]
  rw [hd0, List.singleton_append] at hm; exact hm
theorem exCov_cons_comm {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l) := by
  have hm := exCov_cons hx hl
  rwa [show Nat.lor x.2.2.2 o = Nat.lor o x.2.2.2 from Nat.or_comm _ _,
       show Nat.land x.2.2.2 o = Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem exCov_kmCov {u P Q o d l} (h : ExCov u P Q o d l) : KMaskCov u P Q o (l.map Prod.fst) := by
  refine ⟨h.2.1, fun i j hi hj w hw hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hlt : i * Q.length + j < P.length * Q.length := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  have h0 := (h.2.2.2 (i * Q.length + j) hlt).1 hm x hx
  have htb := ((h.1 x hx).2.2.2.2 i j hi hj).2.2
  rw [h0] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
theorem suffEx_ne_nil : ∀ l : List (Nat × Nat × Nat × Nat), suffEx l ≠ []
  | [] => by decide
  | _ :: tl => by unfold suffEx; cases suffEx tl <;> exact List.cons_ne_nil _ _
theorem suffEx_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ExCov u P Q ((suffEx ws).headD (0, 0)).1 ((suffEx ws).headD (0, 0)).2 ws
  | [], _ => exCov_nil u P Q
  | x :: xs, hxs => by
    have ih := suffEx_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hxs x (List.mem_cons_self ..)
    unfold suffEx
    cases hs : suffEx xs with
    | nil => exact False.elim (suffEx_ne_nil xs hs)
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      exact exCov_cons hx ih
theorem exists_tb_of_ne_zero {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m 0 = false) :
    ∃ e < K, m.testBit e = true := by
  by_contra h
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun e => by
    rw [Nat.zero_testBit]
    by_cases he : e < K
    · cases hb : m.testBit e
      · rfl
      · exact False.elim (h ⟨e, he, hb⟩)
    · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm0, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem exists_tb_of_and_ne {K own uw : Nat} (ho : own < 2 ^ K)
    (hne : Nat.beq own (Nat.land own uw) = false) :
    ∃ e < K, own.testBit e = true ∧ uw.testBit e = false := by
  by_contra h
  have heq : own = Nat.land own uw := Nat.eq_of_testBit_eq fun e => by
    rw [tb_land]
    by_cases he : e < K
    · cases hb : own.testBit e
      · rfl
      · cases hu : uw.testBit e
        · exact False.elim (h ⟨e, he, hb, hu⟩)
        · rfl
    · have h0 : own.testBit e = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and]
  rw [← heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem hasTwoPair1_sound {T k o d : Nat} {P Q ws : List Nat} {l : List (Nat × Nat × Nat × Nat)} {x : Nat × Nat × Nat × Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hex : ExCov true P Q o d l) (hx : x ∈ l)
    (hnd : (ws.map W).Nodup) (hlen : ws.length = k + 1)
    (hfin : ((l.map Prod.fst).map W).toFinset = (ws.map W).toFinset)
    (hit : hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  unfold hasTwoPair1 at hit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  obtain ⟨hyes_ne, hown_ne⟩ := hit
  have hxinv := hex.1 x hx
  set K := P.length * Q.length
  set own := Nat.land (Nat.xor o d) x.2.2.2
  have hown_lt : own < 2 ^ K := Nat.and_lt_two_pow _ hxinv.2.2.1
  have hyes_lt : Nat.land own x.2.1 < 2 ^ K := Nat.and_lt_two_pow _ hxinv.1
  obtain ⟨e1, he1, hyes1⟩ := exists_tb_of_ne_zero hyes_lt hyes_ne
  rw [tb_land, Bool.and_eq_true] at hyes1
  obtain ⟨e2, he2, hown2, huw2⟩ := exists_tb_of_and_ne hown_lt hown_ne
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨sg, cover⟩ := signedTight run tight
  have forced : ∀ e, e < K → own.testBit e = true → sg (W x.1) = !(x.2.1.testBit e) := by
    intro e he hown
    have hown' := hown
    dsimp only [own] at hown'
    rw [tb_land, Bool.and_eq_true] at hown'
    obtain ⟨hxd, hkw⟩ := hown'
    have ho_t : o.testBit e = true := by
      cases ho0 : o.testBit e
      · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
      · rfl
    have hd_f : d.testBit e = false := by
      rw [tb_xor, ho_t] at hxd
      cases hd0 : d.testBit e
      · rfl
      · rw [hd0] at hxd; exact False.elim (Bool.noConfusion hxd)
    have hQpos : 0 < Q.length := by
      by_contra hq0
      have he0 : Q.length = 0 := by omega
      dsimp only [K] at he; rw [he0, Nat.mul_zero] at he; omega
    let i := e / Q.length
    let j := e % Q.length
    have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hj : j < Q.length := Nat.mod_lt e hQpos
    have eidx : i * Q.length + j = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e Q.length
    have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
    have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
    let p : Row := ⟨P[i], hpi.1⟩
    let n : Row := ⟨Q[j], hqj.1⟩
    obtain ⟨v, hv, cut⟩ := cover p n ((bit_W p T).trans hpi.2) ((bit_W n T).trans hqj.2)
    rw [← hfin, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w1, hw1, rfl⟩ := hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw1
    have hyinv := hex.1 y hy
    have hy_kw : y.2.2.2.testBit e = true := by
      rw [← eidx, (hyinv.2.2.2.2 i j hi hj).2.2]
      simp only [↓reduceIte]
      cases hs : sg (W y.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1, cut.2] <;> rfl
    have hyx : y.1 = x.1 := (hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw
    rw [hyx] at cut
    have hxu : x.2.1.testBit e = x.1.testBit P[i] := by rw [← eidx]; exact (hxinv.2.2.2.2 i j hi hj).1
    rw [hxu]
    cases hs : sg (W x.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1] <;> rfl
  have f1 := forced e1 he1 hyes1.1
  have f2 := forced e2 he2 hown2
  rw [hyes1.2] at f1
  rw [huw2] at f2
  exact Bool.noConfusion (f1.symm.trans f2)
theorem hasTwoPairWI_mem {only : Nat} : ∀ {ws : List (Nat × Nat × Nat × Nat)},
    hasTwoPairWI only ws = true → ∃ x ∈ ws, hasTwoPair1 only x.2.1 x.2.2.2 = true
  | [], h => by cases h
  | x :: xs, h => by
    unfold hasTwoPairWI at h
    cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0) && !(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, hit⟩ := hasTwoPairWI_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · exact ⟨x, List.mem_cons_self .., hc⟩
def lazyD (oR dR o0 kz kaM kbM : Nat) (ja jb : Bool) : Nat :=
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
theorem fastAuto_sound {u : Bool} {R : List Nat} {t : Tabs} {T k rlen o oR dR o0 a b z uz kz ua kaM ub kbM : Nat} {ja jb : Bool}
    {prefWs bsWs : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t)
    (nd : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup)
    (rlen_eq : rlen = (prefWs ++ bsWs).length)
    (hex : u = true → ExCov true t.mts t.xts o (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfin : ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b z ja jb).toFinset)
    (hz_m : ∃ vz, (z, uz, vz, kz) ∈ kidWI)
    (ha_m : ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : ∀ x ∈ bsWI, x ∈ kidWI)
    (h : fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI = true) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
  cases hu : u with
  | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at h; cases h
  | true =>
    subst hu
    simp only [fastAuto, Bool.not_true, Bool.false_or] at h
    cases hlen_b : Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))
    · simp only [hlen_b, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hlen_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hkeq : k = (prefWs ++ bsWs).length + (bl ja + bl jb) := by
        have e := Nat.eq_of_beq_eq_true hlen_b; rw [← rlen_eq]; exact e
      have hkid_len : (kidRaw (prefWs ++ bsWs) a b z ja jb).length = k + 1 := by
        cases ja <;> cases jb <;>
          simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons] at hkeq ⊢ <;> omega
      have hfin' : ((kidWI.map Prod.fst).map W).toFinset = ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset := by
        rw [hfin, kidRaw_fin]
      rw [← kidRaw_fin]
      have run1 : ∀ x ∈ kidWI, hasTwoPair1 (Nat.xor o (lazyD oR dR o0 kz kaM kbM ja jb)) x.2.1 x.2.2.2 = true →
          Impossible true (W T) k ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset :=
        fun x hx hit => hasTwoPair1_sound ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (kidRaw_nd nd) hkid_len hfin' hit
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((hz | ⟨hja, ha⟩) | ⟨hjb, hb⟩) | hp) | hs
      · obtain ⟨vz, hzm⟩ := hz_m; exact run1 _ hzm hz
      · obtain ⟨va, ham⟩ := ha_m hja; exact run1 _ ham ha
      · obtain ⟨vb, hbm⟩ := hb_m hjb; exact run1 _ hbm hb
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hp; exact run1 x (hp_m x hx) hit
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hs; exact run1 x (hs_m x hx) hit
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o uz kz ua kaM ub kbM oR dR o0 oM : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length)
    (hmc : KMaskCov u t.mts t.xts oM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hex : u = true → ExCov true t.mts t.xts oM (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfinWI : u = true → ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hz_m : u = true → ∃ vz, (nb o a b, uz, vz, kz) ∈ kidWI)
    (ha_m : u = true → ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : u = true → jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : u = true → ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : u = true → ∀ x ∈ bsWI, x ∈ kidWI)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs prefWI bsWI a b (nb o a b) uz kz ua kaM ub kbM oR dR o0 oM ja jb hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.beq oM (2 ^ (t.mts.length * t.xts.length) - 1)
  · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hc hmc.2
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : fastAuto u k (s.length - 2) oM oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI with
    | true =>
      cases hu : u with
      | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at hauto; cases hauto
      | true =>
        subst hu
        exact fastAuto_sound ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM o uz kz oR dR : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_w : WInv u t.mts t.xts (a, ua, va, kaM)) (hb_w : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hfresh : W (nb o a b) ∉ s.map W)
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hwz : u = true → ∃ vz, WInv true t.mts t.xts (nb o a b, uz, vz, kz))
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      a ua kaM b ub kbM (nb o a b) uz kz oR dR prefWs bsWs prefWI bsWI hs = some hs') :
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
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
    · exact ha_w.2.2.2.1
    · exact hb_w.2.2.2.1
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  have hkR : KMaskCov u t.mts t.xts oR (prefWs ++ bsWs) := by
    have h := exCov_kmCov hexR; rwa [List.map_append, ← hpWs, ← hbWs] at h
  have hka := kmCov_single ha_w
  have hkb := kmCov_single hb_w
  have hfstR : (prefWI ++ bsWI).map Prod.fst = prefWs ++ bsWs := by rw [List.map_append, hpWs, hbWs]
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  have mkFin : ∀ (ex : List (Nat × Nat × Nat × Nat)),
      (((prefWI ++ bsWI) ++ ex).map Prod.fst).map W = ((prefWs ++ bsWs) ++ ex.map Prod.fst).map W := by
    intro ex; rw [List.map_append, hfstR]
  have hblt0 : Nat.blt k (s.length - 2) = false := by
    rw [rlen_eq]; cases h0 : Nat.blt k (prefWs ++ bsWs).length
    · rfl
    · rw [Nat.blt_eq] at h0; omega
  unfold chkOpKill at hchk
  simp only [hblt0, Bool.false_eq_true, ↓reduceIte] at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set o0 := Nat.lor oR kz
  have doFF : ∀ {hs0 hs1 : List Nat}, ja = false → jb = false →
      chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs0 = some hs1 →
      Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
    intro hs0 hs1 hja hjb hbr; subst hja hjb
    cases hu : u
    · subst hu
      exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) hbr
    · subst hu
      obtain ⟨vz, hvz⟩ := hwz rfl
      let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
      exact chkBr_ok (kidWI := (prefWI ++ bsWI) ++ [zWI]) ht hn opk nk sub rlen_eq
        (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => exCov_snoc hexR hvz)
        (fun _ => by rw [mkFin [zWI]]; exact kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => ⟨vz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
        (fun _ hh => Bool.noConfusion hh) (fun _ hh => Bool.noConfusion hh)
        (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ hx))
        (fun _ x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hbr
  cases hblt1 : Nat.blt k (Nat.add (s.length - 2) 1)
  · simp only [hblt1, Bool.false_eq_true, ↓reduceIte] at hchk
    set oA := Nat.lor o0 kaM
    cases h1 : (if Nat.blt k (Nat.add (s.length - 2) 2) = true then some hs
        else chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact doFF rfl rfl hchk
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h3
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) hb_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [bWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h2
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) ha_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [aWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨va, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
          · have hblt2 : Nat.blt k (Nat.add (s.length - 2) 2) = false := by
              rw [rlen_eq]; simp only [bl, Bool.cond_true] at hfit
              cases h2b : Nat.blt k (Nat.add (prefWs ++ bsWs).length 2)
              · rfl
              · rw [Nat.blt_eq] at h2b; change k < (prefWs ++ bsWs).length + 2 at h2b; omega
            simp only [hblt2, Bool.false_eq_true, ↓reduceIte] at h1
            cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h1
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := (((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => exCov_snoc (exCov_snoc (exCov_snoc hexR hvz) ha_w) hb_w)
                (fun _ => by rw [List.append_assoc, List.append_assoc, mkFin ([zWI] ++ ([aWI] ++ [bWI]))]; exact kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
                (fun _ _ => ⟨va, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
  · simp only [hblt1, ↓reduceIte] at hchk
    rw [Nat.blt_eq, rlen_eq] at hblt1
    change k < (prefWs ++ bsWs).length + 1 at hblt1
    cases ja <;> cases jb
    · exact doFF rfl rfl hchk
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_true] at hfit; omega
theorem wInv_true_mk {P Q : List Nat} {z uz vz : Nat}
    (hz_lt : z < 2 ^ 64)
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    WInv true P Q (z, uz, vz, Nat.xor uz vz) := by
  refine ⟨hu_lt, hv_lt, Nat.xor_lt_two_pow hu_lt hv_lt, hz_lt, fun i j hi hj => ?_⟩
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  refine ⟨eu, by simp only [↓reduceIte]; exact ev, by simp only [↓reduceIte, tb_xor, eu, ev]⟩
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM oR dR o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bsWI hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 uz kz hkz hwz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha hb hfresh hpWs hbWs hexR (uz := uz) (kz := kz) hkz hwz (hs := hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua kaM b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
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
          exact chk1 hs hs1 0 _ hkz (fun hh => Bool.noConfusion hh) hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out 0 _ hkz (fun hh => Bool.noConfusion hh) hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else
          let uz0 := Nat.land ua ub
          chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua kaM b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else
            let uz1 := Nat.lor ua ub
            chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
              a ua kaM b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else
              let uz2 := Nat.sub ua (Nat.land ua ub)
              chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
                t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
                a ua kaM b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.land ua ub).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.mts[i] ∧
                (Nat.land va vb).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_land, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) hbit
            exact chk1 hs hs1 (Nat.land ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.land va vb, hw⟩) hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.lor ua ub).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.mts[i] ∧
                (Nat.lor va vb).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_lor, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) hbit
            exact chk1 hs1 hs2 (Nat.lor ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.lor va vb, hw⟩) hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ua (Nat.land ua ub)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.mts[i] ∧
                (Nat.sub va (Nat.land va vb)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) hbit
            exact chk1 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub va (Nat.land va vb), hw⟩) hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ub (Nat.land ub ua)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.mts[i] ∧
                (Nat.sub vb (Nat.land vb va)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) hbit
            exact chk1 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub vb (Nat.land vb va), hw⟩) hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
      ExCov u P Q oR dR (pWI ++ bWI) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffEx_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ExCov u P Q sf.1 sf.2 tl := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hexR := exCov_merge hexP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
            (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) prefWs tlWs prefWI tl hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, prefWI, tl, Nat.lor prefO sf.1, Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1), hs, hs1, ?_, hpWs, htlWs, hexR, hpk_eq⟩
            rw [htlWs, List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ :=
              ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo'' w hw
            refine ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (sf :: sfs) prefO prefD hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (suffEx tl) prefO prefD hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
            refine Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
            refine Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩
            · exact Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
            · exact Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] [] winfo s (suffEx winfo) 0 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] [] 0 0 hs hs_out hfst.symm rfl hwinfo (exCov_nil u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        pW = pWI.map Prod.fst → bW = bWI.map Prod.fst →
        ExCov u t.mts t.xts oR dR (pWI ++ bWI) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm hp1w hb1w hexR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hp1w hb1w hexR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hp1w hb1w hexR hpk hd (W_nb d a c) fits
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
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hp1w hb1w hexR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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
def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)
def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))
def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))
def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩
theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e
theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav
theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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
def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2
end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)

def wBank : List (List Nat) := [[0xa0a0a0a0a0a0a0a0,0xf000f000f000f000,0xffffffffffff0000,0x4444444444444444,0xcc00cc00cc00cc,0xff00ff00,0xc0c0c0c0c0c0c0c0,0x5500550055005500,0xaa00aa00aa00aa00,0xccc0ccc0ccc0ccc,0xfffff000fffff000,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xcccccccc,0x5050505050505050,0xeeeeeeeeeeeeeeee],[0xffffffffff00ff00,0x3300330033003300,0xaaaaaaaa,0xf0a0f0a0f0a0f0a0,0x44cc44cc44cc44cc,0x8888888888888888,0xffaaffaaffaaffaa,0xffffffffaaaaaaaa,0xf000f000f000f0,0xf0f0f0f0,0x8080808080808080,0x4040404040404040,0xc000c000c000c000,0xffffa0a0ffffa0a0,0xaa00aa00aa00aa,0xee00ee00ee00ee00],[0xff000000ff00,0xb0b0b0b0b0b0b0b0,0x4c4c4c4c4c4c4c4c,0xbb00bb00bb00bb00,0xffccffcc,0xffffffffcccccccc,0xaaa0aaa0aaa0aaa,0xc000c000c000c0,0xeecceecceecceecc,0xcccc0000cccc,0xe0e0e0e0e0e0e0e0,0xf0c0f0c0f0c0f0c0,0xffffff00ffffff00,0xeeaaeeaaeeaaeeaa,0xfaaafaaafaaafaaa,0xf030f030f030f030],[0x2222222222222222,0xff00ff0033003300,0x3030303030303030,0xaaaaaaaaeeeeeeee,0x5544554455445544,0xc0c0c0c0c0c0c0c,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0xff44ff44ff44ff44,0xcc88cc88cc88cc88,0xeeeeeeee,0xcc44cc44cc44cc44,0xeeee0000eeee,0xffffffff44444444,0xffff3030ffff3030,0xbf00bf00bf00bf00],[0xcc0ccc0ccc0ccc0c,0x88cc88cc88cc88cc,0x4400440044004400,0xe0a0e0a0e0a0e0a0,0xff00ff0055005500,0xffcc0000ffcc,0xfffff0a0fffff0a0,0x30f030f030f030f0,0xfffffffff000f000,0xf000f000,0xff88ff88ff88ff88,0x7700770077007700,0xaaeeaaeeaaeeaaee,0xaa88aa88aa88aa88,0xff00ffccff00ffcc,0x8c8c8c8c8c8c8c8c],[0xf080f080f080f080,0xf0f0f000f0f0f000,0x55aa55aa55aa55aa,0xeeeee000eeeee000,0xff00ff00ffccffcc,0xcc00cc00,0xff80ff80ff80ff80,0x8888cccc8888cccc,0xdd00dd00dd00dd00,0xfcccfcccfcccfccc,0xffffffff33003300,0xa0f0a0f0a0f0a0f0,0xbbaabbaabbaabbaa,0xffffffff55005500,0x22aa22aa22aa22aa,0xf0b0f0b0f0b0f0b0],[0xff55ff00ff55ff00,0xcccccc00cccccc,0x5000500050005000,0x5555550055555500,0xff000000ff000000,0xfffff030fffff030,0x5f5f5f5f5f5f0000,0xecececececececec,0xaa22aa22aa22aa22,0x5f005f005f005f00,0xc0c0c0c0,0xf0f0f0f030303030,0xffffffffcc00cc00,0xfff0fff0fff0fff0,0xc0c00000c0c0,0xc0c00000c0c00000],[0x50f050f050f050f0,0xffffaaaaffffaaaa,0xaaaa0000aaaa,0xf000f000faaafaaa,0xaaaaaaaaaaaa0000,0x5555555555550000,0xffffc000ffffc000,0xcccccccc44444444,0xfff0fff0fff0000,0xcf00cf00cf00cf00,0x5555555544444444,0x4ccc4ccc4ccc4ccc,0xf0f0f0f0f0f00000,0x7070707070707070,0x55005500,0x44444444],[0xa000a000a000a000,0xc0f0c0f0c0f0c0f0,0xf0f0f0f0f000f000,0xff003f00ff003f00,0xffc0ff00ffc0ff00,0x7f007f007f007f00,0xaa00ff00aa00ff00,0x40c040c040c040c0,0xc4c0c4c0c4c0c4c,0xaaaaaa00aaaaaa00,0xaaaa0000aaaa0000,0x5555000055550000,0xff000000ff0000,0xb300b300b300b300,0xe000e000e000e000,0xee44ee44ee44ee44],[0xfffff000,0xffffffff44cc44cc,0xf0f0f0f0f0a0f0a0,0xf0f0f0f0a0a0a0a0,0xcccccccc44cc44cc,0xa0a0a0a0f0a0f0a0,0xaafaaafaaafaaafa,0x5555555555005500,0xaa00aa00,0xaaaaaaaa22222222,0xaa0aaa0aaa0aaa0a,0xffa0ffa0ffa0ffa0,0xffffffff00f000f0,0xffff0000fffff000,0xff40ff40ff40ff40,0x40f040f040f040f0],[0xf0f05050f0f05050,0xa0a0f0f0a0a0f0f0,0xcccc00cccccc00cc,0xc080c080c080c080,0x444400004444,0x44004400440044,0xffffe000ffffe000,0xee22ee22ee22ee22,0xaeeeaeeeaeeeaeee,0xcc00cc00eeaaeeaa,0xe0c0e0c0e0c0e0c0,0xeecc0000eecc,0x44cc44cc,0xa0a0a0a0a0a0f0f0,0xbaaabaaabaaabaaa,0xfffffffffffff000],[0xff00ff0077007700,0xdd88dd88dd88dd88,0xcccccccc00cc00cc,0xffffffffaa00aa00,0xaaaaaaaa0a0a0a0a,0xaaaaaaaaaa00aa00,0xffffffffa0a0a0a0,0x3f003f003f003f00,0xf0f0f0f0c0c0c0c0,0xff00ff00cc00cc00,0xffaaffaa,0xf050f050f050f050,0xffffffff00aa00aa,0xff00ff00ffaaffaa,0xffffffff30303030,0x8800880088008800],[0xaaaaaaaafafafafa,0xf0c0f0c0,0xffffffff00cc00cc,0x88888888,0xa0a0a0a0e0e0e0e0,0xcc00cc,0x3000300030003000,0xcccccccccc00cc00,0xff00ff00ff000000,0xf400f400f400f4,0xbbb0bbb0bbb0bbb0,0xf4f4f4f4f4f4f4f4,0xff4c0000ff4c,0xff80bf80ff80bf80,0xbf80bf00bf80bf00,0xff4cff4cff4cff4c],[0xff8cff8cff8cff8c,0xbfbfbf00bfbfbf00,0x444444cc444444cc,0x888888cc888888cc,0xf0f04040f0f04040,0x44444400444444,0xf0f0f000f0f0f0,0x4444cccc4444cccc,0x8080c0c08080c0c0,0xffff00ccffff00cc,0xcc000000cc,0xffaaaaaaffaaaaaa,0xaaaaaa00aaaaaa,0xc0c0c000c0c0c0,0xcc00cccccc00cccc,0xffff4444ffff4444],[0xcccc0000cccc0000,0xcceecceecceeccee,0xeeeee020eeeee020,0xeee0eee0eee0eee,0xeeeeeeeeeeee0000,0xffffffff40404040,0xffffffff44004400,0xbb00bb00,0xff00ff0044004400,0x55cc55cc55cc55cc,0xaaccaaccaaccaacc,0xbb88bb88bb88bb88,0xffffffff4c4c4c4c,0x5f4c5f4c5f4c5f4c,0xaa00aa00ee00ee00,0xa222a222a222a222],[0xcfcfcfcfcfcf0000,0xffcc,0xbbaabbaa,0xeccceccceccceccc,0xffffffff0ccc0ccc,0x8aaa8aaa8aaa8aaa,0xcccccccceecceecc,0xaa00aa00aa00ff00,0xcc00cc00cc00ff00,0xcc00cc00cccccc,0xcc00cc00cc00cccc,0xffffffff88888888,0xff00ff00ff88ff88,0xe0e0e0e0,0xd0d0d0d0d0d0d0d0,0xff22ff22ff22ff22],[0xffffffff22222222,0xffffb0b0ffffb0b0,0xff00ff00aa00aa00,0xa0a0a0a0,0xffffffffc0c0c0c0,0xb030b030b030b030,0xf0a0f0a0f0a0f0a,0x3322332233223322,0xfffffffff0a0f0a0,0xf0a0f0a0,0x88aa88aa88aa88aa,0xaaaaaaaa88888888,0xcc00cc44cc44cc,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xff00ff000f000f00],[0xba00ba00ba00ba00,0xbabababa,0x7500750075007500,0x33cc33cc33cc33cc,0xa0b0a0b0a0b0a0b0,0xffffffff55445544,0xfffff0f0ffff3030,0xfffff0f0fffff000,0x33003300,0xcccccccccccc0000,0x3333333333330000,0xff00ff00ff0000,0xf000f0,0x5550555055505550,0xfafafafafafafafa,0x50a050a050a050a0],[0xf0a05000f0a05000,0x7f7f7f007f7f7f00,0x7777770077777700,0xb0b0f0f0b0b0f0f0,0xff44ff00ff44ff00,0xbb00ff00bb00ff00,0xff444444ff444444,0x4444440044444400,0xbbbbbb00bbbbbb00,0xffaa5500ffaa5500,0xf0f0f0a0f0f0f0a0,0xf0f05000f0f05000,0xf0a0f000f0a0f000,0xc0c04040c0c04040,0xc0c0c000c0c0c000,0x5555440055554400],[0xf0f0c000f0f0c000,0xaaaaaaeeaaaaaaee,0xf0f0f030f0f0f030,0x5544550055445500,0xf0c0f000f0c0f000,0xa0a0e0e0a0a0e0e0,0xffaabbaaffaabbaa,0xf0c0f000f0c0f0,0xcc444444cc444444,0xffff0000ffff00,0xa0a0a000a0a0a000,0x5050500050505000,0xc0c0ccc0c0c0ccc,0xa0a0f0a0a0a0f0a0,0x4444000044440000,0xbbbb0000bbbb0000],[0xffffffaaffffffaa,0xffaa0000ffaa,0xffff5500ffff5500,0x550000005500,0xffaaff00ffaaff00,0x5500ff005500ff00,0xcccc4444cccc4444,0xff00ffaaff00ffaa,0xff005500ff005500,0xffffcc00ffffcc00,0xcc000000cc00,0xffccff00ffccff00,0x3300ff003300ff00,0xaaaaeeeeaaaaeeee,0xff003300ff003300,0xcccccc00cccccc00],[0xaaaaffaaaaaaffaa,0xfffff080fffff080,0xf7f00000f7f0000,0xf000f0e0f0e0f0,0xbbccbbccbbccbbcc,0xfffff0b0fffff0b0,0xf4f00000f4f0000,0x5f5f50005f5f5000,0xffffb030ffffb030,0xffffc080ffffc080,0xf5f00000f5f0000,0xffff3020ffff3020,0xaaaaa0a0aaaaa0a0,0x5555500055555000,0xfffffffffffff0a0,0xfffff0a0],[0xffff0000fffff0a0,0xf5f0f5f0f5f0000,0xfffff0f0fffff0a0,0xf0f00000f5f0000,0x66aa66aa66aa66aa,0xffffe0a0ffffe0a0,0x1f5f00001f5f0000,0xffff0000,0xffffa0b0ffffa0b0,0xffffa080ffffa080,0xaaaaaaaa66666666,0xff00ff0033cc33cc,0x5aaa5aaa5aaa5aaa,0x3ccc3ccc3ccc3ccc,0xffffa0a0fffff0a0,0x5f5f00000f5f0000],[0x7000700070007000,0x80f080f080f080f0,0xffffffff77007700,0x77007700,0x6666666666666666,0x7722772277227722,0xf888f888f888f888,0x88f888f888f888f8,0x7777777777007700,0x44ee44ee44ee44ee,0xe000e000e000e0,0x10f010f010f010f0,0xffffffffee00ee00,0xee00ee00,0xf010f010f010f010,0xf0f0f0f010101010],[0xff00ff0011001100,0xeeee,0xee0eee0eee0eee0e,0xeeeeeeeeee00ee00,0xd000d000d000d000,0xf020f020f020f020,0x20f020f020f020f0,0xffffffffdd00dd00,0xdd00dd00,0xf222f222f222f222,0x22f222f222f222f2,0xdddddddddd00dd00,0xb000b000b000b000,0x4f004f004f004f00,0xffffffffb0b0b0b0,0xb0b0b0b0],[0xb0f0b0f0b0f0b0f0,0xf040f040f040f040,0xffffffffbb00bb00,0xf0f0f0f040404040,0xf0f0f0f0b0b0b0b0,0xff00ff00bb00bb00,0x44444444eeeeeeee,0xf444f444f444f444,0x44f444f444f444f4,0xbbbbbbbbbb00bb00,0xec00ec00ec00ec00,0x4c004c004c004c00,0x4c4c4c4c,0xcc80cc80cc80cc80,0xcc4ccc4ccc4ccc4c,0xffffffff00a000a0],[0x80cc80cc80cc80cc,0xffffffff5f005f00,0x5f005f00,0xffffa0a0,0xcccccccc4c4c4c4c,0xff00ff005f005f00,0xf5a0f5a0f5a0f5a0,0xeca0eca0eca0eca0,0xa0eca0eca0eca0ec,0xb3a0b3a0b3a0b3a0,0x5f5f5f5f4c4c4c4c,0xa0a0a0a0ecececec,0x5f5f5f5f5f005f00,0x7300730073007300,0x8ccc8ccc8ccc8ccc,0xffffffff50005000],[0xcc40cc40cc40cc40,0xcc8ccc8ccc8ccc8c,0x40cc40cc40cc40cc,0xcccccccc40404040,0xff00ff0050005000,0xba30ba30ba30ba30,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xcf8acf8acf8acf8a,0x33aa33aa33aa33aa,0xccaaccaaccaaccaa,0x3070307030703070,0xffffffffcc88cc88,0xcc88cc88,0xffaaffaacc88cc88,0xffaaffaa33223322],[0xfcecfcecfcecfcec,0x3020302030203020,0xcccccccccc88cc88,0xc040c040c040c040,0x30b030b030b030b0,0xffffffffcc44cc44,0xcc44cc44,0xcccccccccc44cc44,0x30ba30ba30ba30ba,0xff55ff55cc44cc44,0xaa00aacceeccee,0x80c080c080c080c0,0x7030703070307030,0xffffffff88cc88cc,0x88cc88cc,0x4c0c4c0c4c0c4c0c],[0xffffffffa0f0a0f0,0xa0f0a0f0,0xcccccccc44004400,0xf0f0f0f050005000,0xcccccccc88cc88cc,0xf0f0f0f0a0f0a0f0,0x7530753075307530,0xaaffaaff88cc88cc,0x55005500ddccddcc,0x3300330077007700,0xc0c0c0c4c4c4c4c,0xf000f005f005f00,0xcc00cc00cc44cc44,0xc0c0c0c0e0e0e0e0,0xcccc0000eeee,0xc0c0c0c040404040],[0x30303030b0b0b0b0,0xcc00cc0044004400,0x33003300bb00bb00,0xf000f00050005000,0xcc00cc00cc88cc88,0xf000f000f0a0f0a0,0xcc00cc88cc88cc,0xf000f0a0f0a0f0,0x30303030babababa,0xffccffcc55445544,0xcc00ccaaeeaaee,0x33003300bbaabbaa,0xf000f0aafaaafa,0xffff8080ffff8080,0xea00ea00ea00ea00,0xeaeaeaea],[0xd500d500d500d500,0xffffffffc000c000,0xc000c000,0xaa80aa80aa80aa80,0x5540554055405540,0xffffffff3f003f00,0xff00ff00c000c000,0xff00ff003f003f00,0xc0c0c0c0c000c000,0xba00ba00ba00ba,0xff8aff8aff8aff8a,0xffffffffcf00cf00,0xcf00cf00,0xff00ff0030003000,0xffffffffffff3030,0xcfcfcfcfcf00cf00],[0xeeaaeeaa,0xeaaaeaaaeaaaeaaa,0xffffffff30f030f0,0x30f030f0,0xf0f0f0f0c000c000,0xf0f0f0f030f030f0,0x33ff33ff33003300,0xa080a080a080a080,0x5040504050405040,0xaa88aa88,0x55445544,0xffccffccffcc0000,0xa0e0a0e0a0e0a0e0,0xaaeeaaee,0xfabafabafabafaba,0xfffffffff030f030],[0xf030f030,0xf0f0f0f0f030f030,0xb0a0b0a0b0a0b0a0,0xc0f0c0f0,0xf0f0f0f030003000,0x5500550077007700,0xa0a0a0a0b0b0b0b0,0xaa00aa00bb00bb00,0xf000f000c000c000,0xfff0fff0ccc0ccc,0xff0fff0fcc0ccc0c,0xf000f030f030f0,0xf000f000f030f030,0xaaaa0000eeee,0x55005500dd00dd00,0xf000f00030003000],[0xf000f00cf00cf00,0xff000000ffcc,0xf000f000f0c0f0c0,0xf000f0c0f0c0f0,0xf000f000fcccfccc,0xccc0ccc,0xf000f0ccfcccfc,0xcc0ccc0c,0xffffa000ffffa000,0xc888c888c888c888,0xfaaafaaa,0xc444c444c444c444,0xffff5000ffff5000,0xffff3000ffff3000,0xccccccccc000c000,0xcccccccc0ccc0ccc],[0x88c888c888c888c8,0xaafaaafa,0x44c444c444c444c4,0xffffffffcc0ccc0c,0xcccccccccc0ccc0c,0x88888888c8c8c8c8,0xaa00aa00fa00fa00,0x44444444c4c4c4c4,0x55005500f500f500,0xaaaaaaaababababa,0xffff0000ffff3030,0x33003300f300f300,0xcc00cc00ccc0ccc0,0xcc00ccc0ccc0cc,0x4444444444cc44cc,0x8888888888cc88cc],[0xa0a0a0a0a0f0a0f0,0x3030303030f030f0,0xc0c0c0c0ccc0ccc,0x88888888cc88cc88,0x44444444cc44cc44,0x30303030f030f030,0xc0c0c0ccc0ccc0c,0x444444444444cccc,0x550055005500ff00,0x888888888888cccc,0x330033003300ff00,0x88008800880088,0xee00ee00ee00ee,0xa000a000a000a0,0xff50ff50ff50ff50,0x50005000500050],[0xaf00af00af00af00,0xffffffff50505050,0x50505050,0xffffffffffaaffaa,0xaa00aa,0xddccddccddccddcc,0xcccccccc88888888,0xff00ff00aa00aa,0xcccccccceeeeeeee,0xf0f0f0f050505050,0xffc0ffc0ffc0ffc0,0xff30ff30ff30ff30,0xff00ff00cc00cc,0xccfcccfcccfcccfc,0x30303030,0xcccccccc0c0c0c0c],[0xff00ff00fff0fff0,0x3333333333003300,0xaaaaaaaaffaaffaa,0xaaaaaaaa00aa00aa,0xf0f0f0f000f000f0]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 1 3 2 2 4 (mkRep 2 2) (2^(2*2)-1) n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := Packed.states n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x606060606060606
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[(n1_T,[])],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4]
def n1_QM : List Nat := [1,8,0x10,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := Packed.states n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[(n2_T,[])],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,0x10]
def n2_QM : List Nat := [1,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := Packed.states n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n4_T : Nat := 0x6e6e6e6e6e6e6e6e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[(n4_T,[])],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20,0x40]
def n4_QM : List Nat := [1,0x10,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := Packed.states n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x8e8e8e8e8e8e8e8e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[(n5_T,[])],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x80]
def n5_QM : List Nat := [1,0x10,0x20,0x40]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 1 15 4 4 16 (mkRep 4 4) (2^(4*4)-1) n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := Packed.states n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n7_T : Nat := 0xbcbcbcbcbcbcbcbc
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[(n7_T,[])],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x10,0x20,0x80]
def n7_QM : List Nat := [1,2,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := Packed.states n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n10_T : Nat := 0x6e006e006e006e
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[(n10_T,[])],[[],[0]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,0x20,0x40]
def n10_QM : List Nat := [1,0x10,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := Packed.states n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n12_T : Nat := 0x7aa07aa07aa07aa
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[(n12_T,[])],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,0x20,0x80,0x100,0x200,0x400]
def n12_QM : List Nat := [1,4,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 1 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d4_0 := Packed.states n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 := lowSearch n12_B n12_l4 (by decide +kernel)

def n14_T : Nat := 0x8b808b808b808b8
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[(n14_T,[])],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n14_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := Packed.states n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 0 []) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 := lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x8bc08bc08bc08bc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[2,3,0],true),(0x55005500550055,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n15_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 2) n15_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n15_B n0_B n0_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[(n15_T,[])],[[]],[2,3,4,5,7,11],[0,1,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,0x10,0x20,0x80,0x800]
def n15_QM : List Nat := [1,2,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 3 4 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[1,0,5,2,4,8,9,11,7,10,6,12,13,14,15,16],[18,17,19]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d2_0 := Packed.states n15_I wBank 10 2 [0x4a0d4a0030d4c930,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3_0 := Packed.states n15_I wBank 10 7 [0x4b00c35380843529,0x8061a9c00664931,0x418381b4030d4e02,0x650f0061a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 2) (nx := n15_x2) (decHints n15_P 4 [0x2244]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxHeartbeats 0 in
theorem n15_len3 : 7 = n15_d3.length := by decide +kernel
def n15_d4_0 := Packed.states n15_I wBank 10 16 [0xcb8030d4b4211f,0x61a960420197196,0x500c182e1b4032e0,0x563680c560306a5,0xd4ac35010b40606,0x4e178f86a0c158da,0x4747818010]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 7) (nx := n15_x3) (decHints n15_P 20 [0x5965820080a0244,0x6506]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxHeartbeats 0 in
theorem n15_len4 : 16 = n15_d4.length := by decide +kernel
def n15_d5_0 := Packed.states n15_I wBank 10 10 [0x7c031e00c7c151e,0x6a3e030f81c3e8f,0x181f1b47c041f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 := levelStep_fast (nl := 16) (nx := n15_x4) (decHints n15_P 56 [0x1e08a11201433e01,0x1b0b072e07009605,0xb3b2b1e075022e07,0xb0b7b165b2b036b4,0x5b4b1b90003]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
def n15_x5 := toC16 n15_d5
set_option maxHeartbeats 0 in
theorem n15_len5 : 10 = n15_d5.length := by decide +kernel
def n15_d6_0 := Packed.states n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6_0 : LevelN true n15_T 6 n15_d6_0 := levelStep_fast (nl := 10) (nx := n15_x5) (decHints n15_P 26 [0x631315181a21041,0x31b0b3070309]) n15_cfg n15_l5 n15_len5 rfl (by decide +kernel)
def n15_d6 : List (List Nat) := n15_d6_0
theorem n15_l6 : LevelN true n15_T 6 n15_d6 := n15_l6_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 := lowSearch n15_B n15_l6 (by decide +kernel)

def n17_T : Nat := 0xac80ac80ac80ac8
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[(n17_T,[])],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [8,0x40,0x80,0x200,0x800]
def n17_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d4_0 := Packed.states n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 := lowSearch n17_B n17_l4 (by decide +kernel)

def n19_T : Nat := 0x88b088b088b088b0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[(n19_T,[])],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [0x10,0x20,0x80,0x800,0x8000]
def n19_QM : List Nat := [1,2,4,8,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d4_0 := Packed.states n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0x88fa88fa88fa88fa
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[(n20_T,[])],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x800,0x8000]
def n20_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d3_0 := Packed.states n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 0 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 := lowSearch n20_B n20_l3 (by decide +kernel)

def n22_T : Nat := 0x8aea8aea8aea8aea
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n22_B n5_B n5_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[(n22_T,[])],[[]],[1,3,5,6,7,9,11,15],[0,2,4,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x8000]
def n22_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x2000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 2 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d5_0 := Packed.states n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0xde0]) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
def n22_d5 : List (List Nat) := n22_d5_0
theorem n22_l5 : LevelN true n22_T 5 n22_d5 := n22_l5_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 := lowSearch n22_B n22_l5 (by decide +kernel)

def n23_T : Nat := 0xabccabccabccabcc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[(n23_T,[])],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,0x10,0x20,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 1 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d4_0 := Packed.states n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 := lowSearch n23_B n23_l4 (by decide +kernel)

def n25_T : Nat := 0xbcfcbcfcbcfcbcfc
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n25_B n7_B n7_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[(n25_T,[])],[[],[1]],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n25_QM : List Nat := [1,2,0x100,0x200,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 2 31 11 5 32 (mkRep 5 11) (2^(11*5)-1) n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d4_0 := Packed.states n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 1 [0]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 := lowSearch n25_B n25_l4 (by decide +kernel)

def n28_T : Nat := 0x808b8000808b80
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xffff0000ffff,5,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n28_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n28_B n19_B n19_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[(n28_T,[])],[[]],[7,8,9,11,15,23],[0,1,2,3,4,5,6,10,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [0x80,0x100,0x200,0x800,0x8000,0x800000]
def n28_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 2 3 67108863 6 26 67108864 (mkRep 26 6) (2^(6*26)-1) n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[3,0,1,4]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n28_d5_0 := Packed.states n28_I wBank 10 2 [0x201782a3e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
def n28_x5 := toC16 n28_d5
set_option maxHeartbeats 0 in
theorem n28_len5 : 2 = n28_d5.length := by decide +kernel
def n28_d6_0 := Packed.states n28_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6_0 : LevelN true n28_T 6 n28_d6_0 := levelStep_fast (nl := 2) (nx := n28_x5) (decHints n28_P 4 [0x3210]) n28_cfg n28_l5 n28_len5 rfl (by decide +kernel)
def n28_d6 : List (List Nat) := n28_d6_0
theorem n28_l6 : LevelN true n28_T 6 n28_d6 := n28_l6_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 := lowSearch n28_B n28_l6 (by decide +kernel)

def n29_T : Nat := 0x80bfcc0080bfcc
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,10,14),(3,0,8),(4,2,18)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xcccccccccccccccc,6,[4,3,2,0],true),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0x5555555555555555,5,[3,1,2,4],false),(0x555500005555,4,[3,1,2],false),(0x505000005050,3,[1,3],false),(0xc0c0c0c0c0c0c0c0,4,[3,4,0],true)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n29_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 6) n29_B n5_B n5_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(2,1,3),(2,2,3)]),(5,[]),(1,[(2,2,3),(2,1,2)]),(1,[(2,2,3),(2,1,2),(3,0,1)]),(1,[(2,2,3),(0,1,2)]),(1,[(2,2,3),(3,0,1)]),(1,[(2,1,2),(1,2,3)]),(1,[(2,1,2),(1,2,3),(3,0,1)]),(1,[(0,1,2),(1,2,3)]),(1,[(1,2,3),(3,0,4)]),(1,[(1,2,3),(3,0,1)]),(1,[(3,0,1)]),(1,[(1,2,3),(3,0,1),(2,4,5)]),(1,[(0,0,1)]),(1,[(2,1,3)]),(1,[(2,1,2),(2,1,3)]),(1,[(2,1,3),(2,2,4)]),(1,[(2,1,2)]),(1,[(3,0,1),(2,1,2)]),(1,[(2,1,2),(0,1,2)]),(1,[(2,1,2),(3,0,1),(1,2,5)]),(1,[(0,1,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(3,0,1),(2,2,4)]),(1,[(3,0,1),(1,2,4)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[(n29_T,[])],[[]],[2,3,6,7,8,9,10,11,12,13,15,23],[0,1,4,5,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x800000]
def n29_QM : List Nat := [1,2,0x10,0x20,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 33 34 1048575 12 20 1048576 (mkRep 20 12) (2^(12*20)-1) n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[8,0,3,2,1,4,25,18,20,24,36,34,45,28,35,38],[5,39,40,44,47,48,49,6,41,42,46,51,29,16,37,43],[50,53,54,70,31,21,52,55,67,68,69,74,77,79,81,84],[130,30,56,57,64,65,72,73,75,76,78,80,128,161,59,71],[82,83,85,98,106,135,147,152,7,58,60,62,63,66,32,17],[12,86,91,92,93,94,97,99,104,112,124,125,126,132,133,136],[138,141,145,146,148,149,151,155,159,26,15,11,22,23,61,87],[88,90,95,102,103,107,108,113,114,115,116,117,119,120,121,122],[123,127,129,131,134,137,139,140,143,150,153,154,156,157,158,160],[164,167,13,9,27,14,10,19,89,96,100,101,105,109,110,111],[118,142,144,162,163,165,176,177,179,166,168,169,170,171,172,173],[174,175,178,180,181,182,183,184]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d2_0 := Packed.states n29_I wBank 10 3 [0x3404280380d19860,0xce010a06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 0 []) n29_cfg (LevelN_nil true n29_T 1) rfl rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxHeartbeats 0 in
theorem n29_len2 : 3 = n29_d2.length := by decide +kernel
def n29_d3_0 := Packed.states n29_I wBank 10 15 [0x6804380ac0d80870,0x1a0cf0701a3807e0,0x70380d1c006068cc,0x1d0380d04014a004,0x39c083068043819a,0x68036139c03f13c2,0xa50027036139c0,0x21c0ce1d0361384,0x31a2021c08406c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 3) (nx := n29_x2) (decHints n29_P 12 [0xa1e03b3b000b0b00,0xa]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxHeartbeats 0 in
theorem n29_len3 : 15 = n29_d3.length := by decide +kernel
def n29_d4_0 := Packed.states n29_I wBank 10 52 [0x403a47c740982858,0x6010e22b0365a4,0x36021e03f068b42b,0xf06780c0d1e01a0,0x581c068e40e03411,0x1c8560181a011202,0x510a022401c06885,0x3c0380d012780181,0x4068293c0380d008,0x101c82c0701a3903,0x63c1060d1681c068,0x60680448034020d,0x60680408120160,0x4014a204e0181a3c,0xe2032425a0181a0,0x183f13cf00307e02,0x4e783400606cf00,0x13c0d84e7213c1b,0x9ce44f00c0d8089,0x60fc1b011201f836,0x149e04006c273c00,0x416036139c81b09c,0x406cb40d84e101c,0x6022406f06c043c1,0x3602040900b00606,0x5102700c0d9e0060,0x18d12d00c0d84014,0x528113806070e20,0x700c139c40607020,0x3880c1384014a044,0x3018043890803008,0x31a658018d22c10,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 15) (nx := n29_x3) (decHints n29_P 69 [0xa3ca0b3b3b00b0b0,0x7b6b006b4b4e00b0,0x3b6b0004b00dbdb,0x3b0eb004ceb4c0eb,0x9b9bfb1b001b8b60,0x4bab1b0008b0ab,0xdb9b1b008b6b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxHeartbeats 0 in
theorem n29_len4 : 52 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n29_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 52) (nx := n29_x4) hs n29_cfg n29_l4 n29_len4 rfl
def n29_d5_0 := Packed.states n29_I wBank 10 128 [0x2a5a14076250065c,0x29360a00a968130,0x220a969221f02a10,0x63b17c761c00e561,0x5a050032e1a83b27,0x32d072019707000c,0x19684100cb80980,0x100cb42b8065c280,0x4300656180032b14,0xc043a07021158,0x193e5a17c032d07,0x300cb411806021d0,0x1280656490032b24,0x400c043a1a801969,0x130f803010203a05,0x316803184b86a8f9,0x169281f24e3e00cd,0x1c76510065c14403,0x284396406050b24,0x78161c0b40b0285c,0x4072d02604168521,0x2c501687104cb409,0x63b04c722d2523e0,0x3b22076098c45a28,0x44ac7603082594a8,0x2b142039685701cb,0x60ec0635cb23000e,0xae5936076968ed2,0x5cd82c8ae5217006,0xc00314c6018cac2,0x6856018b60310c53,0xf20e0345b0681b2,0x181a088f00303402,0x10a7a15806068f40,0x38b40e0345a0181a,0x1e006068043c0343,0x600c0d1e80606829,0xfcb603034101e82,0x58087906c272d80c,0x3d00c27836780181,0x60fc1b3d13c03036,0x378365a06c272d00,0x30a4f003036021e0,0x7a0b00606cf40303,0x20e04e5b0181b080,0x6f070b603038049e,0x149e406070043c8,0x661600c0e1cc0607,0x609cf203038101,0x4e149e4271b8b620,0xe61600c139cc060,0x6484018b60304e10,0x1060316c061bc043,0x64062c80c020dc79,0xc021c406368b26,0x18b203008101c42c,0x1a464018293489c0,0x51b6031680608029,0xc25937476031b85,0x18632d00c4496806,0xb25100c594b8760,0x1bc03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := n29_g5 (decHints n29_P 221 [0xfb5fa5fa5f95f95f,0xb3b3b0bc5fc5fb5,0x7b03c6b4b3caaa3b,0x4c3c0ebdb07b4b0,0x1b4c0ebfb1b0008b,0xc0c5cbb00ab3e09b,0xb8b67b00ab806c0b,0xbb7dcc7c6c2e0abf,0xc0007c05ce0f8d00,0x7b30f030f6b8dcc0,0xd011f01f033ff0f0,0xdc21fad00f0f6b09,0x6000ad11f001f000,0x66bd040f8cfcec00,0xd0600021f9d07b00,0x1dedec0dd70dcd0b,0xed0d8c000cd0fc,0x2dbbfd000ab0009b,0xf06dc2d0c0005c,0x40f3d8c00fc3d0ec,0x60f60fbc50fbd50f,0xd0dcc000cd7c406c,0xd001010000ffddd7,0x70f4d3d2ded8]) (by decide +kernel)
def n29_d5_1 := Packed.states n29_I wBank 10 23 [0x7c980ed2f1f0863b,0x10052654c876988,0x1a8ed341da663e01,0x62703e4dc769b0f9,0xbc61374b2309aa5,0x68d21f0a24496939,0x53a2d1a63e144632,0x769e0ec514ecb428,0x9e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_1 : LevelN true n29_T 5 n29_d5_1 := n29_g5 (decHints n29_P 2 [0x70f4d]) (by decide +kernel)
def n29_d5 : List (List Nat) := (n29_d5_0 ++ n29_d5_1)
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := (LevelN_append n29_l5_0 n29_l5_1)
def n29_x5 := toC16 n29_d5
set_option maxHeartbeats 0 in
theorem n29_len5 : 151 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n29_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 151) (nx := n29_x5) hs n29_cfg n29_l5 n29_len5 rfl
def n29_d6_0 := Packed.states n29_I wBank 10 128 [0x2a019704b1f8943f,0x1501cbc0b02a5e0,0x380a8965e128152f,0x5e0b0152f02a149,0x3f0e07e210fc1508,0x20fcdf1f8463f294,0x58032f01001978a,0x700e0197803078bc,0x1787100cbc450065,0x10ba458065e00c72,0x65e00c422f0060,0xc032f0065297838,0x1be01978034f8bc1,0x713f00cbc019485e,0x4bc320065e00c042,0x185e00c202f05801,0x3b0507a0a0fc032,0x6020b60b0105e1c,0x43882c5e058072f0,0x3f058062d82c3917,0x704c760b0265b0e4,0x1783b1fa823f5007,0x47e0303c5b01c1e,0x72f2863f5087e2,0xc0396c8b01cbc45,0x6a28fd441f9ae3f0,0x3f1c4062d80c4516,0x40fd471f9403b518,0xf4571f80c3916d4,0x40371807e508ec57,0x44596c861b90c3f1,0x6068b4030345b01,0x6030365a0181b2d8,0x5b018272d80c0e16,0x42c80c3716c061bc,0x316c060a4b20300,0x6080b61600c5b190,0x2e85a3f0188c2d80,0x3a943f5247e05808,0xfc0b080ae160165,0x525d3687e6c8fc4c,0x202b8580215c040,0x2027a983f52c7e02,0x61f89c3f5347e700,0x100524f1902927a9,0x68c23f3707c6d8f8,0x583213cd61d8c23,0x463f2247c161125e,0x63f18c7c160c65e1,0x4f14476160a25b53,0x2c080]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := n29_g6 (decHints n29_P 642 [0xa30b22113143b10b,0x222521122383c0b8,0xeb41db4b87b6b34b,0xb129c9c4c439c9c1,0x37ab9b1fb71b1248,0xc70c15c721bb1db1,0x1fccbb3e6337c6cb,0x31f31f317dcc31f3,0xe0f71b19c9c8d79b,0x33ff0f70c9c9c30f,0x1e631b22711f201f,0xd9d5e630f7d3e611,0xf41ffc7ec1dc21fa,0xd41f41f9d40f8c41,0x51fad51f51fcd17b,0x1b35dd1b340d151f,0xd53222331d535ed,0xdfd1d22233fdfb35,0x50f3d1dd10d000f2,0x9b1061f70f4d60f2,0xf43f1caba43d461f,0x53f61f70f50f3d00,0x63fbb12d314d5f2c,0x91f81f2c4d471f2c,0xe5f373f3163f1a1f,0x535c34b1f3173f14,0x1b1f035b1f23360f,0xff5f25c1f0c2480f,0x80f522281f252506,0x2ca1f22291f2bc25,0x2593f2283f2526c2,0xc1f180f05d1f527c,0xa3f90f16f7d1f93f,0x6f7726f790fb3f00,0xc3f2e0e1f08846f3,0x4ff3fe3f00d3f1e0,0x24f014f090f56f80,0x754f44f8834f890f,0x2f2e002f0f1f1e07,0xa3f74f10f64f001,0xe09084f05d1e0e1f,0xf0032f1e022f05d3,0xb0a4f05d42fa0f94,0xd6600f1f014f1e02,0xb4f00900052f1e05,0x2f66fac02f62fc4f,0x2f0c3f76f5d4f002,0xf1132f4640972f05,0x24f00d3fb3fb0f82,0xf0d4f0090032f12f,0xfe4f44a2f92f072,0xb4f094f64fe3f11b,0x5ff4fc0fb2f000,0x10ff3fb2f15f1c2f,0xd2fc4fa0f35f25f,0x4f45f100b0f192f0,0xc0fa2f62f42f74f0,0xf31ee2f1486f20f1,0x3f111ef2f455f96,0xb0fe6f43a6f82f1e,0xe75f9d165f1e13f2,0x5fa2f0e85fad92f0,0xf417f21407ff6f36,0xf42327f23f23f1e4,0x4b11b2f223f23f37,0xfd0f65fc0f0ed0f,0x5347f352dc25f4fd,0xec24c2fdc322505f,0x2252567f57f2515f,0x2cb6f22fc25c2f52,0x22525f5377f35c6f,0xf2c2c87f8c2cd6f3,0xf4d2f8c32c35f283,0xa7f97fbd7b4d6fc6,0x1b7fd2f]) (by decide +kernel)
def n29_d6_1 := Packed.states n29_I wBank 10 4 [0x181013ca21faa03f,0x1bc3f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_1 : LevelN true n29_T 6 n29_d6_1 := n29_g6 (decHints n29_P 8 [0xf2b6f45fcd24c7f,2]) (by decide +kernel)
def n29_d6 : List (List Nat) := (n29_d6_0 ++ n29_d6_1)
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := (LevelN_append n29_l6_0 n29_l6_1)
def n29_x6 := toC16 n29_d6
set_option maxHeartbeats 0 in
theorem n29_len6 : 132 = n29_d6.length := by decide +kernel
def n29_d7_0 := Packed.states n29_I wBank 10 21 [0x7c018fc151f02a3f,0x61f82c3f0207e018,0x1c47e450fc071f83,0x7c061d9163f1c87e,0x23f3807e020fc0b1,0x100fc2c1f8c83f0a,0x460fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l7_0 : LevelN true n29_T 7 n29_d7_0 := levelStep_fast (nl := 132) (nx := n29_x6) (decHints n29_P 709 [0x233b30b384431311,0x33c38383a1311123,0x8831a1211123234b,0xbe123237b36b3883,0x131124ceb25e81db,0xbab29bfb1b8b7447,0xc0c5c1e7111a132b,0xf1118d7dcc7c6cb,0xff0f30f3e71a177e,0x121fad9d11f01f33,0x8cfcec5e72e1dc7e,0x33cdbd31111e340f,0xc323236d30d53444,0xc225ed2333dd3535,0xd6d1d3dd31c1c0c3,0x1fb13d1c00f2dfd1,0x341c41c460f50f1c,0x61f11333270f4d23,0x53bc323231c35443,0x1d22553f3243f333,0x36d446dd5f118b1c,0xd6d6c4b271f63f23,0x1f91f81f43f31d36,0x3544373f113336da,0xf3537c323b1f3e5f,0xd52cc2580f332381,0xbb125c1f2223232f,0x12e3271f4d245421,0xf306f5344433f5f1,0x32d537d32393f383,0x6f21111e25d1f21e,0x22a3f524442290f1,0x3346f36f2226fb3f,0xe1f232391f2528d2,0x1f3fe3f00d3fc3f5,0x80fa1f53f00fed3e,0x4f141e1fd1fc1f,0xf1e1024f014f056f,0xff1f54f144f2e134,0x2b118b364f312f02,0x2b2b110f2b2b002b,0x5d74f2112b2b4040,0x2b02b02b110f3e12,0xfb32f322f84f02b0,0x21199464699110f3,0x9dc1e0f112a0f94f,0xf11134f91199669,0xf6969696942f1e11,0x2125211232352fa4,0x123e1c4f2b4f2544,0x4ac123bb66f362f2,0x1176fa0fd4f5dac4,0x44fac1acac11db12,0x2facac111242f111,0x3b0f22352ec282f7,0xa2f1212554f292f2,0xf25424272f21e4f2,0xeb222c0f22cb24b2,0xd05ff4f3225b5bfc,0xf1f5b25f15fc2f34,0x1a0f135fa4f84f5b,0x5b45b445fd2f0e5b,0x20fcb22220f2c0f4,0xb96f115d371f86f3,0x8c4c5b20f22cb44c,0x22fcb02fcb22cbcb,0xf2cbcb82f62f52f,0x2a6f1123223255f2,0x2f5240f2225b2544,0x255f2251]) n29_cfg n29_l6 n29_len6 rfl (by decide +kernel)
def n29_d7 : List (List Nat) := n29_d7_0
theorem n29_l7 : LevelN true n29_T 7 n29_d7 := n29_l7_0
def n29_x7 := toC16 n29_d7
set_option maxHeartbeats 0 in
theorem n29_len7 : 21 = n29_d7.length := by decide +kernel
def n29_d8_0 := Packed.states n29_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l8_0 : LevelN true n29_T 8 n29_d8_0 := levelStep_fast (nl := 21) (nx := n29_x7) (decHints n29_P 36 [0x6b4b3e43ca113b0b,0x1fb41b8b4cebdb7b,0x415c1bb1ab19b144,0x7c6cbc0c5e]) n29_cfg n29_l7 n29_len7 rfl (by decide +kernel)
def n29_d8 : List (List Nat) := n29_d8_0
theorem n29_l8 : LevelN true n29_T 8 n29_d8 := n29_l8_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 9 := lowSearch n29_B n29_l8 (by decide +kernel)

def n30_T : Nat := 0x88af8c0088af8c
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xcccccccccccccccc,4,[4,3,2,0],true)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n30_B n20_B n20_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[(n30_T,[])],[[]],[2,3,7,8,9,10,11,13,15,19,23],[0,1,4,5,6,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x800000]
def n30_QM : List Nat := [1,2,0x10,0x20,0x40,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 2 2097151 11 21 2097152 (mkRep 21 11) (2^(11*21)-1) n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0,2]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d4_0 := Packed.states n30_I wBank 10 1 [0x83d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 0 []) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
def n30_d5_0 := Packed.states n30_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 := levelStep_fast (nl := 1) (nx := n30_x4) (decHints n30_P 2 [0x10]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 := lowSearch n30_B n30_l5 (by decide +kernel)

def n31_T : Nat := 0x88bb8c0088bb8c
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n31_B n15_B n15_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[(n31_T,[])],[[]],[2,3,7,8,9,11,12,13,15,19,23],[0,1,4,5,6,10,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000]
def n31_QM : List Nat := [1,2,0x10,0x20,0x40,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 2 2097151 11 21 2097152 (mkRep 21 11) (2^(11*21)-1) n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d7_0 := Packed.states n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7_0 : LevelN true n31_T 7 n31_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 2 [0x20fe0]) n31_cfg (LevelN_nil true n31_T 6) rfl rfl (by decide +kernel)
def n31_d7 : List (List Nat) := n31_d7_0
theorem n31_l7 : LevelN true n31_T 7 n31_d7 := n31_l7_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 8 := lowSearch n31_B n31_l7 (by decide +kernel)

def n32_T : Nat := 0x88b0dff088b0dff0
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8),(4,6,22)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x3333333333333333,5,[2,0,4,3],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,4,3],false),(0x2222222222222222,4,[2,4,3],false),(0xf0f0f0f0f0f0f0f0,5,[4,3,0,1],true),(0xffff0000ffff,5,[1,3,2,0],false),(0xffff0000ffff0000,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 1) n32_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 1) n32_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n32_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n19_B n19_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[(n32_T,[])],[[]],[4,5,6,7,8,9,10,11,12,14,15,20,21,23,27,31],[0,1,2,3,13,16,17,18,19,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def n32_QM : List Nat := [1,2,4,8,0x2000,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 6 7 65535 16 16 65536 (mkRep 16 16) (2^(16*16)-1) n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[0,5,4,1,3,7,8,2,9,10,11,12,13,14]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d5_0 := Packed.states n32_I wBank 10 2 [0x4d1f1c23d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 0 []) n32_cfg (LevelN_nil true n32_T 4) rfl rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 2 = n32_d5.length := by decide +kernel
def n32_d6_0 := Packed.states n32_I wBank 10 8 [0x7e0f0fc081f8003f,0x11f8223f0307e190,0x181f80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 2) (nx := n32_x5) (decHints n32_P 10 [0x1236210521]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
def n32_x6 := toC16 n32_d6
set_option maxHeartbeats 0 in
theorem n32_len6 : 8 = n32_d6.length := by decide +kernel
def n32_d7_0 := Packed.states n32_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := levelStep_fast (nl := 8) (nx := n32_x6) (decHints n32_P 40 [0x3132383634350730,0x41b20100b0a09040,0x2112414242b]) n32_cfg n32_l6 n32_len6 rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 := lowSearch n32_B n32_l7 (by decide +kernel)

def n35_T : Nat := 0x800080b180bfcc
def n35_R : List Nat := [0,1,2,3,4,5]
def n35_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,10,14),(3,0,8),(4,2,18),(5,2,34)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,8,[0,1,4,3,5],false),(0xffff0000ffff,9,[0,1,2,3,5],false),(0xffffffff,8,[2,0,3,1,4],false),(0xf0f00000f0f0,7,[0,1,3,5],false),(0xffff0000ffff0000,7,[2,0,1,3,5],false),(0xff00ff00,5,[1,4,0,2],true),(0x5555,4,[3,1,2],false),(0x55555555,5,[3,2,4,1],false),(0xcccc0000cccc,6,[5,3,2,0],true),(0xf0f0,4,[0,1,3],false),(0xffff,5,[0,3,1,2],false),(0x50505050,4,[3,4,1],false),(0xf0f00000f0f00000,5,[0,1,3,5],false),(0xc0c00000c0c0,4,[3,5,0],true),(0xaaaaaaaaaaaaaaaa,6,[2,1,4,3,5],false),(0x8888888888888888,4,[5,3,4,2],true),(0xffff0000,5,[2,0,3,1],false),(0x505000005050,4,[1,3,5],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 4) n35_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 2) n35_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 20) n35_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 6) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 3) n35_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n1_B n1_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(4,[(2,3,4)]),(3,[(2,2,3)]),(1,[(2,3,4)]),(3,[(2,2,3),(2,1,2)]),(3,[(2,2,3),(2,1,2),(3,0,1)]),(3,[(2,2,3),(3,0,1)]),(2,[(0,2,3)]),(3,[(2,2,3),(0,1,2)]),(11,[]),(2,[(2,2,3)]),(2,[(3,1,2)]),(12,[]),(2,[(0,0,2)]),(13,[]),(3,[(2,1,2)]),(3,[(2,1,2),(3,0,1)]),(4,[(0,0,1)]),(3,[(3,0,1)]),(3,[(0,1,2)]),(2,[(2,0,3)]),(2,[(2,0,3),(1,1,5)]),(2,[(0,0,3)]),(1,[(3,0,3)]),(1,[(1,0,3)]),(3,[(1,0,2)]),(2,[(3,1,3)]),(1,[(3,0,1)]),(2,[(1,1,3)]),(2,[(1,1,3),(0,0,5)]),(0,[(2,1,4),(2,3,4)]),(1,[(2,3,4),(2,1,3)]),(1,[(2,3,4),(0,1,3)]),(14,[]),(0,[(1,3,4)]),(1,[(1,3,4)]),(3,[(1,2,3)]),(0,[(2,1,3),(1,3,4)]),(0,[(2,1,3),(1,3,4),(3,0,1)]),(0,[(1,3,4),(3,0,1)]),(0,[(0,1,3),(1,3,4)]),(1,[(1,3,4),(3,0,5)]),(15,[]),(14,[(2,1,3)]),(0,[(2,1,4)]),(0,[(3,0,3)]),(1,[(1,0,3),(0,2,5)]),(3,[(3,0,2)]),(16,[]),(3,[(0,0,1)]),(0,[(2,1,4),(2,1,3)]),(0,[(2,1,4),(2,3,5)]),(0,[(2,1,3),(0,1,3)]),(0,[(3,0,1),(2,3,5),(2,1,3)]),(0,[(2,1,3),(3,0,1),(1,3,6)]),(0,[(3,0,1),(2,3,5)]),(0,[(3,0,1),(1,3,5)]),(0,[(0,0,1)]),(1,[(2,1,4)]),(1,[(2,1,4),(2,3,5)]),(1,[(2,1,4),(1,3,5)]),(3,[(2,1,3)]),(1,[(0,1,3)]),(1,[(0,0,1),(2,3,5)]),(1,[(3,0,1),(2,3,5)]),(1,[(2,1,3)]),(1,[(0,0,3),(2,1,5)]),(1,[(2,1,3),(3,0,1)]),(1,[(3,0,3),(2,1,5)]),(1,[(2,1,3),(1,4,5)]),(1,[(1,0,3),(0,1,5)]),(1,[(2,1,3),(1,0,5)]),(1,[(2,0,3),(2,1,5)]),(1,[(0,1,3),(3,0,5)]),(1,[(0,1,3),(1,0,5)]),(1,[(2,0,4)]),(17,[]),(1,[(1,0,3),(0,2,5),(2,0,4)]),(1,[(1,0,4)]),(1,[(1,0,3),(0,2,5),(1,0,4)]),(1,[(0,0,3)]),(1,[(1,0,3),(0,2,5),(3,0,3)]),(1,[(0,0,1),(3,0,3)]),(1,[(0,0,3),(3,0,1)]),(1,[(3,0,1),(3,0,3)]),(1,[(2,0,3)]),(1,[(1,0,3),(3,4,5)]),(1,[(1,0,3),(0,1,2),(0,5,6)]),(1,[(1,0,3),(0,2,5),(0,0,3)]),(1,[(0,0,1)]),(1,[(3,0,1),(1,4,5)]),(1,[(3,0,1),(1,3,5)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[(n35_T,[])],[[]],[2,3,6,7,8,9,10,11,12,13,15,23,24,28,29,31,39,55],[0,1,4,5,14,16,17,18,19,20,21,22,25,26,27,30,32,33,34,35,36,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x800000,0x1000000,0x10000000,0x20000000,0x80000000,0x8000000000,0x80000000000000]
def n35_QM : List Nat := [1,2,0x10,0x20,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x2000000,0x4000000,0x8000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 102 103 70368744177663 18 46 70368744177664 (mkRep 46 18) (2^(18*46)-1) n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[5,7,8,24,2,0,19,4,3,1,43,6,10,17,16,28],[29,21,35,25,12,36,20,26,37,14,52,23,32,55,15,33],[18,34,11,38,53,105,54,45,30,58,76,44,56,39,103,104],[114,107,9,27,109,112,113,118,120,121,122,126,130,131,57,106],[124,125,128,132,260,291,428,108,110,115,116,117,123,127,129,137],[167,251,263,265,282,283,290,326,339,350,72,111,119,138,139,170],[194,202,238,261,266,267,300,358,371,373,375,376,421,434,92,93],[13,133,149,157,158,161,163,173,178,185,188,190,195,206,212,215],[218,227,232,234,240,248,250,255,264,268,271,274,277,281,296,303],[308,312,313,320,334,337,340,341,345,346,347,374,378,391,420,427],[431,80,74,75,135,136,140,143,146,148,150,160,162,164,169,184],[189,191,192,193,196,197,198,203,204,213,214,217,219,220,221,225],[226,230,233,237,245,246,247,249,253,270,273,275,276,279,284,285],[286,287,292,294,295,304,305,311,314,315,324,327,331,335,338,342],[343,344,348,349,351,364,365,368,377,31,384,393,396,398,401,413],[425,896,90,68,141,142,147,154,156,159,166,168,171,172,174,175],[176,177,179,180,183,187,199,200,201,205,207]]
def n35_d4_0 := Packed.states xRoots6 wBank 10 3 [0x10e838800010e8,0x29800049d02980]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 0 []) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxHeartbeats 0 in
theorem n35_len4 : 3 = n35_d4.length := by decide +kernel
def n35_d5_0 := Packed.states xRoots6 wBank 10 30 [0x44a06503c0001128,0x802a880501e0000,0x7c003a80203c000,0x2830140f8007514c,0x94a00207c0001,0x8a6001d40501e0,0x4000154214c002a8,0x700802a880100207,0x1f038054180203c0,0x8569c40215a010,0x10150514c092b453,0x4610812788040781,0xcf408c00024f10,0x40181202a0a060e6,0x18f823400024f100,0x5044131d4110121,0x4880a0a0003a0,0x400008a440501804,0xc00433001300280,0x206000220484c980,0x6014c30080002405,0x8c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := levelStep_fast (nl := 3) (nx := n35_x4) (decHints n35_P 16 [0xacaccb3c4dcb3dcb,0x3cac4d3d3b4d33]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 30 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n35_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 30) (nx := n35_x5) hs n35_cfg n35_l5 n35_len5 rfl
def n35_d6_0 := Packed.states xRoots6 wBank 10 32 [0x3141522ad51140ab,0x1e000127c83a1515,0x3b81d03c000112c0,0x2078009503a0f800,0x60a7000043f01d00,0x21f81781e000089,0x103a3f01f000,0x4a700081e000089c,0x113403c000101,0x200a9a020078,0x20080f000044b00f,0x3e001f40f91c001f,0x3d81f000193e8010,0x60000a7b0200f800,0x68fa0081f000ee07,0x780004a70008001,0x4004a80038cba004,0x501e001d40500207,0x320400103c004c80,0x950020780002a,0x700005438020040f,0x5381c021f80101]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := n35_g6 (decHints n35_P 44 [0xdcb33dcb334bcbcb,0xaccbac3c030dfcb4,0xdcb33c0fc0f6d40f,0x6d4d34bd0f39d4b9,0x34bad3b3130df02f,0xadc0fac3bad]) (by decide +kernel)
def n35_d6_1 := Packed.states xRoots6 wBank 10 32 [0x40e8fc07c0e010fc,0x200781c022680700,0x4b00f03804015340,0x6071ec0101e07008,0x381f038053d81007,0x700a870040f81c7,0xad0a8142e40203c,0x28ca07808768281e,0xf010ed010050e8d,0x40780802a0a050,0x30282a2ac2a024b9,0x41500a6594c1515,0x2981f2bc1f024bd0,0x40f80a638140f95e,0x5c090e8bd54c7b00,0x781276802028746,0x4f50400f024f5028,0x101e049da0781202,0x14c6f004532bc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_1 : LevelN true n35_T 6 n35_d6_1 := n35_g6 (decHints n35_P 26 [0xf3d5dbd5d5dbdbd,0xf6d40fbdacf0f4de,0xd0fcdcd01f9d5dc0,0xf0f302f301f]) (by decide +kernel)
def n35_d6_2 := Packed.states xRoots6 wBank 10 32 [0x523c020040f01507,0x54010b00298e7200,0x8e523c0a000303,0x201a6200846109e6,0x403024f90300108,0x504255842049761,0x4f55507d008e623c,0x58141c14e1c00604,0x7517d562ad5517ca,0x46001e611806049,0x3024b5008e723c01,0x460298e050465384,0x334020f40c334020,0x4011d0478041e808,0x7475338020f47433,0x600200006988041,0x4142f00000c093e4,0x50065e1d20197847,0xe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_2 : LevelN true n35_T 6 n35_d6_2 := n35_g6 (decHints n35_P 17 [0xdf3c12f312fcdad,0xdfddddf30df12f04,0x3cdd311f30]) (by decide +kernel)
def n35_d6_3 := Packed.states xRoots6 wBank 10 32 [0xcee02003024fc,0x40400602a0c0501,0x3f00c0040700d340,0x8069a00e01812,0x501700c093f01703,0x18249a018220067,0xfc1cc032f80c004,0x9d6019ea0181209,0x34d00a030033b40,0x6132680605c008,0x20300100d2503001,0x5a01018008069281,0xc043b46500c043,0x10060200a82814,0x24263f02e00c093f,0x768140184c770060,0x3024fc02803024,0x29ea08006049ea54,0x200c093b4030240,0x1f2010020180a838,0x1234003cc6700009,0x6002000449880]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_3 : LevelN true n35_T 6 n35_d6_3 := n35_g6 (decHints n35_P 23 [0xc1cbcb3eded3c33c,0x3c030df3c3ccb1e3,0x311ffd3bfdcbfd]) (by decide +kernel)
def n35_d6_4 := Packed.states xRoots6 wBank 10 32 [0x23b08f00022024f9,0x44131f4158445c80,0x3e459004223e4010,0x4008447580211012,0x40048c1d04cab02,0x80008a460e8180,0xae07400024eb074,0x211e0e8565583a1a,0x3200428000f80742,0x229901800810002,0x93e80102000,0xe99014040007501,0x1c114c80c004000,0x40000e049f400800,0x18072b80a000073a,0x1902e06002002643,0x93e81700400045,0x702e050007502e00,0x1000124c8a9000b,0x20002209264060,0x9048fa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_4 : LevelN true n35_T 6 n35_d6_4 := n35_g6 (decHints n35_P 19 [0x50f60f50fcb3c11f,0xf21f300f2e360fcb,0x1e370f21f00f70]) (by decide +kernel)
def n35_d6_5 := Packed.states xRoots6 wBank 10 32 [0x6198ab02800048ea,0x7d05a000087e00,0x42d000fa0b41c0,0x6001d605800049f2,0x1c0a02c003ac7602,0x76966010160000a8,0x53103033000fc004,0x6000758180080006,0xc00400099320280,0x1a60501800800918,0x40040048c0100024,0x7832800021d60101,0x43ac33000043,0x6010000200a83814,0x44093e45a004003c,0x1901400022758000,0x4094c40100011099,0x80008a460080008,0x200400045230280,0x5f04a000127c8,0x3cc010cc003e8ee,0x620080]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_5 : LevelN true n35_T 6 n35_d6_5 := n35_g6 (decHints n35_P 13 [0xd3d3e321f331f31f,0x31f10f10f70fac4]) (by decide +kernel)
def n35_d6_6 := Packed.states xRoots6 wBank 10 32 [0x50351300009034f9,0x7405026558020000,0x263a800024263,0x27d0140001275814,0x3c00024fa2a00002,0x29e608000049e67,0x402000093ac00024,0x180048156002ae55,0x662ac02004000150,0x1c5f0cc0291e008,0x70080b0380541ca9,0x285c8040700802a0,0x148bc050ab2b4aa0,0x5c826140107c050,0x14cd028282b4130a,0x7c0a40a178010500,0x22448f04c08050,0x607c0a15a1b0285e,0x2d050b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_6 : LevelN true n35_T 6 n35_d6_6 := n35_g6 (decHints n35_P 15 [0x20feb9d60f10f50f,0xf180f20fad80f20f,0xfbd80]) (by decide +kernel)
def n35_d6_7 := Packed.states xRoots6 wBank 10 32 [0x50ac142e434050bc,0x2a0a0484e8282295,0x500531c140140d3,0x20a19aac02856804,0x6414014ac3540224,0x5685c0a178098285,0x410050053540a050,0x200a628040a00a66,0x3a11813020ea0081,0x140601073886041,0x44e702011024f5,0x5423026039d40501,0x4c123a817118133,0x4099560986e5d08c,0x64132ac3104cb30f,0x2d82655ab444156a,0x55d3a84604d5c3a9,0xaf0265588c09]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_7 : LevelN true n35_T 6 n35_d6_7 := n35_g6 (decHints n35_P 4 [0x70f21f0b1]) (by decide +kernel)
def n35_d6_8 := Packed.states xRoots6 wBank 10 32 [0x3580132ac1357cab,0x56b112455826b095,0x83b014c7249632,0x45680e750142d956,0x5c242740a24cab00,0x218245d0881212e3,0x473044b7030732dc,0x281a888040e00a63,0x30282b2ac010180,0xf0558040080c02a,0x72e8020d80533806,0x1c1b80a069b82806,0x1e40531c020dc053,0x2b20fc7800a47804,0x2d6510cab0b4092f,0x558042195621acc5,0x211c0531c4359c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_8 : LevelN true n35_T 6 n35_d6_8 := n35_g6 (decHints n35_P 1 [0xed]) (by decide +kernel)
def n35_d6_9 := Packed.states xRoots6 wBank 10 32 [0x65a0342b80a134ae,0x18008667a8141a15,0x302639c0a0908f0,0x638140084863814,0x4243c4c70080109,0x281a6aad2159560,0x8f0082f014c70bc,0x31ea2e0125e80479,0xa0442639c110242,0x17ab50fc3d0125e8,0x2150a75ac770cc09,0xa069aa050625381,0x1ecbc028f32b4090,0x2b60fc050f65685c,0x508f2b8092f16d1f,0x570040480a638047,0xa2b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_9 : LevelN true n35_T 6 n35_d6_9 := n35_g6 (decHints n35_P 8 [0xb20ffdcd310f331f,0xe]) (by decide +kernel)
def n35_d6_10 := Packed.states xRoots6 wBank 10 16 [0x71209023c0a3d4ae,0x700291e578020298,0x150300478014c71,0x42000a638043e002,0x14cd008f6014cd00,0x55adc4a956011280,0x4022b40532c955bc,0x400a638047b80a63,0x47008f9014c7008f,0x11f4029]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_10 : LevelN true n35_T 6 n35_d6_10 := n35_g6 (decHints n35_P 1 [0xb]) (by decide +kernel)
def n35_d6 : List (List Nat) := (((n35_d6_0 ++ n35_d6_1) ++ (n35_d6_2 ++ (n35_d6_3 ++ n35_d6_4))) ++ ((n35_d6_5 ++ (n35_d6_6 ++ n35_d6_7)) ++ (n35_d6_8 ++ (n35_d6_9 ++ n35_d6_10))))
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := (LevelN_append (LevelN_append (LevelN_append n35_l6_0 n35_l6_1) (LevelN_append n35_l6_2 (LevelN_append n35_l6_3 n35_l6_4))) (LevelN_append (LevelN_append n35_l6_5 (LevelN_append n35_l6_6 n35_l6_7)) (LevelN_append n35_l6_8 (LevelN_append n35_l6_9 n35_l6_10))))
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 336 = n35_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n35_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 336) (nx := n35_x6) hs n35_cfg n35_l6 n35_len6 rfl
def n35_d7_0 := Packed.states xRoots6 wBank 10 32 [0x72f8851fc4a00cbd,0x603f8020d1760d00,0x187d2ec7d01cbe5,0x63e8085f8163e97e,0x5c4a03cbd140152e,0x3f8940096e250165,0x7f5c47f1407b140,0x38162596eb98feb9,0x370044b2dc4b010b,0x13e01096578960c1,0x72c07f3f0773ec0d,0x76ba8feba0fa580e,0x1cbe2c47f04c152,0x162]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := n35_g7 (decHints n35_P 26 [0x3d3e097552697101,0x1e10051551004d]) (by decide +kernel)
def n35_d7_1 := Packed.states xRoots6 wBank 10 32 [0x6174152f8b1054be,0x4a0a80e7e02a3f17,0x1cee05407034fc0,0x25f0880a97c0102a,0x54be130152f82d05,0x6e8660a81a7e0660,0x4be5d87f05405034,0x295e0a8125f85c0a,0x16054be5dc7f0281,0x19e0a92e5f2f03f9,0x50740f2bc0205405,0x540017607800021f,0x3c2bc1f000bf0,0x6001dc0081e001f6,0x780f000043f01d03,0x7d0001d17c0f8005,0x40f000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_1 : LevelN true n35_T 7 n35_d7_1 := n35_g7 (decHints n35_P 122 [0xf33cb0100b60b660,0xccb788ac1014b30d,0x34b340f4b72a2ac9,0x2f33d0f9d8c0f86d,0x3336d39ccb3cb330,0xfe0f1e35dbd1e3ad,0x133c0f3a3cd01ff0,0x3dd5312f3ad333ad,0x385350f11ffded1e,0xf1e39d4b34b60fbd,0x3dd21f3335d33300,0xf331f70f60f3383,0x380f20f1]) (by decide +kernel)
def n35_d7_2 := Packed.states xRoots6 wBank 10 32 [0x7000fe03c00064fa,0x5c07800029fc0801,0x38043f00203c003,0x41d17c0f81c5f01e,0x14fe0400f038fe03,0x101e071dc0781c0,0xbb5e47f03c142f4,0x78fe040785785404,0x1e0f0af0a81e2ec8,0x780915e150245d8,0x703c043f4a7010bd,0x81d17a0f8085e85,0x64fd0040f010fd0,0x20801e021ea07808,0x3c043b40f010053d,0x5d9fa3f91c3f8040,0xa8182ec010a8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_2 : LevelN true n35_T 7 n35_d7_2 := n35_g7 (decHints n35_P 111 [0xf130df8ede0f34b6,0x11f01f3b310ffdf0,0xb50f8cd34b63f20f,0xc2e3680df63f80f0,0x41fa6f1e396f3339,0x396f633a3332f22f,0x83abf9bfb6f396f3,0xbf22f3b6f41fa6f3,0xf7dabf832f38c6f9,0x1190df0b6090dfc6,0xd0f1190df2090df2,0xfad1d6f02f3680df,0xe6f5d3bbfa6fbd96,0xf22f01f41ff0fe0f,0x97173f32fcd73fbb,0x22790df0f6f]) (by decide +kernel)
def n35_d7_3 := Packed.states xRoots6 wBank 10 32 [0x30082a2bc2a064bb,0x76152f45d8544717,0x2ec100a8bb0a8fd2,0x45f804151561500a,0x7d7c1fd7b1fc1f23,0xc97e0083e5fafa3,0x4052dc1007cb707c,0x7afc3f8040f95e0f,0x2f0603c2bc010f0a,0x15e08078578780c9,0x76007f5fc7f0f005,0x3e008745f874c095,0x40f024fd0143a2,0x6779c63f81e0497a,0x280103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_3 : LevelN true n35_T 7 n35_d7_3 := n35_g7 (decHints n35_P 84 [0x990df2890dff6f24,0xfcbf12f22990df2d,0xdeddbfcbfdd1b90d,0xf83f9bf11f4b6ff,0x977c729783f1abf5,0xebf60f299793f544,0xf307fbbf7c007f3,0x1e340f3cb333a3f0,0x17febf1e3cbf3f6f,0x3321f3795327fb3f,0x5a0df3a3f70f3]) (by decide +kernel)
def n35_d7_4 := Packed.states xRoots6 wBank 10 32 [0x40f3dc0a03caf,0x1e778020780a7b82,0x60c7f6087f008010,0x40780a6781e5917a,0x78bb6107f3906f00,0x428fe7f8065e8027,0x458038be160002f9,0x3b103fb0e3fb0c3f,0x2f160052dc10160b,0x1f48000a4f8042c1,0x504c302ec0100030,0x5ec48fe1800a069b,0x62c7f6287f028302,0x61f8fe010600299e,0xe51f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_4 : LevelN true n35_T 7 n35_d7_4 := n35_g7 (decHints n35_P 61 [0xdbf8790dfe6f331f,0x3f20f317f10f7fbf,0x1f327f80f51f07fb,0xdf73fc6f63f5335,0x51f7c0cf083f9b99,0x970cf1b997d0b20b,0xe35037f37f4970b0,0xcf37f042f33042f1,1]) (by decide +kernel)
def n35_d7_5 := Packed.states xRoots6 wBank 10 32 [0x706c122f80806cbe,0x5e0d8085f8160d97,0x2bc23084bf0081b2,0x206042019fa80806,0x4033ec2100c043f,0x397c108105f0021,0x4122f817084be084,0x95ec68fec60fe10,0x3b63c7f6387f4042,0x17e058425f80c109,0x12ec01084bb08404,0x203f8041095e1083,0x2f40c108bd3987f6,0x7a8042115e21008,0x600100cf70e00301,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_5 : LevelN true n35_T 7 n35_d7_5 := n35_g7 (decHints n35_P 55 [0xc3f3332cfa41cf33,0x3f3cf3b2cf3cb3c3,0x29794b97123b33bc,0x45cf334cf0338597,0xc46cf1d3f6cf1b72,0x37cf240df040df9]) (by decide +kernel)
def n35_d7_6 := Packed.states xRoots6 wBank 10 32 [0x70e0012dc3802cb7,0x7a2f8f62f8fec88f,0x8c03010f5050032,0x60017e00846019ee,0xc142f40c08cbd08,0x738fec90fe4f8fe1,0x423010b702c232dc,0x38021196e118085e,0x37040232dc23060b,0x19e0104657846029,0x50f40c2f4020f403,0x7e1e81a4f87a0217,0x83d23ce81fd931,0x3f97aca8feca0fe,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_6 : LevelN true n35_T 7 n35_d7_6 := n35_g7 (decHints n35_P 55 [0xdf5b0df1e0978cf,0x9cf3140df2cf006b,0xf47fd3f5e3f1147f,0x141acfab0df5140d,0x7f141f3fe3f41f3f,0xf77f1167f44504f5,0x99e3f67f04f57f87,0x1197]) (by decide +kernel)
def n35_d7_7 := Packed.states xRoots6 wBank 10 32 [0x5074032bc041fcbd,0x6021fa06000019f,0x2f801000033ec000,0x67e11e0417c47806,0x201400cfc0a00800,0x19305f1660197c0,0x4043f00c020033f0,0x3002040067f01001,0x3014f60400800cf,0x17c01010019dc040,0x40300700cfc17403,0xe019fc03806021f,0x3f00201c033b8010,0x6018087e02e06006,0xcbe05c0100cfe05,0x197ccb0065f2040,0xfc03003048fc110,0x806091fc0180809,0x70032fc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_7 : LevelN true n35_T 7 n35_d7_7 := n35_g7 (decHints n35_P 58 [0xf3b47f33c352f331,0x7f2297f97f252f14,0xcfccfbcf3b3cb7fa,0xa7f62fb7f33dcf2d,0xd7f062fc7f3b3c3c,0x23bd7fecf3c3c133,0xf3cfcf24f324f03b,0xcb3fcf1d0df0d0d]) (by decide +kernel)
def n35_d7_8 := Packed.states xRoots6 wBank 10 32 [0x600cfb01803010fd,0x65e8062f17c0080,0xcfd134032f0eb0,0x206002019ea06002,0xc193f40c00c183d,0x5f00406006768180,0xbd0bc032fc6800c,0x6098018087e02802,0x3010fd1a003010f,0x1fa00806021fa178,0xc043d40301019,0x8768060200a7a82,0x1fc9900cbe008030,0x47f05c008067f32e,0x7403098be0040309,0x18125f8b2008067,0x4092f40100c093f4,0x195e05002019de01,0x280]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_8 : LevelN true n35_T 7 n35_d7_8 := n35_g7 (decHints n35_P 125 [0xfb2e122d0df33133,0x3f3333d0dfcb62f3,0x52fe7f34f32d0dfc,0x3f7f3cbfcfd7f4e3,0x3357f3fb1e344f4e,0xb9c30e3c3cb344f1,0x9c08fcb9c38d0dfc,0x3c1030df030df1cb,0x54fcbcb04f154f3c,0xe7f28f3b3b34f18f,0x18f1e34cf3cb338f,0xdf1cbed0dfcb28f,0xf7cf3cfcb33cb3fd,0x3ccb3c14fab0df9c,0xfecf3c3cc7fbcfcb,0xb58f48f0e0df1d0d,0xf8f7fed0df4b38fc,0xdfccf4bacf8cf5c,0x8f3d]) (by decide +kernel)
def n35_d7_9 := Packed.states xRoots6 wBank 10 32 [0x3014f70400100cf7,0x7e01002019de0080,0xcbe268032f9981,0x25a8065f3323f968,0x803014cf2c8032f,0x19dc010e8019dc0,0xf9074672bc021d4,0x3800021fa3380c00,0x67000fb668002fc6,0x445791a0017e008,0x23f406000223e41d,0x110087e8180004,0x66c7f00400088fb0,0x4ce0fe760fe468fe,0x7807088be020222f,0x5e8440917c0b8445,0xc088]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_9 : LevelN true n35_T 7 n35_d7_9 := n35_g7 (decHints n35_P 58 [0x48f3b30e0df130df,0x164f44f58f4b64f,0x4fdcf3b3bf3f0e3f,0x3ac4b87f777f64f5,0xb3b85e0df34e0df3,0xdf3cb3c368f3334,0x1568f7e0df4b3b5e,0x78f3131333574f]) (by decide +kernel)
def n35_d7_10 := Packed.states xRoots6 wBank 10 32 [0x3004222ec22010bd,0x7601044578440c97,0x38043ec0b0000e3,0x5d8f63e8f63f800,0xf30749b2bc0620,0x3f826001764d8020,0x4af67c5f6787f674,0x7802000d27983a34,0x3b6887f6847f6807,0x1dc010d25780c349,0x5018003ac1d00007,0x7783a058007783,0x7400010ef0740c0,0x2001d60e800089de,0x1caf074162bc1d00,0xe8165783a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_10 : LevelN true n35_T 7 n35_d7_10 := n35_g7 (decHints n35_P 39 [0xdfbe0df84f053c1,0x19c474f854b88fce,0x8d7b72f72f8821e,0xf94f6dfe0df38ac0,0x4ffe0df1f0df9d72,0x872f8d9]) (by decide +kernel)
def n35_d7_11 := Packed.states xRoots6 wBank 10 32 [0x7074042bc1d030af,0x5e1283a5783a0895,0x2bc10074af0740d2,0x403176d18de0e80a,0x7da41fcb60149f2d,0x178032065db4a3,0xfe01808000fa0a0,0x6010001fc0581000,0x113f808000043f80,0x2040007d010000,0x6174002f9a601cbe,0xc0000e7d0003f17,0x1cfe02c0001cfe0,0x40000e021fc06000,0x73e80001c113f,0x77000038327d0020,0x406000fa0080001c,0xb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_11 : LevelN true n35_T 7 n35_d7_11 := n35_g7 (decHints n35_P 63 [0x170b83f0df2f0df1,0x1827c08777c4f0df,0x98f30b1e36311613,0x8f3a8f3331e10b66,0xb8fa8fa4f98f305b,0x3361f33b4f330c8f,0xfd8f61fb4fcf0df0,0xef0d]) (by decide +kernel)
def n35_d7_12 := Packed.states xRoots6 wBank 10 32 [0x4000fe05c0b000fe,0x7c0b800021fc0b81,0x4003e817000113,0x91f4220005f02e,0x780b000123f80600,0x20247f018000247,0xfa00011048fe000,0x5838001760080009,0x3b410002ec002dcb,0x16030007d800351,0x6000f901800010fb,0x5603000069f21280,0x3f9a71fc02018003,0x4168005f05a05800,0x43f40b0005e3f,0x7d8160e0007d8160,0x400064fb0040b000,0x29ee08016001ee05,0x202c003bc0b0000,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_12 : LevelN true n35_T 7 n35_d7_12 := n35_g7 (decHints n35_P 54 [0x101df0001df3c4f3,0xdf201df3001dfc4f,0x1df0382f390f3301,0xd8b3a71f82f90f60,0xfad4f222332d3338,0x81fa2f3581f92f81,0xa2f3d01df3e4f92f,0xf4ff4fe8fe4f3]) (by decide +kernel)
def n35_d7_13 := Packed.states xRoots6 wBank 10 32 [0x53f4000d0be3b47f,0x18008007d8180001,0xbb03001000f30,0x257818000327d856,0xef0002427c0011,0x21fcd40fe010180,0xfe130002f84c000,0x7800021f63400002,0x11010fd0bc002ec2,0x1fa12800021fa000,0x1000043ec000100d,0x87b800020327d80,0x4014f7040000,0x6d48fe01000021de,0x6c5a000bf204002e,0x2279802000227,0x4ef00011064fb004,0xd50fe0100008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_13 : LevelN true n35_T 7 n35_d7_13 := n35_g7 (decHints n35_P 117 [0xf22f0df011df7950,0xf8b3b4fa8f305ff8,0xf011df3368f33309,0x1e319f52f2e3fe0d,0xf38b05f1e390fc4f,0x8f329f611df2e315,0x4f0df72323f0df07,0x33329f3611df1e32,0x8d338b30811df02f,0xfe0f91f5d325f33,0xf225a1fcda1f01ff,0x59f349f61fb8f339,0x3394f33339f352e3,0x3382f001df3369f3,0x3b1f3121df021df3,0x45b1f]) (by decide +kernel)
def n35_d7_14 := Packed.states xRoots6 wBank 10 32 [0xbb09401000fb,0x7cd58fe5c8005f97,0x3ec31000bf0cc002,0x281a6f8020001a,0x4003e813004bb00,0x7d8020004c7d05c0,0x400024fb16401000,0x800758000497600,0x2ec0a000ab0280,0x7980024976240,0x300400014f304001,0x7cd60fe01002001d,0x33c82000bb000972,0x23f8cc378040000a,0x2c4f2fc4f01cbe6b,0x3fb5c3f89e0217e0,0x6bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_14 : LevelN true n35_T 7 n35_d7_14 := n35_g7 (decHints n35_P 153 [0x879f52d42233a0f3,0xdf89f521df25ff8f,0xf35f05f99f89f521,0x1df84f37b921df35,0xdfb21df69f19fa2,0xfce0df338b33be,0xf8bb2f021dfa21df,0xeb58b3e21dfad21d,0xf0df7e0df4e0dfeb,0xdfa4f14f3340f8b1,0x1df101dfebebcf0,0xf99fa0f49f33e4f6,0x1df88f8bb9fa9f45,0x15fb2fb21df70f92,0x1f231df8d88121df,0xdf8d8dd8fc8f42f3,0xf91f09fe8f71f201,0xf8d08d331df8d59,0x35fa9f20f33345f1,0xfb9f80f531df055f,0x330df455f8db1f29,0x31df7c018de20df0,0xb655fa1ff4f163f6,0xd4f11ef0df111991,0x3631df1116531df6,0x97]) (by decide +kernel)
def n35_d7_15 := Packed.states xRoots6 wBank 10 32 [0x11fdb01fc02188af,0x683fb663fb643fb6,0x200e3f828038bc6,0x7f0180401c7f016,0x200e044fe0200e01,0x381c7f0ba0717c0,0xee01c0e010fe02c,0x3816071fc0100e07,0xe2f817038043f81,0x1fc0581c091fc220,0x6010123f80c03812,0x1c7f01c088247f01,0x2c0e178fe0b40b0,0x6071ee0581c021fa,0x3c0b038053dc1002,0x701a7e8040581c7,0x452bc2b038bb030,0x1c1213e07]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_15 : LevelN true n35_T 7 n35_d7_15 := n35_g7 (decHints n35_P 32 [0x3e363116397541b7,0xc9c33c9f0382e366,0x1e30fb65f65f9]) (by decide +kernel)
def n35_d7_16 := Packed.states xRoots6 wBank 10 32 [0x6010fe0080c038ef,0x7a3401c021fc2601,0x38043f40e044043,0x7b81c0201a7e84a,0x3804014f70400e01,0x717e0101c021de0,0xbf0080e044ef168,0x69be1881c5f97207,0x20380533c0e0140,0x500a17a1d8105f0,0x5020ab2bcaa020bb,0x2c140107e0500397,0x2aced0a0aa020f90,0x5e82c1417a14010,0x20bd0a0182f4010a,0x1415a1400a5e8201,0x143f007050bd008,0x10e3f82c04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_16 : LevelN true n35_T 7 n35_d7_16 := n35_g7 (decHints n35_P 51 [0x2f75f22f41f9c2e3,0x75f65f6c6f6075f3,0x2d9f2e9f0b6d9f12,0xd9fd31dfc31dfe9f,0xf33398f6e31dfe9f,0xb62612185f0bf31d,0xdf141df0b185f120,0x241]) (by decide +kernel)
def n35_d7_17 := Packed.states xRoots6 wBank 10 32 [0x52b07f2447f4147f,0x7a0a0645e80c0a17,0x2f40c050bd02c142,0x25e84a0a17a0a022,0x14b7040142dc1403,0x4397a01028578280,0x422f505050bd050,0x21585e9220a17a0a,0x1050bd058142f41,0x200a17a0a0305e8,0x5050052f410050b5,0x7601028568280296,0x1fcb30149f004702,0x5d8a43f9283e928,0x1302]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_17 : LevelN true n35_T 7 n35_d7_17 := n35_g7 (decHints n35_P 78 [0x1f9f5341df19713b,0xf0af1c1f50b541df,0x1df1941df0b6841d,0xfc41df1af11af4a4,0xdf1f9fc41df4341d,0xdf2af95fc1f0bd41,0xd1f0b3af1a5f6051,0x1d1fb5fd1fd1f111,0x195f11c5f10b2af1,0x50b1c5f1b5f110b1,0x51dfe31df11050b,0xa]) (by decide +kernel)
def n35_d7_18 := Packed.states xRoots6 wBank 10 32 [0x21f808148be14877,0x260417c1c8105f0a,0x2f9b51fc13020ba0,0x5f07c0415e1b010,0x20342f8e91fc2d02,0x417606002041ee0,0x2427c08114af0ac,0x38b80417c750fe04,0x3e6d87f00408044f,0x1a6bb6e3f8103d1,0x12fc2e020be02005,0xa6b8140415e0401,0x808014cf040080,0x20397c010100298e,0x4c072e81301cbe0e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_18 : LevelN true n35_T 7 n35_d7_18 := n35_g7 (decHints n35_P 98 [0xdf00141dfc31df11,0xf4af000a241dfd31,0xdf2f9f213b00260d,0xf2a7f105afc1f541,0x841df26afa8f330a,0xb7f0a41df2941df2,0x121e5fd5fb8f3321,0x4fbcf30a5f11af79,0xfccf3aff31dfd5fa,0x5f85fd1fe5f6afc8,0xfc41df1111e0440b,0xb161dcf11b161c5,0xb50dff5f000a]) (by decide +kernel)
def n35_d7_19 := Packed.states xRoots6 wBank 10 32 [0x205c132f8170e4be,0x7c098245d82e0997,0x2e813048be0e4122,0x603176518fe09824,0x3db81fc160dcbe04,0x3f826191761f02c5,0x5ba1fc1302cbb6e4,0x58261c976098225d,0x3c1fdbb1fc39418b,0x17a128725eb7a3fb,0x72ec020e4af0e40d,0x7c3f84a0997609a0,0x2edbf1fc160c4b76,0x1740693e0981a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_19 : LevelN true n35_T 7 n35_d7_19 := n35_g7 (decHints n35_P 36 [0xa00aa2e0950df7af,0xf809700750df8af0,0xaf0e1fa89af516e1,0x61df0061df4017b9,0]) (by decide +kernel)
def n35_d7_20 := Packed.states xRoots6 wBank 10 32 [0x7118162bc0a058af,0x103f88c0995e440f,0x2bc13064bb4247f4,0x62302c099d601026,0x6dc004cbb04ca32e,0x55826e0976099105,0x4bb420132ec4604c,0x10fe010265582684,0x3a23c921ec921fdc,0x765f0760397c011,0x770c7f0ec122f817,0x6ee30fee28fee20f,0x2bc3b014b70403b2,0x1760397c01076]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_20 : LevelN true n35_T 7 n35_d7_20 := n35_g7 (decHints n35_P 71 [0x7095057b1d8921df,0x61df7bf5f1b74979,0xdf7b07ba160df7b1,0x8d7b361dfe1fa261,0x1df461dff5f4af7b,0xfc2f7b7b8af7af56,0x7b861df7bc2f761d,0x7b000961dfc2f1e0,0x4400b61dfa61df97,0xaafaaf973b0199]) (by decide +kernel)
def n35_d7_21 := Packed.states xRoots6 wBank 10 32 [0x72f00d27cbb018bb,0xe5f38e3f8045e11,0xd81e2f9c81fc520,0x43fb923f87c0f15e,0x78af07805034d772,0x3f8040f00a638140,0x7f7347f7307f72c,0x8225e8162097ae7,0x41034bd094412f44,0xfee78fe01082578,0x30185b2edd11fdd0,0x5e2d8325d8022d97,0x74c7f7487f0085b2,0xba0293e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_21 : LevelN true n35_T 7 n35_d7_21 := n35_g7 (decHints n35_P 35 [0xf013e0443b994400,0x4d3f519711b060aa,0x5974baf5255]) (by decide +kernel)
def n35_d7_22 := Packed.states xRoots6 wBank 10 32 [0x67587f7547f7507f,0x7c1f00e5786e0397,0x3dc4d01cbe01c5e2,0x61580e5d8180080e,0x78070909f01c452b,0x80e089ee8500e5,0x7f42c072f9d71fc,0x80e5b8a80396eec,0x7024bf01c262f83,0xe0299e0500e578,0x73b8021d0073b802,0x5e4980c5d8043a80,0x5c0c004f705c3e2,0x60b88a5782e15976,0x5c01044f705c2427,0xec8fe0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_22 : LevelN true n35_T 7 n35_d7_22 := n35_g7 (decHints n35_P 29 [0x3161f33b4f62f331,0x8fbaf8cf0dfc7feb,0x4fd7f82e61df701d,0x3001df033c]) (by decide +kernel)
def n35_d7_23 := Packed.states xRoots6 wBank 10 32 [0x305c0a2bc17024bf,0x7e0b9384f9260097,0x1f50c1fddb1fdda1,0x6ee8245dbb83fa18,0x7f77c7f778122b,0x3b97af10fef08fef,0x5e31fc77010bd030,0x28fef20fe5e8225b,0x37030442dde61fde,0x3d03fbce3f888089,0x70f8122bc36048be,0x523f85a0917c548f,0x34048be7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_23 : LevelN true n35_T 7 n35_d7_23 := n35_g7 (decHints n35_P 38 [0x201dfeb3101dfecf,0xe150f61df08f61df,0x9741caf114973b1,0xf3b1171df124f197,0x40271dfc9f301d]) (by decide +kernel)
def n35_d7_24 := Packed.states xRoots6 wBank 10 32 [0x3048bb03001048f7,0x480913e228245785,0x48be7ac7f7a87f0,0x63f802088247b8b8,0x24122fc2e048be1c,0x57bd83f8140915e0,0x5ef1fdee1fded018,0x7176f80fe0121a57,0x62bc0611cbb0050,0x8e5d8380497a3b0,0x77c47f1d81c2bc1c,0xa5b8200e16ef90f,0x7cc7e0081c2bc1c0,0x5e03176fa0fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_24 : LevelN true n35_T 7 n35_d7_24 := n35_g7 (decHints n35_P 44 [0xf0caf090ffcfd2f3,0xdf82f471df4171d,0xd0df30471dfd2f0d,0x523313471f601df1,0x2f1b7e2f49797955,0x857e011e]) (by decide +kernel)
def n35_d7_25 := Packed.states xRoots6 wBank 10 32 [0x61fc022dcaf7d47f,0x56351763580c5dbe,0x9401018f97dc7f1,0x4069f23580c069f2,0x6c060140d3740101,0x7c856009760304c5,0x406024f916401018,0x317605002031d600,0x63cc06124bb1200,0x20300a79820008,0x62d0bb00801018eb,0x76fc0fe8780c5d80,0x806014cf208062,0x6880fe010f8031d6,0x40be008362bd111f,0x897c1b3f25f06c8,0xd9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_25 : LevelN true n35_T 7 n35_d7_25 := n35_g7 (decHints n35_P 42 [0x6f202205859754,0x88f2f8b22f2f06f,0x9703fdaf003f06f8,0x9f2212703f0e2f80,0xf]) (by decide +kernel)
def n35_d7_26 := Packed.states xRoots6 wBank 10 32 [0x60d8052f8100d8be,0x6e5f2243f8041b15,0x34bc0dd122f9fa0,0x60297c0806e5f06e,0x7dfb1fc020dcae0d,0x296e080f25bbf83,0x3e2bc021e4af1e4,0x700a4f87c0295e08,0x5d7f8be2bdfd1fcb,0x19eff8fe1900a069,0x72f8f01bc020c805,0x385f85a0217a1697,0xb4bd10c0b2ec2d0,0x3f8863d8863f818,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_26 : LevelN true n35_T 7 n35_d7_26 := n35_g7 (decHints n35_P 71 [0xdf13b3b16feaf16f,0xdf11c71df1126b71,0x1df11162d71dfc71,0xe71dfe71df40b1d7,0x1df9297541a7c07c,0x71df0d71df16f0c7,0x91b1b7d2f71df7ce,0x1ffafc1ff71df1b9,0xf975c181df92f9c8,0xdf281df271dfaa5a,0x581df481df381]) (by decide +kernel)
def n35_d7_27 := Packed.states xRoots6 wBank 10 32 [0x60082d2bc010b4bf,0x7b008165f8842f17,0x1fc7602caf02c092,0x60088e5dc063fc04,0x5c1011cb711c192e,0x4f8042395e2380a5,0x46c02c0535c6c154,0x293f020fe3601a4f,0x51fc3102cb71b00,0x168997a188aa5bc,0x535c5402cb744c7d,0x5e170165f8160281,0x35c0b300bf0280b2,0x605c0c5b8200580a,0x2c0531c0202c0533,0x40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_27 : LevelN true n35_T 7 n35_d7_27 := n35_g7 (decHints n35_P 49 [0xaf8481df181dfa2f,0xfe30dfe4f181df5f,0x1df681df455bd01d,0x4220055059750568,0xf4f11004405be8f0,0x81dfe2f0065f5c5c,0x1b1b6]) (by decide +kernel)
def n35_d7_28 := Packed.states xRoots6 wBank 10 32 [0x60044d2f84d034bc,0x2a3fa283f8042695,0x450342f8020d0af4,0x4008685f22a1a17c,0x74020d0ae0d0192f,0x6002069ea060665,0x42b034b90ac0d2f4,0x78022295e0501857,0xc0b8013dc010909,0x2738180084c7b8,0x425c01090b70280c,0x2e01018009ce0084,0x64bb3047f060242,0x7039760105657856,0x2cc12ec2b820bb0a,0x4159561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_28 : LevelN true n35_T 7 n35_d7_28 := n35_g7 (decHints n35_P 98 [0x2e0110b26f2e0211,0x20bf2881df09700b,0xfa81df1fbf8f2000,0xdf32e02305fa81d,0xf0bf26f6af309f3d,0xdf72b81dfec788f2,0x9fe7f33334f02b81,0x8315f1bff7f31bf1,0x3f81df332bfd81df,0x81df002e3611df1e,0xe02bf8329f44f33d,0x2091df78f243032,0x22e]) (by decide +kernel)
def n35_d7_29 := Packed.states xRoots6 wBank 10 32 [0x70901927c45064af,0x3e124124f8041211,0x23c243049f0920a2,0x7060ff058de121e2,0x10bf0084c2be0d1f,0x1797a3280857c1c0,0x42f2bc2f034bd094,0x796f080ff078fe32,0x2f2bc2f014b70402,0x184479840693e010,0x5170042f6111fc02,0x2e188085b8f40217,0xcc042f4040140d3,0x2069aa18808069ea,0xb8042fc0401]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_29 : LevelN true n35_T 7 n35_d7_29 := n35_g7 (decHints n35_P 73 [0xf202bf0290904405,0xf0200020171df0ca,0xd6f9c91b93e0f81d,0x93bf8b811df8d0df,0xf1b7291df3bf9797,0x331339799445291d,0x1000442029c25f20,0x9c3bf0]) (by decide +kernel)
def n35_d7_30 := Packed.states xRoots6 wBank 10 32 [0x7300042fc0a010af,0x7f090fe010080298,0x170af0045c2fcf21,0x6009025dc263f804,0x5c02204af204192e,0x3f8b40c16e2d0025,0x4092f45a0149f850,0x830798140895e08,0x770b801044f70041,0x22049ea00822131,0x139c0a0041139c01,0x220c032798040082,0x14cf00811060e70,0x70b0ff0a8fe01022,0x24bd0047a2fe171f,0x128145784a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_30 : LevelN true n35_T 7 n35_d7_30 := n35_g7 (decHints n35_P 74 [0x2e09c8b91f08fe6f,0x73f1b0291df02b01,0x97275febeba1f54f,0x1df43491df3391df,0x1df0597339f42539,0x5f359fd5f349f349,0x691df591df69f33e,0x91df83021df591df,0x202b3b1f83121df6,0xf33a0f3791df3197,0x791d]) (by decide +kernel)
def n35_d7_31 := Packed.states xRoots6 wBank 10 32 [0x4bb8647f8607f,0x383fc363fc343f97,0x2c00d2dcfc034b78,0x66201a5d8666197c,0x107b3107f8740d2b,0x5f0021997e770fe6,0xd2be1e1fc991fc,0x595f100ff0f8fe8b,0xd35c54154b74586,0x16f1081a578a8028,0x1314b78887f15001,0x463f8620281a6b86,0xc4182dc31004b78,0x1120fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_31 : LevelN true n35_T 7 n35_d7_31 := n35_g7 (decHints n35_P 36 [0xd891df9754205974,0x1df521dfa79f11e2,0x741a891dfa81df99,0xdf3b91df4a91df99,0x1df5d30df89f4a91,0xc9]) (by decide +kernel)
def n35_d7_32 := Packed.states xRoots6 wBank 10 32 [0x52bc09034bd8947f,0x7e0080a069ae0501,0x2700d27e271fe261,0x27997a0c00a069ae,0x20012bc011ecbd00,0x51005785c4017d1,0x40a0b8af0b8092fc,0x105c57c543fc523f,0x9098bf188262f80,0x15f158fe0504c578,0x12bc0a188af8b001,0x38578b20e17a3b00,0x24bd028592bc0a0,0x497e050125798c,0xef024bf2a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_32 : LevelN true n35_T 7 n35_d7_32 := n35_g7 (decHints n35_P 70 [0xfc30df99f991df45,0x35f3c91dfb91df4b,0x5406f4bf820df,0x1df1f91df0be91df,0x1a1dff91df980b0a,0x18f30f0a1dfe91df,0xb31a1df08921dfeb,0xf8591dfa21df28fe,0x8691df1bfb21df38,0x2f22a1df980bbaf9,0xfa3f83a1df2a1dff,0xdffd0df8bb2fed0d,0xe21df3ebeb3d21]) (by decide +kernel)
def n35_d7_33 := Packed.states xRoots6 wBank 10 32 [0x52dc10024b73d07f,0x5c5f0040495e0480,0x4af004f52f8012,0x24d1760518c57c5a,0x4183ac01100bb00,0x2495e24014578140,0x4e70400a004e7028,0x795e0095e0500202,0x2f0400a2bc01240a,0x924f92037814029,0x61fc480040535c48,0x5e2415e2400a4fc5,0x2be2f1fc9d004af2,0x608002029ae4e892,0x40531c020040533,0x8f0578040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_33 : LevelN true n35_T 7 n35_d7_33 := n35_g7 (decHints n35_P 90 [0xf45f0e0df17f636f,0xfeba9f48fb3ff20d,0x58f27f436f813f4b,0xdf3a1df213f8bb9f,0x1df980b7a1df26a1,0x8a1df855b7a1df6a,0xf985bf1b5bf81b97,0xb331df777cec8a1d,0xa1df7c05975bf059,0x440aa1df7c99898,0x2f9b55f1164f51f0,0x5bf1b009b03f13fe,0x46f79bb0f1b46f]) (by decide +kernel)
def n35_d7_34 := Packed.states xRoots6 wBank 10 32 [0x70087c004eb1e06f,0x44b15f188ff180f,0x64bb8cc7f8c87f0,0x296e080805b880,0x89c23c02100af10,0x10300298f1a0fe0,0x6371fe361fe351fc,0x495f1c8325f4703f,0x1d064af8ec7f8e81,0x47c3fc7a3fc783f9,0x70149f9007f8fc7f,0x7e0822e57c823f98,0x45c822be421]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_34 : LevelN true n35_T 7 n35_d7_34 := n35_g7 (decHints n35_P 34 [0xaa1df1b1b7ddaf99,0xdf8da1df05b0f71b,0xa1df012e09944da1,0x950fbfba1b09b0d]) (by decide +kernel)
def n35_d7_35 := Packed.states xRoots6 wBank 10 31 [0x7250052f4f6014bd,0x7f218fe0100a4c19,0x147e33c951ec951,0x4028aa67c883f804,0x147f00805460cf00,0x28926793a0295f2,0x74014cf9187f008,0x299e010ea0299e01,0x24680533c024640,0xa678043e00a678,0x7008c8014c7008c8,0x52395e012360298,0xa492bc02920af0,0x6011ee5780456956,0x3c023e0af00a4a2b,0x47d15e011f25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_35 : LevelN true n35_T 7 n35_d7_35 := n35_g7 (decHints n35_P 86 [0x56fea1df56fea1df,0x1b1df0b1df9706b,0xc67c9702b0bb013e,0xdf023f9b101509b7,0x4b1df01b01b0b3b1,0x1004400049b0f01b,0x7d1b7c1b5b1df1b1,0x7c07d06b1df012e0,0xe1be61df0b1b642,0xdf1b3b1df1b1b23f,0x6b1df5b1df424b1]) (by decide +kernel)
def n35_d7 : List (List Nat) := (((((n35_d7_0 ++ n35_d7_1) ++ (n35_d7_2 ++ n35_d7_3)) ++ ((n35_d7_4 ++ n35_d7_5) ++ (n35_d7_6 ++ (n35_d7_7 ++ n35_d7_8)))) ++ (((n35_d7_9 ++ n35_d7_10) ++ (n35_d7_11 ++ n35_d7_12)) ++ ((n35_d7_13 ++ n35_d7_14) ++ (n35_d7_15 ++ (n35_d7_16 ++ n35_d7_17))))) ++ ((((n35_d7_18 ++ n35_d7_19) ++ (n35_d7_20 ++ n35_d7_21)) ++ ((n35_d7_22 ++ n35_d7_23) ++ (n35_d7_24 ++ (n35_d7_25 ++ n35_d7_26)))) ++ (((n35_d7_27 ++ n35_d7_28) ++ (n35_d7_29 ++ n35_d7_30)) ++ ((n35_d7_31 ++ n35_d7_32) ++ (n35_d7_33 ++ (n35_d7_34 ++ n35_d7_35))))))
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n35_l7_0 n35_l7_1) (LevelN_append n35_l7_2 n35_l7_3)) (LevelN_append (LevelN_append n35_l7_4 n35_l7_5) (LevelN_append n35_l7_6 (LevelN_append n35_l7_7 n35_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n35_l7_9 n35_l7_10) (LevelN_append n35_l7_11 n35_l7_12)) (LevelN_append (LevelN_append n35_l7_13 n35_l7_14) (LevelN_append n35_l7_15 (LevelN_append n35_l7_16 n35_l7_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n35_l7_18 n35_l7_19) (LevelN_append n35_l7_20 n35_l7_21)) (LevelN_append (LevelN_append n35_l7_22 n35_l7_23) (LevelN_append n35_l7_24 (LevelN_append n35_l7_25 n35_l7_26)))) (LevelN_append (LevelN_append (LevelN_append n35_l7_27 n35_l7_28) (LevelN_append n35_l7_29 n35_l7_30)) (LevelN_append (LevelN_append n35_l7_31 n35_l7_32) (LevelN_append n35_l7_33 (LevelN_append n35_l7_34 n35_l7_35))))))
def n35_x7 := toC16 n35_d7
set_option maxHeartbeats 0 in
theorem n35_len7 : 1151 = n35_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n35_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1151) (nx := n35_x7) hs n35_cfg n35_l7 n35_len7 rfl
def n35_d8_0 := Packed.states xRoots6 wBank 10 32 [0x7054032f41500cbf,0x7e5f8fe3e8fe0d0f,0x12c7f1287f128152,0x63f8963f82a2597f,0x780f054bd30c7f3e,0x5f82c0a97e0402a5,0x4be054072f81501c,0x297e0a8245f02e0a,0x42fc0b054bf0181,0x1a5f84a0a97a0a8,0x1054bf0540d2f415,0x200a97e0a8305f80,0x8152bc15014bf0,0x78005f01e0017e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_0 : LevelN true n35_T 8 n35_d8_0 := n35_g8 (decHints n35_P 627 [0x613d2e1251db1222,0x1614b4e10b1a11,0x134114991777194d,0x1640f1e10b1ac116,0xd116554b2165562e,0x6163466497796006,0xd0f69d6636c0f661,0x1fcfc1111e6302f3,0x1149779940df1655,0xf11940df013d1e14,0x20100013dbd6ad33,0xb0066f05d0006b00,0x501f0f0f0e0f00b,0x400497791e0505,0x79006550250df010,0x133f18e011400497,0xde40dfbb0a16b01e,0xd12f4977911cd556,0x1150f11ffded114d,0xf1414111940df60f,0xdd0156514ab4100,0x16551ab2e1797911,0x77931f70f1021f01,0x211211bd10f24e19,0x6143f11023e120b6,0xb133f11611211001,0x3f680f33f20f5e10,0x1662296f680df1a6,0xfacaa41fa6f0b0b1,0x33fb6f32f22f00c0,0x11121e1440061ab1,0x414110b11141f116,0x10b19bf116112141,0x52e141140061ab11,0xfa066f13139d54b5,0xdf0331abfed5dd0,0x2fd40df1c6f10e4,0x6214400611133fd0,0x22e121110b122f11,0x2400f1090df4ab41,0x2111190df4141421,0x32f11641140061e1,0xbf14b11d6f1110b1,0x6f11fe0f540f6d1b,0xbf6f3373f340df1e,0x1890df10790df00,0xf11990df0010150f,0x6f10141f10dd01cb,0x16881db111b90dfd,0x211b771411460f00,0x1110b111b6f11611,0xa12dbf4b0b1b90df,0xf07f8ebf593f83f3,0x1317f3a4b34b33a3,0x7f3553533b3f3e31,0xf35a0df383883332,0x2f37f0cf51f2e3fb,0x34]) (by decide +kernel)
def n35_d8_1 := Packed.states xRoots6 wBank 10 32 [0x703c082fc0f038be,0x7a078245f81e0f17,0xa87b0a87f03c042,0x61e0df260fe0f8fe,0x60bf0040f2fc3a1f,0x797e078325f81e0,0xf2bc0f014bf040,0x40fe7f8fe7f0fe01,0x3e00c302f5001fc5,0x17e070605f000181,0x52f4070c0bf05830,0x305f8021817e1801,0x14bf040302fc300,0x106057860]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_1 : LevelN true n35_T 8 n35_d8_1 := n35_g8 (decHints n35_P 746 [0x1e3663a535533663,0x3332cf35535331cf,0x4cf3cf33c3f38388,0xcf43fd3f6cf235cf,0xdf5b0df118cf0b67,0x7fab1ab9cf0b66b0,0x32ab0df11e3f0b64,0x3f83f2d40df22acf,0xe2f3f1e21cf9c33b,0x7f67f322304f57f1,0x93f4b535252f87f7,0x30014f3e21525a33,0x7f3a7f497f349779,0xccf2dbcf32d1e23b,0xdfa7cfa3393f2e2,0xe22d47fa2d1e2a6b,0xf32d1e2362f3dcfd,0xdecfd7f2d1e22dc7,0xebfa0a12e224f222,0x2222baa2cfa3327f,0xffcf2f3f1e21f3f0,0x9779220d0df53514,0xd0df42d0df1d0df4,0x4ff7fe7f34f32233,0xdf5502b02010a024,0xa040049779008d0,0x1e2777200fe71e02,0xeca9cfa8cfa3307f,0x354f308f9e2ae3fa,0xc38f28fec318f3ec,0x5597f41244ab8c4e,0xd0df002d0dfed0df,0x1229770e0df7992f,0xf28cac3f5a0df212,0x328c58f8c48f2257,0xf321e3fbf3a3f34b,0xf3304f2e34e0df64,0x53a7f325e0df3214,0x48f308f38333d0df,0x78f74f237e0df68f,0xf1e3be0df020384f,0x51f62697f54f85b7,0xf18f834f5bcf67f3,0xe7f0dd7f77f3cf0c,0x4f200ce0df28fcc0,0x37f0202d0df88f27,0xb0f7f9becf87f4cf,0x2172f78f58f438f9,0x2f2115cf42f2db21,0x44f2882824fccf25,0xfe0df1b248c24200,0x2272f8c84f1b7727,0x1166262565115151,0xdf4664977960094f,0x12f0df22e60b61f0,0xf002002b206b0010,0x497791e05053f0d,0x4f0df6b101220040,0x594f222022b1198f,0x4fb8f4977911a8f5,0x6121261fb4fc8f4a,0x5651142412414111,0x79110a4f01cf0df1,0x2f0df1110fa11179,0x115513115553e121,0x3116132e1884f0df,0x1e10b66d8f111e36,0x898f65536340df66,0x63f1e61e31163668,0x118c33f20f6ef0df,0xc4f161440061e121,0xdf594f1001df1311,0xb101df333d8f1f0,0xf001c8f010201df0,0xdfb4f00a4f01301d,0x81211190fc4f4cf0,0xb771411461f00168,0xb190f1116121111]) (by decide +kernel)
def n35_d8_2 := Packed.states xRoots6 wBank 10 32 [0x11fc2100cbf06c7f,0x7e1c0065f8843f84,0x8c032fca51fc381,0x23f87a0197e118fe,0x7c0000cbf1fc7f0f,0x5f8100197c040065,0x4be01c032f803078,0x117c018245f82e01,0x32fc0600cbf00c1,0x85f8180197a058,0x3034bf00c042f403,0x60c17e008065f80,0x40032fc03064bf0,0x1006578060297e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_2 : LevelN true n35_T 8 n35_d8_2 := n35_g8 (decHints n35_P 743 [0x77982f00a4ba6633,0x4b3ba334a601df49,0x1fd4fa3b3ba71f3b,0x4ba534ba2f392f38,0xfdbd01df4b3b2e4f,0x524b25011dff4fe8,0xff8fa3b3b4b3323b,0xb55119f09f3b3b05,0xf9611df0015f4ba4,0xf811df4994b77729,0x339f3a1f4b91f425,0xa4b69f59f1e4b49f,0xa021df55ae40dfaa,0xf4a121df4977976f,0xf0a350df79fa0fb1,0x1df243fa240dfa76,0x200010a0089f1252,0xb00250df099f0020,0x505921df035fb,0x4004977900560df,0x1df05550066f0a00,0x4977900b21dfa2,0xfa243faae4fa4e04,0xdfd21dfb2f2a140d,0x140dfa45f2021e21,0xcfcb9fbb0a9f1aaa,0x779aa231df5515ff,0x531df455f331df49,0x5f65fc9f631dfa9f,0x1dfe9fd9f76f76f7,0xdfab2a4aab176fc3,0x31df2424aba11d31,0x414ab85fabf31dfe,0x241df525f5141df,0x341dfab460df055f,0x118caaab7979abab,0x79541df00af9f55a,0xbab0afc1f11aba97,0xb841df3b45f5a33a,0xdf1afa41df941dfd,0xdfc41dfa1b2f25b0,0x95f00f8f71f11d41,0x3b3baa3b3b2af222,0x5fd1f3afa5f051df,0xd3f43f5af4afc5fb,0xfa33fa202a21143f,0xfa3b3ba22aa00a05,0xe5fd5fa6af3b3b43,0x9fa11e50df7aff5f,0x8af442244aba4000,0xdf3b3b9af1221e1f,0xcaab3b3bababa061,0x3b3b22161df8ca18,0x1aba3b3b261dfa5f,0x361df440019fd4f1,0x4babab561df461df,0x23c2f4b3391f5155,0x250dfa861df761df,0x531df99fa1f81f10,0xc2fd40df33961dfa,0xfa9fb1fe8f33fb22,0x1dfc1fe31df2a61d,0xf21d5f3affb1e394,0x361df8af2221b61d,0x33e23e61dfbafaaf,0xcaf2e2d40dff61df,0x71df171dfaa0fc02,0x332631df039f92f2,0xfcb2fd2f2cb761df,0xcb1e2f471df1a0f1,0xff4fcbcb9c1e206f,0xfc9fd21df521dfa0,0x1ecba41df0aff31d,0x1dfe1f22e5fd1f9c,0xfdaf03f1ecbf2f46,0x14abd40dfb71df16,0xfa33485f1c71dfa4,0x11df54b15fad71d,0x5fe21df35f89f49f,0xfaff71dfae71df36,0x5fb5f4b3b4b3b1af,0xc2f561df9af3b3bf,0x381df281df2181df,0xaaf34b861df481df,0x81df581df3f2fbaf,0xbf881df26fdb4b6,0xb81dfaa0a81df04b,0xae61df3b3b75f04b,0xf4b59f51bfa625f6,0xdf00ad9f003ff61d,0xc5f130df130dfd81,0x55f0a26fdafa2bf,0x3be9f0f81df2aa5f,0x1df881df16f4af3b,0x9f69f88a2f112209,0xabd31df4c31df007,0xb771b44abab341df,0xb7af5af4b4b21211,0xdfcaf291df3bfaba,0xbdb091dfab0bfb71,0xd]) (by decide +kernel)
def n35_d8_3 := Packed.states xRoots6 wBank 10 32 [0x7000222fc67000bf,0x3f80007176110f,0x1fc9b1fc9b000bf2,0x6348fe000d25fc9a,0x587f0746f074002b,0x5f8100017c818fe5,0x4be000072fc16000,0x117c0b8005f00003,0x2fc06000bb0001,0x85f8180017e058,0x5000bf000112fc00,0x2001760001a5f84,0x40002fc00064bb0,0x1000578000297e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_3 : LevelN true n35_T 8 n35_d8_3 := n35_g8 (decHints n35_P 1042 [0x1df5312391df4b11,0x91df593f591df349,0x891df5a532791df6,0x91df14b991df113b,0x354bfc91dfb91dfa,0xf4b554b11554bdb2,0x49779f91df00e91d,0xb313141a1df0a1df,0xb3b3a1df2a1df3b3,0x6a1df4b4b13f36f3,0x4b4b8a1df4b7a1df,0xa6a2e54baa1df5bf,0x188a11a815511886,0x1e181fbb0ffb46f1,0x61ea1dfda1df1122,0xf4114991777192c1,0x7b0b1df2c02e1656,0x1523f1b1df2c51,0x3b1df0006b505050,0x5051d07b0007b200,0x1000400497792e0,0x7770900604b1df02,0x44005b1df004990,0xf6b1df115a2c5ae,0x91df56b057b1df13,0x9112c55a8b1df22e,0x14ab1df9b1df4977,0xfcb1df0e2cbb1df1,0x991df1391df18830,0x886b1df10b1df181,0x1df11888117f1e19,0xb1df8eb1df1188db,0x2c1df1c1df0c1dff,0xdbf1e180b883c1df,0x14c1df11e8841df1,0xdf1e81e13e85c1df,0x1df8c1df7c1df6c1,0xbc1dfac1df11e79c,0x1dfcc1df11e79e81,0x45117ec1df1e71dc,0x11a1df216fc1df45,0xdf010d1df1565161,0xe179197179110ab1,0x1df001611d1df122,0xd1df11991777192d,0x12a1df1505151163,0x1114d1df31e10016,0x65d1df11882c1155,0xf8d1df7d1df6d1df,0x3e10b66ad1df9d1d,0xb523f2c6c4c1df2c,0x1df1aa4c5c1df5a7,0xdf88115a5a337bbd,0xa3a1dfacdd1dfcd1,0xed1df30fdb1df00a,0xe1df0e1dffd1df2c,0xf2c2c3e1df2e1df1,0xf5e1df4e1df2c30,0xf114411006136f13,0xf8e1df7e1df66e1d,0xbe1df13ae1df9e1d,0xdd1df15115110b66,0x5511345554118811,0x113f11188ce1df11,0xf6de1df411411006,0xdf0f1dffe1dfee1d,0x51e10b662f1df1f1,0xf22491dfa22293f5,0x1df8bb1df56fa91d,0xa3d1dffc1df888eb,0x8ed1df5d1df33a33,0x1df55de1df6e1df8,0xdf5f1df884f1df3f,0xf38f1df37f1df6f1,0xc8bf1dfaf1df9f1d,0xfe91df1cf1df15c5,0x5b6c1dffb1df5b46,0xff1dfef1dfdf1df2,0x1df6d1df46f5c331,0xee1df7e1df5c5cfd,0xf1df102df8b002df,0x2df5b7f1df3355b3,0x2df1e5b202df300,0x602df502df402df3,0x6a1dfb91df23335b,0x1df702df300133fb,0x41df1e3237c1df0c,0x130e1df7d1dffb39,0x1df8e1df33802df3,0xa02df3902df4e3fe,0x353c02df333b02df,0x2df38338bd02df33,0x3012dff02df313e0,0x2df212df10112df0,0xb5b002df1412df31,0xeb33612df512df58,0x1dfc91df2591dfeb,0xc1df1c1df8bb0f7a,0x41df3b3f383f28b8,0x1e1df8d1dfb0feba,0xdf0f1df9e1dfebeb,0x12df33002df8b8f1,0xa12df912df812df7,0xdfc12dfb12df1e8b,0xf12df18be12dfd12,0xb3022df352e31312,0xc1df3fb333122df5,0x1dffb333239c1df2,0xdfae1df332e1df9d,0x22df3712df2e31f1,0xdf422df2e3322df2,0xf1212ac1df113522,0x2df39f1df131622d,0x2df5822df722df81,0xf11a1dfa22df1392,0xc22df56f1df1b22d,0xdfaf1df12bc1df11,0x2dfd22df912df902,0xf4bf791df40f55e2,0xa01df22df23f8a1d,0xc1df7b1df001b1df,0xfa1afd8ffbfa3f83,0xfad1dfa132df032d,0x2f1dfbe1df883e1d,0xf332df232df3f1df,0xdfa02df202df432d,0x2df222dfa12dfb02,0xdf55d22df722df32,0x732df88632df8532,0xfa32df932df832df,0xdf1116414148b32d,0x11e5886832df66f1,0x1151f411481005bf,0xdf302df11884e1df,0x181422dfb12dfd02,0xc32df001cccc1df0,0xf402dfd32df110cf,0x5e32df932df3c12d,0x33dd1df10ab1df01,0xf9bdc1df015832df,0xdf502df137f40d1d,0x2dfa32dfe22dfd12,0x181aa1df12188f3,0x1777114114cb1df0,0x11888142f042df1b,0x8bf1df0b1115e1df,0xfe12df012df602df,0x10b8188b32df522d,0x88f32df]) (by decide +kernel)
def n35_d8_4 := Packed.states xRoots6 wBank 10 32 [0x79387f1887f13c7f,0x7f288ff280ff278f,0x38be0200e2fa521,0x40917c0b81c5f00e,0x300e2fc0b038bf03,0x70225f81c0217e0,0x40e034bf0940e2fc,0x781c0297e0801c5f,0x3f0201e2f802038a,0xfa140105e850041,0x50bd020142fc28,0x603f8283e8283f81,0x20072dc0801cbf1,0x598fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_4 : LevelN true n35_T 8 n35_d8_4 := n35_g8 (decHints n35_P 907 [0x665514b61655561,0x3646649779142df0,0x2df1e636242df4e6,0xa7ba1e63442df334,0x77a9662ca542df22,0xdfaa4a642df499a7,0x50501060030f742,0x5606200842df005,0xa000400497791e05,0x9001d7b0942df020,0xe650513e04004977,0x79a66551a42df622,0x45466113e6466497,0xf515666266b42df5,0x1e6797966060c42d,0x669779600a11626a,0xf360011671f1e611,0xdf6688a65566d42d,0x2df052dff42dfe42,0x242dfa505a51e615,0x866a55a3360062ca,0xdffb352dfa252df8,0x16a30f552dffb452,0x52df545544664001,0x155163fb752dffb6,0xdf655631e68866a6,0x400116d4f6688852,0xb52dfa52df952df4,0xf6a6a5c5c66c52df,0x52df5b46f342df81,0xb5c46f336e52dfad,0xc5c352dfe42df5c5,0xf52df952df652df5,0xf062df3f52df338b,0xfb1e35b262df162d,0x33fbfb1e36300a33,0xfb33a363fbf42df3,0x333362df2e3a52df,0x2df38338b53462df,0x3762df662df36356,0x6962dfa862dfa060,0x92febeb335bf52df,0x1cf39c8bb0f442df,0x52dfeb8bebb0f9c3,0xf752dfebeb452df0,0xa62df33f52dfb52d,0xfd62dfc62dfb62df,0x366328bf62dfe62d,0x2e3072df5b2e363a,0xb152df333fb333fb,0x2df333c52dffb33f,0x626a663172df33a6,0xa3272dfb62df3636,0x2df666372df6aa66,0xa60472dfc62df36,0x2df062dfa663cf60,0x4cf6033a6060a3d6,0x472dfe62df162df6,0xf81626a2f88572df,0x6771b4664600742d,0x66552df6888165cf,0x2df762df262df7d6,0x572df680b172dff6,0x10060672df051088,0xf1fc772df114e011,0xdf0b6872df43f195,0x161fc772df111972,0x2e10b10b1a72df16,0x2df11b72df16195f,0x1222e1d72df0b6c7,0xd42df6164d1df122,0x10b1a72df1e72df1,0xe20b3e266221e10b,0x2df6f72df12210b1,0x220b16616260b608,0xb11282df182df10b,0x143f02120b382df0,0x1772df2af11772df,0x82df16161112af12,0x82df162e10b10b14,0x682df111db203e15,0x77976f00a782df55,0xcf14982df882df49,0x82df66a82dfb2f16,0xdfd2fd82dfc82dfb,0x82df10bfcfc0be82,0x92df192df1092dff,0x1b2f6cf1fc392df2,0x92df592df66492df,0xfc0bb9fd2fd82df6,0x1892df792df10bfc,0x482df1992df16161,0xf6a92df1e10b10b1,0x616650df60b6b92d,0xc92df10bfcfc0b16,0x1f92dfe92dfd92df,0x5501fc0b0a2df0b1,0x9655a11626682df1,0xb61a2df114664977,0x482dfa72df004e60,0x11161a5e1a516b1a,0x14041110061051df,0xa2df156511982df2,0x1179791146b412]) (by decide +kernel)
def n35_d8_5 := Packed.states xRoots6 wBank 10 32 [0x2dc16020bf2607f,0x105f82c0417c0b01,0x20bf020322fc060,0x217e060105f816,0x14082fc08044bf02,0x8105f8100697e1,0x410020bf020182fc,0x38100297e080105b,0x37008082bc08014b,0x17c0b00e5f02c0f1,0x22f816048bf05c16,0x645f82c0317e0b02,0x44bf0580b2fc160,0x61c8fe0b0725f82c,0x25058bf059072f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_5 : LevelN true n35_T 8 n35_d8_5 := n35_g8 (decHints n35_P 433 [0x2df3a2df11221100,0x11197796b165514a,0xdfe72df110061a5f,0x66a2dfa05a2df992,0x16aa17a2dfa11100,0xdf0a582dfb72df1e,0xaa2df009a2df08a2,0x13e0ca2df0ba2df0,0x56fa82df2682df13,0xda2df15d1df71f15,0x20bfa2df1ea2df12,0xcc82df2a121b82df,0x42df6d1df10b2df5,0x3af1b2df3d82df2e,0x2b2df1f42df7d1df,0x2df0b64b2df3b2df,0x2007b2df6b2df15b,0x2df8d1dfd1febd2f,0xf218b2df1276f105,0xf152df9d1df3e82d,0x2df121f82df29b2d,0xfcb2df1bb2df11ab,0xb2df1092df21982d,0xa551a92dff72df3d,0xf1eb2dfb5f1a2df5,0xdf3b2dffb2dfad1d,0xdf002c0b0c2df9b2,0x2df182dfb92df082,0xf111001c2df06bc9,0x6b14461d92df192d,0x411c2df2e161c5f1,0xfe92df282df0046b,0x2c2df1c2df042a2d,0x11c2df011041414,0x61f92df292df1110,0xdb2df1614af14114,0xf21100113c2df10b,0xa2df392df11382d,0x1b77141146b16881,0xf110b11001615af1,0x100b13c2df12c2d,0xdf00506b0a6e0150,0x6c2df05c2df04c2,0xdf08c2df07c2df3e,0x44040400012e09c2,0x6ac2dfa06ba00040,0x2df0bc2df0a06b00,0xf00441e0dc2df0cc,0xdfa5fc2df300ec2d,0x2d2df1d2df0020d2,0x2df4d2df53d2df6c,0xf37d2df6d2df5b5d,0xd2df8d2df0024c2d,0xc2dfaa2dfaaa1a19,0x2df00bc2df7c2df4,0x9bb002bad2df55ec,0x4cd2dfbd2df4977,0xd2dfdd2df66f66f0,0xdf0066f66ffd2dfe,0x31e2df2dd2df30e2,0x202e2df]) (by decide +kernel)
def n35_d8_6 := Packed.states xRoots6 wBank 10 32 [0x7058012fc16034bf,0x265d8263f82c0997,0x59062ec131ec160,0x43fca63f82c0c97e,0x41e2fc02058af2e,0x3f8763f8760f17e7,0xbf9507f2f07f2ec,0x717c0383c5b80e0f,0x122f817078be01c1,0x3c5f80c0f17e0f0,0x1078bf02c1e2fc32,0x3c0697e1283c5f82,0x401e2dc01078bf0,0x103c5783c0296e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_6 : LevelN true n35_T 8 n35_d8_6 := n35_g8 (decHints n35_P 583 [0x2df00cd2df3e2df0,0x4bc5e2df2ed2df4e,0x2df6c7e2df66e2df,0x6c8e2df55c2df5f2,0x7b7b23fa57b57b00,0x8c2df5c2dfba2dfa,0x9e2df2ec2dfcc2df,0x3d2df7b7bfc2df2,0x7b777ae2df950050,0xdf4ce2dfbe2df499,0xe2df7b02e7b00f22,0xf0a000a7bee2df0d,0x2df008d2df006c2d,0xb001dfe2df507b0e,0xef0dfa80f4e01d07,0x2df6a2dfa7ba23fa,0xb1da7b6c2dfa00ca,0x2dfac2df9c2dfa07,0x2df1f2df0f2df0dc,0xdf005d2df3f2df2f,0xe2df07b1d1d7b7d2,0x7b00f22df05e2df1,0x1d7b1d4f2df1d7b,0x1d07b06f2df5f2df,0xb01d7b7f2df1d3e0,0xd2df000a00061d07,0xdf3e087b08003009,0x6b015de2df600ce2,0xf09f2df2008f2df0,0x79791e050505af2d,0xf020cd2df46b0400,0x97794004055ce2d,0xdf006e2df00a010,0x6b000100bf2df006,0xee2df200fd2df000,0x442e0808087f2df0,0xc00771b4bf2df000,0x2672df250df006,0xf2df672df11db121,0x2df00ef2dfdf2dfc,0x9bb002b003df55ff,0x4203df103df4977,0x503df403df303df0,0x3df6115151250df,0x703df266ff2df666,0x466497795005006,0x803df04140101e60,0x5650060203df20,0x7900903df00b0404,0x50a03df020100079,0x5a2df1e097790065,0x3e100117a2dfa101,0xf2df09a2dfb03df0,0x2df5e0100603df0c,0x12e010440060df,0xdf00101004040410,0x32e040040060ef2,0x3df0703df5ff2df,0xbe03df1d03df20c,0xf020004d2df6d2df,0x203df013df0f03d,0x7b113df4803df00,0x303df0100b213df5,0x11e044004400460,0x460403df0100017e,0x13df00b113df0004,0x880503df02010003,0x4400903df004006,0x313df4e01001b77,0xb]) (by decide +kernel)
def n35_d8_7 := Packed.states xRoots6 wBank 10 32 [0x7104072fe5501cbf,0x363f8b60397e208f,0x1fc5d1fc5d01cbf1,0x40397e038245f8fc,0x2c072fc070c8bf01,0x38085f8180397e0,0x42501cbf01c112fc,0x78020397e0381a5f,0x3f01c192fc07060b,0x15e0380a5f820039,0x62fc170489f00807,0x165f82e1917e0b80,0x10bf05c0c2fc170,0x72b0fe0b8225f82e,0x5c012f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_7 : LevelN true n35_T 8 n35_d8_7 := n35_g8 (decHints n35_P 438 [0xfaa2a33fae40df2a,0x5413dfaa10a1a033,0x79940df001513df5,0xaa4713df613df497,0xfa13df913df813df,0xa5e40dfc13dfb13d,0x22413df50a5a02ca,0x97792c551aad13df,0xdfaa4f13dfe13df4,0xf2c2c123df2c023,0x30f323df223df2c3,0xd1df6afa6f4a6b10,0x4046ba0101252dfc,0xdf2713df2423df6b,0x23df6b5f13df5523,0x6b79796b6b4146b6,0xdf55a723df22a00a,0xa41f6ba977911823,0x6b6b0101add1df,0xc023df5413df33a1,0xaa2923df2ed1dfaa,0x122a4cb23dfa23df,0xc23dfa5c5c813df2,0x332b1f352dffd1df,0xffb0e1dfd5f7b2df,0xcf23dfe23dfad23d,0xf133df6b033df4c2,0x5febeb2a0f001b2d,0x40df2452df1e1dfe,0x3913df2233dfaa19,0xdf2333dffb2e1df3,0xdf22f433df22aa13,0xa713df633dfaa533,0xb13df2833df733df,0xf123df5155a3332f,0x3df3e1df933dfaf5,0x33df333dfe23dfa3,0xf56f13df6a0064cb,0x146b0114e1df223d,0xc33df04623df1004,0x42dfc13df2279f00,0x46b6b411323df887,0xe1df7afb6f1b771b,0xfd33df0101552df5,0x44c6bc33df6be33d,0x1dfa1441a61a151e,0xdf1a5f33df1a316e,0x7e1df1a12a10b043,0x8af5c5c1aa1652df,0x3dfc1f2a1fb8e1df,0x43df0b336243df14,0x10a1e0a01443df43,0xaf2752df9e1dfe1f,0xae1df12a11aebeb0,0x111414133543dffb,0x79643df0016551ab,0xdf1a9af1e1411497,0x3df143df743dfbe1,0xdf1aa10b843df354,0x5943]) (by decide +kernel)
def n35_d8_8 := Packed.states xRoots6 wBank 10 32 [0x21fc931fc17060bf,0x7f2c0245fcae3fa0,0x1647f1dc7f1dc122,0x45f97a3f97a0917f,0x18122fc441fc4404,0x58245f8640917e0,0x404048bf030122fc,0x78020917e088245f,0x7f0181a2fc18048b,0xc0d97e870fe868,0x21fc1c1fc06070bf,0x7e138fe0304e5fcb,0x186a2fd041fcb71,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_8 : LevelN true n35_T 8 n35_d8_8 := n35_g8 (decHints n35_P 592 [0x454510a04a43df00,0x6f33df1b43df2111,0x177719c43df00161,0x10b66943df511599,0x400414161061df2e,0xdf1d43df21211001,0x497796b156511e43,0x3df02014401e1411,0x40049779006550f4,0x3dfab41ab111e010,0xab4112153df0b605,0x55253df1e1db4241,0x53df00453df353df,0x653df4abab497795,0xf1154541eab753df,0x853df11266253d,0x12e60b566597796,0x3df06b404014006b,0x5b53df200a53df95,0x400497791e050,0x1df261df9bf14011,0x6b46b4004852dfce,0x2c53df2453df0101,0x5853dfe53dfd53df,0xb6b49779115f53df,0xdf253df1311e6b46,0xdf1de1dfd4f153d1,0x263df1163df21063,0x5c453df1363df10b,0x952dfee1df1463df,0x1d53df03653df2,0xffe1df361df563df,0xf763df663df1a52d,0x3df4963df0b6863d,0x753df201b63df0a6,0xdf0f1df461df00eb,0x53df321c63df1b52,0xf1df1d63dfe53df9,0x3df13e63dfc52df1,0x3df561df853df1f6,0x3df173df2f1df107,0xf00b273dfe63df76,0xdf9d4b4b0001373d,0x333a34b333138473,0x3df2535222e31525,0x673df34977930057,0x5515125113773df4,0x1149779873df0016,0x2e16973df1161314,0xa73df8b04b3391f6,0xc2f3a1a1338b73df,0xdf8bc73df5b3f1df,0x777e73df9335bd73,0x3346bff73df4995b,0xb383df283df183df,0x83df0a00483df015,0x2000300bb505035,0x400497792e05052,0x10a030683df5b5b0,0x40049779008b05b0,0x525bb0513a17e030,0x3783df497795b325,0x883df2e34f1df334,0x54533a13135f1df3,0xc030983df5252334,0xa83df6431c797931,0x33]) (by decide +kernel)
def n35_d8_9 := Packed.states xRoots6 wBank 10 32 [0x42fc0b018bf1a87f,0x1a5f84a0317a0300,0x18bb0180d2f4060,0x317e030325d802,0x8062bc06014bf04,0x1b8fe1b0fc1b0fe0,0x4791fe5b1fc371f8,0x101a5e97c3f87c37,0x32014bf040322fc3,0x165f97e01064578,0x62fc2d1fc2d02cbf,0x162117e2f0fe058b,0x2c042f40b010bf0,0x160e17e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_9 : LevelN true n35_T 8 n35_d8_9 := n35_g8 (decHints n35_P 777 [0x6bfdcb83df661aa1,0x1df339779c83df00,0xf1df81f31c1cbc6f,0xa73df5335055b37,0xf292f3683df55b55,0xdf113038f1df761d,0x83df6644002239f1,0x1c21c52251c3223d,0x2243a83df54551c2,0x2e83df55bc455542,0x340022bcaf1df112,0xf0e1c22bcf83df43,0x973df40f1c1c093d,0x55193df56f861df3,0xdf23003202293df2,0xd83df332493df393,0x888593df855f83df,0xf893df793df693df,0xf3d1df8a93df993d,0x3df622642424b93d,0x55115588c93df79,0x183df80e1c43340,0x3df893df300d93df,0xf5793df0306bf5e9,0xf993df093df0283d,0xdfa2f1773df1f93d,0xf00383df82888bf1,0x1b771b41c1c4883d,0xc88a93df1c1c2888,0x88f93df1c80a3df1,0xea2df4b3b3b4b3e2,0xeaf3b223bad03dfa,0x4bdb551eaf163dfa,0x9779a001a3df4b55,0xb223a3df42a3dfa4,0x4a3df4b3b3b4b223,0xeaf3b223ba5a3dfa,0xe23b3b2eaf6a3dfa,0x4b3b4b1e23b223b2,0x223b3b4b3b4b2e3b,0xf8a3df7a3dfeaf3b,0x11223b9a3df23bea,0xa3df0016551db551,0x161212141149779a,0xb1a23df10d2df16,0x612122e1621e10b1,0xb1ca3df1ba3df161,0xb3e266221e10b10,0xdf1da3df22210b22,0x16260b6340df6340,0xfea3df10b220b166,0x20b0b3df0b11fa3d,0x8b005052b20a0011,0x497791e05058b0,0xb1e25052ba1a1004,0xb3df49779225b555,0x3b3df5b5b42b3df1,0x1e82e25b3df4b3df,0xfe03df2d2dffa2df,0xdf043dfec1e7b23d,0xe21e81e21e8ec263,0xdf6b3dfec1e79e81,0xe2a1a1721e7ec7b3,0xc51c5dcbcdc54541,0xb3df09b3df8b3dfd,0x9297ab3df792dc02,0x3df1221225566227,0x3dfdc4422001c2da,0xea3df7a3df2dcbb,0xf002cc6b3df3b3df,0xa3df02b3df02cb3d,0xb3df4b3df0fa3df8,0xdfbb3df48b3df9b7,0x29a3df3a3df21db3,0xdf00282880b3df12,0xb277721b42dc45b3,0xfdcdc28882eb3df1,0xdfedc82dfa88db3d,0xfdf1dfafb3df1fb3,0xf1c3df10c3dfd52d,0xdfaaaabf5b5c2c3d,0x463dfaa0b2dfaef1,0xc3df3c3df10266f,0xa55a55c3df4c3dfa,0x46c3dfa497792002,0xa450df8c3df7c3df,0x2dfff1df9c3df15c,0x6551250df12011e5,0x1df1411497792001,0x3df4e1c23df16196,0xa0f9c3dfa531df81,0xf0c3df0052b02022,0x30dfe30df002dfa0,0xfac3df4e02f52dfe,0xc3df55b102df1c3d,0x3d73df5b2cc3df3b]) (by decide +kernel)
def n35_d8_10 := Packed.states xRoots6 wBank 10 32 [0x32fc471fc0b11cbf,0x162a97e360fe3601,0x2fc0c02cbd1547f0,0x5f8020597e0581a,0x2cbf02c192fc0b06,0x297e080165b8200,0xb2bc0b014b702c,0x20fe268fc268fe01,0x3f0300d2f4341f83,0x16e060025b818009,0x70ac7b0ac7f03018,0x483f88a378180c97,0x2fc02030af0905f0,0x26008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_10 : LevelN true n35_T 8 n35_d8_10 := n35_g8 (decHints n35_P 855 [0x5501aa135bd73df5,0x77925525bd73df5b,0x3df4ec3dfdc3df49,0xf5b5bfc3df335ba7,0xdf2d3df1d3df0d3d,0xdf44d3df2b05b3d3,0xdf2b00a1a122b5d3,0xdf57d3df4042b6d3,0xbb42b8d3df2b5ec3,0x4d3df2b79792b2b4,0x12b4d3df09d3df04,0xfad3df556bf001aa,0xb4d3df9779bbbd3d,0xb1f3c3df2b2b002,0xe0dd3df0cd3df020,0x9d3dfed3df4042b9,0xc3dffd3df46d3df0,0x55b5b202df0e3df7,0xfbc3df23fc3df525,0x66bf2e3df3321e3d,0xdf55b302df6ec3df,0x2df113e3df0bb0d3,0x62df230df230df40,0xf441d3df183df000,0xe3df0e2b22bb4e3d,0x48d3df004bb42b3,0x42b45e3df2b3e3df,0xf112b3e3df022042,0xf00162df5c5c502d,0xb5d3df42d3df283d,0x2ba20dffd3df2b42,0x18c3df12b2b6e3df,0x62df5b5b602df79f,0x23d3df88383df002,0x21b771b42b2b4bb,0x3df2b5e3df2b2b20,0x1db1122110022b6e,0x411497796b001655,0x16161b61df211211,0x1100b10b1d23df00,0x161b61df21222e10,0xb10b1d23df0016,0xb220b20022662011,0x8e3df07e3df22200,0x200b06606260b600,0x20b9e3df0b3e0,0x6bae3df55a122db,0xe24abe3df4977910,0x2b2dfa33802df1,0xe3df0663dfa01e2a,0xf00ade3df33a2e2c,0x20aee3df01e22b2d,0xfe3df02202e2002e,0x200f3df301e2300,0x3df0221f3df23e02,0x2df020bb00c1f2f,0x7e3df01362df339,0x3df04f3df03f3df0,0xbaaf30040446e05f,0x23df3b2df3a02dff,0xdf8b3fe3df8e3dfe,0xf3df85293df026f3,0xdfbaf2e38f3df0c7,0xe3b02df3af3df9f3,0xdf4e3763df143df7,0x533bf3df38b003f3,0xdf3dfcf3df2e3535,0x5503030003ef3df,0x1e03001e3e61df35,0xa13100ff3df6e055,0x2525462df33c02df,0x7795005004f3df3e,0x293df4004df349,0x4df0104df301e23,0x404df33304df2e22,0x1e2f23df004b2df,0x2e20863df243df,0x3df05f3df22202e2,0x504df301e230029,0xb022604df23e0202,0xff61df3600004dff,0x4df00f3df63d02d,0xe7804df4704df851,0x3e02df1e2777200f,0x3df005b2df562df3,0xe20963df343df003,0x3007f3df02202002,0x40a012e0704df30,0x4004055004df4bb,0xf443df0009770799,0xcf3df0220020a63d,0x4df023e0804df300,0x4df0a04df020290,0x2e030c04df02020b,0x2df1e20d04df2022,0x6b2df662df33f0,0x3df3e2007e2133df,0x23ff3df00df3df8f,0x33012dfcaf20202e,0xdf009e3df01762df,0xbb00021f3df0ce3,0xdf0204df0ef3df00,0x442e080808604,0x7e04df1b04904df,0x2df471df10020077,0xebeba0f2862df21]) (by decide +kernel)
def n35_d8_11 := Packed.states xRoots6 wBank 10 32 [0x1fc68010bf1307f,0x7e178fe178085f8d,0x44042f4c51fcc21,0x20201a5f84a0217a,0x7c01010bf0100d2f,0x5b8200216e020325,0x7f008042bc04014,0x50fe408fe850fe2e,0x1044b7004112fc5,0x220c16e088305f8,0x7040112fc11064bf,0x7e01022578220297,0x94012fc7a1fd0b1,0x4a0c17e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_11 : LevelN true n35_T 8 n35_d8_11 := n35_g8 (decHints n35_P 740 [0xdf00a312dfac6f00,0x1a55f04dfa12e40,0xf4014dfa497796b0,0xd2f200a150df114d,0x962df412dfe2feb,0x16551fcfc112110,0xdf111411497796b0,0xcf30053e10061171,0x8b512df214df06fa,0xa1a1271df32314df,0x3df58b55b8b612df,0x514df414df338b68,0xb777614df9500500,0x4814df714df4998,0xb14dfa14df914df0,0x2b40c14df001a08b,0xf0404005814df504,0x797900d14df0f40d,0x14df5502b010a000,0xdd3df24e0977900e,0x12df00022f14df00,0x4df012e0a62df337,0x33812df2b0440041,0x22e0024df2b62df,0xdf124df042b40200,0x404224df2204c14,0x424df000af324df4,0x400514df010020,0xc30dfc30df912df4,0x300524df1e0c62df,0xdf624dff2f04f350,0x4df602724df8ba12,0x3f67f50824df081,0x4df02b0108bb12df,0xaf77f44004400491,0xf20dff20dfc12dfd,0x27e021e0d62df,0x7f4040a14df02b01,0x2dfebebd12df16f8,0xf524df0224df00e6,0x4df000924df0920d,0xb14df8802b01011,0x7704400d14df0040,0xbe12dfb71df52f1b,0xdf4e0200f62df8b8,0x2a8b2df332e20924,0x24dfdb201d63dfa2,0xa49779a0076fa55a,0x24dff14df24b24df,0x51db021112d24dfc,0x149779940df00165,0x10b1233df1161241,0x250253022dfa132e,0x24df3497793555b2,0x4df3223f24df224e,0xf33122df2134df03,0x4bb20202a1a1072d,0xdf334df234dfbb40,0x34dfbb5e24df5434,0xb7979bbbb42b4bb5,0xdf55b5523c24df2b,0x9b2df3222dffbf24,0x34df3634df2333df,0x5335554e3834df27,0xf934df2e3234df35,0x3df3e3322df3a34d,0x3b34df333e63df54,0x4df3c34df3834df3,0x3335b834df05b3d3,0x3334df55003834df,0xf623f34dfe34df3e,0x2df034df5fb6e24d,0x4bb02b2be34df342,0xdf04534df2b0042b,0x8820012d24df1044,0x1b4bbbb42b2134df,0x172df33522df1b77,0xbbf34dfd34df0202,0x1db441112bb044df,0x49779144df001655,0xb1533df11612411,0x55a114442db221e1,0x779344df00a244df,0x2df3321214abab49,0xf024df2abab22abb,0xdf33722df2ab444d,0xf3d83df544df2444,0x44df22744df2644d,0xdf02000335944df8,0x300a44]) (by decide +kernel)
def n35_d8_12 := Packed.states xRoots6 wBank 10 32 [0x79707f2e47f2e07f,0x7e1981a5f81a6197,0x34bf0347f2fc331,0x6068d45f9323f932,0x54bf1ac7f1ac0d2f,0x2a0fe2a01a5f81a2,0x431034bf034c52fc,0x697e0081a5f8623f,0x2fc050349f0600,0x5c3f85c0097e009,0x22fc261fc01098bf,0x25f8020e17e008c,0x247f004092fc590,0x26317e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_12 : LevelN true n35_T 8 n35_d8_12 := n35_g8 (decHints n35_P 639 [0xe245453822dfa131,0xc359779300744df1,0x21c1c3223944df51,0xa1a1272df33922df,0x22b200240042b42b,0x9bb25b44df5744df,0xa01e2b42b2b4977,0xc44df5502b4401,0xbab1e02040049779,0xdf00fe44dfd44dfa,0x190df1af44df1f44,0xb154df2bc054df14,0xab22dfa1090df1aa,0x254dfa4112440e8c,0x454dfa55a5354df,0xdf4224977a799aa0,0xc8c554df324df2f3,0xf18c654dfa85f118,0x655141241e14654d,0x41149779754df001,0xbc3651e161c71df1,0xf24bcb83df5b83df,0x54a1a12854dfe83d,0x1cb83dfbca83df54,0x4df9a54df00954df,0x522599740df777b5,0xc54df6d3df001edc,0x400bb0c54dfbd3df,0xdf024e54df2d54df,0x4040ed3dfa001733,0x505064df0f54dfbb,0x707992e0640df000,0xf2b2b00420004097,0xbd3df0164df0c14d,0xdf24424df40164df,0xdfd30dfc22df264,0x3e2dfa1a1372dfd3,0xdfbb4bb4004833df,0x5954df0124df09d3,0x564df464df5364df,0xbbbb497792bbd3df,0xf1ebb540df540df4,0x64df664df6bf554d,0x464dff54df954df7,0x3df864df2bcd22df,0x4df2964df3f3dff8,0xf00c64dfb64df0a6,0x4df04d64df00564d,0xd54df4420202e6,0xf4402207c7c264df,0xf820dfe22dfc4fd6,0xdfdb2df472df820d,0x3dfbb3df093df113,0xdf524df0224df0fd,0x4dff64dfe64dfa64,0x8174df2c1a2dfa07,0x1df0b374df1274df,0x4df032dfa274dfe7,0x4df1934df9f3df47,0xbaae6f5f22df7b57,0x73dfaaeb2dfaa0e7,0xfb0e3df2a2674df0,0xb5051da7bfb624df,0x774dfa4977950057,0x1df507b37b874df4,0x4df132df974df1f7,0x74dfa34dfaf3dfa7,0x550c74df121110bb,0xaf14114977950056,0x193df11933df161f,0x8d74df6123df2e16,0xf230fe74df974dfa,0x84df8f74df3fc3d,0x1df35b184dfc73df,0xdf2084df3232df18,0x93df2284df8b3393,0x81df64f535025352,0x332dfa74df474df3,0x93df384dfc73df8b,0xdf18b484dfb34df4,0xc73df1684dfaa584,0x9558b00358b5505b,0xf4764df784df4977,0xdf281df34e0df373,0x8bebeb432df8b481,0xebeba33dffb2df8b,0xdf8b8b173df743df,0xf544df634df33bc3,0xdf984df884df864d,0xbc84dfb84df8ba84,0xf28d84df5bf24df5,0x2e84df384d]) (by decide +kernel)
def n35_d8_13 := Packed.states xRoots6 wBank 10 32 [0x7028012bc01060bb,0x103f8900097e050d,0x2fc491fc01124bf1,0x25f8200096e08002,0x4af004052dc0101,0x4b0fe4b0305f8040,0xbf2687f268182fc,0xfe200305fcba0c,0x192ed1c1fc9c1fc4,0xa5b8200c16e0c0,0x73007f008182bc18,0x3c5f8323517e5a0f,0x64492fe5f1fc199,0x1300fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_13 : LevelN true n35_T 8 n35_d8_13 := n35_g8 (decHints n35_P 732 [0x2e5094df0f84df0,0x2e08194df55834df,0xdf374df581df68f8,0x2dfe74dfb74df574,0x4df284df184df853,0x3df8593dfe84df48,0x92e8194dfc34dfbf,0x88ec394df294dfec,0x594df494df8194df,0xdff6f794df694df,0x2df8681df101df7e,0xf7e2df0c2df1e863,0xdfec1e7b33df213d,0x3df1e8ec273df843,0x34df724df6f3df1e,0x964df644dfec1e77,0x94df894dfecde8ec,0x4df07a94df1e7ec9,0xf4b94df0ce20df29,0x2df8694df50cc94d,0xf0d693dfa1a10d73,0xd0c002764df2d94d,0x545e94df0c5050c0,0xdf97f94df790c0c4,0xf604b94df9b79e20,0x4df9b394df080a4d,0x4df226bf1aa10cb9,0xb7772a4df966001a,0xb832df0cb94df999,0xdf9b0c009b793df9,0xf74f3a4df06cc894,0x183df0d932df1126,0x330d893df884df,0x556644e20df494df,0x4559b3a4df9b0c0c,0x4e94df9b994df05,0x5554334a4df3a4df,0xf78f0c3a4df05504,0x3df9ba32df11881d,0xc9b993df984df28,0xf49b594df00a64df,0x5a4df0c9b40cc94d,0x874df10bf84f9b9b,0x83df8b32df742df1,0xdf8a93df2a84df23,0xc0c48880d34dfef3,0xa4df777694df1b40,0xa4df80887a4df1b6,0x4df0c4a4df0c0c88,0xca890df00100885a,0x552ca229a4df00a2,0xa4dfa497796b551a,0x4df00a30fba4df4a,0x6551ca4df12100f8,0xdf1411497796b551,0x3e16f84df0061b81,0x5094df0023505b00,0x5b5c5c5ba1a103,0xbb35555b2b5b555b,0x4c64dfda4df49779,0xb5b094df30035b5b,0xb4dffa4dfea4df5,0x1a00a43df5b1b4df,0xc64df20d64df00,0x9b54540059b509b,0xa0007979002b4df,0x79000c03b4df0201,0x550600404041e097,0xf0400455ea4df010,0xfa4df0108000e34d,0x305455440040c0,0x1000505035e0550,0xe64df0449b00b4df,0x4df0004b4df09b00,0x88801b4df02010ba,0xb77044002b4df004,0xdf2e01e80f34df01,0xf666161a666884b4,0xdf45154466265b4d,0xdf455497796006b4,0x1166fb824dffb2e3,0xf00145547b4df121,0x1bf1455497798b4d,0x3dc2116b93df1161,0xb4df1c69b4df1c66,0x541c1e616166bc8a,0x549779bb4df00645,0x60d8cb4df003e645,0x406200db4df60016,0x455497791e0545]) (by decide +kernel)
def n35_d8_14 := Packed.states xRoots6 wBank 10 29 [0x52fd0f1fc19470bf,0x204b97e5a8fe0816,0x1fc1031cbf25c7f0,0x4117e084c25f98e,0x7c100149f2087f04,0x3f17f310fe029305,0x405154bf98c7f014,0x497e590fe02a305f,0x20148f9907f0144,0x43a95e010e8578,0x70091a2bc02464af,0x5e01190578043e15,0x91b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_14 : LevelN true n35_T 8 n35_d8_14 := n35_g8 (decHints n35_P 683 [0xdf616166609b0c9b,0x40546eb4df266c93,0x5497799b60606546,0xf1212e06b411e645,0x7796b4416551fb4d,0xb100612bf141149,0xc4df22a2e01141e1,0x4446b6b1c4df55a0,0xacbf46b6b4977911,0xa330df0101ad32df,0xc4df000bb42b1e6b,0xdf55d93df00a1a12,0x2b49779bb442b3c4,0x2b2c4df0e2b0042b,0x4df40c0002b2b42b,0x32dfa1a10005cc4c,0xf25c4df2d93df0de,0x4df95445000de93d,0xb0c599e20df7776c,0x41e0c0de20df0059,0xf03e3df01c2df51e,0x7c04403a4df02c4d,0xdf6b8c4df7c4df6b,0x106b9c4df0002a2,0xbc4df0020ac4df2e,0x44005505cc4df,0x3df1100400497794,0xf02010dc4df00062,0x977940046550ec4d,0x8d3dfbbbb3e04004,0x34df2b2bfc4df000,0x88f01a00d4df0005,0x1d4df5502b0f81df,0x53e0400497794004,0xe94df9b2d4df6,0x4d4df2001a03d4df,0x5005977945549b00,0xf0dc4df09c4df3e0,0x3d4df00d4df0fc4d,0x9053f099b44409b0,0x91df90f72fb90df,0xdf572df9b9bf32df,0xf313df003c2df2c2,0x4df7c7c5d4dfc33d,0xdb3df9b9bf93df6d,0x24df006e3df5e3df,0xf7c7c7d4df044df9,0x5a4df4a4df8d4d,0x7c9b9d4df9b4b4df,0x53f0bd4dfad4df9b,0xdd4df12177cd4df0,0x4994ed4df0016881,0x11d33df1613bf171,0x7715d4df171b1777,0x81b1bfd4df1b21b7,0xf001b0e4df7d1b88,0x91df0b7149941e4d,0x1b1be33df0b7d0b2,0x171b6d4df1b61e71,0x7d881b7771b1b10b,0x71b49942e4df001b,0xdf1b1b71b7771b1b,0x711b0b171b71b7d4,0x3e4df001b7d881b7,0x1b7770e1b71b4994,0xb81b10b171b8d4df,0xa3df1b610df21b0,0x4994610df001b878,0xb87881b888a4df88,0x1b1b10b1889d4df1,0x7d81b71b1b4e4df2,0xb704991b9441b778,0x7bd4df1bad4df1b1,0xdf020100b071b077,0x99904777d8805e4,0xcd4df1e01b77044,0x70777]) (by decide +kernel)
def n35_d8 : List (List Nat) := (((n35_d8_0 ++ (n35_d8_1 ++ n35_d8_2)) ++ ((n35_d8_3 ++ n35_d8_4) ++ (n35_d8_5 ++ n35_d8_6))) ++ (((n35_d8_7 ++ n35_d8_8) ++ (n35_d8_9 ++ n35_d8_10)) ++ ((n35_d8_11 ++ n35_d8_12) ++ (n35_d8_13 ++ n35_d8_14))))
theorem n35_l8 : LevelN true n35_T 8 n35_d8 := (LevelN_append (LevelN_append (LevelN_append n35_l8_0 (LevelN_append n35_l8_1 n35_l8_2)) (LevelN_append (LevelN_append n35_l8_3 n35_l8_4) (LevelN_append n35_l8_5 n35_l8_6))) (LevelN_append (LevelN_append (LevelN_append n35_l8_7 n35_l8_8) (LevelN_append n35_l8_9 n35_l8_10)) (LevelN_append (LevelN_append n35_l8_11 n35_l8_12) (LevelN_append n35_l8_13 n35_l8_14))))
def n35_x8 := toC16 n35_d8
set_option maxHeartbeats 0 in
theorem n35_len8 : 477 = n35_d8.length := by decide +kernel
def n35_d9_0 := Packed.states xRoots6 wBank 10 26 [0x70c07f03c7f0547f,0x7e070fe000fe018f,0x1fc1e1fc161fc081,0x43f8243f82e3f80e,0x307f02c7f0c87f01,0x128fe088fe020fe0,0x4181fc011fc0d1fc,0x780a3f8203f8323f,0x86]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l9_0 : LevelN true n35_T 9 n35_d9_0 := levelStep_fast (nl := 477) (nx := n35_x8) (decHints n35_P 2404 [0x5156ac1db4d3d221,0xd0f19dc0f6d140f6,0x190b7170b91ad02f,0x212e0f2415d1bd14,0x40df1340df614d3d,0x112fcd101ff0f163,0xd1ed1dd1120b10b2,0x220b250f211f266f,0xf121f00f60f210b,0x16650df60b631f67,0xb360df360df0b166,0xb80f0b1120f10f10,0xdb3e2e0f21360df0,0xf96fa33680df63f2,0x22fa8c1e2a41faa6,0xbfb6f8e232f8e28c,0x222abf2225522529,0xdf72272991e2c6f,0x42190df222429209,0x6f38c1e23bbf3d6f,0x8cf6f73f8c1e28ce,0x60df21222790df22,0x890df65156212223,0x91cbf221990df221,0xb90df14190b7170b,0x83f12dbf1e214121,0xb107f1ebf193f616,0x20b2e26621e10b10,0xf617f1a3f22210b2,0x220b16616260b6b3,0xf0b115a0df27f10b,0xdf4d3d222120bfb,0xf0cf54b54b51fa36,0xc3fa2cf1cf42fa37,0xb7db7db9db4cf3cf,0xbd3fa6cf5cf4ab9d,0x7cf2dbf2224d3d4a,0xdfa5b0df8cfa1e4b,0x7faab3edb9cfa6b0,0xb2acfabab0dfe3f4,0x267f04f57f2f3f24,0x4b87f277f2ab1edb,0x14f4bab1edb4b52f,0xaba7f97fab1edb4b,0xc15550edbb7fdbdb,0x2f5dcfccf212bcfa,0x24f1ecfd7fc7f156,0x1d0df8980d0dffcf,0xdf141991e82d0df8,0xdf63f14134f13d0,0x162f3e57cf83f168,0x88d0df44f1f7fe7f,0x18f5154f108f113e,0xdfed0df38f28f1e5,0x148f0e0df11e8fd0,0x8564f2e585e558f5,0x8815e0df4e0df11e,0xa2651fa55588868f,0x74fa562f57e0df62,0x98be0df684fa78f6,0x88f6ce0df64692e8,0x62f5a93f696fa646,0x8fe0dfa6a72f62e5,0xe561f0df694f663e,0x4f0df3f0df2f0df1,0xe56b8fa8f61e898f,0x4f886c8fa4f61e89,0x6d1f50df61f1888b,0x21ef0df2d8fcf0df,0x1df101df001dfc4f,0x301df65156c7f120,0xb7170b914c82f90f,0x4171f1601df14190,0x5b0df8cf1a6ff0f1,0x81fd4f72f616e7f1,0xb182f90f61f192f,0xdfe4f66a2f1e10b1,0xb011dff4fe8fd01,0x105ff8f10b7bf7bf,0x650df60b619f609f,0x10b7bf7bf0b16616,0x811df29f611df15f,0x1f17bf0b25f0b11,0xd4fa7b7bf7faebfa,0xcaa1fa91f092f81f,0x49f39fa01e6ca1f4,0x21df7b7b69f059f,0x79fa0fb1f00121df,0x1e6c2521dfc3f020,0xf7b0035f099f89f0,0x2fb21dfa21df921d,0x5d21df57b84f050b,0xdf00e21df7b01e6c,0x6c2e06c06c91ff50,0xf045f0409076c709,0x106c6cb9f6c040a9,0x2231dfd0f07bf61f,0x5624f055f331df20,0x906c91f0531df650,0x631df04090b7070b,0x6b0df141f140c9f0,0xf65f91f061f16161,0xe9f100b10b1d9f75,0xdf66d31df0c31df1,0xf0b85f00f31dfe31,0x41df00bf50dff50d,0xb600341df0241df1,0xf00b06606650df60,0x541df0f9f000f50d,0xa0f50df0bc1f0b00,0xf2a20af42fa6ca1f,0x52c74fa941df841d,0x82f90f1afa41df5a,0xb94c74c74c94c7bf,0x95fad41dfc41df46,0x9cfa07fa12fcd46b,0xe0dfa2ca8d0df44f,0x5f65fa1fa82f90ff,0x6b2afa6b1e4cd9f7,0xf3afa5f2c2c051df,0xaf6b1e4cc5fb5fd1,0x2cd5f2c6af6b5af4,0xe4c6be5f2c6b1e4c,0xf4c6b6b7aff5f6b1,0x7fa1add16b4c4c8a,0x39fa194f61608f14,0x1f1e40b10b1ae9f1,0xdf061df669af2e4e,0x1df361df261df161,0xb850df850df0b46,0x1d3fa2a561df11e4,0xdf60b6761df6c2f2,0x656861df11e46850,0x50df850df0b5188f,0x45fa961df11e40b8,0xb913e4a61df195fa,0x1444e1f447190b70,0xbafaaf212b61df5d,0xf1e61df6515634f1,0xdfc9f1caff61df71,0xb7170b91271df171,0x3f122fed14e1f490,0xdf61654f1ab0dfe,0xfc31df159f49f11f,0x44e1f4440b10b12a,0x6fe2f471df66d2f4,0xdf550df0b03ff2f0,0x616f6daf1e40b550,0xdf0b1e46650df60b,0x1df7e40b550df550,0xd71df3c71df3acb7,0x5acf22fd51fe71df,0x31df69fa2f1e518f,0x2f9af1c1e8051dfd,0xfaff71df521e51cd,0x381df281df181df3,0x341c92e898481df3,0x54326f681df581df,0x1e820bf2881df23e,0x1bfb81dfa81df21c,0xbf5e582e5d81df52,0x91dff81df1c1e852,0xdf1e28883bf881c0,0x491df1e2391df291,0x1df222521e5591df,0xf82898791df22269,0x91df242991e8891d,0xdfe4f1e51e242229,0xdc1e8a5fe31df021,0xe525dc471df061df,0x2a91df1e21e81e22,0x1dfb91dfdc1e89e5,0x91df8884bf88dcc9,0x1df0a1dff91df6de,0xf42f3a1df2a1df1a,0xdf5b5b28ff3f2211,0x1df121dfd01df2f0,0xf2b2f1ff1f23aff3,0xf13f36f2be2f161d,0x55b55bfaf6a1df86,0x1f91e28a1df7a1df,0xdf5bf42b927f1f7f,0x81df42bb0f46faa1,0xf36fda1df2225b28,0xf2bea1df22b3e213,0x5b5b25b0b1df5b56,0xf1f22b1b1df5b2b2,0xdf3b1df23f2b2f1f,0xff1f2b2b5b1df4b1,0x57f2e22bf1f26b1d,0xf00e8f3f0df3338f,0x208b1df27b1df2d1,0xe2ab1df29b1df220,0xdf3e2006f261df01,0xbb1df22207e20da1,0x1df00db1dfcb1df0,0xc1df2fb1df23eb,0xc1df301e25252205,0x9222e0202286f001,0x420902c1df722709,0x4c1df3c1df20204,0xfd0f00225c1df204,0x1dfc3f07c1df6c1d,0xf1f13f36f9c1df8c,0xac1df5058b381df0,0x70786f90220bc1df,0xdc1df0cc1df04092,0x67f04f232f250f40,0x4f4f0df8b8bed0df,0xf0286f86f2b5f00f,0xf28b20bf0f2f361d,0xe2ec1df222013f36,0x1df0d1dffc1df201,0xb8b28b002d1df01d,0x86f0203d1df8b028,0x5d1df04d1df000,0x222086f26d1df86f,0x3e28d1df2227d1df,0x92f1f229d1df2525,0x2ad1df24bb927272,0x8f33fd0df1e24bb2,0x2c5f85fb1f011df9,0xe2bb03f461dfbb1e,0xfbb22bb1e2ec1df7,0xfdd1df3cd1dfbd1d,0xfd1df3bb1e23ed1d,0xe1df0e1dfbb1e2bb,0x2bb222e1df2bbbb1,0xa8f330e0df1e260f,0xe24af141df89ff8f,0x1df2e23e1df21e41,0xfc1df5e2a81df24e,0x35e1df2e421e42e2,0x1df21e41e236e1df,0xf21e41e25222527e,0x23e49e1df2e28e1d,0xdae1df2447292729,0xde1dfce1dfbe1df5,0x444fe1dfee1dfd3f,0xdf5bc5bc26f0f1df,0xb0f3f1df2f1df1f1,0xf6f1df5f1df4f1df,0x928f1df7f1dfdc1d,0xf4249278bf78bf,0xbc48f77fa3f2221f,0x241df99f05fb8fbc,0xdf1e428bf8bf25af,0xfa91df2bc21bfb81,0xf0d1dfbb1df2ea1d,0xdf44424442e21d1d,0xfbc2bcaf1dfbc9f1,0xe428bf8bf21e428b,0xfd6f70f4e4bf1df1,0x1dfc7fcf1df87f17,0x2dfff1dfef1dfdf,0x1e558f574f102df0,0xe86af341df35f09f,0x202df0cdafc2f0c1,0xdf402df2302dffaf,0x5d81df52602df502,0xfdb1dfcb1df56f1e,0xe8cd1dfbd1df2d1d,0x50c9f1df5e1df0c1,0x802df8981e5702df,0xdf40c991e8902df8,0x2dfc02dfb02dfa02,0x7e5702df1e540cd0,0xff02dfe02df0c1e8,0x2df880c112df012d,0xdf312df24f088821,0x12df512df84f0412,0xf202712df381df06,0x5702df5912df812d,0xa12df04092e8981e,0x3fbbf31f40b12df0,0x8d5f0019f1e552fb,0xf1e5016f761df01e,0xdd1df0eb1df00b1d,0xdf6e1df01e8ed1df,0x2dfae5702df50af1,0xdf0d12df001e85c1,0xf6888f12df880e12,0x2df688f6022df634,0x22df2626f222df12,0x522df545422df623,0x722df622df6d02df,0x2e898822df6b12df,0x64f514f6e6f65559,0x1e8e5f6e21df61e5,0xf1b1df1e52bf51e4,0xe8fd1df3d1df1c1d,0x43e5c12df1e51e41,0xf73f10f7e41e82e5,0x4f0d0d4e0df97f27,0x5ff9f00611df15fa,0x2df922df1e41eccf,0xfb22dfc9f045f0a2,0x1df0d0df81dfc22d,0xd1df003b1df23fb9,0x2df1e41ecc0e1df4,0xfdc1df020e22dfd2,0xf02dfe02df2f22d,0xdcc0dcc0dd12df0,0x50132df032df1e4,0xe40cc0cc50db12df,0x90709cc8e4232df1,0xf332df232df447cc,0x95f532df432df071,0x20b0f732df632df0,0x32df932df02832df,0x32df059b50d02dfa,0x490753f7099b444b,0xa0dff6f20f4232df,0xc8f9b9b5e0dfa7f5,0xf541df00811df29f,0xf1e49b53f53f9b7a,0x1dfc91df9b9b091d,0xdf5d1df005b1df4b,0x1e49b53f53f9b1e1,0x112df012df4bf1df,0x9b1e42e9be12df00,0x2e4232df444053f0,0xf80f1e4c32df453f,0xf8868fb7ffbf790d,0xe48afc1fb9f25fb4,0x3bfe32df77d32df1,0xf5c1df6b1df4bf88,0x32df1e42e1df6d1d,0xdf8212df042df77f,0x4878142df1e48f12,0xf77242df4c32df1e,0x999342d]) n35_cfg n35_l8 n35_len8 rfl (by decide +kernel)
def n35_d9 : List (List Nat) := n35_d9_0
theorem n35_l9 : LevelN true n35_T 9 n35_d9 := n35_l9_0
def n35_x9 := toC16 n35_d9
set_option maxHeartbeats 0 in
theorem n35_len9 : 26 = n35_d9.length := by decide +kernel
def n35_d10_0 := Packed.states xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l10_0 : LevelN true n35_T 10 n35_d10_0 := levelStep_fast (nl := 26) (nx := n35_x9) (decHints n35_P 56 [0xc0f556d40fac4d3d,0xbd41e9ad02fd0f9d,0xcd01ff0f55e0f45d,0x1f4fded41e9dd12f,0x560f545959550f51,0x70f99421f00f41e9,0x999]) n35_cfg n35_l9 n35_len9 rfl (by decide +kernel)
def n35_d10 : List (List Nat) := n35_d10_0
theorem n35_l10 : LevelN true n35_T 10 n35_d10 := n35_l10_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 11 := lowSearch n35_B n35_l10 (by decide +kernel)

def raw : Nat := 18410714723956768819
def wit : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n35_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n35_B n35_L h hlt

end PEqualNP.Outside.V_meta_129917__k13

theorem PEqualNP.Outside.V_meta_129917__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410714723956768819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410714723956768819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129917__k13.upper, PEqualNP.Outside.V_meta_129917__k13.lower⟩
