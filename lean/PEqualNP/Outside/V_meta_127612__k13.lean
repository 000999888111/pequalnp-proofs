import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127612__k13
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
def w0 : Nat := 0xfaaafaaa
def w1 : Nat := 0xfafa00fa
def w2 : Nat := 0xfafa0a0a
def w3 : Nat := 0xfafaaaaa
def w4 : Nat := 0xfafafafa
def w5 : Nat := 0xfafafffa
def w6 : Nat := 0xffaa00aa
def w7 : Nat := 0xffaaaaaa
def w8 : Nat := 0xfffafafa
def w9 : Nat := 0xffff00aa
def w10 : Nat := 0xffff0a0a
def w11 : Nat := 0xffffaaaa
def w12 : Nat := 0xfffffaaa
def w13 : Nat := 0xfffffafa
def w14 : Nat := 0x40400000404
def w15 : Nat := 0xa0a00000a0a
def w16 : Nat := 0xc0c00000c0c
def w17 : Nat := 0xe0e00000e0e
def w18 : Nat := 0x322200003222
def w19 : Nat := 0x323200003232
def w20 : Nat := 0x444400004444
def w21 : Nat := 0x505000005050
def w22 : Nat := 0x5050fffffafa
def w23 : Nat := 0x545400005454
def w24 : Nat := 0x550000005500
def w25 : Nat := 0xaaaa0000aaaa
def w26 : Nat := 0xaeae0000aeae
def w27 : Nat := 0xc8c80000c8c8
def w28 : Nat := 0xcccc0000cccc
def w29 : Nat := 0xeeee0000eeee
def w30 : Nat := 0xf0f00000f0f0
def w31 : Nat := 0xf0f0fffffafa
def w32 : Nat := 0xf4f40000f4f4
def w33 : Nat := 0xfaaa0000faaa
def w34 : Nat := 0xfafa0000fafa
def w35 : Nat := 0xfcfc0000fcfc
def w36 : Nat := 0xff000000ff00
def w37 : Nat := 0xff00fafafffa
def w38 : Nat := 0xffaa0000ffaa
def w39 : Nat := 0xfff00000fff0
def w40 : Nat := 0x22002200220022
def w41 : Nat := 0x30003000300030
def w42 : Nat := 0x44004400440044
def w43 : Nat := 0x44cccc0044cccc
def w44 : Nat := 0x50005000500050
def w45 : Nat := 0x50f0f00050f0f0
def w46 : Nat := 0xaa00aa00aa00aa
def w47 : Nat := 0xcc00cc00cc00cc
def w48 : Nat := 0xcc44cc00cc44cc
def w49 : Nat := 0xea00ea00ea00ea
def w50 : Nat := 0xee000000ee0000
def w51 : Nat := 0xee00ee00ee00ee
def w52 : Nat := 0xf000f000f000f0
def w53 : Nat := 0xf0fff000f0fff0
def w54 : Nat := 0xfa00fa00fa00fa
def w55 : Nat := 0xfafafa00fafafa
def w56 : Nat := 0xfc00fc00fc00fc
def w57 : Nat := 0xff000000ff0000
def w58 : Nat := 0xff00aa00ff00aa
def w59 : Nat := 0xff00fa00ff00fa
def w60 : Nat := 0xffff0000ffff00
def w61 : Nat := 0x303020203030202
def w62 : Nat := 0x404040404040404
def w63 : Nat := 0x4cc04cc04cc04cc
def w64 : Nat := 0x500050005000500
def w65 : Nat := 0x505000005050000
def w66 : Nat := 0x5050000fffffafa
def w67 : Nat := 0x505040405050404
def w68 : Nat := 0x505fafa0505fafa
def w69 : Nat := 0x505fefe0505fefe
def w70 : Nat := 0x5ff00aa05ff00aa
def w71 : Nat := 0x5ff00fa05ff00fa
def w72 : Nat := 0x5ff04fe05ff04fe
def w73 : Nat := 0xa0a0a0a0a0a0a0a
def w74 : Nat := 0xa0a0e0e0a0a0e0e
def w75 : Nat := 0xa0a0f0a0a0a0f0a
def w76 : Nat := 0xa0aaaaa0a0aaaaa
def w77 : Nat := 0xaaa0aaa0aaa0aaa
def w78 : Nat := 0xc0c08080c0c0808
def w79 : Nat := 0xc0c0c0c0c0c0c0c
def w80 : Nat := 0xc0ccccc0c0ccccc
def w81 : Nat := 0xcfc0cfc0cfc0cfc
def w82 : Nat := 0xe0e00000e0e0000
def w83 : Nat := 0xe0e0e0e0e0e0e0e
def w84 : Nat := 0xe0f00000e0f0000
def w85 : Nat := 0xeee0eee0eee0eee
def w86 : Nat := 0xf000f000f000f00
def w87 : Nat := 0xf0a00000f0a0000
def w88 : Nat := 0xf0a0a0a0f0a0a0a
def w89 : Nat := 0xf0a0f0a0f0a0f0a
def w90 : Nat := 0xf0e00000f0e0000
def w91 : Nat := 0xf0e0f0e0f0e0f0e
def w92 : Nat := 0xf0f00000f0f0000
def w93 : Nat := 0xf0f04040f0f0404
def w94 : Nat := 0xf0f0a0a0f0f0a0a
def w95 : Nat := 0xf0f0c0c0f0f0c0c
def w96 : Nat := 0xf0f0e0e0f0f0e0e
def w97 : Nat := 0xf0f5a5a0f0f5a5a
def w98 : Nat := 0xf0f5e5e0f0f5e5e
def w99 : Nat := 0xf0faaaa0f0faaaa
def w100 : Nat := 0xf0fcccc0f0fcccc
def w101 : Nat := 0xf0ff0f00f0ff0f0
def w102 : Nat := 0xf0ffafa0f0ffafa
def w103 : Nat := 0xff00ff00ff00ff0
def w104 : Nat := 0xfff00000fff0000
def w105 : Nat := 0xfff00aa0fff00aa
def w106 : Nat := 0xfff0aaa0fff0aaa
def w107 : Nat := 0x1010101010101010
def w108 : Nat := 0x1010f0f01010f0f0
def w109 : Nat := 0x1100110011001100
def w110 : Nat := 0x1100ff001100ff00
def w111 : Nat := 0x1111222211112222
def w112 : Nat := 0x11cc11cc11cc11cc
def w113 : Nat := 0x11ee11ee11ee11ee
def w114 : Nat := 0x1300130013001300
def w115 : Nat := 0x1500150015001500
def w116 : Nat := 0x1f0a1f0a1f0a1f0a
def w117 : Nat := 0x1f0e1f0e1f0e1f0e
def w118 : Nat := 0x2200220022002200
def w119 : Nat := 0x2222222222222222
def w120 : Nat := 0x2232223222322232
def w121 : Nat := 0x2323222223232222
def w122 : Nat := 0x2a2a2a2a2a2a2a2a
def w123 : Nat := 0x3000300030003000
def w124 : Nat := 0x3030303030303030
def w125 : Nat := 0x3030323230303232
def w126 : Nat := 0x3222322232223222
def w127 : Nat := 0x3232222232322222
def w128 : Nat := 0x3232323232323232
def w129 : Nat := 0x32fa32fa32fa32fa
def w130 : Nat := 0x3300330033003300
def w131 : Nat := 0x3303000033030000
def w132 : Nat := 0x3320332033203320
def w133 : Nat := 0x3322000033220000
def w134 : Nat := 0x3322002233220022
def w135 : Nat := 0x3322332233223322
def w136 : Nat := 0x3333000033330000
def w137 : Nat := 0x3333020233330202
def w138 : Nat := 0x3333222233332222
def w139 : Nat := 0x3333322233333222
def w140 : Nat := 0x3333323233333232
def w141 : Nat := 0x3333333300000000
def w142 : Nat := 0x3333666633336666
def w143 : Nat := 0x3366336633663366
def w144 : Nat := 0x33aa33aa33aa33aa
def w145 : Nat := 0x33cc33cc33cc33cc
def w146 : Nat := 0x33ff22aa33ff22aa
def w147 : Nat := 0x33ff32fa33ff32fa
def w148 : Nat := 0x3636363636363636
def w149 : Nat := 0x3f003f003f003f00
def w150 : Nat := 0x3f0c3f0c3f0c3f0c
def w151 : Nat := 0x3f2a3f2a3f2a3f2a
def w152 : Nat := 0x4040444440404444
def w153 : Nat := 0x40f040f040f040f0
def w154 : Nat := 0x4400440044004400
def w155 : Nat := 0x4444000044440000
def w156 : Nat := 0x4444444444444444
def w157 : Nat := 0x44cc44cc44cc44cc
def w158 : Nat := 0x44ee44ee44ee44ee
def w159 : Nat := 0x4c4c4c4c4c4c4c4c
def w160 : Nat := 0x4f4f44444f4f4444
def w161 : Nat := 0x5000500050005000
def w162 : Nat := 0x5050505050505050
def w163 : Nat := 0x5050545450505454
def w164 : Nat := 0x5050f0f05050f0f0
def w165 : Nat := 0x5050fafa5050fafa
def w166 : Nat := 0x5070507050705070
def w167 : Nat := 0x50a050a050a050a0
def w168 : Nat := 0x50f050f050f050f0
def w169 : Nat := 0x5454545454545454
def w170 : Nat := 0x5500000055000000
def w171 : Nat := 0x5500550055005500
def w172 : Nat := 0x5500ff005500ff00
def w173 : Nat := 0x5505000055050000
def w174 : Nat := 0x5540554055405540
def w175 : Nat := 0x5544554455445544
def w176 : Nat := 0x5555000055550000
def w177 : Nat := 0x5555040455550404
def w178 : Nat := 0x5555444455554444
def w179 : Nat := 0x5555505055555050
def w180 : Nat := 0x5555545455555454
def w181 : Nat := 0x5555aaaa5555aaaa
def w182 : Nat := 0x5555cccc5555cccc
def w183 : Nat := 0x5555fafa5555fafa
def w184 : Nat := 0x5566556655665566
def w185 : Nat := 0x55aa55aa55aa55aa
def w186 : Nat := 0x55cc55cc55cc55cc
def w187 : Nat := 0x55ee55ee55ee55ee
def w188 : Nat := 0x55ff000055ff0000
def w189 : Nat := 0x5f005f005f005f00
def w190 : Nat := 0x5f4c5f4c5f4c5f4c
def w191 : Nat := 0x5f5f00005f5f0000
def w192 : Nat := 0x5f5f5a5a5f5f5a5a
def w193 : Nat := 0x7030703070307030
def w194 : Nat := 0x7070707070707070
def w195 : Nat := 0x7700770077007700
def w196 : Nat := 0x7722772277227722
def w197 : Nat := 0x8888888888888888
def w198 : Nat := 0x8888cccc8888cccc
def w199 : Nat := 0x88aa88aa88aa88aa
def w200 : Nat := 0x88cc88cc88cc88cc
def w201 : Nat := 0x8a8a8a8a8a8a8a8a
def w202 : Nat := 0x8c8c88888c8c8888
def w203 : Nat := 0x8c8c8c8c8c8c8c8c
def w204 : Nat := 0x99aa99aa99aa99aa
def w205 : Nat := 0x99cc99cc99cc99cc
def w206 : Nat := 0xa0a0a0a0a0a0a0a0
def w207 : Nat := 0xa0a0aaaaa0a0aaaa
def w208 : Nat := 0xa0f0a0f0a0f0a0f0
def w209 : Nat := 0xa2a2a2a2a2a2a2a2
def w210 : Nat := 0xaa00aa00aa00aa00
def w211 : Nat := 0xaa22aa22aa22aa22
def w212 : Nat := 0xaa88aa88aa88aa88
def w213 : Nat := 0xaaaa0000aaaa0000
def w214 : Nat := 0xaaaa0a0aaaaa0a0a
def w215 : Nat := 0xaaaaaaaaaaaaaaaa
def w216 : Nat := 0xaaaaaeaeaaaaaeae
def w217 : Nat := 0xaaaaeeeeaaaaeeee
def w218 : Nat := 0xaaaafafaaaaafafa
def w219 : Nat := 0xaaaafefeaaaafefe
def w220 : Nat := 0xaaaaffaaaaaaffaa
def w221 : Nat := 0xaaccaaccaaccaacc
def w222 : Nat := 0xaaeeaaeeaaeeaaee
def w223 : Nat := 0xaaeeeeeeaaeeeeee
def w224 : Nat := 0xaafaaafaaafaaafa
def w225 : Nat := 0xaeaeaeaeaeaeaeae
def w226 : Nat := 0xafaf0000afaf0000
def w227 : Nat := 0xafafaaaaafafaaaa
def w228 : Nat := 0xafafaeaeafafaeae
def w229 : Nat := 0xafffaaaaafffaaaa
def w230 : Nat := 0xb0b0b0b0b0b0b0b0
def w231 : Nat := 0xb3a0b3a0b3a0b3a0
def w232 : Nat := 0xbabababababababa
def w233 : Nat := 0xbb00bb00bb00bb00
def w234 : Nat := 0xbb88bb88bb88bb88
def w235 : Nat := 0xbbaabbaabbaabbaa
def w236 : Nat := 0xbbaaffaabbaaffaa
def w237 : Nat := 0xbbbb0000bbbb0000
def w238 : Nat := 0xbbbb4444bbbb4444
def w239 : Nat := 0xbbbbaaaabbbbaaaa
def w240 : Nat := 0xbfaabfaabfaabfaa
def w241 : Nat := 0xc030c030c030c030
def w242 : Nat := 0xc0c0c0c0c0c0c0c0
def w243 : Nat := 0xc0c0c4c4c0c0c4c4
def w244 : Nat := 0xc0c0ccccc0c0cccc
def w245 : Nat := 0xc0ccc0ccc0ccc0cc
def w246 : Nat := 0xc0e0c0e0c0e0c0e0
def w247 : Nat := 0xc0f0c0f0c0f0c0f0
def w248 : Nat := 0xc4c4c4c4c4c4c4c4
def w249 : Nat := 0xc800c800c800c800
def w250 : Nat := 0xc8c8c8c8c8c8c8c8
def w251 : Nat := 0xcc008800cc008800
def w252 : Nat := 0xcc00cc00cc00cc00
def w253 : Nat := 0xcc880000cc880000
def w254 : Nat := 0xcc88cc88cc88cc88
def w255 : Nat := 0xccaaccaaccaaccaa
def w256 : Nat := 0xcccc0000cccc0000
def w257 : Nat := 0xcccc0404cccc0404
def w258 : Nat := 0xcccc8888cccc8888
def w259 : Nat := 0xccccc8c8ccccc8c8
def w260 : Nat := 0xcccccccccccccccc
def w261 : Nat := 0xcccccececccccece
def w262 : Nat := 0xccccdcdcccccdcdc
def w263 : Nat := 0xccccddccccccddcc
def w264 : Nat := 0xccccfcfcccccfcfc
def w265 : Nat := 0xccccfeeeccccfeee
def w266 : Nat := 0xccccfefeccccfefe
def w267 : Nat := 0xcceecceecceeccee
def w268 : Nat := 0xccfcccfcccfcccfc
def w269 : Nat := 0xcdcccdcccdcccdcc
def w270 : Nat := 0xcdcdcccccdcdcccc
def w271 : Nat := 0xcececececececece
def w272 : Nat := 0xcfcccfcccfcccfcc
def w273 : Nat := 0xcfcfcececfcfcece
def w274 : Nat := 0xd0d0d0d0d0d0d0d0
def w275 : Nat := 0xd0f0d0f0d0f0d0f0
def w276 : Nat := 0xd5c0d5c0d5c0d5c0
def w277 : Nat := 0xdcdcdcdcdcdcdcdc
def w278 : Nat := 0xdd00dd00dd00dd00
def w279 : Nat := 0xddccddccddccddcc
def w280 : Nat := 0xddccffccddccffcc
def w281 : Nat := 0xddddeeeeddddeeee
def w282 : Nat := 0xdfccdfccdfccdfcc
def w283 : Nat := 0xe0a00000e0a00000
def w284 : Nat := 0xe0a0e0a0e0a0e0a0
def w285 : Nat := 0xe0e00000e0e00000
def w286 : Nat := 0xe0e0e0e0e0e0e0e0
def w287 : Nat := 0xe0e0eeeee0e0eeee
def w288 : Nat := 0xe0ec00cce0ec00cc
def w289 : Nat := 0xe0f00000e0f00000
def w290 : Nat := 0xe0f000f0e0f000f0
def w291 : Nat := 0xe0f0e0f0e0f0e0f0
def w292 : Nat := 0xe2f0e2f0e2f0e2f0
def w293 : Nat := 0xea00ea00ea00ea00
def w294 : Nat := 0xeaea0000eaea0000
def w295 : Nat := 0xeaeaaaaaeaeaaaaa
def w296 : Nat := 0xeaeaeaeaeaeaeaea
def w297 : Nat := 0xeaeaeeeeeaeaeeee
def w298 : Nat := 0xeaf0eaf0eaf0eaf0
def w299 : Nat := 0xeaff0000eaff0000
def w300 : Nat := 0xececccccececcccc
def w301 : Nat := 0xecececececececec
def w302 : Nat := 0xececeeeeececeeee
def w303 : Nat := 0xee000000ee000000
def w304 : Nat := 0xee00ee00ee00ee00
def w305 : Nat := 0xee0e0000ee0e0000
def w306 : Nat := 0xee0eee0eee0eee0e
def w307 : Nat := 0xee220000ee220000
def w308 : Nat := 0xee22ee22ee22ee22
def w309 : Nat := 0xee330000ee330000
def w310 : Nat := 0xeeaa0000eeaa0000
def w311 : Nat := 0xeeaaeeaaeeaaeeaa
def w312 : Nat := 0xeecceecceecceecc
def w313 : Nat := 0xeeee0000eeee0000
def w314 : Nat := 0xeeeeaaaaeeeeaaaa
def w315 : Nat := 0xeeeeeeeeeeeeeeee
def w316 : Nat := 0xeefe0000eefe0000
def w317 : Nat := 0xeefe00f0eefe00f0
def w318 : Nat := 0xeefeeefeeefeeefe
def w319 : Nat := 0xeeff0000eeff0000
def w320 : Nat := 0xefef0000efef0000
def w321 : Nat := 0xefefeeeeefefeeee
def w322 : Nat := 0xf0000000f0000000
def w323 : Nat := 0xf000f000f000f000
def w324 : Nat := 0xf000f0f0f000f0f0
def w325 : Nat := 0xf000fa00f000fa00
def w326 : Nat := 0xf000fc00f000fc00
def w327 : Nat := 0xf000ff00f000ff00
def w328 : Nat := 0xf00f0000f00f0000
def w329 : Nat := 0xf0200000f0200000
def w330 : Nat := 0xf020f020f020f020
def w331 : Nat := 0xf030f030f030f030
def w332 : Nat := 0xf0a00000f0a00000
def w333 : Nat := 0xf0a0f0a0f0a0f0a0
def w334 : Nat := 0xf0b03030f0b03030
def w335 : Nat := 0xf0b0f0b0f0b0f0b0
def w336 : Nat := 0xf0c0f0c0f0c0f0c0
def w337 : Nat := 0xf0e00000f0e00000
def w338 : Nat := 0xf0e0c0c0f0e0c0c0
def w339 : Nat := 0xf0e0f000f0e0f000
def w340 : Nat := 0xf0e0f0e0f0e0f0e0
def w341 : Nat := 0xf0f00000f0f00000
def w342 : Nat := 0xf0f0a0a0f0f0a0a0
def w343 : Nat := 0xf0f0aaaaf0f0aaaa
def w344 : Nat := 0xf0f0b0b0f0f0b0b0
def w345 : Nat := 0xf0f0f0f0f0f0f0f0
def w346 : Nat := 0xf0f0f4f4f0f0f4f4
def w347 : Nat := 0xf0f0fafaf0f0fafa
def w348 : Nat := 0xf0f0fcfcf0f0fcfc
def w349 : Nat := 0xf0f0fefef0f0fefe
def w350 : Nat := 0xf0f0fff0f0f0fff0
def w351 : Nat := 0xf0f50000f0f50000
def w352 : Nat := 0xf0fcf0fcf0fcf0fc
def w353 : Nat := 0xf0fff0f0f0fff0f0
def w354 : Nat := 0xf1e0f1e0f1e0f1e0
def w355 : Nat := 0xf1f0f1f0f1f0f1f0
def w356 : Nat := 0xf1f10000f1f10000
def w357 : Nat := 0xf2f2f2f2f2f2f2f2
def w358 : Nat := 0xf300f300f300f300
def w359 : Nat := 0xf3030000f3030000
def w360 : Nat := 0xf3e0f3e0f3e0f3e0
def w361 : Nat := 0xf3f0f3f0f3f0f3f0
def w362 : Nat := 0xf3f3a2a2f3f3a2a2
def w363 : Nat := 0xf3f3f0f0f3f3f0f0
def w364 : Nat := 0xf3f3f2f2f3f3f2f2
def w365 : Nat := 0xf4f4f4f4f4f4f4f4
def w366 : Nat := 0xf500f500f500f500
def w367 : Nat := 0xf5f50000f5f50000
def w368 : Nat := 0xf5f5f0f0f5f5f0f0
def w369 : Nat := 0xf5f5f4f4f5f5f4f4
def w370 : Nat := 0xf8f8f8f8f8f8f8f8
def w371 : Nat := 0xfa000a00fa000a00
def w372 : Nat := 0xfa00aa00fa00aa00
def w373 : Nat := 0xfa00fa00fa00fa00
def w374 : Nat := 0xfa00ff00fa00ff00
def w375 : Nat := 0xfa0a0000fa0a0000
def w376 : Nat := 0xfa0afa0afa0afa0a
def w377 : Nat := 0xfaaa0000faaa0000
def w378 : Nat := 0xfaaafaaac888c888
def w379 : Nat := 0xfaaafaaafaaafaaa
def w380 : Nat := 0xfaf0faf0faf0faf0
def w381 : Nat := 0xfafa0000fafa0000
def w382 : Nat := 0xfafa00fac8c800c8
def w383 : Nat := 0xfafa00fafafa00fa
def w384 : Nat := 0xfafa0a0ac8c80808
def w385 : Nat := 0xfafa0a0afafa0a0a
def w386 : Nat := 0xfafa3232fafa3232
def w387 : Nat := 0xfafaaaaac8c88888
def w388 : Nat := 0xfafaaaaafafaaaaa
def w389 : Nat := 0xfafac8c8fafac8c8
def w390 : Nat := 0xfafaf0f0fafaf0f0
def w391 : Nat := 0xfafafafa00000000
def w392 : Nat := 0xfafafafac8c8c8c8
def w393 : Nat := 0xfafafafafafafafa
def w394 : Nat := 0xfafafefefafafefe
def w395 : Nat := 0xfafafffac8c8ccc8
def w396 : Nat := 0xfafafffafafafffa
def w397 : Nat := 0xfafaffffc8c8cccc
def w398 : Nat := 0xfb00fb00fb00fb00
def w399 : Nat := 0xfbfb0000fbfb0000
def w400 : Nat := 0xfbfbf0f0fbfbf0f0
def w401 : Nat := 0xfc00fc00fc00fc00
def w402 : Nat := 0xfcccfcccfcccfccc
def w403 : Nat := 0xfcfca8a8fcfca8a8
def w404 : Nat := 0xfcfcececfcfcecec
def w405 : Nat := 0xfcfcf8f8fcfcf8f8
def w406 : Nat := 0xfcfcfcfcfcfcfcfc
def w407 : Nat := 0xfcfcfefefcfcfefe
def w408 : Nat := 0xfeee0000feee0000
def w409 : Nat := 0xfeeefeeefeeefeee
def w410 : Nat := 0xfefeccccfefecccc
def w411 : Nat := 0xfefeeeeefefeeeee
def w412 : Nat := 0xfefefefecccccccc
def w413 : Nat := 0xfefefefefefefefe
def w414 : Nat := 0xff000000ff000000
def w415 : Nat := 0xff000a00ff000a00
def w416 : Nat := 0xff000c00ff000c00
def w417 : Nat := 0xff000f00ff000f00
def w418 : Nat := 0xff00aa00ff00aa00
def w419 : Nat := 0xff00af00ff00af00
def w420 : Nat := 0xff00bb00ff00bb00
def w421 : Nat := 0xff00fa00ff00fa00
def w422 : Nat := 0xff00ff00ff00ff00
def w423 : Nat := 0xff00fff0ff00fff0
def w424 : Nat := 0xff030000ff030000
def w425 : Nat := 0xff05fe04ff05fe04
def w426 : Nat := 0xff0a0000ff0a0000
def w427 : Nat := 0xff0aff0aff0aff0a
def w428 : Nat := 0xff0cff0cff0cff0c
def w429 : Nat := 0xff0f0000ff0f0000
def w430 : Nat := 0xff0fff00ff0fff00
def w431 : Nat := 0xff220000ff220000
def w432 : Nat := 0xff22ff22ff22ff22
def w433 : Nat := 0xff330000ff330000
def w434 : Nat := 0xff44ff44ff44ff44
def w435 : Nat := 0xff44ffccff44ffcc
def w436 : Nat := 0xff550000ff550000
def w437 : Nat := 0xff88ff88ff88ff88
def w438 : Nat := 0xffa0ffa0ffa0ffa0
def w439 : Nat := 0xffaa0000ffaa0000
def w440 : Nat := 0xffaa00aacc880088
def w441 : Nat := 0xffaa00aaffaa00aa
def w442 : Nat := 0xffaaaaaaffaaaaaa
def w443 : Nat := 0xffaaff00ffaaff00
def w444 : Nat := 0xffaaffaaffaaffaa
def w445 : Nat := 0xffaf0000ffaf0000
def w446 : Nat := 0xffbb0000ffbb0000
def w447 : Nat := 0xffc0ffc0ffc0ffc0
def w448 : Nat := 0xffccffccffccffcc
def w449 : Nat := 0xffcf0000ffcf0000
def w450 : Nat := 0xffea0000ffea0000
def w451 : Nat := 0xffeaffeaffeaffea
def w452 : Nat := 0xffecffecffecffec
def w453 : Nat := 0xffee0000ffee0000
def w454 : Nat := 0xffeeccccffeecccc
def w455 : Nat := 0xffeecceeffeeccee
def w456 : Nat := 0xffeeff00ffeeff00
def w457 : Nat := 0xffeeffeeffeeffee
def w458 : Nat := 0xfff00000fff00000
def w459 : Nat := 0xfff0f0f0fff0f0f0
def w460 : Nat := 0xfff0fff0fff0fff0
def w461 : Nat := 0xfffafafaccc8c8c8
def w462 : Nat := 0xfffafafafffafafa
def w463 : Nat := 0xffff0000ffff0000
def w464 : Nat := 0xffff00aaffff00aa
def w465 : Nat := 0xffff00f0ffff00f0
def w466 : Nat := 0xffff0404ffff0404
def w467 : Nat := 0xffff0a0acccc0808
def w468 : Nat := 0xffff0a0affff0a0a
def w469 : Nat := 0xffff0c0cffff0c0c
def w470 : Nat := 0xffff0e0effff0e0e
def w471 : Nat := 0xffff3232ffff3232
def w472 : Nat := 0xffff4444ffff4444
def w473 : Nat := 0xffff5050ffff5050
def w474 : Nat := 0xffff5454ffff5454
def w475 : Nat := 0xffffa0a0ffffa0a0
def w476 : Nat := 0xffffaa00ffffaa00
def w477 : Nat := 0xffffaaaa00000000
def w478 : Nat := 0xffffaaaacccc8888
def w479 : Nat := 0xffffaaaacccca8a8
def w480 : Nat := 0xffffaaaaffffaaaa
def w481 : Nat := 0xffffaeaeffffaeae
def w482 : Nat := 0xffffc8c8ffffc8c8
def w483 : Nat := 0xffffccccffffcccc
def w484 : Nat := 0xffffceceffffcece
def w485 : Nat := 0xffffeeeecccccccc
def w486 : Nat := 0xffffeeeeffffeeee
def w487 : Nat := 0xfffff000fffff000
def w488 : Nat := 0xfffff0f0fffff0f0
def w489 : Nat := 0xfffff4f4fffff4f4
def w490 : Nat := 0xfffffaaaccccc888
def w491 : Nat := 0xfffffaaafffffaaa
def w492 : Nat := 0xfffffafa00000000
def w493 : Nat := 0xfffffafaccccc8c8
def w494 : Nat := 0xfffffafafffffafa
def w495 : Nat := 0xfffffcfcfffffcfc
def w496 : Nat := 0xfffffeeefffffeee
def w497 : Nat := 0xfffffefecccccccc
def w498 : Nat := 0xfffffefefffffefe
def w499 : Nat := 0xffffff00ffffff00
def w500 : Nat := 0xffffffff00000000
def w501 : Nat := 0xffffffffcccccccc
def w502 : Nat := 0xffffffffccccdcdc
def w503 : Nat := 0xffffffffccccfcfc
def w504 : Nat := 0xffffffffcdcdcccc

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w215,w260]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8825501086245354106
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8861530433028520698
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s3_s_0
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14],[0,2,8,10,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0xae0]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 1 = s3_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 9114861777597660798
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def s4_d_2 : List (List Nat) := [[w197,w315,w345],[w201,w260,w345],[w203,w215,w345],[w206,w260,w393],[w209,w260,w345],[w215,w230,w260],[w215,w242,w406],[w215,w248,w345],[w215,w260,w274],[w215,w260,w357],[w215,w260,w365],[w215,w271,w345],[w215,w277,w345],[w225,w260,w345],[w232,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 15 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w73,w215,w260,w345],[w79,w215,w260,w345],[w119,w215,w260,w345],[w124,w215,w260,w345],[w156,w215,w260,w345],[w162,w215,w260,w345],[w197,w215,w260,w345],[w206,w215,w260,w345],[w215,w242,w260,w345],[w215,w260,w315,w345],[w215,w260,w345,w393],[w215,w260,w345,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 15) (nx := s4_x_2) (decHints s4_P 18 [0xb3ba982b7651b43,0x210210]) s4_cfg (s4_l_2) s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 12 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 12) (nx := s4_x_3) (decHints s4_P 12 [0x1837a09450b62]) s4_cfg (s4_l_3) s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 4503105389352337022
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6,9,10,11,12,13],[0,7,8,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0xcfe0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 9218446149599264750
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14],[0,4,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 3 - 1) 13 3 (Nat.pow 2 3) (mkRep 3 13) (Nat.pow 2 39 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0xcfe0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 4606760130098135022
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,0,8),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,17,18,19,21,22,23,24,25,26,27,28,29],[0,4,15,16,20,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 7 - 1) 25 7 (Nat.pow 2 7) (mkRep 7 25) (Nat.pow 2 175 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_6 : List (List Nat) := [[w215,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x22fe0]) s8_cfg (LevelN_nil true s8_T 5) rfl rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 5642533481369980494
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 6365935209750747224
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x1e0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 6655295901103053916
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 6700895543125499134
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,14],[0,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,0,3,1]]
def s12_d_3 : List (List Nat) := [[w210,w215,w260,w345],[w215,w345,w406,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [0x3210]) s12_cfg (s12_l_3) s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 2170205185142300190
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x2e0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 2233256542012841726
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x4e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 1579661673024460268
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (5787213827046133840,3,[1,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3472328296227680304,3,[0,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(5787213827046133840,3,[1,3],false),(3472328296227680304,3,[0,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,8,10,12],[0,1,4,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,6,2,4,5,8,9,3,7,19,20,11,12,13,14],[15,16,18,17,10]]
def s15_d_3 : List (List Nat) := [[w51,w171,w260,w345],[w171,w260,w286,w422],[w171,w260,w333,w422],[w215,w247,w422,w448],[w215,w286,w422,w448],[w215,w304,w345,w448]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 6 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w51,w215,w260,w345,w422],[w109,w215,w260,w345,w422],[w130,w215,w247,w260,w422],[w130,w215,w345,w422,w448],[w135,w215,w260,w345,w422],[w171,w260,w315,w345,w422],[w171,w260,w345,w422,w444],[w175,w215,w260,w345,w422],[w215,w235,w260,w345,w422],[w215,w247,w260,w422],[w215,w260,w279,w345,w422],[w215,w260,w286,w315,w422],[w215,w260,w286,w422],[w215,w260,w304,w345,w422],[w215,w260,w333,w422],[w215,w260,w333,w422,w444],[w215,w260,w345,w422,w457],[w215,w315,w345,w422,w448]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 6) (nx := s15_x_3) (decHints s15_P 35 [0x125084102203081,0x305506019004011,0x69]) s15_cfg (s15_l_3) s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 18 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w52,w215,w260,w345,w422],[w130,w215,w260,w345,w422],[w171,w215,w260,w345,w422],[w215,w260,w315,w345,w422],[w215,w260,w323,w345,w422],[w215,w260,w345,w422,w444],[w215,w260,w345,w422,w448]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 18) (nx := s15_x_4) (decHints s15_P 96 [0xe3110e00e31e11e0,0x12b153e12041b000,0x63e0143b1071120e,0xb1e0602e12e071e0,0x48a6b2e15b14b10,0xe0330e00e33e13e,0xb4e08b7b091a1707,0x3e12122e19b0a010]) s15_cfg (s15_l_4) s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 7 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 7) (nx := s15_x_5) (decHints s15_P 18 [0x4172e15062e01020,0x1819]) s15_cfg (s15_l_5) s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 1 = s15_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 1579918967335354350
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s16_B s13_B s13_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false),(18446462603027742720,7,[0,1,2,3],false),(5787213827046133840,4,[1,3,4],false),(6148820867675914240,4,[1,2,3],false),(217020518514230019,3,[0,3,4],false),(3472328296227680304,4,[0,3,4],false),(3689292520605548544,4,[0,2,3],false),(1085086035472220160,3,[0,1,3],false),(17361376567555522560,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
  · exact s16_s_3
  · exact s16_s_4
  · exact s16_s_5
  · exact s16_s_6
  · exact s16_s_7
  · exact s16_s_8
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(2,[]),(6,[]),(0,[]),(3,[]),(8,[]),(4,[]),(0,[(1,1,2)]),(2,[(0,1,2)]),(5,[(0,0,2)]),(1,[(1,0,1)]),(1,[(1,0,3)]),(1,[(1,0,1),(1,3,4)]),(1,[(1,0,1),(0,2,4)]),(7,[]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,1),(2,3,4)]),(1,[(1,1,3)]),(1,[(2,3,1)]),(1,[(2,3,0)]),(1,[(2,2,3)]),(1,[(2,3,1),(2,2,4)]),(2,[(0,0,2)]),(1,[(0,2,3)]),(1,[(2,2,1)]),(1,[]),(1,[(1,1,3),(1,0,1)]),(1,[(1,0,3),(2,4,2)]),(1,[(1,0,3),(2,4,1)]),(1,[(1,0,1),(2,4,3)]),(1,[(2,3,1),(1,0,4)]),(1,[(2,3,0),(1,1,4)]),(1,[(1,1,3),(2,4,0)]),(1,[(1,0,1),(2,4,2)]),(0,[(0,0,3)]),(1,[(1,1,3),(1,0,1),(0,3,5)]),(1,[(1,0,1),(2,3,0)]),(1,[(1,0,1),(0,3,4)]),(5,[(0,1,2)]),(1,[(1,0,3),(2,3,0)]),(1,[(1,1,3),(2,3,1)]),(1,[(2,3,1),(1,2,4)]),(1,[(0,2,3),(1,0,4)]),(1,[(2,2,0)]),(1,[(2,2,3),(1,0,4)]),(1,[(0,2,3),(1,1,4)]),(1,[(1,0,1),(0,2,4),(2,1,3)]),(1,[(1,1,3),(1,0,1),(0,2,5)]),(1,[(2,2,3),(1,1,4)]),(1,[(1,1,3),(2,3,1),(2,2,5)]),(1,[(1,1,3),(2,2,1)]),(1,[(2,0,2),(1,0,1),(2,1,2)]),(1,[(2,1,3),(2,3,1),(2,2,5)]),(1,[(1,0,3),(0,2,4),(2,3,0)]),(1,[(2,3,0),(1,0,1),(2,5,3)]),(1,[(1,0,1),(0,2,4),(2,3,0)]),(1,[(1,0,3),(0,2,4),(0,0,3)]),(1,[(1,0,1),(0,2,4),(0,0,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,24,26,28],[0,4,16,17,20,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 58 58 (Nat.pow 2 10 - 1) 22 10 (Nat.pow 2 10) (mkRep 10 22) (Nat.pow 2 220 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,3,2,4,5,6,7,8,9,14,12,16,13,15,10],[11,64,26,34,59,35,144,22,58,62,70,74,29,28,63,97],[80,183,137,65,73,114,161,189,116,30,60,38,93,184,96,102],[176,124,69,68,71,27,76,78,99,188,162,190,182,105,106,66],[136,145,147,81,37,31,36,21,32,234,61,86,148,139,149,92],[82,104,156,84,72,100,98,101,107,160,178,202,111,103,94,95],[113,33,67,168,167,174,175,177,127,75,133,138,142,77,79,39],[222,20,17,187,158,89,170,186,179,180,151,154,134,110,159,120],[163,130,121,131,164,123,109,108,90,198,169,115,172,173,112,125],[132,135,157,185,193,220,387,18,19,87,140,129,152,150,119,171],[118,197,153,85,88,91,122,192,165,166,194,83,195,200,181,126],[117,143,201,146,141,155,205,203,204,196,199,40,212,213,209,208],[217,241,259,23,46,191,128,47,371,366,373,392,367,395,216,219],[252,218,325,328,223,396,374,232,210,270,277,278,228,221,266,231],[211,214,236,230,233,239,240,363,249,260,362,345,42,24,25,51],[49,244,224,285,245,263,250,251,330,353,391,394,372,321,349,350],[369,370,215,207,287,247,253,248,269,268,275]]
def s16_d_3 : List (List Nat) := [[w49,w294,w345,w448],[w82,w215,w303,w448],[w215,w288,w313,w422],[w215,w309,w345,w448],[w294,w301,w315,w422],[w295,w300,w313,w422],[w296,w301,w313,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 7 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w47,w215,w285,w313,w422],[w47,w215,w286,w313,w422],[w47,w215,w319,w345,w422],[w49,w260,w294,w345,w422],[w49,w296,w345,w448,w463],[w50,w215,w313,w345,w448],[w51,w215,w286,w448,w463],[w51,w215,w313,w345,w448],[w76,w260,w285,w313,w422],[w80,w215,w285,w313,w422],[w82,w110,w215,w260,w422],[w82,w215,w260,w303,w422],[w82,w215,w313,w422,w448],[w83,w215,w260,w319,w422],[w83,w215,w260,w422,w453],[w83,w215,w304,w448,w463],[w83,w215,w313,w422,w448],[w84,w215,w260,w319,w422],[w89,w215,w260,w422,w453],[w90,w215,w260,w422,w453],[w91,w215,w260,w422,w453],[w112,w215,w304,w345,w463],[w112,w215,w345,w422,w463],[w112,w215,w345,w448,w463],[w113,w215,w260,w345,w463],[w116,w215,w260,w422,w463],[w117,w215,w260,w422,w463],[w130,w215,w260,w345,w431],[w135,w222,w345,w422,w463],[w143,w215,w345,w422,w463],[w145,w215,w241,w422,w463],[w145,w215,w247,w422,w463],[w158,w260,w313,w345,w422],[w167,w185,w260,w422,w463],[w171,w315,w345,w422,w433],[w184,w260,w345,w422,w463],[w185,w260,w333,w422,w463],[w185,w260,w345,w422,w439],[w186,w315,w345,w422,w463],[w187,w260,w345,w422,w463],[w199,w260,w319,w345,w422],[w200,w215,w319,w345,w422],[w204,w260,w345,w422,w463],[w205,w215,w345,w422,w463],[w210,w315,w345,w422,w433],[w215,w233,w260,w345,w439],[w215,w245,w422,w429],[w215,w247,w260,w278,w463],[w215,w247,w260,w313,w422],[w215,w247,w260,w319,w422],[w215,w247,w260,w422,w439],[w215,w247,w260,w432,w463],[w215,w247,w279,w422,w463],[w215,w247,w312,w422,w463],[w215,w260,w283,w310,w422],[w215,w260,w284,w310,w422],[w215,w260,w286,w319,w422],[w215,w260,w286,w422,w439],[w215,w260,w286,w422,w453],[w215,w260,w289,w319,w422],[w215,w260,w290,w313,w422],[w215,w260,w291,w313,w422],[w215,w260,w291,w319,w422],[w215,w260,w292,w422,w463],[w215,w260,w298,w422,w463],[w215,w260,w299,w345,w422],[w215,w260,w305,w345,w422],[w215,w260,w313,w333,w422],[w215,w260,w313,w339,w422],[w215,w260,w313,w340,w422],[w215,w260,w316,w345,w422],[w215,w260,w317,w345,w422],[w215,w260,w319,w355,w422],[w215,w260,w319,w361,w422],[w215,w260,w322,w422,w426],[w215,w260,w323,w422,w426],[w215,w260,w328,w422,w429],[w215,w260,w329,w422,w431],[w215,w260,w330,w422,w431],[w215,w260,w331,w422,w439],[w215,w260,w333,w422,w453],[w215,w260,w334,w422,w439],[w215,w260,w335,w422,w439],[w215,w260,w337,w422,w453],[w215,w260,w338,w422,w439],[w215,w260,w340,w422,w439],[w215,w260,w340,w422,w453],[w215,w260,w345,w408,w422],[w215,w260,w345,w422,w450],[w215,w260,w345,w431,w448],[w215,w260,w345,w434,w439],[w215,w260,w345,w435,w439],[w215,w260,w354,w422,w463],[w215,w260,w358,w422,w429],[w215,w260,w359,w422,w429],[w215,w260,w360,w422,w463],[w215,w260,w373,w422,w429],[w215,w260,w375,w376,w422],[w215,w260,w375,w422],[w215,w260,w375,w422,w429],[w215,w267,w345,w422,w433],[w215,w279,w286,w422,w463],[w215,w279,w291,w422,w463],[w215,w279,w304,w345,w463],[w215,w279,w313,w345,w422],[w215,w279,w319,w345,w422],[w215,w280,w313,w345,w422],[w215,w285,w300,w313,w422],[w215,w285,w313,w422,w448],[w215,w286,w301,w313,w422],[w215,w286,w304,w448,w463],[w215,w286,w313,w422,w448],[w215,w286,w315,w422,w433],[w215,w291,w312,w422,w463],[w215,w293,w345,w448,w463],[w215,w294,w345,w422,w448],[w215,w303,w313,w345,w448],[w215,w304,w313,w345,w448],[w215,w307,w315,w345,w422],[w215,w310,w345,w422,w448],[w215,w312,w319,w345,w422],[w215,w312,w331,w422,w463],[w215,w312,w345,w422,w433],[w215,w313,w345,w402,w422],[w215,w319,w345,w422,w448],[w221,w315,w345,w422,w463],[w222,w260,w345,w422,w439],[w222,w260,w345,w422,w453],[w222,w312,w345,w422,w463],[w223,w260,w345,w422,w439],[w235,w260,w313,w345,w422],[w235,w260,w319,w345,w422],[w235,w312,w345,w422,w463],[w236,w260,w313,w345,w422],[w260,w285,w295,w313,w422],[w260,w286,w294,w315,w422],[w260,w286,w296,w313,w422],[w260,w294,w345,w422,w444],[w260,w294,w345,w422,w451],[w260,w296,w299,w345,w422],[w260,w296,w345,w422,w439],[w260,w296,w345,w422,w450],[w260,w313,w345,w379,w422],[w260,w315,w345,w377,w422],[w279,w296,w345,w422,w463],[w293,w296,w345,w448,w463],[w294,w296,w345,w422,w448],[w296,w301,w315,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 7) (nx := s16_x_3) (decHints s16_P 27 [0x9b4bf4bfdbdbcbfc,0x6b3c0d0d660f0f9b,0xbdb86beb3c09b98f,0xa6be]) s16_cfg (s16_l_3) s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 148 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w40,w175,w260,w345,w422,w463],[w42,w135,w215,w345,w422,w463],[w42,w215,w260,w345,w422,w439],[w43,w215,w260,w345,w422,w439],[w44,w215,w260,w345,w422,w439],[w45,w215,w260,w345,w422,w439],[w46,w175,w260,w345,w422,w463],[w46,w215,w247,w260,w422,w463],[w46,w215,w252,w345,w448,w463],[w46,w215,w260,w331,w422,w463],[w46,w215,w260,w345,w422,w433],[w46,w222,w260,w345,w422,w463],[w47,w109,w215,w345,w422,w463],[w47,w130,w215,w247,w422,w463],[w47,w135,w215,w345,w422,w463],[w47,w171,w315,w345,w422,w463],[w47,w210,w315,w345,w422,w463],[w47,w215,w235,w345,w422,w463],[w47,w215,w247,w422,w463],[w47,w215,w260,w345,w422,w439],[w47,w215,w267,w345,w422,w463],[w47,w215,w286,w315,w422,w463],[w47,w215,w286,w422,w463],[w47,w215,w304,w345,w422,w463],[w47,w215,w312,w345,w422,w463],[w47,w215,w313,w315,w345,w422],[w47,w215,w313,w345,w422],[w49,w215,w260,w345,w422,w463],[w49,w260,w296,w345,w422,w463],[w50,w215,w260,w313,w345,w422],[w51,w83,w215,w260,w422,w463],[w51,w109,w215,w260,w345,w463],[w51,w130,w215,w260,w345,w463],[w51,w171,w215,w260,w345,w463],[w51,w171,w260,w315,w345,w463],[w51,w171,w260,w345,w422,w463],[w51,w210,w260,w345,w422,w463],[w51,w215,w260,w286,w422,w463],[w51,w215,w260,w313,w345,w422],[w51,w215,w260,w345,w444,w463],[w51,w215,w260,w345,w448,w463],[w51,w215,w260,w345,w457,w463],[w51,w215,w315,w345,w448,w463],[w51,w222,w260,w345,w422,w463],[w52,w215,w245,w422,w463],[w52,w215,w260,w313,w345,w422],[w52,w215,w260,w345,w422,w439],[w52,w215,w260,w358,w422,w463],[w52,w215,w260,w373,w422,w463],[w52,w215,w260,w381,w422],[w79,w215,w260,w422,w429],[w81,w215,w260,w422,w463],[w82,w215,w260,w313,w315,w422],[w82,w215,w260,w313,w422],[w83,w109,w215,w260,w422,w463],[w83,w171,w260,w315,w422,w463],[w83,w215,w260,w304,w422,w463],[w83,w215,w260,w313,w315,w422],[w83,w215,w260,w313,w422],[w83,w215,w260,w422,w457,w463],[w83,w215,w315,w422,w448,w463],[w85,w215,w260,w345,w422,w463],[w86,w215,w260,w422,w429],[w87,w215,w260,w422,w439],[w87,w215,w260,w422,w439,w444],[w89,w135,w215,w260,w422,w463],[w89,w171,w260,w422,w444,w463],[w89,w215,w260,w422,w439],[w89,w215,w260,w422,w439,w444],[w89,w215,w260,w422,w457,w463],[w91,w215,w260,w422,w457,w463],[w103,w215,w260,w422,w463],[w107,w215,w260,w313,w345,w422],[w108,w215,w260,w313,w345,w422],[w109,w199,w260,w345,w422,w463],[w109,w200,w215,w345,w422,w463],[w109,w215,w247,w260,w422,w463],[w109,w215,w260,w286,w422,w463],[w109,w215,w260,w291,w422,w463],[w109,w215,w260,w304,w345,w463],[w109,w215,w260,w313,w345,w422],[w109,w215,w260,w319,w345,w422],[w109,w215,w260,w355,w422,w463],[w109,w215,w260,w361,w422,w463],[w109,w215,w279,w345,w422,w463],[w109,w215,w312,w345,w422,w463],[w109,w215,w345,w422,w448,w463],[w109,w235,w260,w345,w422,w463],[w110,w215,w260,w313,w345,w422],[w114,w215,w260,w345,w422,w463],[w114,w215,w301,w345,w422,w463],[w115,w215,w260,w345,w422,w463],[w115,w260,w296,w345,w422,w463],[w118,w215,w247,w260,w422,w463],[w118,w235,w260,w345,w422,w463],[w119,w175,w260,w345,w422,w463],[w119,w215,w247,w260,w422,w463],[w119,w235,w260,w345,w422,w463],[w120,w215,w260,w345,w422,w463],[w124,w215,w260,w345,w422,w439],[w124,w215,w279,w345,w422,w463],[w126,w215,w260,w345,w422,w463],[w130,w145,w215,w345,w422,w463],[w130,w168,w215,w260,w422,w463],[w130,w215,w247,w422,w448,w463],[w130,w215,w260,w275,w422,w463],[w130,w215,w260,w278,w345,w463],[w130,w215,w260,w286,w422,w463],[w130,w215,w260,w291,w422,w463],[w130,w215,w260,w304,w345,w463],[w130,w215,w260,w313,w345,w422],[w130,w215,w260,w319,w345,w422],[w130,w215,w260,w333,w422,w463],[w130,w215,w260,w345,w422,w429],[w130,w215,w260,w345,w422,w439],[w130,w215,w260,w345,w432,w463],[w130,w215,w279,w345,w422,w463],[w130,w215,w301,w345,w422,w463],[w130,w215,w312,w345,w422,w463],[w130,w215,w345,w402,w422,w463],[w130,w215,w361,w422,w448,w463],[w131,w215,w260,w345,w422,w429],[w132,w215,w260,w345,w422,w463],[w133,w215,w260,w345,w422,w439],[w135,w156,w215,w345,w422,w463],[w135,w171,w260,w345,w422,w463],[w135,w210,w260,w345,w422,w463],[w135,w215,w260,w333,w422,w463],[w135,w215,w260,w345,w422,w439],[w135,w215,w315,w345,w422,w463],[w135,w215,w345,w422,w448,w463],[w135,w215,w345,w422,w457,w463],[w144,w215,w260,w345,w422,w463],[w145,w215,w345,w422,w448,w463],[w145,w215,w345,w422,w463],[w149,w215,w345,w422,w448,w463],[w150,w215,w345,w422,w448,w463],[w151,w215,w260,w345,w422,w463],[w153,w215,w233,w260,w422,w463],[w154,w215,w279,w345,w422,w463],[w156,w215,w260,w345,w422,w439],[w156,w215,w279,w345,w422,w463],[w158,w260,w315,w345,w422,w463],[w166,w215,w260,w422,w448,w463],[w168,w215,w260,w422,w448,w463],[w170,w215,w260,w345,w422,w439],[w170,w260,w345,w422,w439,w444],[w171,w185,w260,w345,w422,w463],[w171,w193,w215,w260,w422,w463],[w171,w196,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 148) (nx := s16_x_4) (decHints s16_P 352 [0x1ff5f82d01fe5f1d,0xb431f21f8883f0b1,0xffc65c093f4c3b53,0x4d16c41f13d01fa3,0x882d430df60073e0,0xb3f11693f1180b7c,0xe07000e10e098f9b,0xf11c3fab198f98f1,0xe399bcb5d4e3f4d3,0x43f0feb0209db7b4,0xe04c630df51f03c,0x18c6bab0e08c336b,0x6f0061f50e61e01,0x1104f0f3f0556d,0x60e8005571f50e8b,0x2b11558816f6f3f6,0xd581f8d7d9fb2b95,0x6f90c2b952b9c109,0x62e800c19c7591f2,0x3b553b814f56661f,0x25bd653b3b80adad,0xfb1fa1f2b2b1e5cd,0x34fd1fa24f1dd6c1,0xbc44fa0e1faca26f,0x54fcc36f90bfded0,0x574f64f5244f64f3,0x100f54fbce1f084f,0xc010f1ab7f1f446f,0x8d56f9394f3a8fc,0xaa0002fa4faa0202,0xfa1f20f12f74f66f,0x3e0a3f0020fb4f00,0xdabab007776f720f,0x10fb1fcc30f97b4e,0x4fc4f82521d1f84f,0x1100f21124f086fb,0x6f071e025072212f,0x1fc1f070e0707339,0x44d4f0022f1]) s16_cfg (s16_l_4) s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w171,w200,w315,w345,w422,w463],[w171,w215,w233,w260,w345,w463],[w171,w215,w247,w260,w422,w463],[w171,w215,w260,w286,w422,w463],[w171,w215,w260,w291,w422,w463],[w171,w215,w260,w304,w345,w463],[w171,w215,w260,w313,w345,w422],[w171,w215,w260,w319,w345,w422],[w171,w215,w260,w331,w422,w463],[w171,w215,w260,w333,w422,w463],[w171,w215,w260,w345,w422,w429],[w171,w215,w260,w345,w422,w433],[w171,w215,w260,w345,w422,w439],[w171,w215,w260,w345,w434,w463],[w171,w222,w260,w345,w422,w463],[w171,w235,w260,w345,w422,w463],[w171,w260,w267,w345,w422,w463],[w171,w260,w286,w315,w422,w463],[w171,w260,w296,w345,w422,w463],[w171,w260,w304,w315,w345,w463],[w171,w260,w311,w345,w422,w463],[w171,w260,w313,w315,w345,w422],[w171,w260,w333,w422,w444,w463],[w171,w260,w345,w379,w422,w463],[w171,w260,w345,w422,w432,w463],[w171,w260,w345,w422,w439,w444],[w171,w260,w345,w422,w457,w463],[w171,w279,w315,w345,w422,w463],[w171,w315,w345,w422,w448,w463],[w173,w215,w260,w345,w422,w429],[w174,w215,w260,w345,w422,w463],[w175,w260,w315,w345,w422,w463],[w175,w260,w345,w422,w444,w463],[w175,w260,w345,w422,w457,w463],[w175,w315,w345,w422,w448,w463],[w185,w260,w345,w422,w444,w463],[w185,w260,w345,w422,w463],[w186,w215,w260,w345,w422,w463],[w190,w215,w260,w345,w422,w463],[w199,w215,w247,w260,w422,w463],[w210,w215,w247,w260,w422,w463],[w210,w215,w252,w345,w448,w463],[w210,w215,w260,w331,w422,w463],[w210,w215,w260,w345,w422,w433],[w210,w222,w260,w345,w422,w463],[w210,w235,w260,w345,w422,w463],[w210,w260,w286,w315,w422,w463],[w210,w260,w311,w345,w422,w463],[w210,w260,w313,w315,w345,w422],[w210,w260,w333,w422,w444,w463],[w210,w260,w345,w422,w439,w444],[w210,w260,w345,w422,w457,w463],[w210,w315,w345,w422,w448,w463],[w212,w260,w345,w422,w457,w463],[w212,w315,w345,w422,w448,w463],[w215,w221,w260,w345,w422,w463],[w215,w231,w260,w345,w422,w463],[w215,w233,w260,w345,w444,w463],[w215,w233,w345,w422,w448,w463],[w215,w234,w345,w422,w448,w463],[w215,w235,w247,w260,w422,w463],[w215,w235,w260,w361,w422,w463],[w215,w235,w345,w422,w448,w463],[w215,w240,w260,w345,w422,w463],[w215,w242,w260,w345,w422,w439],[w215,w242,w279,w345,w422,w463],[w215,w246,w260,w267,w422,w463],[w215,w247,w260,w315,w422,w463],[w215,w247,w260,w422,w444,w463],[w215,w247,w260,w422,w448,w463],[w215,w247,w422,w448,w463],[w215,w252,w260,w345,w422,w439],[w215,w252,w279,w345,w422,w463],[w215,w252,w312,w345,w422,w463],[w215,w253,w260,w345,w422,w439],[w215,w254,w260,w345,w422,w439],[w215,w254,w345,w422,w457,w463],[w215,w255,w260,w345,w422,w463],[w215,w260,w276,w345,w422,w463],[w215,w260,w278,w345,w448,w463],[w215,w260,w282,w345,w422,w463],[w215,w260,w284,w311,w422,w463],[w215,w260,w285,w313,w315,w422],[w215,w260,w285,w313,w345,w422],[w215,w260,w285,w313,w422],[w215,w260,w286,w304,w422,w463],[w215,w260,w286,w313,w315,w422],[w215,w260,w286,w313,w345,w422],[w215,w260,w286,w313,w422],[w215,w260,w286,w422,w444,w463],[w215,w260,w286,w422,w448,w463],[w215,w260,w286,w422,w457,w463],[w215,w260,w291,w315,w422,w463],[w215,w260,w293,w345,w422,w463],[w215,w260,w294,w296,w345,w422],[w215,w260,w294,w345,w422],[w215,w260,w303,w313,w345,w422],[w215,w260,w304,w313,w345,w422],[w215,w260,w304,w345,w444,w463],[w215,w260,w304,w345,w448,w463],[w215,w260,w304,w345,w457,w463],[w215,w260,w306,w345,w422,w463],[w215,w260,w310,w311,w345,w422],[w215,w260,w310,w345,w422],[w215,w260,w313,w323,w345,w422],[w215,w260,w313,w345,w422,w444],[w215,w260,w313,w345,w422,w448],[w215,w260,w313,w345,w422,w456],[w215,w260,w313,w345,w422,w457],[w215,w260,w315,w319,w345,w422],[w215,w260,w315,w320,w345,w422],[w215,w260,w315,w333,w422,w463],[w215,w260,w315,w340,w422,w463],[w215,w260,w315,w345,w422,w429],[w215,w260,w315,w345,w422,w439],[w215,w260,w315,w345,w422,w453],[w215,w260,w315,w356,w422,w463],[w215,w260,w318,w345,w422,w463],[w215,w260,w319,w345,w422],[w215,w260,w323,w345,w422,w439],[w215,w260,w323,w422,w427,w463],[w215,w260,w330,w422,w432,w463],[w215,w260,w331,w422,w444,w463],[w215,w260,w332,w345,w422,w439],[w215,w260,w332,w422,w439],[w215,w260,w332,w422,w439,w444],[w215,w260,w333,w345,w422,w439],[w215,w260,w333,w422,w439],[w215,w260,w333,w422,w439,w444],[w215,w260,w333,w422,w448,w463],[w215,w260,w333,w422,w457,w463],[w215,w260,w335,w422,w444,w463],[w215,w260,w340,w422,w444,w463],[w215,w260,w340,w422,w448,w463],[w215,w260,w340,w422,w457,w463],[w215,w260,w345,w377,w379,w422],[w215,w260,w345,w377,w422],[w215,w260,w345,w409,w422,w463],[w215,w260,w345,w422,w424],[w215,w260,w345,w422,w426],[w215,w260,w345,w422,w426,w427],[w215,w260,w345,w422,w429,w444],[w215,w260,w345,w422,w429,w448],[w215,w260,w345,w422,w431],[w215,w260,w345,w422,w431,w432],[w215,w260,w345,w422,w433,w444],[w215,w260,w345,w422,w439,w448],[w215,w260,w345,w422,w439,w454],[w215,w260,w345,w422,w439,w457],[w215,w260,w345,w422,w444,w445]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 148) (nx := s16_x_4) (decHints s16_P 361 [0xbc6e1f034f024f01,0x41f52dd54f3fd0,0xf13020e002f730df,0xf0e0526c0800530d,0xd00441a6f442f132,0xd3fab012f0b6f03,0x600c3f4d600e3f20,0xd4f300930df0000f,0xd04c42f830df32f9,0x22f6002116c001d3,0xf11002f8e4f0707,0xf005bf70ac4f02a3,0x2f0e02e5f5c5bf5b,0xc6f99443a62f2ba5,0xe6f72fd6f2b2b40f,0xbcb99a982f0199db,0xb9bf4fcb92f9f6fc,0xdc81f0a05f07f092,0x98b115f10a36f00a,0xcb17fcbcb1e398b3,0xf348b998b325f3cb,0x36d051fb2f347da2,0x27f935f3c2f952f3,0x47f3945f1b3337f4,0x2339dac339d2f1b9,0x80dad2f00a45f009,0x91fdc33805fa6d52,0x10f3b8f022e62f33,0xf11f2f0e2f57ffc,0xbaad3b2e837c11a5,0x13f5f11a03f0a883,0x77f388babb0a67f1,0x60f028b888b8b1e8,0xd0d885652e63e83,0x255f2f0d55f0df2f,0x5f86f70f88577455,0x813f44063850f886,0x38823867f]) s16_cfg (s16_l_4) s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w215,w260,w345,w422,w444,w446],[w215,w260,w345,w422,w444,w453],[w215,w260,w345,w422,w448,w449],[w215,w260,w345,w422,w448,w453],[w215,w260,w345,w422,w451,w463],[w215,w260,w345,w422,w452,w463],[w215,w260,w345,w422,w453],[w215,w260,w345,w422,w453,w457],[w215,w260,w345,w432,w448,w463],[w215,w260,w345,w434,w444,w463],[w215,w260,w351,w422,w444,w463],[w215,w260,w376,w422,w463],[w215,w260,w393,w422,w429],[w215,w267,w345,w422,w448,w463],[w215,w268,w315,w345,w422,w463],[w215,w268,w345,w422,w448,w463],[w215,w279,w315,w345,w422,w463],[w215,w286,w301,w315,w422,w463],[w215,w286,w315,w422,w448,w463],[w215,w286,w422,w448,w463],[w215,w296,w345,w422,w448,w463],[w215,w301,w345,w422,w448,w463],[w215,w301,w345,w422,w452,w463],[w215,w304,w312,w345,w422,w463],[w215,w304,w315,w345,w448,w463],[w215,w304,w345,w422,w448,w463],[w215,w304,w345,w448,w463],[w215,w308,w315,w345,w422,w463],[w215,w311,w345,w422,w448,w463],[w215,w312,w345,w422,w448,w463],[w215,w313,w315,w345,w422,w448],[w215,w313,w345,w422,w448],[w215,w315,w345,w402,w422,w463],[w215,w315,w345,w422,w433],[w222,w260,w345,w422,w444,w463],[w222,w260,w345,w422,w457,w463],[w224,w260,w315,w345,w422,w463],[w224,w260,w345,w422,w444,w463],[w235,w260,w315,w345,w422,w463],[w260,w286,w296,w315,w422,w463],[w260,w293,w296,w345,w422,w463],[w260,w294,w296,w345,w422],[w260,w296,w345,w422,w444,w463],[w260,w296,w345,w422,w451,w463],[w260,w315,w345,w379,w422,w463],[w296,w345,w422,w448,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 148) (nx := s16_x_4) (decHints s16_P 193 [0x20d7744bd03f4406,0xdbb23f97f77387f0,0x2ead11f0e670f03c,0x60d0d5571f5a7f00,0x75571f75f5504f1e,0xb7ffdbc34f077107,0x8ff4f16b82fa92f0,0x7c8fc8f00c8f2e7c,0xb07700e725f15f70,0x33f5cabb2f9c82fa,0x2fab75d001eab80f,0x6f48cb2f0cf4fabc,0x37f22333ca2ffbe,0x35d0b3f3341f4d1e,0x601f32d0601f00e,0x95f0b7fed0e0385f,0x7f3e920c7f01af6f,0xf0fe7f98b98b339d,0xe7f3e4f0217f08b9,0x777f27f013f7f02,0xe707703d7febc7f,0x2e3]) s16_cfg (s16_l_4) s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2))
def s16_x_5 := toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5 : 346 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w40,w215,w260,w345,w422,w448,w463],[w41,w215,w260,w345,w422,w448,w463],[w42,w215,w260,w345,w422,w444,w463],[w44,w215,w260,w345,w422,w444,w463],[w46,w47,w215,w260,w345,w422,w463],[w46,w130,w215,w260,w345,w422,w463],[w46,w171,w260,w345,w422,w463],[w46,w215,w252,w260,w345,w422,w463],[w46,w215,w260,w345,w422,w448,w463],[w47,w130,w215,w345,w422,w463],[w47,w171,w215,w260,w345,w422,w463],[w47,w210,w215,w260,w345,w422,w463],[w47,w215,w260,w345,w422,w444,w463],[w47,w215,w315,w345,w422,w463],[w51,w215,w260,w315,w345,w422,w463],[w51,w215,w260,w345,w422,w463],[w52,w79,w215,w260,w422,w463],[w52,w86,w215,w260,w422,w463],[w52,w130,w215,w260,w345,w422,w463],[w52,w171,w215,w260,w345,w422,w463],[w52,w215,w260,w315,w345,w422,w463],[w52,w215,w260,w345,w422,w444,w463],[w52,w215,w260,w345,w422,w448,w463],[w52,w215,w260,w393,w422,w463],[w54,w215,w260,w345,w422,w463],[w56,w215,w260,w345,w422,w463],[w73,w215,w260,w323,w422,w463],[w83,w215,w260,w315,w422,w463],[w83,w215,w260,w422,w463],[w89,w215,w260,w422,w444,w463],[w89,w215,w260,w422,w463],[w107,w215,w260,w315,w345,w422,w463],[w109,w130,w215,w260,w345,w422,w463],[w109,w171,w215,w260,w345,w422,w463],[w109,w215,w260,w315,w345,w422,w463],[w109,w215,w260,w345,w422,w463],[w118,w130,w215,w260,w345,w422,w463],[w119,w130,w215,w260,w345,w422,w463],[w119,w171,w260,w345,w422,w463],[w119,w215,w260,w345,w422,w448,w463],[w122,w260,w345,w422,w463],[w123,w130,w215,w260,w345,w422,w463],[w124,w171,w215,w260,w345,w422,w463],[w124,w215,w260,w345,w422,w444,w463],[w124,w215,w345,w422,w448,w463],[w130,w162,w215,w260,w345,w422,w463],[w130,w171,w215,w260,w345,w422,w463],[w130,w199,w215,w260,w345,w422,w463],[w130,w206,w215,w260,w345,w422,w463],[w130,w210,w215,w260,w345,w422,w463],[w130,w215,w235,w260,w345,w422,w463],[w130,w215,w247,w260,w345,w422,w463],[w130,w215,w247,w260,w422,w463],[w130,w215,w260,w315,w345,w422,w463],[w130,w215,w260,w323,w345,w422,w463],[w130,w215,w260,w345,w422,w444,w463],[w130,w215,w260,w345,w422,w448,w463],[w130,w215,w260,w361,w422,w463],[w130,w215,w345,w422,w448,w463],[w135,w215,w260,w345,w422,w444,w463],[w135,w215,w260,w345,w422,w463],[w149,w215,w260,w345,w422,w463],[w154,w171,w215,w260,w345,w422,w463],[w156,w171,w215,w260,w345,w422,w463],[w156,w215,w260,w345,w422,w444,w463],[w156,w215,w345,w422,w448,w463],[w157,w215,w345,w422,w463],[w159,w215,w345,w422,w463],[w161,w171,w215,w260,w345,w422,w463],[w162,w215,w260,w345,w422,w448,w463],[w168,w215,w260,w422,w463],[w171,w200,w215,w260,w345,w422,w463],[w171,w208,w215,w260,w345,w422,w463],[w171,w215,w242,w260,w345,w422,w463],[w171,w215,w252,w260,w345,w422,w463],[w171,w215,w260,w279,w345,w422,w463],[w171,w215,w260,w315,w345,w422,w463],[w171,w215,w260,w323,w345,w422,w463],[w171,w215,w260,w345,w422,w444,w463],[w171,w215,w260,w345,w422,w448,w463],[w171,w260,w315,w345,w422,w463],[w171,w260,w345,w422,w444,w463],[w175,w215,w260,w345,w422,w448,w463],[w175,w215,w260,w345,w422,w463],[w189,w215,w260,w345,w422,w463],[w194,w215,w260,w422,w463],[w195,w215,w260,w345,w422,w463],[w206,w215,w260,w345,w422,w448,w463],[w210,w215,w252,w260,w345,w422,w463],[w210,w215,w260,w345,w422,w448,w463],[w210,w260,w315,w345,w422,w463],[w210,w260,w345,w422,w444,w463],[w211,w260,w345,w422,w463],[w212,w215,w260,w345,w422,w448,w463],[w215,w222,w260,w345,w422,w463],[w215,w224,w260,w345,w422,w463],[w215,w233,w260,w345,w422,w463],[w215,w235,w260,w345,w422,w463],[w215,w242,w260,w345,w422,w444,w463],[w215,w242,w345,w422,w448,w463],[w215,w245,w345,w422,w463],[w215,w247,w260,w422,w463],[w215,w252,w260,w345,w422,w444,w463],[w215,w252,w345,w422,w448,w463],[w215,w254,w260,w345,w422,w444,w463],[w215,w260,w267,w345,w422,w463],[w215,w260,w268,w345,w422,w463],[w215,w260,w278,w345,w422,w463],[w215,w260,w279,w345,w422,w463],[w215,w260,w286,w315,w345,w422,w463],[w215,w260,w286,w315,w422,w463],[w215,w260,w286,w422,w463],[w215,w260,w296,w345,w422,w463],[w215,w260,w301,w345,w422,w463],[w215,w260,w304,w315,w345,w422,w463],[w215,w260,w304,w345,w422,w463],[w215,w260,w311,w345,w422,w463],[w215,w260,w312,w345,w422,w463],[w215,w260,w313,w315,w345,w422],[w215,w260,w313,w345,w422],[w215,w260,w315,w323,w345,w422,w463],[w215,w260,w315,w345,w422,w444,w463],[w215,w260,w315,w345,w422,w448,w463],[w215,w260,w315,w345,w422,w457,w463],[w215,w260,w323,w345,w422,w444,w463],[w215,w260,w323,w345,w422,w448,w463],[w215,w260,w323,w406,w422,w463],[w215,w260,w323,w422,w460,w463],[w215,w260,w331,w422,w463],[w215,w260,w333,w345,w422,w444,w463],[w215,w260,w333,w422,w444,w463],[w215,w260,w333,w422,w463],[w215,w260,w336,w345,w422,w448,w463],[w215,w260,w345,w358,w422,w463],[w215,w260,w345,w366,w422,w463],[w215,w260,w345,w373,w422,w463],[w215,w260,w345,w379,w422,w463],[w215,w260,w345,w381,w422],[w215,w260,w345,w401,w422,w463],[w215,w260,w345,w402,w422,w463],[w215,w260,w345,w422,w427,w463],[w215,w260,w345,w422,w428,w463],[w215,w260,w345,w422,w429],[w215,w260,w345,w422,w432,w463],[w215,w260,w345,w422,w433],[w215,w260,w345,w422,w434,w463],[w215,w260,w345,w422,w437,w463],[w215,w260,w345,w422,w438,w463],[w215,w260,w345,w422,w439],[w215,w260,w345,w422,w439,w444]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 346) (nx := s16_x_5) (decHints s16_P 2090 [0xf8fdb10be8fd8f,0x1df109f077861df3,0x9b0661df40b19f35,0x1df4113b29f3fc06,0xd0cd011c0aeb1256,0x18c100f8d472f117,0xe443f117bf6bfb7f,0x10b00d8f40f8bf3,0x2e0c6fe1f040f6b1,0xd09d00fbe2f0008f,0x9f1153f9bf1e300b,0x59fabf9cfb049f43,0xc60051fcbf4bbf11,0xf4100b1dbf1109f0,0x10e0323f0691f0eb,0x37b001100181df01,0xf339c0c0033fbf1e,0x307ffb80f005c033,0x41f90f10101e381f,0x3da3fdd96f42fa1f,0x110132f0e0c1f11c,0x32f1e1c0bdd20020,0x4fb1f1c1c1da6f4c,0x21e016b4f661e1cd,0x5020f000e1c4f50e,0x50e21e01106f0211,0xf3055204d02e144f,0xf10cf0269f412046,0xcf3531df279f201c,0x42e129f522f02102,0x32e0f8f561f023cf,0x5cf0200110774cf,0x30f1e6006cf50e20,0xe57e01e155d1f0e5,0xe66e01e1551e0111,0xe63e1a51df563e50,0x89f5cf20e0110e56,0xb2e0551e011000e5,0x10e0100441df02b2,0x2f0056f1162f152f,0xf05f35f96f57fac6,0xe100fe52e62fdc62,0x1df13b3b11e55e09,0x2f0ad16d16d0e107,0xad47fadad11a4f0d,0x9e100fe52ead45f,0x31df2b2b1101e55e,0xfe6f0a2f1a64f02e,0x7fbb55f60ff4f392,0x428f18f199f014f9,0xbb9fa9ff2f13f7cf,0x65fd31df3c21df00,0x60f1b03fa3f7c35f,0xf0e0f5f2a0f13fec,0x21f2e1b90f7c2250,0xd2e1bfbbb641df1b,0xf3f1116f94f54f05,0x1a7f94f25f1b12c1,0x1c9fb0f18cf104f1,0xb19cfe8f7b5e41e0,0x2fe1076f1a0f10,0x2070c0fc2f06e3ae,0x2020202093f0202,0x7000e703e70375f,0x30df0e0700e70770,0x111b202112230df2,0x1ec0a2fd9f1199f0,0x70f801df1acf155f,0x1bcf01b010b2f211,0x60f16fbc005dccf1,0xf00770ecfdcfe9f1,0xfd0e0acf14fecff3,0xfd03ec0f000aff9f,0x17b1a9fc0fc0f9d0,0x92f0d6ffcf111b0b,0x10c2f22e0382fd4f,0x315f0b3f8bf411df,0xf197fdcf11e0f9f0,0xe920df0020c0f0f1,0x9f1e920df00f1f01,0x2e00af7fdf1f7bbe,0x6c008f08f001e08f,0x2cc3fa4f85f9bcc,0x11020020bcc01bec,0xc6c2d10f83f1e2c0,0x1df11e2c91fed2c2,0x2e26e095f1131ff0,0x3222e095f1e021e3,0xf0066f38f1af1b0e,0x7f38f2afb0f1b0d0,0xec00b0901df19f0f,0xe07b03e4f0610f0,0xe31e130b01df03af,0x2fe06e3ae104fe05,0xe72114af06e3ae10,0xf6ae100fe2071210,0xf2f0a0f4e46bc602,0x12048fec0df1153f,0x111df031fe11df0,0x1df01b1012e0df20,0xdf013f66f11af081,0x1b0b00b9f1e0fbe0,0x6afa6f28f15af110,0x1158f1e14af22e14,0xe0f7afabfbb04a5f,0xfe0f0048fbe0df01,0x1e1b0fb0f111e053,0x1e0dfb0fb0f9c7af,0x1d41fe0f3e0df52f,0x43f2e12eb0f5e0df,0x43f6d8af6ce0f43f,0x3f9af43f43f1143f,0xfdb68f2f0df1bb04,0x1200201ba0f00b68,0xaf76faaf1ed0f100,0x21df01e13ed0f6bb,0xe40e23e43e1070f0,0x7e01e19e3ae1ee20,0xf10b71df3e3113e3,0x190f00776f0df1ca,0xf1ff0df600911df0,0xeaf9bf02f00b5fda,0x27f1000e1daf178f,0xaf111e4b0f110011,0x2f78f1ef0df440ce,0x143f2e10e4001df3,0xf2d78f416bf3f0df,0xe14201df3e41101d,0x7f00b5f6e3ae004f,0x1501df601dfd0f7,0x5e353f7d09f59f7e,0xcf225e311c0b11e0,0x71f79f0129f0e10,0x1b1ec13ec20df5e1,0xe03af038f901df00,0x333af4e320e7f7,0xcfa7fa9f60f1b1e3,0x202c0b0ecec99fb,0xe2fe9f1eec011020,0xf0faf01091df1eec,0xa71df3011df0217,0xf095f1e0700391df,0xe02e30e7077030f6,0x6e3004dae000fe14,0xdfccf004ffcf01e2,0xae21ec0fd9f8c411,0xc0fbd00aff9f0c0f,0x1df3711df0600f6e,0x8f0e040fdaf028,0x11df2c4e30c6fa8f,0x7bf4e13b11df060c,0x1df44cdd8f110e41,0x3e401c0b02e12221,0x8f4e606179f101cf,0x30df3364e0220e6f,0x3e1030df030df020,0x3e194f9cf1b0a0f0,0xb0f7fb9f1e4111e4,0xf111df13f1bd0f00,0xa0fa0fa2f811df93,0x1e05ea0f10012002,0xdf0101a721df24e1,0x1e0dfef0df0e0d81,0x71df0e1771df2b2b,0xf2b2b0e02b2b33f8,0xf65f42fb21df521d,0x2e2b821df2b621d,0xaf1921df13e2012b,0xfa21df03e20e2b15,0x20e2b0d6f5c0971d,0x11e01e23e02e2b6e,0x5e312e0df1091df,0xdf0e01e20a71df0e,0x21df31f86ffafd21,0xe102202e3f21df3e,0x2f0b71df01e11e2b,0x6caf60e01e20e40b,0xdf0144020e4670f,0x521df1ce71df013e,0xf131df7c431dfac,0xf1028f231df01019,0xf331df180f01d71d,0x292f80f081dff71d,0xf3e03e90f1b7c200,0x3281df3e31afff0d,0xb1190f2e022121df,0x14e3731df3631df1,0x45d51fb5f911dfbe,0x34e41b0090f1e11e,0xe0df001df2e94b34,0x307f481df2ecb4b5,0xf621df24f221df0e,0xdc905f9821df721d,0xf3dc31df131df64f,0x2ecb30e4b344b303,0x940e4b6afcb931df,0x81f9581dfa31df2e,0xf99421df321df82f,0xfb31df031df84f12,0xf922f9831df87fe5,0xbf210681df01291d,0xb0f5831df02236f0,0xc231df1921df83f0,0x1df4931df1b00b04,0xf0aaf103241df0f3,0xb1b1f331df0a21d,0xf83faaf3a31df1b1,0x1bdd431df57fb21d,0x1df0041df0bc31df,0xe75741df021334,0x61e56b4f3e63e120,0x25506f023e01e106,0xf72fdbfbbf5e0552,0xf12112e36e2de339,0xf8af1101df1ae41d,0x6251df63b3b8af58,0x3b3b113b3b0e185f,0x2e3bf41df3b051df,0x13b10e2661f31df1,0x151df2e60e3b158f,0x2e3b6e20e3b6b3f6,0x20f9e06e12000e7,0xe03e1007e3020f0e,0x30f9e06e1007e59,0xe1291df5e5030f0e,0xbf0211bf14af123,0xdf2e122113e234f0,0x2e1bf851df1bf751,0x1f6e57e000fe14e0,0x1df5e59e03e12e5d,0xf6c2f3e610bf1068,0xed20df2e02e2d20d,0x89f1e089f5e05e11,0x51df5c51df3e52e0,0xcf67e39e07e12e5b,0x83cf80e26cf26682,0xf0e2ade0dfaa869f,0x3faa646f64cf62c4,0x1e63f2e244f1e2ad,0xf41c9f3e1c9f2e15,0xdf0e12c00b025fe8,0x4061df3e42e12941,0x4e0fbf002e4f51df,0xfe349f8debfcbf,0x10b12af19f6e32e0,0x5e17e33e05e3d0f,0xf0caf0125e17e37e,0xf87e412e2110e2e3,0x5f85b2e8e4f8241d,0x88011dfc7f5b5b8a,0x23f261df711df75f,0xf0f361dfa11df15f,0x1df861f8741df37f,0x5b74f83c8c41dfb4,0xf5b9af8201df880e,0x1dfb11df9afa5fd7,0xfb6fd41dfc3ffc46,0xb8f41df051dfe41d,0x3e45b45f47f8e]) s16_cfg (s16_l_5) s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w215,w260,w345,w422,w444,w448,w463],[w215,w260,w345,w422,w444,w457,w463],[w215,w260,w345,w422,w447,w463],[w215,w260,w345,w422,w448,w457,w463],[w215,w260,w345,w422,w457,w463],[w215,w260,w352,w422,w463],[w215,w260,w361,w422,w463],[w215,w260,w370,w422,w463],[w215,w260,w380,w422,w463],[w215,w272,w345,w422,w463],[w215,w301,w345,w422,w463],[w215,w312,w345,w422,w463],[w215,w315,w345,w422,w448,w463],[w222,w260,w345,w422,w463],[w260,w296,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 346) (nx := s16_x_5) (decHints s16_P 212 [0xb00151dfed0baf1,0xdfbafe0f3261df01,0x1dfd2f251dfccc11,0x1df0b461df04c145,0x9e0ee0df1faf1476,0x1dfed68f501df7e3,0x78f3961df1b1f055,0xc2c0b0b68fd0fe0f,0xf0202651df20b0bc,0xf0b0bdd1c0b0b0b8,0x12e0bc61df0bd61d,0x2fe16e3ae006fe,0xe09e16e00e16e5ae,0x6e5ae09e17e06e3a,0x3fe16e5ae002fe1,0x611f6c71df6110e2,0x2fe16e4112e20e4,0xe467f51fb5fd71df,0x7afeaf1e06e42e11,0x7b7b2f0df1601df1,0xf756f971df7871df,0x1f081dff71dfe71d,0x481dfbb11b5f1bba,0xb7b007b7b581df7b,0x1df59f5e01e7b007,0x2e000fe353fc1f98,0xe25e0391dfbe06e3,0x1f191dfe81df000,0x21e01e3f81df326f,0x2e34e]) s16_cfg (s16_l_5) s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (s16_d_6_0 ++ s16_d_6_1)
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append s16_l_6_0 s16_l_6_1)
def s16_x_6 := toC16 s16_d_6
set_option maxHeartbeats 0 in
theorem s16_n_6 : 165 = s16_d_6.length := by decide +kernel
def s16_d_7 : List (List Nat) := [[w46,w215,w260,w345,w422,w463],[w47,w215,w260,w345,w422,w463],[w52,w215,w260,w345,w422,w463],[w73,w215,w260,w345,w422,w463],[w79,w215,w260,w345,w422,w463],[w86,w215,w260,w345,w422,w463],[w119,w215,w260,w345,w422,w463],[w124,w215,w260,w345,w422,w463],[w130,w215,w260,w345,w422,w463],[w156,w215,w260,w345,w422,w463],[w162,w215,w260,w345,w422,w463],[w171,w215,w260,w345,w422,w463],[w197,w215,w260,w345,w422,w463],[w206,w215,w260,w345,w422,w463],[w210,w215,w260,w345,w422,w463],[w215,w242,w260,w345,w422,w463],[w215,w252,w260,w345,w422,w463],[w215,w260,w315,w345,w422,w463],[w215,w260,w323,w345,w422,w463],[w215,w260,w345,w393,w422,w463],[w215,w260,w345,w406,w422,w463],[w215,w260,w345,w422,w444,w463],[w215,w260,w345,w422,w448,w463],[w215,w260,w345,w422,w460,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 165) (nx := s16_x_6) (decHints s16_P 896 [0x45b7e100e154f3e1,0xf8c1e13e46b04fe,0xe06e42e11e43ceb4,0xe026f11e02af16f1,0x373f00c3f2e028f5,0xe39d3302f2e34b2e,0x6e38debfb7d1e00,0x26e32e032e072f4e,0x294f0e210e276f0e,0x63f26e63f02e200e,0x21180f1101cd027f,0xe20e63f123f133f1,0xe63f0bd05c020c1,0xe12e63f2e2e2f3e2,0xe0c6f0e0e4f8e03,0x81fbe08e16e04e4,0xe0f7f4e07e16e52e,0x5fe14e30e0a8f0,0x58f09e16e3000cbe,0xfe15e522e093f2e0,0xb2e16e50e2fce005,0xe1d6f0e177f8e14,0x2e042e13d8e108e4,0x6e42e10e3042f04c,0x2200225e022000e2,0x1c1f126e04e2bf00,0xe04d6e00e2bf1a1f,0xf132f6e2bf001e25,0xac120f1dd4fa7fc4,0x6af005f02dd73fdc,0xf0e034f224fb4f00,0x30f042f12f05ec5,0xf61f3c52fd1f22f0,0x72f00dcac3e01ec5,0x9ec5f0bd035f0e30,0x4f0e0c7fbe04b00,0xf1b6f12e017e30e0,0x35e0a4f3e02e3174,0xe1220e12e06e32e0,0xe10e522112211222,0xf55022f0d2f0208f,0xeb20df4e21e1b20d,0xf2f044f5b21f50f2,0x247f006f1da6fe6f,0x15ed5f0e1264f1e1,0xf3e174f3d103f14f,0x84f0e416b1121f50,0xf61f8d7c55fa1f11,0xed5f123f165f1ed5,0x67f2e07cf3e02e19,0xe40e0bb0e0d7f0e0,0x4e16e3ae09e16e04,0x3e145f01e169f46f,0x18e40e113f0e1b7f,0x30f060f0110e2be,0x2f4e16e4112e20e4,0x39f2e16d01e149fb,0x1f7e4d5f11b8f2e1,0x87f1e15e431f6e41,0xe42e11e4d1f7d70f,0x1f01053f0b3f0e06,0x4f171f1000e24e0b,0x6f0e0d9f1e05e318,0x8e075f4e04e30e03,0xe010a2f0e02e34e2,0x7e355f8ce1f87f7,0x2e05e3bcbe3c5f4e,0xe0112e0110116e3,0x103f14f1d3f11f11,0x3f000e1000e12e4b,0xf2e4b012f9d0a5fe,0x86f0e0f4f282f92,0x37f25f15f2a3f01f,0xd4b1d41f9c91f18f,0xcd0f1f5e4bc2f4b5,0x6f0e201f1f07e4b0,0xf110f1281f3e212f,0x266f0e20e88f165,0x35f06c00e22d1e2,0x5e88f02e20e88f,0xe14e02e88f6e285f,0x3e50080f06fe004f,0x517f2e551f0e595f,0x3fe00bfe13e54b2e,0xf0e5e7f3e52e02d0,0x3e1b6f1d3f1be507,0x5f50f21f50f1131f,0xc1f1171f3e5b21fd,0x8f0fd52ffb48fe1f,0xe5b56f57f0fc18f3,0xced283f133f110f1,0xb96fe5f112f0f11c,0xf5b8cf4e5b0e13e5,0xca5fe3f05e5bec0d,0x70fd2f0060fa4f04,0xf5af1f3f7c40f48f,0x1e73f97ff5f1db18,0xc00bc004d0e075f0,0xc3e73fdcc5facdca,0x29b00200f05c06,0xfe1be73f0e03e73f,0x3e55e085f05fe009,0x9e522]) s16_cfg (s16_l_6) s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 24 = s16_d_7.length := rfl
def s16_d_8 : List (List Nat) := [[w215,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 24) (nx := s16_x_7) (decHints s16_P 30 [0xf23f9d72f6be2ffb,0xbf7ddb33f91f8df0,0xb5c0c8cebcd9c1e3,0xfc80fbd1e3bf40f9,0x7e3bf3c]) s16_cfg (s16_l_7) s16_n_7 rfl (by decide +kernel)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 1 = s16_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T : Nat := 16862297253065452034
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,9,11,13,14,15],[0,2,3,4,5,6,7,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_4 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 5063812098665367110
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x1e0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 8536140394893047414
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x1e0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 6086144813637719158
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s20_s_0
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,4,5,6,10,12,14],[0,3,7,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x5e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 6799976246779207262
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1e0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 6808983583474998910
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s22_s_0
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,6,9,10,11,12,14],[0,7,8,13,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0xcfe0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 1 = s22_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 16638239752757634790
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,5,6,7],[0,3,4])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1e0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 8639724766894651366
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(17361641481138401520,5,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,1)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(2,1,0)]),(1,[(2,2,0)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,5,6,7,8,9,10,12,13,14],[0,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 13 13 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,6,7,8,4,2,9,10,5,3,11,12,1]]
def s24_d_5 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 23 [0x88760e50e044321,0x2e1b0ba0e90e]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 6189203619081123814
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s22_B s22_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,5,6,7,8,9,10,12,13,14,18,21,22,23,24,26,28,30],[0,3,4,11,15,16,17,19,20,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w215,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x1efe0]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 1 = s25_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 17795682518166861558
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s26_s_0
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,4,5,6,7],[0,3])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w215,w260,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x1e0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 17651565131034195190
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s27_s_0
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,4,5,6,7,10,12,13,14,15],[0,3,8,9,11])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x7e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 8644228435242547190
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s28_B s26_B s26_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,4,5,6,7,8,9,10,12,13,14],[0,3,11,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 2 2 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,0,2,5,3,4,6]]
def s28_d_3 : List (List Nat) := [[w197,w315,w345,w422],[w215,w260,w345,w432],[w215,w260,w345,w434],[w215,w260,w357,w422],[w215,w260,w365,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 5 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w119,w215,w260,w345,w422],[w156,w215,w260,w345,w422],[w197,w215,w260,w345,w422],[w215,w260,w315,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 5) (nx := s28_x_3) (decHints s28_P 10 [0x2215061403]) s28_cfg (s28_l_3) s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 4 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w215,w260,w345,w422]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 4) (nx := s28_x_4) (decHints s28_P 12 [0x7e11e01e11e04235]) s28_cfg (s28_l_4) s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 6193707287429019638
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,4,5,6,7,8,9,10,12,13,14,18,20,21,22,23,24,26,28,30],[0,3,11,15,16,17,19,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w215,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x1cfe0]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 1 = s29_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 3996943527760625398
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,2,3,4],true) := mkSlice (w := 2) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (6124988953138320640,5,[1,2,4],false) := mkSlice (w := 8) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (1080880403494997760,5,[0,1,4],false) := mkSlice (w := 8) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(14757395258967641292,5,[0,2,3,4],true),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(6124988953138320640,5,[1,2,4],false),(4222189076152335,4,[0,1,4],false),(1080880403494997760,5,[0,1,4],false),(16557098929935,4,[0,1,3],false),(1095216660735,4,[0,1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
  · exact s30_s_4
  · exact s30_s_5
  · exact s30_s_6
  · exact s30_s_7
  · exact s30_s_8
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(1,[]),(8,[]),(4,[]),(6,[]),(4,[(2,0,2)]),(0,[]),(5,[]),(4,[(0,0,2)]),(4,[(2,0,1)]),(4,[(1,0,2)]),(6,[(2,1,2)]),(4,[(1,0,1)]),(2,[]),(2,[(2,1,0)]),(3,[]),(4,[(0,0,1)]),(6,[(1,1,2)]),(7,[(0,1,2)]),(4,[(2,2,1)]),(4,[(1,1,2)]),(2,[(0,0,1)]),(4,[(2,0,1),(1,2,3)]),(4,[(2,1,2)]),(2,[(1,0,1)]),(0,[(2,0,3),(1,1,4)]),(0,[(0,0,1)]),(4,[(2,0,2),(1,1,3)]),(4,[(2,2,0)]),(4,[(2,1,0)]),(3,[(2,1,0)]),(6,[(0,1,2)]),(2,[(2,1,0),(1,3,4)]),(4,[(2,1,2),(2,0,3)]),(2,[(1,0,1),(0,0,1)]),(3,[(2,1,0),(1,2,4)]),(3,[(2,1,0),(1,3,4)]),(0,[(1,0,1),(0,0,1)]),(0,[(2,3,1),(2,0,4)]),(0,[(1,0,3),(0,0,3)]),(3,[(1,0,1)]),(7,[(0,0,2)]),(4,[(0,0,2),(1,0,2)]),(7,[(0,1,2),(2,0,3)]),(4,[(2,0,1),(2,2,3)]),(4,[(2,2,0),(1,1,3)]),(4,[(2,1,0),(1,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,4,5,6,7,9,10,11,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29],[0,3,8,19,23,27,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 47 47 (Nat.pow 2 8 - 1) 24 8 (Nat.pow 2 8) (mkRep 8 24) (Nat.pow 2 192 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,5,6,7,4,9,8,14,10,11,15,12,13],[22,19,20,47,49,25,48,51,55,16,52,56,60,75,50,62],[21,58,63,66,77,78,76,65,74,53,54,18,57,24,27,67],[64,70,17,81,23,94,99,122,59,71,72,69,73,28,80,30],[84,107,105,100,106,113,111,132,131,32,68,29,61,79,119,85],[93,120,98,124,115,116,117,112,128,109,133,160,190,35,82,148],[232,83,212,87,86,95,92,90,89,91,96,31,149,101,26,123],[222,114,121,125,142,126,129,130,134,157,153,154,155,224,163,169],[110,191,97,39,36,34,37,33,172,186,231,118,102,104,103,174],[188,230,175,150,135,138,139,143,151,187,189,192,162,161,152,158],[156,159,166,168,182,180,179,183,181,185,195,196,197,194,88,108],[206,229,207,216,217,127,44,43,42,46,45,171,146,202,226,227],[208,203,193,173,145,144,210,219,225,204,220,164,199,40,177,176],[211,228,147,221,205,170,200,38,178,223,136,137,141,140,214,184],[165,201,41,209,213,167,215,198,218]]
def s30_d_4 : List (List Nat) := [[w28,w146,w215,w260,w345],[w28,w215,w250,w422,w488],[w34,w215,w260,w373,w488],[w48,w138,w215,w345,w463],[w48,w215,w258,w345,w463],[w63,w128,w215,w345,w463],[w63,w215,w250,w345,w463],[w79,w129,w215,w260,w463],[w128,w215,w345,w422,w466],[w129,w156,w260,w345,w463],[w138,w156,w345,w418,w463],[w138,w215,w346,w422,w463],[w142,w215,w345,w422,w463],[w146,w156,w260,w345,w463],[w147,w215,w260,w345,w463],[w148,w215,w345,w422,w463],[w215,w238,w260,w345,w422],[w215,w250,w345,w422,w466],[w215,w252,w260,w345,w466],[w215,w252,w260,w346,w463],[w215,w258,w346,w422,w463],[w215,w260,w345,w373,w466],[w215,w260,w345,w373,w471],[w215,w260,w345,w398,w466],[w215,w260,w346,w418,w463],[w215,w260,w346,w420,w463],[w215,w260,w364,w418,w463],[w215,w260,w365,w399,w422],[w215,w260,w386,w422,w488],[w217,w250,w345,w422,w463],[w217,w258,w345,w422,w463],[w217,w260,w346,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0x2]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 32 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w14,w215,w260,w345,w422,w463],[w16,w215,w252,w260,w345,w463],[w16,w215,w260,w345,w422,w469],[w16,w215,w260,w348,w422,w463],[w16,w215,w260,w393,w422,w463],[w17,w215,w260,w345,w422,w463],[w20,w138,w215,w345,w422,w463],[w20,w215,w237,w260,w345,w422],[w20,w215,w252,w260,w345,w463],[w20,w215,w258,w345,w422,w463],[w20,w215,w260,w344,w422,w463],[w20,w215,w260,w345,w418,w463],[w20,w215,w260,w345,w420,w463],[w20,w215,w260,w345,w422,w472],[w20,w215,w260,w346,w422,w463],[w20,w217,w260,w345,w422,w463],[w23,w215,w260,w345,w422,w463],[w26,w215,w260,w345,w422,w463],[w27,w215,w260,w345,w422,w463],[w28,w79,w215,w260,w422,w488],[w28,w94,w215,w260,w345,w422],[w28,w100,w215,w260,w345,w422],[w28,w138,w215,w345,w422,w480],[w28,w156,w260,w345,w422,w480],[w28,w182,w215,w260,w345,w422],[w28,w215,w227,w260,w345,w422],[w28,w215,w250,w345,w422,w463],[w28,w215,w252,w260,w345,w480],[w28,w215,w252,w260,w345,w488],[w28,w215,w258,w345,w422,w463],[w28,w215,w258,w345,w422,w480],[w28,w215,w260,w345,w418,w480],[w28,w215,w260,w345,w422,w469],[w28,w215,w260,w345,w422,w472],[w28,w215,w260,w345,w422,w494],[w28,w215,w260,w346,w422,w463],[w28,w215,w260,w348,w422,w488],[w28,w215,w260,w393,w422,w488],[w28,w217,w260,w345,w422,w480],[w29,w92,w215,w260,w345,w422],[w29,w215,w260,w345,w422,w488],[w32,w215,w260,w345,w422,w463],[w34,w79,w215,w260,w422,w463],[w34,w156,w260,w345,w422,w463],[w34,w215,w252,w260,w345,w463],[w34,w215,w260,w345,w373,w463],[w34,w215,w260,w345,w422,w483],[w34,w215,w260,w345,w422,w494],[w34,w215,w260,w393,w422,w488],[w35,w215,w260,w345,w422,w480],[w48,w215,w260,w345,w463,w480],[w62,w128,w215,w345,w422,w463],[w62,w215,w250,w345,w422,w463],[w62,w215,w252,w260,w345,w463],[w62,w215,w260,w345,w373,w463],[w62,w215,w260,w345,w398,w463],[w62,w215,w260,w345,w399,w422],[w62,w215,w260,w345,w422,w466],[w62,w215,w260,w365,w422,w463],[w62,w215,w260,w422,w463,w488],[w62,w225,w260,w345,w422,w463],[w63,w215,w260,w345,w393,w463],[w67,w215,w260,w345,w422,w463],[w74,w215,w260,w345,w422,w463],[w78,w215,w260,w345,w422,w463],[w79,w128,w215,w393,w422,w463],[w79,w156,w260,w393,w422,w463],[w79,w215,w250,w393,w422,w463],[w79,w215,w252,w260,w393,w463],[w79,w215,w252,w260,w463,w488],[w79,w215,w258,w345,w422,w463],[w79,w215,w260,w345,w422,w466],[w79,w215,w260,w348,w422,w463],[w79,w215,w260,w365,w422,w463],[w79,w215,w260,w373,w393,w463],[w79,w215,w260,w422,w463,w494],[w79,w215,w260,w422,w469,w488],[w79,w225,w260,w393,w422,w463],[w83,w215,w260,w422,w463,w488],[w92,w215,w260,w365,w422,w463],[w93,w215,w260,w345,w422,w463],[w94,w156,w260,w345,w422,w463],[w94,w215,w252,w260,w345,w463],[w94,w215,w260,w345,w418,w463],[w94,w215,w260,w406,w422,w463],[w94,w215,w260,w422,w463,w494],[w95,w215,w260,w393,w422,w463],[w128,w156,w345,w393,w422,w463],[w128,w215,w260,w345,w373,w463],[w129,w215,w260,w345,w393,w463],[w129,w215,w260,w345,w463],[w138,w156,w345,w422,w463,w480],[w138,w215,w260,w345,w418,w463],[w146,w215,w260,w345,w463],[w146,w215,w260,w345,w463,w480],[w152,w215,w260,w345,w422,w463],[w155,w215,w260,w345,w422,w472],[w156,w215,w260,w345,w399,w422],[w156,w215,w260,w345,w422,w466],[w156,w215,w260,w346,w422,w463],[w156,w215,w260,w400,w422,w463],[w156,w217,w260,w345,w422,w463],[w156,w225,w260,w345,w422,w463],[w156,w227,w260,w345,w422,w463],[w156,w237,w260,w345,w422,w480],[w156,w250,w345,w393,w422,w463],[w156,w252,w260,w345,w393,w463],[w156,w252,w260,w345,w463,w480],[w156,w256,w260,w345,w422,w480],[w156,w258,w345,w422,w463,w480],[w156,w260,w314,w345,w422,w463],[w156,w260,w345,w373,w393,w463],[w156,w260,w345,w418,w463,w480],[w156,w260,w345,w422,w463,w494],[w156,w260,w345,w422,w472,w480],[w156,w260,w365,w393,w422,w463],[w156,w260,w393,w422,w463,w488],[w160,w215,w260,w345,w422,w463],[w163,w215,w260,w345,w422,w463],[w169,w260,w345,w422,w463,w480],[w177,w215,w260,w345,w422,w463],[w178,w260,w345,w393,w422,w463],[w178,w260,w345,w422,w463,w480],[w202,w215,w260,w345,w422,w463],[w215,w216,w260,w345,w422,w463],[w215,w217,w252,w260,w345,w463],[w215,w219,w260,w345,w422,w463],[w215,w225,w252,w260,w345,w463],[w215,w225,w260,w422,w463,w488],[w215,w228,w260,w345,w422,w463],[w215,w243,w260,w345,w422,w463],[w215,w249,w250,w260,w345,w463],[w215,w250,w252,w260,w345,w463],[w215,w250,w260,w345,w373,w463],[w215,w250,w260,w422,w463,w488],[w215,w250,w345,w413,w422,w463],[w215,w250,w345,w422,w463,w483],[w215,w251,w258,w260,w345,w463],[w215,w252,w258,w260,w345,w463],[w215,w252,w260,w345,w348,w463],[w215,w252,w260,w345,w365,w463],[w215,w252,w260,w345,w463,w469],[w215,w252,w260,w345,w463,w472],[w215,w252,w260,w345,w463,w494],[w215,w252,w260,w393,w463,w488],[w215,w256,w260,w345,w422,w472],[w215,w257,w260,w345,w422,w463],[w215,w258,w260,w345,w418,w463],[w215,w258,w345,w406,w422,w463],[w215,w258,w345,w422,w463,w483]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 32) (nx := s30_x_4) (decHints s30_P 246 [0x7c6cdd5005b23d3d,0xb84f4d09c68c9920,0x6fd0b0b6ede0f67a,0x94f94fe0f84f94f3,0x4ac9c0fd3d04dac,0xbb0bc0111e023d3d,0xabac100309c18b44,0x23d3d0e02bb2c20,0x3319b005b9b0e601,0xfa4fa4fdb4c3ccb2,0xf3b3b2ccebeb5db4,0x7f5bdc26d322f2f0,0xfb4fb4f06d5b5d2b,0xc33a4fa4f0e2dc22,0xdfc881105b230fbe,0x22fab0e0130e00d0,0xf0eeb6100ab5b23,0xf01f0c0e01f2fb20,0xd0e9610f21dfc6c7,0xb2220f1c0e20f3c1,0x10c11e0dc7cab228,0x5b0ab01d2609011c,0xc1eebec3ab884400,0x1b1b99cb34cbb22e,0xbd7f0e211f2620f2,0xcb99c4f5]) s30_cfg (s30_l_4) s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w215,w258,w345,w422,w463,w486],[w215,w259,w260,w345,w422,w463],[w215,w260,w287,w345,w422,w463],[w215,w260,w297,w345,w422,w463],[w215,w260,w326,w345,w348,w463],[w215,w260,w345,w346,w422,w463],[w215,w260,w345,w349,w422,w463],[w215,w260,w345,w362,w422,w463],[w215,w260,w345,w369,w422,w463],[w215,w260,w345,w373,w413,w463],[w215,w260,w345,w373,w463,w494],[w215,w260,w345,w386,w422,w463],[w215,w260,w345,w389,w422,w463],[w215,w260,w345,w393,w422,w466],[w215,w260,w345,w393,w422,w471],[w215,w260,w345,w394,w422,w463],[w215,w260,w345,w403,w422,w463],[w215,w260,w345,w405,w422,w463],[w215,w260,w345,w416,w463,w469],[w215,w260,w345,w418,w463,w486],[w215,w260,w345,w418,w463,w494],[w215,w260,w345,w421,w463,w494],[w215,w260,w345,w422,w463,w466],[w215,w260,w345,w422,w463,w470],[w215,w260,w345,w422,w463,w474],[w215,w260,w345,w422,w463,w481],[w215,w260,w345,w422,w463,w482],[w215,w260,w345,w422,w463,w489],[w215,w260,w345,w422,w466],[w215,w260,w346,w422,w463],[w215,w260,w346,w422,w463,w480],[w215,w260,w364,w422,w463,w480],[w215,w260,w373,w393,w463,w488],[w215,w260,w393,w422,w463,w469],[w217,w260,w345,w393,w422,w463],[w217,w260,w345,w422,w463,w480]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 32) (nx := s30_x_4) (decHints s30_P 66 [0x6b813233223232dd,0xf5bf0fdb5d3212c5,0x7d7d3232322e7f00,0x5bcc3236630e6374,0xf10f3ded6c4d3d8c,0x4bc00ec4f29b2f7,0x49c]) s30_cfg (s30_l_4) s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (s30_d_5_0 ++ s30_d_5_1)
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append s30_l_5_0 s30_l_5_1)
def s30_x_5 := toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5 : 186 = s30_d_5.length := by decide +kernel
def s30_d_6 : List (List Nat) := [[w16,w28,w215,w260,w345,w422,w463],[w16,w79,w215,w260,w345,w422,w463],[w16,w215,w260,w345,w422,w463],[w20,w28,w215,w260,w345,w422,w463],[w20,w156,w215,w260,w345,w422,w463],[w20,w215,w260,w345,w422,w463],[w20,w215,w260,w345,w422,w463,w480],[w28,w47,w215,w260,w345,w463],[w28,w79,w215,w260,w345,w422,w463],[w28,w92,w215,w260,w345,w422],[w28,w156,w215,w260,w345,w422,w463],[w28,w176,w215,w260,w345,w422],[w28,w215,w217,w260,w345,w422,w463],[w28,w215,w252,w260,w345,w463],[w28,w215,w260,w345,w348,w422,w463],[w28,w215,w260,w345,w393,w422,w463],[w28,w215,w260,w345,w422,w463],[w28,w215,w260,w345,w422,w463,w480],[w28,w215,w260,w345,w422,w480],[w28,w215,w260,w345,w422,w488],[w29,w215,w260,w345,w422,w463],[w34,w215,w260,w345,w393,w422,w463],[w34,w215,w260,w345,w422,w463],[w35,w215,w260,w345,w422,w463],[w47,w215,w256,w260,w345,w463],[w62,w79,w215,w260,w345,w422,w463],[w62,w156,w215,w260,w345,w422,w463],[w62,w215,w260,w345,w393,w422,w463],[w62,w215,w260,w345,w422,w463],[w79,w156,w215,w260,w345,w422,w463],[w79,w215,w225,w260,w345,w422,w463],[w79,w215,w252,w260,w345,w463],[w79,w215,w260,w345,w422,w463,w469],[w79,w215,w260,w345,w422,w463,w480],[w79,w215,w260,w393,w422,w463],[w79,w215,w260,w422,w463,w488],[w83,w215,w260,w345,w422,w463],[w92,w156,w215,w260,w345,w422,w463],[w92,w215,w260,w315,w345,w422,w463],[w94,w215,w260,w345,w422,w463],[w94,w215,w260,w345,w422,w463,w480],[w95,w215,w260,w345,w422,w463],[w128,w215,w260,w345,w393,w422,w463],[w138,w215,w260,w345,w422,w463,w480],[w155,w156,w215,w260,w345,w422,w463],[w156,w215,w237,w260,w345,w422,w463],[w156,w215,w252,w260,w345,w463],[w156,w215,w256,w260,w345,w422,w463],[w156,w215,w260,w345,w365,w422,w463],[w156,w215,w260,w345,w422,w463,w472],[w156,w215,w260,w345,w422,w463,w488],[w156,w260,w345,w393,w422,w463],[w156,w260,w345,w422,w463,w480],[w169,w215,w260,w345,w422,w463],[w178,w215,w260,w345,w422,w463],[w198,w215,w260,w345,w422,w463],[w215,w217,w260,w345,w422,w463],[w215,w225,w260,w345,w422,w463],[w215,w227,w260,w345,w422,w463],[w215,w239,w260,w345,w422,w463],[w215,w244,w260,w345,w422,w463],[w215,w250,w260,w345,w393,w422,w463],[w215,w250,w260,w345,w422,w463],[w215,w252,w260,w345,w393,w463],[w215,w252,w260,w345,w463,w480],[w215,w252,w260,w345,w463,w488],[w215,w256,w260,w345,w422,w480],[w215,w258,w260,w345,w422,w463],[w215,w258,w260,w345,w422,w463,w480],[w215,w260,w314,w345,w422,w463],[w215,w260,w315,w345,w422,w463,w488],[w215,w260,w345,w348,w422,w463],[w215,w260,w345,w365,w422,w463],[w215,w260,w345,w373,w393,w463],[w215,w260,w345,w393,w413,w422,w463],[w215,w260,w345,w393,w422,w463,w483],[w215,w260,w345,w393,w422,w463,w494],[w215,w260,w345,w406,w422,w463,w480],[w215,w260,w345,w418,w463,w480],[w215,w260,w345,w422,w463,w469],[w215,w260,w345,w422,w463,w472],[w215,w260,w345,w422,w463,w480,w483],[w215,w260,w345,w422,w463,w480,w486],[w215,w260,w345,w422,w463,w480,w494],[w215,w260,w345,w422,w463,w494],[w215,w260,w363,w422,w463],[w215,w260,w393,w422,w463,w488],[w239,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 186) (nx := s30_x_5) (decHints s30_P 1365 [0x9b31f0e03c021f00,0xe1b03c0058b08f50,0xbc5001bbb0cb09b1,0xf044c30f21b1b32f,0xcfc1c40f3a18f942,0xb38f28f11f090c44,0xb1c24dd2e4001d8,0xb0b23048f52f4db,0x11e1b226e46cec0c,0xe01b1b0e121e4221,0xe0f0f8c021f031f2,0xe41b21e0110fd2,0xe0bed6d030f542f,0xf44c4421e01140e0,0xf63e23dbd4f30141,0xe2122dc44116bbe4,0x262f03c0022c0e10,0xb72fcccb05f4f014,0x8d4250f110f058f8,0x1144111e23e01e40,0xe40e0b52f000e10,0x5004441f5421bc00,0x119c4dc046d0e411,0x62f0e04ac4d8d00f,0xc008d050f00110e0,0x4e40e2001101b2c8,0x441e11e40fb68f00,0xf0050e092f82f1e1,0x11cc5e0ad9db2fa2,0xf9d0ad1e9d1e078f,0x9de2fd2f000e9dc2,0x8e057c88f50e051f,0x100e100f2f111e1b,0x1b1b27e912e9000e,0x220e103f0e10e03f,0xf6761f5c5c03f03f,0xfebeb13f0860f005,0x3b2da70fa8f98f40,0x823f71fbd0b8f60e,0xe83b70f33fbd860f,0xd8fc8f25f22815f2,0x8a90f880f2235f8b,0xf8a0f061f513f00e,0x380f45f30181f860,0x1f882bb55f2113e6,0x1f0d0d0e10e60e79,0xf766143f1e09b06a,0xd1b1f0e8f8b53fb0,0x3115008881f5766c,0xe78a0f8cb65f1e,0xf00791fc1f1163f0,0xe690f75fd2fcd773,0xf0cd00110e043f01,0x80e011008c0e07a1,0x10fbf8f01e80e14e,0x9f02d83f1e1881,0xa3f40f3385f93f,0x92f07229f319f11,0x6b0c0f39f11b0f1e,0xd0f00e6bd1f6b04e,0xc0f1e04d06bb3f0,0x3e15e1f49f56bc3f,0x1102e10f1f003e7d,0xf059f61eeb5c5c00,0x1f95f71f1c1fd3,0xfa5f0e923069f5,0x5f4e3f420fb5fec1,0xa79fd5f51fc00b0c,0x80fe5f63e31140f3,0x1340f40f2dbf5f26,0x44990e304f3f3f0e,0x70fa914f5e3f006f,0x126f01cc5f5116fa,0xf34f08b24f090f05,0xe7110ea16f00e502,0xfd3f1136fa0fa001,0x2f346fa34f2e3f3,0x1100d5f26f055c2f,0x1156f6d14f304f00,0x10e366fd1f02fa5f,0x7c89f01e3b1ea3e,0x99f07e13b76faa11,0xb86f11443e0b0e1f,0x23e01e41e10b44f0,0xc400440e23e0445e,0xe452f0e4f4f42f44,0x112e4054f72f001,0x1e2d13f860f84d4f,0x53f01e80e2d0e33f,0x6b002d75f845f05d,0xe093f11a9f1e085f,0xe03e100fd06b6e21,0xe16e21e01e15e21,0xe0c9fc9f93f5b9f5,0xe01b22e02e1b1e23,0x1f01f5c36f5c5c1,0xfeba6fbd96f63f36,0x2d9f0e5caabd3e33,0x5c5c0cce9f02eeb2,0x5cd6f10fc6febb6f,0x6332e0d0e3f3f366,0x1b6f91f60aff9f5e,0x2f12f2664f33180f,0x3e231e20e304f32e,0x1db1e6fdc22af1af,0xd0d64f33b3f612f6,0xa1f3e60e70d312f0,0xe95e0d1bb10d2c2,0x20020f0400914f90,0x3af040c4e9200119,0xf6f05e9224af0b0f,0x6f05bc07f9e6fb1f,0x27f0c17f9c10e925,0x9244990e09e3f99,0x7283f004e91e21e,0xb72f0eab1fb1082f,0x1be4f1e031f05afa,0x226af001b1b3c0e0,0xa61fa3e3b0e03e1b,0x3b70f83be5f5c5ca,0x7f24f01e3ba3fa3b,0x7af32e60e346f303,0x3f57fa6f47f673f6,0xf21e767f30e695f2,0x57f88196fa2b2f77,0xf1f01c6f86f5363b,0x6e1f118af51f00b2,0x5360ad07b77f6b03,0xf032d0f01f6f076f,0x66f33b617c19aff2,0xf27fac274f1e20e3,0x3c3f697f6b5f6c87,0x5b53f5b5b0065f2e,0xce021f007d55faaf,0xb9b02e7d2baf7d7d,0xb30f06f0bf5f3e0,0x7fe0f24f0ee0f00e,0x107f44f51c43e0ba,0x17f44f4110e420b2,0xc0f0e00e420b87f1,0xb02f7b0e9d27b97f,0xaf8d07b12fcd1e07,0x7b2daf2c0f018b1c,0xe15e21e01e1ad02e,0xe00e77b34f7b9e0d,0xf0764f90fd6f051,0x2f0e0772267fcb05,0x21e01e11e7051e0a,0x9e0de15e]) s30_cfg (s30_l_5) s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6 : 88 = s30_d_6.length := by decide +kernel
def s30_d_7 : List (List Nat) := [[w28,w215,w260,w345,w422,w463],[w47,w215,w260,w345,w463],[w79,w215,w260,w345,w422,w463],[w92,w215,w260,w345,w422,w463],[w136,w215,w260,w345,w422,w463],[w156,w215,w260,w345,w422,w463],[w176,w215,w260,w345,w422,w463],[w215,w252,w260,w345,w463],[w215,w256,w260,w345,w422,w463],[w215,w260,w315,w345,w422,w463],[w215,w260,w345,w393,w422,w463],[w215,w260,w345,w406,w422,w463],[w215,w260,w345,w422,w463,w480],[w215,w260,w345,w422,w463,w483],[w215,w260,w345,w422,w463,w488]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 88) (nx := s30_x_6) (decHints s30_P 610 [0x2e044fb3c35fdd44,0xe422009b8b05f11f,0x44c01d1140e1221,0x1db106c04cc5d2e4,0xb001e10e2fc441c2,0xe30e200c008c01e1,0xfc1ed1e702fe32b3,0x82cfd25f9c881e71,0xf21f005e7111e4b8,0xb4bbc118009bbba3,0xe0830f2e80e4b8d4,0xdb1001e7ac661e10,0xe70e4b32f2e4b001,0x10e050e070f0e01,0x2b222e74e060f0e,0xe76b50f6b41f6b0e,0xe00c1e0771e25e04,0xe1551e0d3f90f02f,0xe232e24b2e0c0f04,0x5e21e01e10e02b2,0xaa0e50e1ae09e13e,0x5e3aa2c10f31fa2f,0x2ffbcba7ff2f0e2f,0x6e571f1e5110e50b,0xe351f31bc1a0e5bd,0xfa74fa1e311d1ad1,0xf0e010e05001e350,0x556e21e0be38e015,0xae06c1e0331e21e0,0x6354f351f1131e2b,0xc164e2b1e723b0f2,0xe026c1f211c121a,0x21e0ad1190050a1f,0x5e00e27c2e2a0f3e,0xe0122ed1e23e05e2,0xce1ce515113e501f,0xe32b2b1e162f0e10,0xf2d1e3114d0e1015,0x71f2e51e341f2db1,0xd0e4b002e57e73e5,0xcdc173fe1f47f4b8,0xccd01e354f31d2f2,0x1f0e70f1f006e304,0xfd0f43f005e32b76,0x4b1e10e30e000ff0,0x2e3b80f2e13b3b1e,0x10ae10e4b003b81f,0x5e72b2b16e714b2e,0xd2e51e7116d0e100,0xf2030f81f2e0be5b,0xcc5dd1fa0f01e3b0,0xffbec1b3f63f91f0,0xd0fc3f3e01e31c2,0x2b83f2e2092f82f0,0x2e0b00bcd01e18e3,0x23f2e10b0b00bd1f,0xe12e02e7d4e109e1,0x3132e12b13e237f2,0x7b74f7bb1f7b17c1,0xf3e02e7b0e0f1f0,0xe7c1f2032f3e050d,0x4e09b011e08c1e01,0x5e78e04e7]) s30_cfg (s30_l_6) s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 15 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w215,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 15) (nx := s30_x_7) (decHints s30_P 37 [0xd2e34b51d5fb50c5,0xfc2b4b9b6c4bec3d,0x2bcb8b1cdb2bbb33,0x32b32b3c711f1e7]) s30_cfg (s30_l_7) s30_n_7 rfl (by decide +kernel)
def s30_x_8 := toC16 s30_d_8
theorem s30_n_8 : 1 = s30_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 384493667225042676
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s31_B s15_B s15_L (by decide +kernel)
def s31_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,4,5,6,7,9,10,11,12,13,14,15,16,18,20,22,24,26],[0,1,3,8,17,19,21,23,25,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_7 : List (List Nat) := [[w215,w260,w345,w422,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x1cfe0]) s31_cfg (LevelN_nil true s31_T 6) rfl rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 1 = s31_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def stop_T : Nat := 384493668066131702
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,9,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,6,[1,2,4,5],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3674993371882992384,5,[0,2,4,5],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348813882916864,7,[0,2,3,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3435973836,5,[0,2,3,4],true) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395255531667456,5,[0,2,3,4],true) := mkSlice (w := 34) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4222189076152335,5,[0,1,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,1,4,5],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1095216660735,5,[0,1,2,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1229782937960972288,4,[2,3,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1426085120,5,[1,2,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (6124988951712235520,4,[1,2,4],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (844437815230467,3,[0,4,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (216176080698999552,4,[0,4,5],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14355442855575552,3,[0,2,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (64424509455,4,[0,1,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1080880403243335680,4,[0,1,4],false) := mkSlice (w := 40) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3855,4,[0,1,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4,5],false),(3689348814741910323,9,[0,2,3,4,5],false),(1085102592571150095,7,[0,1,3,4,5],false),(71777214294589695,7,[0,1,2,4,5],false),(4294967295,9,[0,1,2,3,4],false),(18446744069414584320,8,[0,1,2,3,4],false),(1229782938247303441,5,[2,3,4,5],false),(6124988953138320640,6,[1,2,4,5],false),(1431655765,6,[1,2,3,4],false),(3674993371882992384,5,[0,2,4,5],false),(3689348813882916864,7,[0,2,3,4],false),(3435973836,5,[0,2,3,4],true),(14757395255531667456,5,[0,2,3,4],true),(4222189076152335,5,[0,1,4,5],false),(1080880403494997760,6,[0,1,4,5],false),(252645135,6,[0,1,3,4],false),(1095216660735,5,[0,1,2,5],false),(16711935,6,[0,1,2,4],false),(1229782937960972288,4,[2,3,4],false),(1426085120,5,[1,2,4],false),(6124988951712235520,4,[1,2,4],false),(844437815230467,3,[0,4,5],false),(216176080698999552,4,[0,4,5],false),(217020518463700992,4,[0,3,4],false),(14355442855575552,3,[0,2,4],false),(64424509455,4,[0,1,5],false),(1080880403243335680,4,[0,1,4],false),(3855,4,[0,1,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(25,[]),(7,[]),(27,[]),(14,[]),(8,[]),(20,[]),(19,[(2,2,1)]),(25,[(2,0,2)]),(3,[]),(24,[]),(26,[]),(14,[(2,0,3)]),(7,[(1,1,2)]),(17,[(1,0,2)]),(11,[]),(19,[(1,1,2)]),(7,[(2,1,2)]),(1,[(1,0,1),(0,2,5)]),(1,[(1,0,3),(0,2,5)]),(14,[(1,0,2)]),(10,[(1,0,1)]),(19,[(2,1,2)]),(4,[(1,0,2),(1,4,5)]),(10,[(1,0,3)]),(7,[(0,1,2)]),(1,[(2,1,3),(1,0,5)]),(10,[(1,0,3),(0,2,4)]),(17,[(1,0,3)]),(1,[(1,0,1),(2,5,3)]),(1,[(1,0,3),(2,5,1)]),(10,[(1,0,1),(1,3,4)]),(22,[]),(9,[]),(10,[(1,0,1),(0,2,4)]),(1,[(0,1,2),(1,0,5)]),(10,[(0,1,2),(1,0,4)]),(23,[(0,0,1)]),(1,[(0,0,3),(1,1,5)]),(1,[(0,0,2),(1,1,5)]),(1,[(1,0,1),(0,3,5)]),(1,[(2,3,1),(1,0,5)]),(1,[(1,0,1),(1,1,3)]),(8,[(0,2,3)]),(1,[(1,0,1),(1,3,5)]),(1,[(2,3,1),(2,2,5)]),(1,[(1,0,1),(2,3,5)]),(14,[(2,0,2)]),(4,[(1,0,2),(0,3,5)]),(1,[(1,0,3)]),(1,[(1,0,1)]),(1,[(1,0,1),(2,3,0)]),(4,[(1,0,4),(2,5,2)]),(1,[(2,3,0)]),(1,[(1,0,3),(2,5,2)]),(1,[(1,1,3)]),(1,[(2,2,3),(1,0,5)]),(1,[(1,0,1),(2,5,2)]),(1,[(2,1,3)]),(1,[(2,2,3),(1,1,5)]),(1,[(0,2,3)]),(1,[(2,3,1)]),(1,[(0,1,2),(1,0,5),(1,1,3)]),(10,[(1,0,3),(2,4,2)]),(10,[(1,0,1),(2,4,2)]),(1,[(0,1,3)]),(1,[(0,1,2)]),(1,[(2,2,3)]),(1,[(0,2,3),(1,0,5)]),(1,[(2,3,1),(1,2,5)]),(1,[(2,0,3),(1,1,5)]),(1,[(2,1,0),(1,3,5)]),(1,[(2,0,1),(1,3,5)]),(8,[(0,1,2)]),(1,[(2,0,3)]),(1,[(0,0,3)]),(1,[(0,0,2)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(1,[(0,1,3),(1,0,5)]),(1,[]),(1,[(2,3,0),(1,1,5)]),(1,[(2,1,3),(1,0,1)]),(1,[(1,0,3),(2,3,0)]),(4,[(1,0,2),(2,5,4)]),(1,[(2,1,3),(2,2,5)]),(3,[(2,0,4)]),(1,[(2,1,0)]),(1,[(0,2,3),(1,1,5)]),(19,[(0,1,2)]),(1,[(0,0,3),(1,0,1)]),(1,[(1,0,2),(2,5,3)]),(1,[(1,0,1),(2,2,5)]),(1,[(1,2,3)]),(1,[(2,2,0)]),(1,[(2,0,2),(1,3,5)]),(4,[(1,0,2),(2,5,3)]),(1,[(1,0,1),(2,5,3),(1,1,3)]),(1,[(1,0,1),(0,2,5),(1,1,3)]),(1,[(1,0,1),(0,2,5),(2,1,3)]),(1,[(1,0,1),(0,3,5),(1,1,3)]),(5,[]),(1,[(2,1,2)]),(1,[(2,0,2)]),(1,[(0,1,2),(1,3,5)]),(18,[]),(4,[(1,0,4),(0,3,5)]),(1,[(2,3,2)]),(4,[(1,0,2)]),(1,[(2,1,0),(2,3,5)]),(1,[(2,2,1)]),(4,[(1,0,4),(2,5,3)]),(1,[(0,0,3),(2,2,5)]),(15,[(0,0,2)]),(10,[(1,0,1),(0,3,4)]),(1,[(2,1,3),(2,0,3)]),(4,[(0,2,3),(1,0,5)]),(19,[(1,1,2),(0,1,2)]),(4,[(0,0,2)]),(1,[(1,1,2)]),(1,[(1,0,2)]),(1,[(1,0,3),(2,1,3)]),(1,[(0,0,1),(2,3,5)]),(1,[(0,0,1),(1,3,5)]),(1,[(1,0,1),(2,5,3),(1,0,3)]),(1,[(2,3,1),(2,0,1)]),(5,[(2,4,2),(1,0,5)]),(1,[(0,1,3),(2,0,3)]),(1,[(1,1,2),(2,5,3)]),(1,[(1,1,2),(0,3,5)]),(1,[(0,1,2),(2,0,5)]),(1,[(1,0,2),(0,3,5)]),(1,[(0,0,1),(2,2,5)]),(1,[(0,0,1),(1,2,5)]),(1,[(2,3,1),(2,2,5),(1,1,3)]),(5,[(1,2,4)]),(1,[(2,3,2),(2,1,5)]),(1,[(2,3,2),(1,1,5)]),(1,[(1,0,2),(2,2,3)]),(1,[(1,0,1),(2,2,3)]),(1,[(1,0,3),(0,2,3)]),(1,[(0,2,3),(2,0,2)]),(1,[(0,2,3),(1,0,1)]),(1,[(2,3,1),(1,1,3)]),(1,[(1,0,1),(2,3,1)]),(1,[(2,1,3),(1,2,5)]),(1,[(2,1,3),(2,0,5)]),(1,[(2,2,1),(1,1,3)]),(1,[(1,1,3),(2,5,0)]),(1,[(1,1,3),(1,0,3)]),(1,[(2,1,0),(1,1,3)]),(1,[(1,0,3),(0,1,3)]),(1,[(1,0,3),(0,1,2)]),(6,[]),(1,[(0,0,3),(1,0,3)]),(1,[(1,0,3),(1,0,1)]),(1,[(0,0,3),(1,2,5)]),(1,[(0,0,3),(2,1,5)]),(1,[(0,0,2),(2,1,5)]),(1,[(2,1,3),(2,3,1),(2,2,6)]),(1,[(1,0,3),(2,5,1),(1,1,3)]),(10,[(1,0,3),(2,4,1)]),(10,[(1,0,1),(2,4,3)]),(5,[(2,3,4)]),(5,[(2,4,2)]),(1,[(1,0,3),(2,2,3)]),(1,[(2,3,1),(2,0,3)]),(1,[(1,0,3),(2,3,1)]),(1,[(2,3,1),(2,0,5)]),(1,[(1,1,3),(2,0,3)]),(1,[(1,1,3),(2,0,1)]),(1,[(0,1,2),(2,3,5)]),(1,[(1,0,3),(0,1,5)]),(1,[(1,0,3),(2,1,0)]),(5,[(2,4,0)]),(4,[(1,0,4)]),(4,[(0,3,4),(1,0,5)]),(1,[(2,3,1),(2,1,3)]),(1,[(0,1,3),(1,1,3)]),(1,[(0,1,2),(1,1,3)]),(4,[(1,2,4),(1,0,2)]),(4,[(0,2,4),(1,0,5)]),(1,[(2,3,1),(2,2,5),(2,0,1)]),(1,[(2,1,3),(2,2,5),(2,0,3)]),(0,[(2,1,3),(1,0,5)]),(19,[(2,2,1),(1,0,3)]),(1,[(2,1,3),(1,0,5),(1,0,3),(2,7,1)]),(10,[(0,2,3),(1,0,4)]),(4,[(1,0,2),(0,3,5),(2,2,4)]),(5,[(1,0,4),(2,5,2)]),(5,[(1,0,2),(2,5,4)]),(4,[(1,2,4),(1,0,2),(0,3,6)]),(10,[(0,1,3),(1,0,4)]),(1,[(1,0,1),(2,5,3),(2,3,0)]),(10,[(2,0,2),(1,3,4)]),(10,[(2,0,1),(1,3,4)]),(10,[(1,0,1),(2,3,4)]),(13,[(1,1,3)]),(4,[(1,0,2),(2,2,4)]),(1,[(1,1,3),(2,0,5)]),(1,[(2,2,1),(1,0,3)]),(1,[(1,0,3),(2,2,5)]),(1,[(1,0,3),(2,1,5)]),(1,[(2,3,1),(2,2,5),(2,0,3)]),(1,[(2,3,1),(2,2,5),(1,0,3)]),(1,[(2,3,1),(2,2,5),(1,0,1)]),(1,[(2,1,3),(1,0,5),(2,0,3)]),(1,[(1,0,3),(2,5,1),(2,1,3)]),(1,[(2,1,3),(2,2,5),(1,0,3)]),(1,[(2,1,3),(1,0,5),(1,0,3)]),(12,[]),(1,[(0,1,2),(1,0,5),(1,0,3)]),(1,[(1,0,1),(2,3,0),(1,1,6)]),(1,[(1,0,3),(0,2,5),(1,0,1)]),(1,[(1,0,1),(0,2,5),(1,0,3)]),(16,[(1,1,3)]),(5,[(0,3,4)]),(1,[(2,3,2),(2,2,3)]),(1,[(2,1,2),(2,2,3)]),(1,[(1,2,3),(0,2,3)]),(1,[(1,1,2),(0,2,3)]),(5,[(2,4,2),(2,3,5)]),(1,[(2,1,2),(2,3,5)]),(1,[(2,1,2),(1,3,5)]),(1,[(2,3,0),(2,0,3)]),(1,[(2,3,0),(2,0,1)]),(1,[(2,0,2),(2,3,5)]),(1,[(0,0,2),(2,3,5)]),(1,[(0,0,2),(1,3,5)]),(1,[(2,0,1),(2,3,5)]),(1,[(2,3,2),(2,1,5),(2,2,3)]),(1,[(2,2,3),(1,0,5),(1,0,3)]),(1,[(2,2,3),(1,1,5),(1,0,1)]),(1,[(2,2,3),(1,0,5),(1,0,1)]),(1,[(1,0,1),(2,5,3),(2,3,1)]),(1,[(2,3,0),(1,0,3),(2,6,2)]),(1,[(2,3,0),(1,0,1),(2,6,2)]),(1,[(1,0,3),(2,5,1),(2,1,0)]),(1,[(1,0,3),(2,5,1),(1,0,1)]),(1,[(1,0,1),(0,3,5),(1,0,3)]),(25,[(0,0,2)]),(1,[(1,1,3),(2,3,1),(1,0,6)]),(10,[(2,1,3),(1,0,1)]),(8,[(0,1,3)]),(10,[(1,0,1),(1,1,3)]),(10,[(2,3,0),(1,0,3)]),(10,[(2,3,0),(1,0,1)]),(10,[(0,0,3),(1,0,1)]),(18,[(0,1,2)]),(10,[(0,1,2),(1,0,4),(1,1,3)]),(18,[(0,0,1)]),(2,[(0,0,2),(0,0,4)]),(6,[(0,1,2),(0,3,4)]),(14,[(0,0,2)]),(1,[(0,2,3),(1,1,5),(1,0,1)]),(1,[(2,0,2),(1,3,5),(0,2,3)]),(1,[(0,2,3),(1,0,5),(1,0,1)]),(1,[(2,3,1),(1,0,5),(2,1,3)]),(1,[(2,3,1),(1,0,5),(2,0,1)]),(1,[(2,0,1),(1,3,5),(2,3,1)]),(1,[(1,0,1),(2,3,1),(1,0,6)]),(1,[(2,0,3),(1,1,5),(2,1,3)]),(1,[(1,1,3),(0,1,3),(2,0,3)]),(1,[(1,1,3),(0,1,3),(1,0,6)]),(1,[(1,1,3),(2,0,1),(1,3,6)]),(1,[(1,1,3),(2,0,3),(1,1,6)]),(25,[(1,1,2)]),(5,[(1,2,4),(1,0,2)]),(7,[(2,2,0)]),(1,[(1,0,3),(2,1,0),(1,3,6)]),(1,[(1,0,3),(1,1,3),(2,6,0)]),(1,[(1,0,1),(1,3,5),(2,3,0)]),(1,[(1,0,3),(2,1,0),(2,3,6)]),(1,[(2,0,1),(1,3,5),(2,3,1),(2,2,7)]),(10,[(1,0,1),(0,3,4),(1,1,3)]),(10,[(1,0,1),(0,2,4),(1,1,3)]),(21,[]),(4,[(2,2,4),(1,1,5)]),(4,[(1,2,4),(1,0,2),(2,6,4)]),(4,[(2,4,0),(1,0,4),(2,6,3)]),(4,[(2,4,0),(1,0,2),(2,6,3)]),(7,[(1,0,2)]),(13,[(0,0,3)]),(7,[(1,0,2),(1,0,3)]),(16,[(0,0,3)]),(1,[(1,0,1),(2,5,2),(1,0,1),(2,7,4)]),(8,[(0,0,2),(0,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,4,5,6,7,9,10,11,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,34,36,37,38,39,41,42,43,44,45,46,47,48,50,52,54,56,58],[0,3,8,19,23,27,30,31,32,33,35,40,49,51,53,55,57,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 286 286 (Nat.pow 2 22 - 1) 42 22 (Nat.pow 2 22) (mkRep 22 42) (Nat.pow 2 924 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,3,6,5,9,7,4,10,8,12,14,13,11,16],[15,32,19,22,30,27,31,36,21,24,20,17,18,480,26,46],[23,301,570,29,25,33,28,286,42,40,292,291,297,299,296,300],[96,298,288,289,290,293,294,295,302,309,328,307,308,304,303,305],[338,340,116,377,51,526,117,287,315,104,306,364,330,317,313,339],[333,343,344,356,152,399,401,434,392,464,100,312,314,321,318,319],[324,320,316,325,329,351,337,342,345,353,395,360,362,367,369,371],[372,370,398,402,373,374,352,376,414,385,387,389,391,85,493,41],[47,112,88,72,354,436,311,310,335,348,393,326,322,336,331,332],[341,350,357,358,361,363,366,397,400,365,406,375,407,410,378,412],[380,384,435,123,125,439,446,441,499,550,323,327,386,196,347,346],[355,403,405,349,409,411,379,413,415,381,417,382,383,420,422,394],[396,408,159,429,437,189,188,183,443,472,457,510,519,542,560,45],[185,428,184,214,334,359,368,404,419,421,423,388,390,430,432,35],[554,447,444,532,495,534,483,453,454,467,455,466,452,477,521,546],[566,559,558,83,162,44,50,134,105,57,60,52,239,97,416,418],[424,425,426,431,438,433,179,63,62,581,487]]
def stop_d_3 : List (List Nat) := [[w378,w380,w413,w463]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w33,w260,w378,w422,w488],[w33,w345,w378,w422,w483],[w34,w215,w373,w412,w488],[w69,w215,w345,w422,w501],[w72,w215,w345,w463,w501],[w98,w215,w422,w463,w501],[w215,w345,w425,w463,w501],[w215,w345,w440,w455,w463],[w215,w345,w440,w463,w483],[w215,w384,w413,w422,w463],[w260,w378,w380,w393,w463],[w260,w379,w380,w392,w463],[w265,w345,w378,w422,w463],[w345,w373,w378,w413,w463],[w345,w378,w422,w463,w496],[w379,w380,w413,w463,w501]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 5 [0x4cccc4cc]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 16 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w0,w33,w260,w379,w422,w488],[w0,w260,w379,w380,w393,w463],[w4,w34,w215,w260,w373,w488],[w4,w34,w215,w270,w345,w422],[w4,w54,w215,w260,w381,w488],[w4,w54,w215,w270,w345,w463],[w4,w68,w215,w260,w345,w422],[w4,w70,w215,w260,w345,w463],[w4,w71,w215,w260,w345,w463],[w4,w260,w379,w380,w393,w463],[w4,w260,w379,w380,w463],[w10,w215,w260,w327,w345,w468],[w11,w70,w215,w260,w345,w463],[w11,w94,w215,w262,w422,w463],[w11,w94,w215,w264,w422,w463],[w11,w94,w218,w260,w422,w463],[w11,w97,w215,w260,w422,w463],[w13,w68,w215,w260,w345,w422],[w13,w71,w215,w260,w345,w463],[w13,w94,w218,w260,w422,w463],[w13,w97,w215,w260,w422,w463],[w22,w94,w215,w260,w422,w463],[w31,w94,w215,w260,w422,w463],[w33,w215,w345,w422,w483,w501],[w33,w260,w345,w378,w422,w463],[w33,w260,w379,w422,w488,w501],[w33,w345,w379,w422,w483,w501],[w34,w54,w215,w270,w345,w500],[w34,w54,w215,w345,w483,w501],[w34,w66,w215,w260,w345,w422],[w34,w70,w215,w260,w345,w500],[w34,w71,w215,w260,w345,w500],[w34,w141,w215,w260,w373,w488],[w34,w215,w260,w373,w391,w488],[w34,w215,w260,w373,w488,w501],[w34,w215,w270,w345,w422,w501],[w34,w215,w270,w345,w422,w504],[w34,w215,w345,w373,w412,w463],[w34,w215,w345,w373,w483,w501],[w34,w215,w345,w412,w422,w494],[w34,w215,w345,w422,w485,w494],[w34,w215,w345,w422,w494,w497],[w34,w215,w345,w422,w498,w501],[w34,w218,w345,w422,w483,w501],[w54,w68,w215,w260,w345,w500],[w54,w215,w260,w345,w397,w463],[w54,w215,w260,w345,w463,w493],[w54,w215,w260,w381,w488,w501],[w54,w215,w260,w392,w463,w488],[w54,w215,w266,w345,w463,w501],[w54,w215,w270,w345,w463,w501],[w54,w215,w270,w345,w463,w504],[w54,w215,w345,w381,w483,w501],[w54,w215,w345,w410,w463,w501],[w54,w215,w345,w463,w498,w501],[w58,w94,w215,w406,w463,w501],[w58,w215,w260,w345,w463,w493],[w58,w215,w273,w345,w463,w501],[w58,w215,w345,w463,w498,w501],[w59,w68,w215,w260,w345,w500],[w59,w215,w260,w345,w463,w493],[w59,w215,w345,w463,w498,w501],[w68,w215,w260,w345,w422,w501],[w69,w215,w260,w345,w422,w500],[w70,w215,w260,w345,w463,w501],[w71,w215,w260,w345,w463,w501],[w72,w215,w260,w345,w463,w500],[w88,w215,w406,w422,w463,w501],[w94,w215,w262,w422,w463,w501],[w94,w215,w262,w422,w463,w502],[w94,w215,w264,w422,w463,w503],[w94,w215,w345,w418,w463,w485],[w94,w215,w406,w418,w463,w501],[w94,w215,w412,w422,w463,w494],[w94,w215,w422,w463,w485,w494],[w94,w215,w422,w463,w494,w497],[w94,w215,w422,w463,w498,w501],[w96,w215,w422,w463,w494,w501],[w97,w215,w260,w422,w463,w501],[w98,w215,w260,w422,w463,w500],[w101,w215,w315,w422,w463,w501],[w128,w260,w379,w380,w463,w500],[w165,w260,w345,w392,w422,w463],[w180,w345,w422,w463,w494,w501],[w181,w260,w345,w422,w463,w478],[w181,w281,w345,w422,w463,w501],[w181,w345,w422,w463,w486,w501],[w215,w260,w345,w372,w387,w463],[w215,w260,w345,w373,w463,w493],[w215,w260,w345,w374,w392,w463],[w215,w260,w345,w382,w422,w463],[w215,w260,w345,w392,w421,w463],[w215,w260,w345,w395,w422,w463],[w215,w260,w345,w415,w463,w467],[w215,w260,w345,w418,w463,w493],[w215,w260,w345,w419,w463,w478],[w215,w260,w345,w421,w463,w478],[w215,w260,w345,w421,w463,w493],[w215,w260,w345,w422,w461,w463],[w215,w260,w345,w422,w463,w490],[w215,w260,w345,w425,w463,w500],[w215,w260,w345,w440,w441,w463],[w215,w260,w345,w440,w463],[w215,w260,w373,w380,w392,w463],[w215,w260,w384,w393,w422,w463],[w215,w262,w345,w422,w463,w478],[w215,w264,w345,w422,w463,w479],[w215,w266,w345,w373,w463,w501],[w215,w270,w345,w392,w422,w463],[w215,w273,w345,w418,w463,w501],[w215,w273,w345,w422,w463,w478],[w215,w302,w327,w345,w463,w501],[w215,w321,w327,w345,w463,w501],[w215,w321,w345,w430,w463,w501],[w215,w325,w345,w407,w463,w501],[w215,w342,w422,w463,w498,w501],[w215,w345,w372,w411,w463,w501],[w215,w345,w373,w412,w463,w494],[w215,w345,w373,w463,w494,w497],[w215,w345,w373,w463,w498,w501],[w215,w345,w374,w413,w463,w501],[w215,w345,w381,w422,w498,w501],[w215,w345,w404,w422,w463,w478],[w215,w345,w412,w421,w463,w494],[w215,w345,w413,w421,w463,w501],[w215,w345,w415,w463,w484,w501],[w215,w345,w418,w463,w485,w494],[w215,w345,w418,w463,w494,w497],[w215,w345,w418,w463,w498,w501],[w215,w345,w419,w463,w486,w501],[w215,w345,w421,w463,w485,w494],[w215,w345,w421,w463,w486,w501],[w215,w345,w421,w463,w494,w497],[w215,w345,w421,w463,w498,w501],[w215,w345,w422,w463,w478,w498],[w215,w345,w422,w463,w486,w493],[w215,w345,w422,w463,w493,w495],[w215,w345,w441,w455,w463,w501],[w215,w345,w441,w463,w483,w501],[w215,w373,w380,w413,w463,w501],[w215,w385,w413,w422,w463,w501],[w218,w260,w345,w422,w463,w493],[w218,w266,w345,w422,w463,w501],[w218,w345,w422,w463,w498,w501],[w260,w345,w373,w378,w393,w463],[w260,w345,w373,w379,w392,w463],[w260,w345,w378,w422,w463,w491],[w260,w345,w379,w422,w463,w490],[w260,w379,w380,w393,w463,w501],[w260,w379,w380,w413,w463,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 127 [0xccc0f6d67740e644,0x64f64f7d6bc0f6cc,0x46b4fc49c60e167d,0x1669d8d4644311df,0x5b1142b11540d60e,0xdfad4fc115b5b144,0xdfd11df1e955bf0,0xe1cd41dbf0dfbdbf,0xd149d442b6b0d6b0,0x4bbdbdb46b5b6b48,0xad6cb5b6b45b6b41,0xd159f1cd4bb6cbd4,0xd3d66c14d1d2b3d2,0x546c61]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w265,w345,w379,w422,w463,w501],[w345,w373,w379,w413,w463,w501],[w345,w379,w422,w463,w496,w501]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 7 [0x14d2b2dbb6c6d]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 153 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w33,w215,w260,w345,w422,w463],[w0,w33,w260,w345,w379,w422,w463],[w0,w215,w260,w345,w422,w463,w491],[w0,w215,w260,w379,w422,w463,w488],[w0,w260,w345,w373,w379,w393,w463],[w0,w260,w345,w379,w422,w463,w480],[w0,w260,w345,w379,w422,w463,w491],[w0,w260,w379,w422,w463,w488],[w1,w215,w260,w345,w383,w422,w463],[w2,w215,w260,w385,w393,w422,w463],[w3,w215,w260,w345,w372,w388,w463],[w3,w215,w260,w345,w372,w463],[w3,w215,w260,w388,w422,w463,w488],[w4,w30,w215,w260,w373,w393,w463],[w4,w30,w215,w260,w373,w463],[w4,w34,w54,w215,w260,w345,w463],[w4,w34,w65,w215,w260,w345,w422],[w4,w34,w92,w215,w260,w345,w422],[w4,w34,w176,w215,w260,w345,w422],[w4,w34,w176,w260,w345,w393,w422],[w4,w34,w215,w260,w345,w373,w463],[w4,w34,w215,w260,w345,w422,w480],[w4,w34,w215,w260,w345,w422,w488],[w4,w34,w215,w260,w345,w422,w494],[w4,w34,w215,w260,w393,w422,w488],[w4,w34,w218,w260,w345,w422,w463],[w4,w54,w65,w215,w260,w345,w463],[w4,w54,w176,w260,w345,w393,w463],[w4,w54,w215,w260,w345,w381,w463],[w4,w54,w215,w260,w345,w463,w494],[w4,w54,w215,w260,w393,w463,w488],[w4,w55,w215,w260,w345,w422,w463],[w4,w59,w215,w260,w345,w463,w494],[w4,w94,w215,w260,w393,w422,w463],[w4,w94,w215,w260,w422,w463,w494],[w4,w165,w260,w345,w393,w422,w463],[w4,w215,w260,w327,w345,w393,w463],[w4,w215,w260,w345,w373,w379,w463],[w4,w215,w260,w345,w373,w463,w480],[w4,w215,w260,w345,w373,w463,w494],[w4,w215,w260,w345,w374,w393,w463],[w4,w215,w260,w345,w374,w463],[w4,w215,w260,w345,w381,w422,w480],[w4,w215,w260,w345,w381,w422,w494],[w4,w215,w260,w345,w383,w422,w463],[w4,w215,w260,w345,w393,w418,w463],[w4,w215,w260,w345,w393,w421,w463],[w4,w215,w260,w345,w396,w422,w463],[w4,w215,w260,w345,w418,w463,w480],[w4,w215,w260,w345,w421,w463],[w4,w215,w260,w345,w421,w463,w494],[w4,w215,w260,w345,w422,w462,w463],[w4,w215,w260,w350,w393,w422,w463],[w4,w215,w260,w368,w393,w422,w463],[w4,w215,w260,w373,w380,w393,w463],[w4,w215,w260,w373,w380,w463],[w4,w215,w260,w373,w393,w463,w488],[w4,w215,w260,w373,w463,w488],[w4,w215,w260,w381,w393,w422,w488],[w4,w215,w260,w381,w422,w488],[w4,w215,w260,w385,w393,w422,w463],[w4,w215,w260,w393,w422,w459,w463],[w4,w215,w270,w345,w393,w422,w463],[w4,w220,w260,w345,w393,w422,w463],[w4,w227,w260,w345,w393,w422,w463],[w4,w260,w345,w373,w379,w393,w463],[w4,w260,w345,w373,w379,w463],[w4,w260,w345,w393,w422,w442,w463],[w5,w215,w260,w345,w396,w422,w463],[w6,w215,w260,w345,w441,w463],[w7,w88,w215,w260,w345,w422,w463],[w7,w215,w260,w345,w422,w462,w463],[w7,w260,w345,w393,w422,w442,w463],[w8,w215,w260,w345,w422,w462,w463],[w9,w215,w260,w345,w414,w463,w464],[w10,w92,w215,w260,w345,w422,w468],[w10,w215,w260,w345,w415,w463],[w10,w215,w260,w345,w415,w463,w468],[w10,w215,w260,w345,w422,w468,w488],[w11,w21,w94,w215,w260,w422,w463],[w11,w30,w94,w215,w260,w422,w463],[w11,w34,w215,w260,w345,w422,w480],[w11,w34,w215,w260,w345,w422,w494],[w11,w58,w94,w215,w260,w345,w463],[w11,w58,w176,w260,w345,w463,w480],[w11,w58,w215,w260,w345,w463,w494],[w11,w59,w215,w260,w345,w463,w494],[w11,w94,w162,w215,w260,w422,w463],[w11,w94,w215,w260,w345,w418,w463],[w11,w94,w215,w260,w393,w422,w463],[w11,w94,w215,w260,w422,w463,w488],[w11,w94,w215,w260,w422,w463,w494],[w11,w99,w215,w260,w345,w422,w463],[w11,w106,w215,w260,w345,w422,w463],[w11,w181,w260,w345,w422,w463],[w11,w181,w260,w345,w422,w463,w480],[w11,w215,w226,w260,w345,w422,w480],[w11,w215,w260,w327,w345,w463,w480],[w11,w215,w260,w342,w422,w463,w494],[w11,w215,w260,w343,w345,w422,w463],[w11,w215,w260,w345,w373,w393,w463],[w11,w215,w260,w345,w373,w463,w480],[w11,w215,w260,w345,w381,w422,w480],[w11,w215,w260,w345,w393,w418,w463],[w11,w215,w260,w345,w417,w463,w480],[w11,w215,w260,w345,w418,w442,w463],[w11,w215,w260,w345,w418,w463,w494],[w11,w215,w260,w345,w419,w463,w480],[w11,w215,w260,w345,w421,w463],[w11,w215,w260,w345,w421,w463,w480],[w11,w215,w260,w345,w421,w463,w494],[w11,w215,w260,w345,w422,w463,w491],[w11,w215,w260,w345,w422,w473,w480],[w11,w215,w262,w345,w422,w463,w480],[w11,w215,w264,w345,w422,w463,w480],[w11,w218,w260,w345,w422,w463,w480],[w11,w220,w260,w345,w422,w463,w480],[w11,w260,w345,w379,w422,w463,w480],[w12,w215,w260,w345,w422,w463,w491],[w12,w260,w345,w379,w422,w463,w491],[w13,w34,w215,w260,w345,w422,w480],[w13,w34,w215,w260,w345,w422,w488],[w13,w34,w215,w260,w345,w422,w494],[w13,w54,w215,w260,w345,w463,w494],[w13,w58,w215,w260,w345,w463,w494],[w13,w59,w215,w260,w345,w463,w494],[w13,w94,w215,w260,w393,w422,w463],[w13,w94,w215,w260,w422,w463,w488],[w13,w94,w215,w260,w422,w463,w494],[w13,w215,w260,w342,w422,w463,w494],[w13,w215,w260,w345,w373,w463,w494],[w13,w215,w260,w345,w381,w422,w494],[w13,w215,w260,w345,w393,w421,w463],[w13,w215,w260,w345,w418,w463,w494],[w13,w215,w260,w345,w421,w463],[w13,w215,w260,w345,w421,w463,w480],[w13,w215,w260,w345,w421,w463,w494],[w13,w218,w260,w345,w422,w463,w494],[w18,w260,w345,w379,w422,w463,w500],[w19,w54,w215,w260,w345,w463,w500],[w19,w215,w260,w345,w373,w463,w500],[w19,w218,w260,w345,w422,w463,w500],[w21,w94,w215,w260,w422,w463,w501],[w22,w215,w260,w345,w422,w463,w480],[w25,w215,w264,w345,w422,w463,w503],[w31,w215,w260,w345,w422,w463,w480],[w33,w215,w260,w345,w422,w463,w501],[w33,w215,w260,w345,w422,w483,w500],[w33,w215,w260,w345,w422,w491,w500],[w33,w215,w260,w379,w422,w488,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 153) (nx := stop_x_5) (decHints stop_P 345 [0xdf773b7471cc571,0xdf571570e15c0faf,0xe711cc13b710e8f0,0x73e674f74f551513,0x2e70e56ecb55db1e,0x3e17d778dfcd0f3b,0x43bc11df0dbd5b7d,0x150e170e49d7749d,0xad7b11df72e84f55,0xbfc1e166551bd1cf,0xb42b2b3b2b2b42b2,0x7141cf660e3c42b2,0x9f0df4cd40e783b4,0xdf77d75b5e73d70e,0xf9d713e7211df211,0x1774411111df111d,0xe65cd2b118d70d7,0x57752e73d764f64f,0x719940e7f0df4711,0x4dcdc661d4571154,0xd6c10f2d6cdd00f1,0xf43e17db7db4114,0xdd1971757157e0fe,0x1df76dabab0eac47,0x191cf2b2b5519991,0x47141cf4abab6655,0x1974d11972d110e7,0x571571570e1976c1,0x4f0f0e17474740e1,0x6694552b2b30f20f,0x9740f15b5b55abab,0xf0e194f59f01f00,0xb710f0e1cb1b5b70,0x4c0e0ed6ed61b15]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w33,w260,w345,w379,w422,w463,w501],[w33,w260,w345,w379,w422,w480,w500],[w33,w260,w345,w379,w422,w483,w500],[w33,w260,w345,w379,w422,w491,w500],[w33,w260,w379,w422,w488,w500],[w34,w54,w65,w215,w260,w345,w500],[w34,w54,w136,w215,w260,w345,w500],[w34,w54,w176,w260,w345,w393,w500],[w34,w54,w215,w260,w345,w463,w501],[w34,w54,w215,w260,w345,w483,w500],[w34,w54,w215,w260,w345,w494,w500],[w34,w54,w215,w260,w393,w488,w500],[w34,w58,w215,w260,w345,w494,w500],[w34,w59,w215,w260,w345,w494,w500],[w34,w65,w215,w260,w345,w422,w501],[w34,w68,w215,w260,w345,w422,w500],[w34,w94,w215,w260,w345,w422,w500],[w34,w94,w215,w260,w393,w422,w500],[w34,w94,w215,w260,w422,w463,w500],[w34,w94,w215,w260,w422,w480,w500],[w34,w94,w215,w260,w422,w488,w500],[w34,w94,w215,w260,w422,w494,w500],[w34,w102,w215,w260,w345,w422,w500],[w34,w140,w215,w260,w345,w422,w500],[w34,w141,w215,w260,w345,w373,w463],[w34,w141,w215,w260,w345,w422,w494],[w34,w183,w215,w260,w345,w422,w500],[w34,w183,w260,w345,w393,w422,w500],[w34,w215,w227,w260,w345,w422,w500],[w34,w215,w260,w270,w345,w422,w500],[w34,w215,w260,w342,w422,w480,w500],[w34,w215,w260,w342,w422,w494,w500],[w34,w215,w260,w345,w373,w391,w463],[w34,w215,w260,w345,w373,w463,w501],[w34,w215,w260,w345,w373,w480,w500],[w34,w215,w260,w345,w373,w483,w500],[w34,w215,w260,w345,w373,w494,w500],[w34,w215,w260,w345,w391,w422,w494],[w34,w215,w260,w345,w418,w480,w500],[w34,w215,w260,w345,w418,w494,w500],[w34,w215,w260,w345,w421,w480,w500],[w34,w215,w260,w345,w421,w494,w500],[w34,w215,w260,w345,w422,w477,w494],[w34,w215,w260,w345,w422,w492,w494],[w34,w215,w260,w345,w422,w494,w500],[w34,w215,w260,w345,w422,w494,w501],[w34,w215,w260,w345,w422,w498,w500],[w34,w215,w260,w347,w422,w488,w500],[w34,w215,w260,w368,w393,w422,w500],[w34,w215,w260,w373,w393,w488,w500],[w34,w215,w260,w373,w488,w500],[w34,w215,w260,w385,w422,w463,w500],[w34,w215,w270,w345,w393,w422,w500],[w34,w215,w270,w345,w422,w500],[w34,w218,w260,w345,w422,w463,w501],[w34,w218,w260,w345,w422,w480,w500],[w34,w218,w260,w345,w422,w483,w500],[w34,w218,w260,w345,w422,w494,w500],[w34,w218,w260,w393,w422,w488,w500],[w34,w227,w260,w345,w393,w422,w500],[w37,w215,w260,w345,w393,w422,w463],[w53,w215,w260,w345,w463,w501],[w54,w65,w215,w260,w345,w463,w501],[w54,w94,w215,w260,w463,w494,w500],[w54,w140,w215,w260,w345,w463,w500],[w54,w215,w260,w266,w345,w463,w500],[w54,w215,w260,w270,w345,w463,w500],[w54,w215,w260,w345,w381,w463,w501],[w54,w215,w260,w345,w381,w483,w500],[w54,w215,w260,w345,w381,w494,w500],[w54,w215,w260,w345,w410,w463,w500],[w54,w215,w260,w345,w463,w494,w501],[w54,w215,w260,w345,w463,w498,w500],[w54,w215,w260,w381,w393,w488,w500],[w54,w215,w260,w381,w488,w500],[w54,w215,w260,w393,w463,w488,w501],[w54,w215,w270,w345,w393,w463,w500],[w54,w215,w270,w345,w463,w500],[w55,w215,w260,w345,w422,w463,w501],[w58,w61,w215,w260,w345,w463,w500],[w58,w94,w215,w260,w345,w463,w501],[w58,w94,w215,w260,w406,w463,w500],[w58,w94,w215,w260,w463,w488,w500],[w58,w94,w215,w260,w463,w494,w500],[w58,w140,w215,w260,w345,w463,w500],[w58,w215,w260,w273,w345,w463,w500],[w58,w215,w260,w345,w463,w494,w501],[w58,w215,w260,w345,w463,w498,w500],[w59,w94,w215,w260,w463,w488,w500],[w59,w94,w215,w260,w463,w494,w500],[w59,w140,w215,w260,w345,w463,w500],[w59,w215,w260,w345,w381,w494,w500],[w59,w215,w260,w345,w463,w494,w501],[w59,w215,w260,w345,w463,w498,w500],[w60,w215,w260,w345,w463,w501],[w61,w215,w260,w345,w418,w463,w500],[w68,w215,w260,w345,w393,w422,w500],[w68,w215,w260,w345,w422,w494,w500],[w68,w215,w260,w345,w422,w500],[w70,w215,w260,w345,w393,w463,w500],[w70,w215,w260,w345,w463,w480,w500],[w70,w215,w260,w345,w463,w500],[w71,w215,w260,w345,w393,w463,w500],[w71,w215,w260,w345,w463,w494,w500],[w71,w215,w260,w345,w463,w500],[w75,w215,w260,w345,w422,w463,w501],[w75,w215,w260,w396,w422,w463,w500],[w75,w220,w260,w393,w422,w463,w500],[w88,w215,w260,w345,w422,w463,w501],[w88,w215,w260,w406,w422,w463,w500],[w88,w215,w260,w422,w462,w463,w500],[w88,w260,w393,w422,w442,w463,w500],[w94,w97,w215,w260,w422,w463,w500],[w94,w102,w215,w260,w422,w463,w500],[w94,w140,w215,w260,w422,w463,w500],[w94,w141,w215,w260,w345,w418,w463],[w94,w141,w215,w260,w422,w463,w494],[w94,w192,w215,w260,w422,w463,w500],[w94,w215,w218,w260,w422,w463,w500],[w94,w215,w260,w262,w422,w463,w500],[w94,w215,w260,w345,w418,w463,w477],[w94,w215,w260,w345,w418,w463,w501],[w94,w215,w260,w373,w393,w463,w500],[w94,w215,w260,w373,w463,w494,w500],[w94,w215,w260,w381,w393,w422,w500],[w94,w215,w260,w381,w422,w494,w500],[w94,w215,w260,w391,w422,w463,w494],[w94,w215,w260,w393,w418,w463,w500],[w94,w215,w260,w393,w421,w463,w500],[w94,w215,w260,w406,w418,w463,w500],[w94,w215,w260,w418,w463,w494,w500],[w94,w215,w260,w421,w463,w494,w500],[w94,w215,w260,w422,w463,w477,w494],[w94,w215,w260,w422,w463,w492,w494],[w94,w215,w260,w422,w463,w494,w500],[w94,w215,w260,w422,w463,w494,w501],[w94,w215,w260,w422,w463,w498,w500],[w94,w215,w260,w422,w468,w488,w500],[w94,w215,w260,w422,w473,w480,w500],[w94,w215,w262,w422,w463,w480,w500],[w94,w215,w262,w422,w463,w500],[w94,w215,w264,w422,w463,w480,w500],[w94,w215,w264,w422,w463,w500],[w94,w218,w260,w422,w463,w480,w500],[w94,w218,w260,w422,w463,w494,w500],[w94,w218,w260,w422,w463,w500],[w94,w227,w260,w393,w422,w463,w500],[w96,w215,w260,w422,w463,w494,w500],[w97,w215,w260,w422,w463,w480,w500],[w97,w215,w260,w422,w463,w494,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 153) (nx := stop_x_5) (decHints stop_P 303 [0xc4fb4f02f566a4f,0x1b4f0e4c1e002f6,0xf21f11f11cc1004c,0x12f6b12f6bd4f931,0xfcbcb0022fe4f3e0,0xdfaf0df122f0132,0xcbcbf4f942ff6faf,0xf052f672f062f52f,0x5f11e0d0f82f121,0x2f1e0fd6fd1007f1,0xf3e032f62f5e07d4,0x9c69f115f008d131,0x47110e092f9c092f,0xf56b25fa2f3e13e5,0x4579f25fd4f54035,0x50f51f450f6b41f,0x5f6b60f89f41f11f,0x9d70f05460f17f54,0xf451f2cf0070f51f,0xfb2f0d79f31f0099,0x55f6b61f6b6b1b79,0x27f61f540e055f6b,0x1f311df5c2f6b71f,0x6b37f6d2f5400547,0x3e12e5437f6547f,0x4f30f1d2f0fc111f,0xf6d40ad472f0e01e,0x21f0bd421f2e0465,0x2f61b0e04a2f20f4,0xf75f194f120e2f6e,0x7b0a9f10085f6f2,0x100f03f107b085f6,0xb1e013f613f1095f,0x4d17b0e0157f2d17,0x7b006c17b0181f00,0xb0a5f059f59f40f1,0xf0f17b0dd17]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w97,w215,w260,w422,w463,w500],[w99,w215,w260,w345,w422,w463,w501],[w101,w119,w215,w260,w422,w463,w500],[w101,w215,w260,w315,w422,w463,w500],[w101,w215,w260,w422,w463,w501],[w105,w215,w260,w345,w463,w480,w500],[w106,w215,w260,w345,w422,w463,w501],[w111,w181,w260,w345,w422,w463,w500],[w121,w215,w260,w327,w345,w463,w500],[w121,w215,w260,w345,w430,w463,w500],[w125,w215,w260,w325,w345,w463,w500],[w127,w215,w260,w345,w372,w463,w500],[w128,w215,w260,w345,w374,w463,w500],[w128,w215,w260,w345,w421,w463,w500],[w128,w215,w260,w373,w380,w463,w500],[w128,w215,w260,w385,w422,w463,w500],[w128,w260,w345,w373,w379,w463,w500],[w134,w215,w260,w345,w441,w463,w500],[w137,w215,w260,w345,w415,w463,w500],[w138,w181,w260,w345,w422,w463,w500],[w138,w215,w260,w345,w419,w463,w500],[w138,w215,w260,w345,w421,w463,w500],[w139,w260,w345,w379,w422,w463,w500],[w140,w215,w260,w342,w422,w463,w500],[w140,w215,w260,w345,w373,w463,w500],[w140,w215,w260,w345,w381,w422,w500],[w140,w215,w260,w345,w418,w463,w500],[w140,w215,w260,w345,w421,w463,w500],[w140,w218,w260,w345,w422,w463,w500],[w141,w215,w260,w345,w373,w463,w494],[w141,w215,w260,w345,w418,w463,w494],[w141,w215,w260,w345,w421,w463,w494],[w165,w260,w345,w393,w422,w463,w501],[w180,w260,w345,w422,w463,w494,w500],[w181,w260,w281,w345,w422,w463,w500],[w181,w260,w345,w422,w463,w480,w501],[w181,w260,w345,w422,w463,w486,w500],[w181,w260,w345,w422,w463,w501],[w207,w215,w260,w327,w345,w463,w501],[w215,w227,w260,w327,w345,w463,w501],[w215,w227,w260,w345,w430,w463,w501],[w215,w229,w260,w345,w422,w463,w501],[w215,w260,w266,w345,w373,w463,w500],[w215,w260,w273,w345,w418,w463,w500],[w215,w260,w302,w327,w345,w463,w500],[w215,w260,w321,w327,w345,w463,w500],[w215,w260,w321,w345,w430,w463,w500],[w215,w260,w325,w345,w347,w463,w501],[w215,w260,w325,w345,w407,w463,w500],[w215,w260,w327,w345,w468,w500],[w215,w260,w342,w422,w463,w494,w501],[w215,w260,w342,w422,w463,w498,w500],[w215,w260,w343,w345,w422,w463,w501],[w215,w260,w345,w372,w388,w463,w501],[w215,w260,w345,w372,w411,w463,w500],[w215,w260,w345,w373,w391,w463,w494],[w215,w260,w345,w373,w463,w492,w494],[w215,w260,w345,w373,w463,w494,w501],[w215,w260,w345,w373,w463,w498,w500],[w215,w260,w345,w374,w393,w463,w501],[w215,w260,w345,w374,w413,w463,w500],[w215,w260,w345,w381,w422,w494,w501],[w215,w260,w345,w381,w422,w498,w500],[w215,w260,w345,w383,w422,w463,w501],[w215,w260,w345,w391,w421,w463,w494],[w215,w260,w345,w393,w421,w463,w501],[w215,w260,w345,w396,w422,w463,w501],[w215,w260,w345,w413,w421,w463,w500],[w215,w260,w345,w415,w463,w468,w501],[w215,w260,w345,w415,w463,w484,w500],[w215,w260,w345,w418,w463,w477,w494],[w215,w260,w345,w418,w463,w492,w494],[w215,w260,w345,w418,w463,w494,w501],[w215,w260,w345,w418,w463,w498,w500],[w215,w260,w345,w419,w463,w480,w501],[w215,w260,w345,w419,w463,w486,w500],[w215,w260,w345,w421,w463,w477,w494],[w215,w260,w345,w421,w463,w480,w501],[w215,w260,w345,w421,w463,w486,w500],[w215,w260,w345,w421,w463,w492,w494],[w215,w260,w345,w421,w463,w494,w501],[w215,w260,w345,w421,w463,w498,w500],[w215,w260,w345,w422,w462,w463,w501],[w215,w260,w345,w422,w463,w478,w494],[w215,w260,w345,w422,w463,w480,w493],[w215,w260,w345,w422,w463,w488,w493],[w215,w260,w345,w422,w463,w491,w501],[w215,w260,w345,w441,w455,w463,w500],[w215,w260,w345,w441,w463,w483,w500],[w215,w260,w345,w441,w463,w501],[w215,w260,w371,w385,w393,w463,w500],[w215,w260,w373,w380,w393,w463,w501],[w215,w260,w373,w380,w413,w463,w500],[w215,w260,w373,w385,w393,w463,w500],[w215,w260,w385,w393,w422,w463,w501],[w215,w260,w385,w413,w422,w463,w500],[w215,w260,w385,w422,w463,w494,w500],[w215,w261,w345,w422,w463,w488,w501],[w215,w262,w345,w422,w463,w480,w501],[w215,w262,w345,w422,w463,w480,w502],[w215,w264,w345,w422,w463,w480,w503],[w215,w270,w345,w393,w422,w463,w504],[w215,w273,w345,w422,w463,w480,w501],[w215,w345,w404,w422,w463,w480,w501],[w215,w345,w422,w463,w480,w485,w494],[w215,w345,w422,w463,w480,w494,w497],[w215,w345,w422,w463,w480,w498,w501],[w215,w345,w422,w463,w486,w494,w501],[w215,w345,w422,w463,w488,w498,w501],[w215,w345,w422,w463,w494,w495,w501],[w218,w260,w266,w345,w422,w463,w500],[w218,w260,w345,w422,w463,w494,w501],[w218,w260,w345,w422,w463,w498,w500],[w260,w265,w345,w379,w422,w463,w500],[w260,w345,w373,w379,w393,w463,w501],[w260,w345,w373,w379,w413,w463,w500],[w260,w345,w379,w422,w463,w491,w501],[w260,w345,w379,w422,w463,w496,w500],[w260,w379,w380,w393,w463,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 153) (nx := stop_x_5) (decHints stop_P 476 [0xb5f1e1b5f61b101f,0xb6b1b1940991e1bb,0x2b23f5465b6162b6,0x165b6151545423f6,0x9644649165b54545,0x43f33f0b9f51465b,0x563f589f91f53f20,0x89f91f43f512053f,0x1f673f6c5f553e15,0xf2f0f4f6b6b1b6ba,0x5f46d5fa1f73fc5f,0x11df011df1e06bd,0x5fb1f01fb1f1d440,0x93fbbbb83f4661be,0x9f7467f62b6b83f6,0x7f6a3fa2f677f74c,0x606f466f5f54b3f7,0x6fe4f16f616b0f5f,0x7f5c3f6b6b1b87f1,0xf41680f46626f479,0xa7f565b6b026f536,0x6f546ba7f05b7f46,0xf96d3f7dbc7f7db4,0x466d7f54bbd3f556,0x743cf6130d7f6e7f,0x6b0f7f608f466f7f,0x18f46d9f744cf65b,0x6f4661b65b6bd9f6,0xe9f9508f5c28f156,0x9b38f55c2f56f19b,0xf54f9f5e3f4661b1,0xb5cf6bf9f1e9555c,0xe30550af5f3f46b6,0x76f504f466cfc1f0,0xf47cf833054bb6cf,0xbcb1be0f1b07cf1a,0xcb1b914f927f94fc,0xb1b914f927f57fcb,0x1b9d1f927f81fcbc,0x5f89fb2f89f3c0df,0x61ff2f1c1c1b48f1,0x68f927f1c1c1b58f,0xdbab5b46f03f0e19,0xbab5bc7f95f0e10e,0x3f13fb1fd01df0ed,0xf11b28fcb86f71fd,0xfa11dff7fa5fe01d,0xd78f1be9f19b9b86,0x901df78f33f191f5,0x69f1b38f9b9b5dbb,0x1df927f59f59f88f,0xa4f913059f88f9ba,0x8cf2af5c1f698f20,0x69cf62bbb76f98f6,0x51209cf5acf563af,0x1e84fc1f23f676f6,0xe2b3e020c0f2b2e0,0x2b3d2bcd1]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 419 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w215,w260,w345,w379,w422,w463],[w0,w260,w345,w379,w422,w463],[w3,w215,w260,w345,w388,w422,w463],[w4,w30,w215,w260,w393,w422,w463],[w4,w34,w215,w260,w345,w393,w422,w463],[w4,w34,w215,w260,w345,w422,w463],[w4,w36,w215,w260,w345,w393,w422,w463],[w4,w54,w215,w260,w345,w393,w463],[w4,w54,w215,w260,w345,w463],[w4,w64,w215,w260,w345,w393,w422,w463],[w4,w64,w215,w260,w345,w422,w463],[w4,w65,w215,w260,w345,w393,w422,w463],[w4,w65,w215,w260,w345,w422,w463],[w4,w92,w215,w260,w345,w393,w422,w463],[w4,w176,w215,w260,w345,w393,w422,w463],[w4,w176,w260,w345,w393,w422,w463],[w4,w213,w260,w345,w393,w422,w463],[w4,w215,w260,w345,w373,w393,w422,w463],[w4,w215,w260,w345,w373,w393,w463],[w4,w215,w260,w345,w373,w422,w463],[w4,w215,w260,w345,w373,w463],[w4,w215,w260,w345,w381,w393,w422,w463],[w4,w215,w260,w345,w381,w422,w463],[w4,w215,w260,w345,w393,w414,w422,w463],[w4,w215,w260,w345,w393,w422,w463,w480],[w4,w215,w260,w345,w393,w422,w463,w488],[w4,w215,w260,w345,w393,w422,w463,w494],[w4,w215,w260,w345,w422,w463,w494],[w4,w215,w260,w393,w422,w463,w488],[w7,w215,w260,w345,w422,w442,w463],[w9,w215,w260,w345,w422,w463,w464],[w10,w215,w260,w345,w422,w463,w468],[w11,w21,w215,w260,w345,w422,w463,w480],[w11,w24,w215,w260,w345,w422,w463],[w11,w24,w215,w260,w345,w422,w463,w480],[w11,w30,w215,w260,w345,w422,w463,w480],[w11,w36,w215,w260,w345,w422,w463,w480],[w11,w58,w215,w260,w345,w463],[w11,w58,w215,w260,w345,w463,w480],[w11,w86,w215,w260,w345,w422,w463,w480],[w11,w92,w215,w260,w345,w422,w463,w480],[w11,w94,w215,w260,w345,w422,w463],[w11,w94,w215,w260,w345,w422,w463,w480],[w11,w162,w215,w260,w345,w422,w463,w480],[w11,w176,w215,w260,w345,w422,w463,w480],[w11,w176,w260,w345,w422,w463,w480],[w11,w213,w260,w345,w422,w463,w480],[w11,w215,w260,w323,w345,w422,w463,w480],[w11,w215,w260,w341,w345,w422,w463,w480],[w11,w215,w260,w342,w345,w422,w463,w480],[w11,w215,w260,w345,w393,w422,w463,w480],[w11,w215,w260,w345,w414,w422,w463,w480],[w11,w215,w260,w345,w418,w422,w463],[w11,w215,w260,w345,w418,w422,w463,w480],[w11,w215,w260,w345,w418,w463],[w11,w215,w260,w345,w418,w463,w480],[w11,w215,w260,w345,w422,w463,w480,w488],[w11,w215,w260,w345,w422,w463,w480,w494],[w11,w215,w260,w345,w422,w463,w494],[w13,w215,w260,w345,w393,w422,w463,w494],[w13,w215,w260,w345,w422,w463,w480,w494],[w13,w215,w260,w345,w422,w463,w488,w494],[w13,w215,w260,w345,w422,w463,w494],[w21,w94,w215,w260,w422,w463,w480,w500],[w21,w94,w215,w260,w422,w463,w500],[w25,w215,w260,w327,w345,w463,w500],[w25,w215,w260,w341,w422,w488,w500],[w25,w215,w260,w345,w417,w463,w500],[w25,w215,w264,w345,w422,w463,w500],[w25,w218,w260,w345,w422,w463,w500],[w30,w34,w215,w260,w393,w422,w463,w500],[w30,w94,w215,w260,w422,w463,w480,w500],[w30,w94,w215,w260,w422,w463,w500],[w30,w215,w227,w260,w422,w463,w500],[w30,w215,w260,w327,w463,w500],[w30,w215,w260,w347,w422,w463,w500],[w30,w215,w260,w373,w393,w463,w500],[w30,w215,w260,w373,w463,w500],[w30,w215,w260,w393,w422,w463,w480,w500],[w30,w215,w260,w393,w422,w463,w494,w500],[w33,w215,w260,w345,w379,w422,w463,w500],[w33,w215,w260,w345,w422,w463,w500],[w33,w260,w345,w379,w422,w463,w500],[w34,w54,w215,w260,w345,w393,w463,w500],[w34,w54,w215,w260,w345,w463,w500],[w34,w65,w215,w260,w345,w393,w422,w500],[w34,w65,w215,w260,w345,w422,w500],[w34,w92,w215,w260,w345,w393,w422,w500],[w34,w92,w215,w260,w345,w422,w500],[w34,w176,w215,w260,w345,w393,w422,w500],[w34,w176,w215,w260,w345,w422,w500],[w34,w176,w260,w345,w393,w422,w500],[w34,w215,w218,w260,w345,w422,w463,w500],[w34,w215,w260,w345,w347,w422,w463,w500],[w34,w215,w260,w345,w373,w393,w463,w500],[w34,w215,w260,w345,w373,w463,w500],[w34,w215,w260,w345,w393,w422,w463,w500],[w34,w215,w260,w345,w393,w422,w480,w500],[w34,w215,w260,w345,w393,w422,w488,w500],[w34,w215,w260,w345,w393,w422,w494,w500],[w34,w215,w260,w345,w422,w463,w480,w500],[w34,w215,w260,w345,w422,w463,w494,w500],[w34,w215,w260,w345,w422,w480,w494,w500],[w34,w215,w260,w345,w422,w480,w500],[w34,w215,w260,w345,w422,w488,w494,w500],[w34,w215,w260,w345,w422,w488,w500],[w34,w215,w260,w345,w422,w494,w500],[w34,w215,w260,w393,w422,w463,w488,w500],[w34,w215,w260,w393,w422,w488,w500],[w34,w218,w260,w345,w393,w422,w463,w500],[w34,w218,w260,w345,w422,w463,w500],[w36,w215,w260,w324,w463,w500],[w53,w215,w260,w345,w463,w500],[w54,w65,w215,w260,w345,w393,w463,w500],[w54,w65,w215,w260,w345,w463,w500],[w54,w176,w260,w345,w393,w463,w500],[w54,w215,w260,w345,w381,w393,w463,w500],[w54,w215,w260,w345,w381,w463,w500],[w54,w215,w260,w345,w393,w463,w494,w500],[w54,w215,w260,w345,w463,w494,w500],[w54,w215,w260,w393,w463,w488,w500],[w55,w215,w260,w345,w393,w422,w463,w500],[w55,w215,w260,w345,w422,w463,w500],[w58,w92,w215,w260,w345,w463,w480,w500],[w58,w94,w215,w260,w345,w463,w480,w500],[w58,w94,w215,w260,w345,w463,w500],[w58,w176,w260,w345,w463,w480,w500],[w58,w215,w260,w345,w463,w480,w488,w500],[w58,w215,w260,w345,w463,w480,w494,w500],[w58,w215,w260,w345,w463,w494,w500],[w59,w215,w260,w345,w393,w463,w494,w500],[w59,w215,w260,w345,w463,w480,w494,w500],[w59,w215,w260,w345,w463,w488,w494,w500],[w59,w215,w260,w345,w463,w494,w500],[w60,w215,w260,w345,w463,w500],[w61,w215,w260,w345,w422,w463,w480,w500],[w73,w215,w260,w327,w345,w463,w500],[w73,w227,w260,w345,w422,w463,w500],[w75,w215,w220,w260,w345,w422,w463,w500],[w75,w215,w260,w345,w422,w463,w500],[w88,w215,w260,w345,w422,w442,w463,w500],[w88,w215,w260,w345,w422,w463,w500],[w92,w215,w260,w345,w422,w468,w500],[w94,w162,w215,w260,w422,w463,w480,w500],[w94,w162,w215,w260,w422,w463,w500],[w94,w215,w227,w260,w345,w422,w463,w500],[w94,w215,w260,w345,w393,w422,w463,w500],[w94,w215,w260,w345,w418,w463,w480,w500],[w94,w215,w260,w345,w418,w463,w500],[w94,w215,w260,w345,w422,w463,w468,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 419) (nx := stop_x_6) (decHints stop_P 2047 [0x3e3b1e4af114e4af,0x50d11e3b24f24f55,0x4f3b8d5e3b1e4af1,0x24f51cc7d10e51e2,0xe3b06fe4af19e4af,0x3b3b0e24f1e3badb,0xf24f0e3b11c0ffc1,0x3b3b3e10efb0df24,0x6d1e3b0efb0df611,0x15512e3b1d3b3d3b,0xe3b10e1f0df3b3b,0xb553b3b47f0e3b88,0xd72d111e3bbcf3b3,0xf183b13b0e13b3b4,0x85dded6cf0fc4f40,0xe3bb4f81e1a0df11,0x718810e1a0df6110,0xf120f00f18bed744,0xf30f10f1a0df1a0d,0x73b50f887f150f1d,0xeccf5753b11f751f,0xe3b0e5acac2e5440,0xb72f441eccf31f50,0xf7e502f6cd0f12f3,0x3b5eccf0afe59ecc,0x60e457ac443b441e,0x8b7e7ac0e72e650e,0xf58b41face4f65f1,0xdf8b18bdd702f705,0xdf1196f13c0df3c0,0x51e10e3c0df0e1d0,0xf865f11e707f710e,0xf13b715f5518b1bc,0x83b18b3b3b41f130,0xe10e5f0df20f1578,0x7731f7113e51e3b5,0x3b2e10e6f0df740f,0x10e41e10e3b122f1,0xac74e51e3b411571,0xe3ba2f7570e84f0e,0xc2f0e560f1eac770,0x8e67f0f82f70e52d,0x73e57e63b2e53e3b,0x5ac708feacae752e,0x52f70e3bb3ff6f77,0x755755f778eac775,0x3b81e12e74d761f7,0xdf792f12f7a8f71f,0xdf11fd183b15e170,0x1d2f2e180e12e170,0xb37f3b8e2f12e70e,0x115157121fb2f153,0x3b00ffd552f42f3b,0x3b73b1e1535f118b,0x2f42f1e188b110f1,0x9b545f1ed92fd0f8,0x762fb8f1e9b3e10e,0xa8f532f474d4f25f,0x3b3b0e10e3f0dfed,0x72f61f7c2f181811,0x88187c4fd2f771f7,0x5f110eab0df1e3b1,0x50eab0df60e13e58,0xe24f781f175f124f,0xe1c0df1e524f552,0x3f5e90e1c0df67e8,0xe2c0df4e903f1e90,0xe2c0df613e814e80,0xe5b8f19b195f01f0,0x1f188f4e513fa5f0,0x19b73ff4f55ca1fb,0x72e650e60e497e5f,0x57443c83f1e43c2e,0xf55cd5f8b1f188cf,0x18497b5f1819b51a,0x59edcf8e572e583f,0xedcf1e95edcf0afe,0xf563f0e53c3c5440,0x433f943f91edcf63,0xe3f18f5157979714,0xe0a0df1190f90f97,0xf0e0a0df61196f81,0xf06f188774479b80,0x3f0a0df0a0df1193,0xa3fe5f80f0e1b5fc,0x6f19b108f73f133f,0xdf5571e85793f19,0xf8763f7113e80e4f,0x71156fe7f5e10ee0,0xb7f1c5f1867f10e5,0x166f90f19736f157,0xaf5f3f06f90e1597,0x741504f119b923f0,0x544ee76e64e58e65,0xf77504f708fe3c57,0xe78e3c7753c77514,0x3c0e7570edc0e3c9,0x1e12e5a3f7d1f71e,0xf66f2e189b997c3f,0x123f5f2f43fd1f80,0xf90f1e9b3e10e9b,0xf553f47448f58f78,0x3cf46f10e8bb9fa8,0x9b54cf168ff7f97f,0xf26fd9fd3fd7f1e1,0x6f97c7f1e1f5f5e9,0xb8f1e9b3e10e9b51,0xa7f57528f38f7d3f,0x42df842df68fa8f5,0xb007ce32dff32df3,0xa42df422df0e5f17,0x2dfb22df0ecf5af0,0xc0df400169f5e004,0x440e01e1045e00ea,0xf1e0ac0dfac0df0,0xf501df00e70f0e07,0xe6b0df63e0501d,0xb0df04b4b3e14b5e,0xcbcb1b1bcb1e01e6,0xc8fc8f3e1c8f4e0,0xedc0df4b0012af,0xc0dfdc0df4e14b5e,0xdf2e05d4bfcf4b2d,0x17b1e07c142df342,0xecf5af0522df0b5f,0xdf242dfec0df0e0,0xfec0dfbe0ec0dfec,0xdf001df02fe0ec0d,0xee90dfbb09fe0001,0xee90df5e01e15e00,0x2200eb0e022ce03,0xc0e0401df401df6e,0xf00221e0220e01e4,0x303e260df7e07a2d,0xb0df2d1ebb0df1e0,0xfae02de0bb0df4db,0x5e01edb7e01e260d,0x3e01e29e03e260df,0xe00b0baa2df0b913,0xf098f4c023e09132,0x1b64e0cc10c1f076,0xedb0c1f4e0cbcb1b,0x2df60e13af0acf04,0xa6f1e4c7e065cfbb,0x2e011a4f19cf1e10,0xa6f04c0e08b1df,0xfd8f00230311c0f1,0x6e4c6cdbc6fb6f6a,0x206b6cf5f1df6b00,0xdf05edb5b5bb6f02,0xc4cdb7afab1dfdb1,0x1df8e1df9af08af4,0x3c1dfdd1c6f02c4e,0x1d1df0e1f0e0aaf0,0xf012c1df5e09e1df,0xdf30f14c002c5d9a,0xf9e0df0e1f2e0ac1,0xe0df9e0df1e09e0d,0xdb04b02c4e1df009,0xf4b3e0ec1df20fdb,0xc0df1e00c0df0c0d,0x4b00fc1df0c0df0,0xe4b00c0df0c0df3e,0xe1df1e040f1d8f00,0xc4b0baf021e02c0b,0x4b5e1df4b0021e02,0x64e0f0f4d1df0e8f,0x4b4b1e067cf472df,0xe00edb5540e8f2e0,0xdf07d1df006d1df0,0x6e1df1e0cc1df5d1,0xe00ebc2c3ebc4e0,0xfdb02c4b6d1dfcaf,0xe010f102c4c3e000,0x9d1df0b6fe8fcaf0,0xa8fdbdb0daf6e0ed,0xe0a8fdbdb0daf2e0,0xfbd1dffaff8feaf1,0xed1df4bcd1df0c1d,0xbe1df2f5fdbb9f,0x2c0bf1e86f2e02c2,0xfdbdbad1dffaf1bf,0x6f14c08c1df2e023,0xd0e02c0e0baf0e01,0x4f1e01e5d002c005,0xdfbc1df2e1df3e03,0xbff8f1bfdc1df1e1,0xe068ffd1df1c1df2,0xc4c5e0ee1df3e021,0x1df05e1df5d5d004,0xc4f511df0e06af6e,0x4f4c0ee1df004b00,0xf8b2df9c00b4f103,0x1034f4e09c9cba1d,0x1df1ce1df1134f2e,0xe201fe022e00e1ae,0xfe01e5e0df04fe13,0xf1df115e000fe20e,0x2df7b0a12dfce11,0x2f4c6f0450b0bbb0,0xf1df0040c12df040,0x53e06b6b00102df6,0x2e20042f1df4400e,0x201ebe0df00335e0,0x31f711df0d8f1e0,0x9f1df4bdf1df321e,0xf1df09eeb12f74f0,0xf7f1df08f1df06ba,0x74f2e009f2e02e74,0xb4b6f9f1df40e00e,0xf1df6b4e055bd0f5,0x45bbf1df4f1df6bc,0xb97f1e5bb6f4bd6f,0x202001e3000e3455,0x9f0df1df5bff1df0,0x372f5b01e0b06af0,0xdbdb04b4c2020e03,0xcbcb1b1b61e021f,0xdf04edb0e02e4b3e,0x4eb02f42df2e1202,0x7e433f47b19f0e09,0xb19f6b302df3bf6b,0x7b502df04e4020e7,0x2e07b602df4402df,0x1df20e01eae0df22,0xb0602df1e063f61,0x4b19f7b1e095b00b,0xf6b4e055b43f5b4b,0xa02df802df6bb02d,0xe5b0c1df4b19f45b,0xdf40e00b455b26f1,0x5b32f5b41c1dff02,0xb4bd02df7b1e00b5,0x2df0e055b53f5b4,0x2df6b4e095b4c4cc,0xf45b012dfa0f6b11,0xf1e5b1c1df4bd02d,0xe0de202fe0455ba7,0x2dfcbce1212df115,0xdf4008c8c302df31,0x2df040041e00e5b0,0xe0440e01e11e0b7,0xdf6e041e01e5b0df,0xf12df0e0101df101,0x29f61b1b62e029f,0xe05bd12df3e5b6e,0x81f1004bf322df02,0x46e04bf61b1b61e0,0xe1022df0122df04e,0xeb0b72df3e0200,0xf440e0201df201df,0x3f44007ce32df095,0xfce0df45e0922df9,0xce0dfce0df00ce0d,0xf046e07c642df0e0,0xdf4405bf00b8f11b,0xf572df61e0a3fc22,0xf45546e05bf6312d,0xf0532df040e0332d,0xe022e0722dfd22d,0xb8f44007cd32df]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w94,w215,w260,w345,w422,w463,w494,w500],[w94,w215,w260,w393,w422,w463,w480,w500],[w94,w215,w260,w393,w422,w463,w494,w500],[w94,w215,w260,w393,w422,w463,w500],[w94,w215,w260,w422,w463,w480,w488,w500],[w94,w215,w260,w422,w463,w480,w494,w500],[w94,w215,w260,w422,w463,w488,w494,w500],[w94,w215,w260,w422,w463,w488,w500],[w94,w215,w260,w422,w463,w494,w500],[w99,w215,w260,w345,w422,w463,w480,w500],[w99,w215,w260,w345,w422,w463,w500],[w101,w215,w260,w422,w463,w500],[w106,w215,w260,w345,w422,w463,w480,w500],[w106,w215,w260,w345,w422,w463,w500],[w138,w215,w260,w345,w422,w463,w494,w500],[w140,w215,w260,w345,w422,w463,w480,w500],[w140,w215,w260,w345,w422,w463,w488,w500],[w141,w215,w260,w345,w422,w463,w480,w494],[w165,w260,w345,w393,w422,w463,w500],[w181,w260,w345,w422,w463,w480,w500],[w181,w260,w345,w422,w463,w500],[w207,w215,w260,w327,w345,w463,w500],[w215,w218,w260,w345,w422,w463,w480,w500],[w215,w218,w260,w345,w422,w463,w494,w500],[w215,w220,w260,w345,w396,w422,w463,w500],[w215,w226,w260,w345,w422,w480,w500],[w215,w227,w260,w327,w345,w463,w500],[w215,w227,w260,w345,w393,w422,w463,w500],[w215,w227,w260,w345,w422,w463,w480,w500],[w215,w227,w260,w345,w422,w463,w494,w500],[w215,w227,w260,w345,w430,w463,w500],[w215,w227,w260,w422,w463,w488,w500],[w215,w229,w260,w345,w422,w463,w500],[w215,w260,w261,w345,w422,w463,w488,w500],[w215,w260,w262,w345,w422,w463,w480,w500],[w215,w260,w263,w345,w422,w463,w480,w500],[w215,w260,w269,w345,w393,w422,w463,w500],[w215,w260,w270,w345,w393,w422,w463,w500],[w215,w260,w273,w345,w422,w463,w480,w500],[w215,w260,w325,w345,w347,w463,w500],[w215,w260,w327,w345,w393,w463,w500],[w215,w260,w327,w345,w463,w480,w500],[w215,w260,w327,w463,w488,w500],[w215,w260,w342,w393,w422,w463,w480,w500],[w215,w260,w342,w422,w463,w480,w494,w500],[w215,w260,w342,w422,w463,w494,w500],[w215,w260,w343,w345,w422,w463,w480,w500],[w215,w260,w343,w345,w422,w463,w500],[w215,w260,w345,w347,w422,w463,w494,w500],[w215,w260,w345,w372,w388,w463,w500],[w215,w260,w345,w373,w379,w393,w463,w500],[w215,w260,w345,w373,w393,w463,w480,w500],[w215,w260,w345,w373,w393,w463,w494,w500],[w215,w260,w345,w373,w463,w480,w500],[w215,w260,w345,w373,w463,w494,w500],[w215,w260,w345,w374,w393,w463,w500],[w215,w260,w345,w379,w422,w463,w491,w500],[w215,w260,w345,w381,w393,w422,w480,w500],[w215,w260,w345,w381,w393,w422,w494,w500],[w215,w260,w345,w381,w422,w480,w500],[w215,w260,w345,w381,w422,w494,w500],[w215,w260,w345,w383,w393,w422,w463,w500],[w215,w260,w345,w383,w422,w463,w500],[w215,w260,w345,w388,w422,w463,w480,w500],[w215,w260,w345,w393,w396,w422,w463,w500],[w215,w260,w345,w393,w410,w422,w463,w500],[w215,w260,w345,w393,w418,w463,w480,w500],[w215,w260,w345,w393,w418,w463,w500],[w215,w260,w345,w393,w421,w463,w494,w500],[w215,w260,w345,w393,w421,w463,w500],[w215,w260,w345,w393,w422,w462,w463,w500],[w215,w260,w345,w393,w422,w463,w494,w500],[w215,w260,w345,w396,w422,w463,w500],[w215,w260,w345,w404,w422,w463,w480,w500],[w215,w260,w345,w414,w463,w464,w500],[w215,w260,w345,w415,w463,w468,w500],[w215,w260,w345,w417,w463,w480,w500],[w215,w260,w345,w418,w442,w463,w480,w500],[w215,w260,w345,w418,w463,w480,w494,w500],[w215,w260,w345,w418,w463,w494,w500],[w215,w260,w345,w419,w463,w480,w500],[w215,w260,w345,w421,w463,w480,w494,w500],[w215,w260,w345,w421,w463,w480,w500],[w215,w260,w345,w421,w463,w494,w500],[w215,w260,w345,w422,w442,w462,w463,w500],[w215,w260,w345,w422,w462,w463,w500],[w215,w260,w345,w422,w463,w468,w494,w500],[w215,w260,w345,w422,w463,w477,w480,w494],[w215,w260,w345,w422,w463,w480,w491,w500],[w215,w260,w345,w422,w463,w480,w492,w494],[w215,w260,w345,w422,w463,w480,w494,w500],[w215,w260,w345,w422,w463,w480,w494,w501],[w215,w260,w345,w422,w463,w480,w498,w500],[w215,w260,w345,w422,w463,w486,w494,w500],[w215,w260,w345,w422,w463,w488,w494,w501],[w215,w260,w345,w422,w463,w488,w498,w500],[w215,w260,w345,w422,w463,w491,w500],[w215,w260,w345,w422,w463,w494,w495,w500],[w215,w260,w345,w422,w468,w488,w500],[w215,w260,w345,w422,w473,w480,w500],[w215,w260,w345,w441,w463,w500],[w215,w260,w347,w422,w463,w488,w500],[w215,w260,w350,w393,w422,w463,w500],[w215,w260,w368,w393,w422,w463,w500],[w215,w260,w373,w380,w393,w463,w500],[w215,w260,w373,w393,w463,w488,w500],[w215,w260,w373,w463,w488,w500],[w215,w260,w379,w422,w463,w488,w500],[w215,w260,w381,w393,w422,w488,w500],[w215,w260,w381,w422,w488,w500],[w215,w260,w385,w393,w422,w463,w500],[w215,w260,w388,w422,w463,w488,w500],[w215,w260,w393,w422,w459,w463,w500],[w215,w260,w393,w422,w463,w480,w488,w500],[w215,w260,w393,w422,w463,w488,w494,w500],[w215,w262,w345,w422,w463,w480,w500],[w215,w264,w345,w422,w463,w480,w500],[w215,w264,w345,w422,w463,w503],[w215,w270,w345,w393,w422,w463,w500],[w215,w270,w345,w422,w463,w500],[w218,w260,w345,w422,w463,w480,w500],[w218,w260,w345,w422,w463,w494,w500],[w220,w260,w345,w393,w422,w463,w500],[w220,w260,w345,w422,w463,w480,w500],[w227,w260,w345,w393,w422,w463,w500],[w260,w345,w373,w379,w393,w463,w500],[w260,w345,w379,w422,w463,w480,w500],[w260,w345,w379,w422,w463,w491,w500],[w260,w345,w393,w422,w442,w463,w500],[w260,w379,w422,w463,w488,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 419) (nx := stop_x_6) (decHints stop_P 1987 [0xfaf0e0b8f41bf400,0xe006f44332df07c,0xdff8f132dfd6f6bf,0x4caf4432df62f232,0xe07c200642df246f,0xede0df00e4001e20,0xdafcaf7c39f47bf1,0x107c602df2e042f4,0xfaf19f5bf1e0c3f,0xc02df3e080f832df,0x32df2e0c7f18c1df,0x78f007c3e07c0e0d,0x2dfe6fc32df6e01e,0x2df732df822dfb3,0x2d3f932dff8fdafd,0x1b1b61e036f440e0,0x1b42df3e18e0cbcb,0xdfd42dfbb05fe01e,0x115e01e15e0bbc42,0x440e0200ce1e42df,0xcbcb1b1b64e0b7f,0x1052df04e404e43e,0xf52df1c1b9b1cb4e,0x1b5c1b86fb01df,0xfe6f162df9b1b516,0xb09b1b802df462d,0x15c19b19b1b9100b,0xab5b862df822df0e,0xdf000e2004e20edb,0xf10020e00e211a62,0x1fe62df91f4e2022,0xe02e1d62dfd52df9,0xf156f1e7f1e11e23,0x91f152dfc62df91,0x2df115e05e13e25e,0x4672df40009fe1f6,0x72df3e01e18e066,0x5af1e04b004b00e1,0x91305af02c009130,0xb4e0205420029f00,0x443e0f01dff01dfe,0x52df772df65e008f,0xe1172df1e18e0662,0x6f1e1f041e00e402,0x7c096f44002009,0x2df6b5e096f4e1f4,0xf1e19e06b352df87,0xf0f0df9e00e1272d,0xb1b1b60442e00f0d,0x2df1e104e43e0cbc,0xfba2dfe0f1b4e137,0x1bcb1bcb0e0f1be0,0x3c3ccb9b9b1ca2df,0x2661b9130b22df11,0xf61bb01df013c3c2,0xc8c00fe49f9eb50d,0xf572df1e8c0b2df8,0xdf603e20e08c8c3b,0x4f972df452df6a72,0x1e84f3e03e284f8,0xe02ecc0df62e041e,0xdf115f1e13e01e45,0xc0df60e041e01cd0,0x46e03f42df3e02eb,0xdf1cd0df118f1e1,0xdf9e01e19e01e58,0xe00bf405fe03e58,0xf7b0842df7c0913,0xf0070f066f100bf7,0x11c72df162dfd72d,0xaf07b0a42df942df,0x4f74f002200d7f1e,0x2df1b61b63e0e3f7,0x4e14eeb1e02e1e7,0xf65e0512002c0b04,0xff72df552df6082d,0xd1e64f1e0336e064,0xe200e2064f1d64f3,0x27bf00f6f2bac2b2,0xb1e06d1df0712df0,0xb7bf0b017f2b52fa,0x182df0e8f0a12df0,0xf60e021e0ac2b82f,0xdf812dfbe02e5d0d,0xc84ff3f2e84f0912,0xf6482df63e00b04a,0xe0762df382df262d,0xc12dfb12df06bf2,0x3cf52b2b282dfe8f,0x682df64e04004ac5,0xe2b582df652df6,0x105f1e11e0225e04,0xd10c1f0e07b0107f,0xeb04b39f051207,0x8af2c39f70f0fd1,0x1eeb092f109f1df,0xf1eb042e01eee0df,0xdf882df1e070f00a,0xdf0e00e1782df362,0x2df0aaf512df0132,0xdfcf0df00f7f1f0,0x74f74f05120eb2cf,0x1b61b6ebeb1e011f,0x4eeb5e01e2b982df,0x21e0152bbd1e2b0,0x4400b0b0913050e4,0xae720df512051f,0xe0ad1df07b0332df,0x20004f2b299fab1,0xb5e0202e4d0df64e,0xc2b35f1e2b2e00e7,0x2bf00b0432df043,0x4cf2b225fa82df,0x52df6d82df64e00b,0x25e00b02bb82df7,0xd4f2b45f1e2b2e02,0x5120b2f100b0402b,0x1b6004e8b2c1e8b0,0x3e029f04c82df1b6,0xb15494f1e41e01e4,0x300e8ccb1b2df1bc,0xef0dfef0df3e291,0x5e02e203fab1e26e,0x82dfc52df6f82df6,0xa5f1edc1e26e0dce,0xf60e04b00dc13fdc,0xe14b0227e02efc0d,0xb3cab1e201911af1,0xb7b7b5bf0e014f2,0xabd1f092df0ad1df,0x6392df60e00b003c,0x862df292df462df,0xdfbd1df07b7b05bf,0x43c5d9f52b2b192,0x2df6592df60e04b0,0x223e02e1492dfe5,0xdf0e0191f4f1e14b,0xdf0cd1df0b0b0732,0xb00e9fab58f692,0xdff52df6892df60e,0xeab0b0227e0ab792,0xf61e0ab48fabf2f1,0xfa92df562df6b92d,0xb0b0732df0962d,0x38f62b2b992df2bf,0x102004bf005b28f6,0xdf1b61b61e05175f,0x1e0b3e04bf11c92,0x7c0e0151a9f1e10,0xf11519b14b4b200b,0xb092df832df12b2d,0xe0188f9bdbdbab5,0x1151c5f14b4b200b,0x192df932df13b2df,0xe0519b1dbdbab5b,0x519b14b4b200b07c,0x1c4b2df9b5b2df11,0xf292dfb32dfc72df,0xdf186f5792dfa02d,0xd01df5e92df9bd92,0xdfd72df4b2df1b9b,0xf20b02df392dfc32,0xce01df519b1bcb86,0xb0742df05b2df1b1,0x6f86f811df892df0,0xf115c1b9b109b9b8,0x78fbb6b2df9b7b2d,0xf9f92df85d9901df,0x9191f5d3078f6b2d,0xe10a2df1b61b61e0,0xf1e1c1f00b0b3e02,0x1bbbb62df0b151c9,0xb5d5dbb078f7b2df,0xe00e0b1d0df161b1,0x2e0701df701df020,0x1f104e0b0e0d32df,0x1dfc01df0e02000,0x2e7b1e0e32df1e0c,0x309e21e33e273f12,0xb52df6b1a2df6b0e,0xdfdcdc06b2a2df6b,0x7f1edcde30edc3a2,0xf801df023e02edc5,0xbaf000b0b0e0801d,0xe01e30e024e021e0,0x35e021e01e7e0df0,0xdf4e021e050f4003,0xb0b0e02e302e3d0,0xf0241f104e1df0e0,0x2df6001e31e00c2d,0xb2b5a2df852df66a,0x1e2b3e020e022002,0xf025e02b55f2b60f,0xf05e1df3e0303e2c,0xeeb0df0022e06e1d,0xb0df61feb0dfc2f1,0x1e5bbe01e2cf00e,0xdf0b07fe03e2cf9e,0xe15e01e33e00ed30,0x330e0d30dfd30df1,0xe0118d10e076f0e0,0xdf3e05d03e360dfb,0x71f1e12e009f0df1,0x19e01e360df1d2f1,0x5fe03e360df5e05e,0x952df9a2df006e30,0xa2df002f0df8a2df,0xa2dfcd2f0df3eeb4,0xf2f0dffcfaa2df37,0x601df0e070f3e047,0x70f0e0330e0601df,0xf0e023e0116d10e0,0x3e0b0e0df0dfdf0d,0xdf1e5b9e037f10e0,0xa01df125d33e0a01,0x1bcb1bcb0e0c8f00,0x2dff32df4e1da2df,0x1e1c8f07b7b3e004,0xcb0e0c8f00191a1f,0xdf4e1ea2df1bcb1b,0x7b7b3e0242df142,0x2e1b191d5f1e1c8f,0xe912afea2df16ebb,0xbfe91ebb1e1bb,0x9f49f1b49f4e079f,0x3e00e79f11fa2df4,0xdf2e0102df0002df,0xe4f1e109e1df08e1,0x1b9e01e1b11d0df1,0xe0be1df08fe004fe,0x2df2e02e0d0df9c5,0x14b07b7b3e0ecf34,0xe034f00191b1f1e,0xdf662df9cab2df9c,0x3e0ecf442df119b2,0x91f9f1e134f07b7b,0x8e0df7e0f12df001,0xf2b00221e00e201e,0x22e01e6e0df6e287,0xe0642df0083fab0e,0xe40301df301df7,0xf665f109af007b0e,0xfcb2dfa52df6db2d,0xe22e00c2df064f64,0xe09d2b3e01e20e00,0x62bb3f2ba2f1e2b1,0x98f0028e02e2d0df,0xe11e23e0110d15e0,0xdf6fb2df619167f1,0x7b7e011eb2df062,0xb3e011fc10e0a6f0,0x19177f1e1a6f07b7,0x1e03e2ff0dfff0df,0x10e03e7b1e0322df,0xf85f10e0220e0e2f,0x1e0331e004fed30d,0x6e1ad1e12e08b1df,0x3fe0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 280 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w4,w215,w260,w345,w393,w422,w463],[w11,w215,w260,w345,w422,w463,w480],[w15,w215,w260,w345,w422,w463,w488,w500],[w21,w215,w260,w345,w422,w463,w480,w500],[w24,w215,w260,w345,w422,w463,w480,w500],[w25,w30,w215,w260,w345,w422,w463,w500],[w25,w92,w215,w260,w345,w422,w463,w500],[w25,w176,w260,w345,w422,w463,w500],[w25,w215,w260,w341,w345,w422,w463,w500],[w25,w215,w260,w345,w422,w463,w488,w500],[w30,w92,w215,w260,w422,w463,w500],[w30,w215,w260,w345,w422,w463,w480,w500],[w30,w215,w260,w393,w422,w463,w500],[w34,w215,w260,w345,w393,w422,w463,w500],[w34,w215,w260,w345,w422,w463,w500],[w36,w52,w215,w260,w345,w463,w500],[w36,w57,w215,w260,w345,w463,w500],[w36,w215,w260,w345,w393,w422,w463,w500],[w36,w215,w260,w345,w422,w463,w480,w500],[w36,w215,w260,w345,w444,w463,w500],[w38,w215,w260,w345,w422,w463,w500],[w39,w215,w260,w345,w422,w463,w500],[w46,w215,w260,w345,w414,w463,w500],[w54,w215,w260,w345,w393,w463,w500],[w54,w215,w260,w345,w463,w500],[w58,w215,w260,w345,w463,w480,w500],[w58,w215,w260,w345,w463,w500],[w64,w215,w260,w345,w393,w422,w463,w500],[w65,w215,w260,w345,w393,w422,w463,w500],[w65,w215,w260,w345,w422,w463,w500],[w73,w92,w215,w260,w345,w422,w463,w500],[w73,w176,w260,w345,w422,w463,w500],[w73,w215,w260,w345,w422,w463,w488,w500],[w77,w260,w345,w422,w463,w500],[w86,w215,w260,w345,w422,w463,w480,w500],[w86,w215,w260,w422,w463,w488,w500],[w92,w207,w215,w260,w345,w422,w463,w500],[w92,w215,w227,w260,w345,w422,w463,w500],[w92,w215,w260,w327,w345,w463,w500],[w92,w215,w260,w345,w393,w422,w463,w500],[w92,w215,w260,w345,w422,w463,w480,w500],[w92,w215,w260,w345,w430,w463,w500],[w92,w215,w260,w422,w463,w488,w500],[w94,w215,w260,w345,w422,w463,w480,w500],[w94,w215,w260,w345,w422,w463,w500],[w104,w215,w260,w345,w422,w463,w500],[w162,w215,w260,w345,w422,w463,w480,w500],[w162,w215,w260,w422,w463,w488,w500],[w164,w215,w260,w422,w463,w500],[w168,w215,w260,w422,w463,w500],[w172,w215,w260,w345,w463,w500],[w176,w215,w260,w345,w393,w422,w463,w500],[w176,w215,w260,w345,w422,w463,w480,w500],[w176,w260,w345,w393,w422,w463,w500],[w176,w260,w345,w422,w463,w480,w500],[w179,w215,w260,w345,w422,w463,w500],[w188,w215,w260,w345,w422,w463,w500],[w189,w215,w260,w345,w463,w500],[w191,w215,w260,w345,w422,w463,w500],[w213,w260,w345,w393,w422,w463,w500],[w213,w260,w345,w422,w463,w480,w500],[w214,w260,w345,w422,w463,w500],[w215,w218,w260,w345,w422,w463,w500],[w215,w220,w260,w345,w422,w463,w500],[w215,w226,w260,w345,w422,w463,w500],[w215,w227,w260,w345,w422,w463,w500],[w215,w260,w323,w345,w422,w463,w480,w500],[w215,w260,w323,w422,w463,w488,w500],[w215,w260,w324,w422,w463,w500],[w215,w260,w327,w345,w463,w500],[w215,w260,w341,w345,w422,w463,w480,w500],[w215,w260,w341,w422,w463,w488,w500],[w215,w260,w342,w345,w422,w463,w480,w500],[w215,w260,w345,w347,w422,w463,w500],[w215,w260,w345,w350,w422,w463,w500],[w215,w260,w345,w367,w422,w463,w500],[w215,w260,w345,w368,w422,w463,w500],[w215,w260,w345,w373,w393,w422,w463,w500],[w215,w260,w345,w373,w393,w463,w500],[w215,w260,w345,w373,w463,w500],[w215,w260,w345,w379,w422,w463,w500],[w215,w260,w345,w380,w422,w463,w500],[w215,w260,w345,w381,w393,w422,w463,w500],[w215,w260,w345,w381,w422,w463,w500],[w215,w260,w345,w388,w422,w463,w500],[w215,w260,w345,w390,w422,w463,w500],[w215,w260,w345,w393,w414,w422,w463,w500],[w215,w260,w345,w393,w422,w463,w480,w500],[w215,w260,w345,w393,w422,w463,w488,w500],[w215,w260,w345,w393,w422,w463,w494,w500],[w215,w260,w345,w414,w422,w463,w480,w500],[w215,w260,w345,w414,w460,w463,w500],[w215,w260,w345,w414,w463,w499,w500],[w215,w260,w345,w417,w463,w500],[w215,w260,w345,w418,w422,w463,w480,w500],[w215,w260,w345,w418,w463,w480,w500],[w215,w260,w345,w418,w463,w500],[w215,w260,w345,w422,w429,w463,w500],[w215,w260,w345,w422,w436,w463,w500],[w215,w260,w345,w422,w439,w463,w500],[w215,w260,w345,w422,w442,w463,w500],[w215,w260,w345,w422,w458,w463,w500],[w215,w260,w345,w422,w459,w463,w500],[w215,w260,w345,w422,w463,w464,w500],[w215,w260,w345,w422,w463,w465,w500],[w215,w260,w345,w422,w463,w468,w500],[w215,w260,w345,w422,w463,w473,w500],[w215,w260,w345,w422,w463,w475,w500],[w215,w260,w345,w422,w463,w476,w500],[w215,w260,w345,w422,w463,w480,w488,w500],[w215,w260,w345,w422,w463,w480,w494,w500],[w215,w260,w345,w422,w463,w487,w500],[w215,w260,w345,w422,w463,w488,w494,w500],[w215,w260,w345,w422,w463,w494,w500],[w215,w260,w345,w423,w463,w500],[w215,w260,w345,w430,w463,w500],[w215,w260,w345,w438,w463,w500],[w215,w260,w345,w443,w463,w500],[w215,w260,w353,w422,w463,w500],[w215,w260,w380,w422,w463,w500],[w215,w260,w390,w422,w463,w500],[w215,w260,w393,w422,w463,w488,w500],[w215,w264,w345,w422,w463,w500],[w218,w260,w345,w422,w463,w500],[w260,w345,w379,w422,w463,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 280) (nx := stop_x_7) (decHints stop_P 4052 [0x883b889efb88defb,0x4fdd550e3b552e3b,0xb0e802fefb6c4d5c,0x12fb4f3b3b0e53b3,0xf40f20f30f2d8d3b,0x3dcdbd3bad0e3bf0,0xd9d31f02f10f00f,0xfe5c3bfc3bed6d1d,0xe0f25f1ee0f0e806,0x1f5545f2e5e0f92f,0xc35fda0df11f35f1,0x99f82f5551f02fe5,0x61f9d4f05f22fc2f,0x5b2f07ffd932f71f,0x60f55f50f41f515f,0xf6f52f5542f62f55,0xbb0b5d1df0b000e5,0xaf00b1e0912df00b,0xb0b1e04e5b8b00ba,0xe1ce02e6c0df0e00,0xdf00c22dfac1df00,0xe01c1c00722df6d1,0x12df00402df00222,0x8100e5c008ba0f07,0x2e9c0dfcb0e04b00,0x7b7b3e065f87f2e0,0xbf2019132f1e14b0,0x21c3e01c07d1df06,0xe02008100e5c003e,0xb1e26e02e8c0df60,0xe0ab42fab62f1ea,0xdf4b1e01e4bbc04b,0xb5e095f04b00e270,0xf001e4b57f4b4e14,0xe01e270df94f270d,0xdb0e51e0e2f00222,0xf043e01e270df05e,0x45e00e5a0df400b6,0xe00e5a0df00e43e1,0xf03e40e0a2f00222,0xdf024e05a0df5a0d,0xafe126e03e28c1,0x8fe01efd0df115e,0xbaf0eb0ee70dfeb,0xdf003eeb3e1eb5e,0x11b3f2e16e04ee7,0xdf00b00e8a0df0b0,0x8b00b1e00b5e0912,0xe0b1e06e5b001e0b,0x3f1e02e8a0df0e00,0xfe06af0e00e1ae0b,0xbb4e003fce0a9f0b,0x5e01e15e00e0b0df,0xc1dfbe01e0b0df11,0x70df002200c22dfa,0x2e01e870df822df8,0xba0f3e0002df0022,0xf8100e5c00221e08,0xe870df0e04b0e001,0xb7b5e085f75f9e03,0x4e319122f1e14b07,0xf3e321e34bf5e322,0xe30e150df4b3e344,0xdf1edb004b01f006,0x3a5f013f000fe150,0xc0df0081fe5f002e,0xe32e05c0df8d1e5,0xbc0e00e3f2f20e10,0x22e00e4b23081f1e,0xb04b1558b8be3f02,0x6f18f04c4c0e04,0x4f66f1e4b5ebc80f,0x7f056f93f81f48ff,0xe3f0063f4b33f4be,0x8bf53f043fd1ff3f,0x4b4b8bf0d8bf9d1e,0x5ebc2e03358f36f,0x1e4b1e04b4b2b7f0,0xc5e8bf8bd1ff3f00,0xf01e4b004bbc01eb,0x1edb0c3f04b04f17,0x3f0014f3e002febc,0xe04e8bf1e01e10a,0x7e203fe022e073f,0xd0df115e000fe28e,0xfe022e028fce01e9,0xde24e0c5f0ce203,0xf2be01e8d0df115e,0xe00ea80df01e27b,0xf1df1e030e0a12df,0xdf1f1df1e0cf1df4,0x2008100efb3e02f1,0x3ea80df0e01e30e0,0xb1e01e23e021e020,0xe01e2b9bf2bfc1e2,0xe4a0df01e26bf20,0x28100e5c005e29e0,0xfe02e4a0df60e02e,0xbfab15f1eab1e200,0xdf2a2e32ea03e219,0x2e33e22ea00e2812,0xe36e980df05e37e2,0x6b6b5e245507e20c,0xe54401fe33ea50df,0x50df5e303fe20e41,0x5e2455006fe39ea,0xe28e00ebb0e01b0e,0xfe2811e0fbfb6e01,0xfe07ef70df7e008,0xf20812dfa3e36e21,0xe30be21e3ae209,0xdcee36ec80df00ea,0xfe20c0c00fe25e,0x3ebb1e2b1f2e21e3,0x3f5f330e2de830df,0x3f77fc9f67f83f4e,0xf50df4d5fa1f63f3,0xf50dfbdf50dfad3e,0xe3be830df12fe23e,0xc1c00fe21ef50df5,0xe246f2246f00fe21,0x7f7b03fe530df7b1,0xd7fd3f7b7b97f7bc,0xe4557ba7f26f7b7b,0xf52f3ee60df44552,0x60dfe60dff6fe60d,0x7e530df1e312fe2e,0x8f03301ee60df5e3,0xfb3e00c003e20c0e,0xb50df4e02008100e,0xb1e00e23e00e203e,0xc1df02b3d2bcd1e2,0x5af9d1df0039ff,0x8b8b0b12df000c0c,0xb1e0be1df00220e0,0xe49f4e04008100ef,0xd5f0a1f3e00e403,0xd11d1e153f043f2e,0xb22df1b1e0ec0016,0xa2e025e00c0c1e0,0x1e49f811e0fb14e,0xfe03e49f5e05e19e,0xdf41e01e48c040b,0x1e069f043e040ec7,0xc70df01e4f9f43e1,0x40e038f00222e00e,0x22e01ec70df2e03e,0x105fe0de18e03e20,0xf0b08fe01e0e0df1,0xb2e044f00b0e9a0d,0xe0b8b00b4e0aaf00,0xe0b5e00b0b4e11,0xe0331e02e9a0df0e,0xdf05e302fe20e17,0xe200e1001fe37e18,0xe7b5e02e7b07b00,0x2e20eab07b7b0e0,0x200fe02e7c0df60e,0x30019ab82f1eab1e,0x290df0b2e307fe03,0xe01e5b6e00e3000e,0xec40cfe03e290df9,0xe00e7a0df1e040e0,0xf42e10e0f8f00222,0xa0df5e19e00e7a0d,0xeec01e47e07a0df7,0xf0e00bf0e0eaf000,0xe01eec6e10e0ec1d,0xec1df4e0ecec1e19,0xe02eabf0e0f8f0e0,0x2e13e0ed1df0e020,0xbf9e01e19e01eabf,0x39ffc1df0bfe03ea,0x4f000ef80df02200,0xe0221e08b8b1e04,0x42e10e0cd1df0022,0xe00e403ef80df4e0,0x10a3f093f1e01e35,0xe1f013a0df12d1e,0x222e00e6a0df02,0x10baf2e1df0e02bf,0x2e6a0dfec0e042e,0xf105f1e140397fbe,0x20e00bf0e013a0d,0x8e1a3e02e440df0e,0x5e05e19e01e440df,0xeaf0bfe03e440df,0xdf1e023e0ed1dfce,0x1e19e00ee80df0f0,0x205fe03ee80df9e0,0xce9fad1df1c00e1f,0xe02200220a0fc6f1,0x40488f98f1e90f1,0xf075f8b1df5e8c1e,0x65f87f07afc6fa4,0x4a7f26f404c1facf,0xf07f90ffd1e90f4,0xf5e8c1e0ec8cf449,0xf1e01e4008b7afa4,0x1e8c5e90f0044276,0x1e402af04a6f3af0,0x2fe8c1e40048c0,0xe01e10085f0d8f3e,0xe04d1df0e04e90f1,0xe00ebb0e01b0e020,0xdf45e11ea006e35,0x15e09e1335e00eaa,0xf0210fe02eaa0df1,0xe0712df6e00eca0d,0xe08ba0f1e0dc1df0,0xb0e02e23e1ece1f1,0xaf88f7e02eca0dfc,0x19192f1e11e23e02,0x90df0b05fe044f00,0xdf9e01e1029e00e5,0x204fe307fe03e590,0x82e06ec90df002fe,0xdf002fe202fe34e,0x12fe24e82e06ed9,0xbbf0209e1aef60df,0xe030e0b12df0e00e,0xe14e0331e08b8b1,0x3e88e00e2001ebbf,0x1e23e00e203ebbf,0x14d1e10c3f006f1e,0xe00e250df01da0df,0xe88e00e250df3e87,0xe27e02e250dfbbf4,0xe01da0df111f1e12,0xfebbfee03301f,0x80f3e0b1f02fe020,0x22ee0ae16c1e100,0x6f09fe07e250dfde,0x135f1e11e023e04,0xfe00c0e01b0e08b0,0xe00e390df0b2e109,0xe03e390df5e05e1d,0xc0e01b0e05e206f,0xf119e009fe804fe0,0x12fe208fe01e2e0d,0xe29e17e380df0e30,0x4fe02e970df0e05,0x70df9e03e29e08e8,0xe0daf00314fe03e9,0xe200fe950dfce031,0xe1dd1e13e022be06,0xe08c1dffaf03fe0a,0x9fe06e990df91fd,0xfe2145f1e11e05e2,0xfe36e190df05e304,0xde35e9c0e00e1002,0x7f4bc22dfac1df00,0xe35e9c111e911005,0xbc36f8bbc1df00d,0xfe3ee9c0e11e9110,0x730df220e00e1002,0x4e26bf8e27bf201e,0xdfcc1df005e730df,0x4be21e06cf5cfcf1,0xfe730df441e54,0x500e21e02b2b556e,0x60df40020ec0e045,0xe10e0dc1df9e00ec,0x7e37e02ec60df4,0xe03ec60df5e0ce1a,0x39ffc1df01eec0ff,0x4e1f01e400f9f4,0x8b1d1df005eec1e4,0x1f1e01e41e08c8cf,0xe11e96f1100442e,0xa9f0eaf3e0eeec,0xf0200e11e41e01e1,0xe790df1e06e2232d,0xf1e08afc02df9e06,0xee01e101c1df0c1d,0xdf0b19151f1e11e2,0x2df0f12df000e2b0,0xf119e0de1335e053,0xe33e21bfe01e2b0d,0x36e780df05e3ae22,0xbf0e102e3c5f00fe,0x38fcd1df00ea01ea,0xfcd0df10a2f2bf00,0xa6e000feabf1cd0d,0x10003f0ed1df000e,0xf1e0eb0e02d6f04e,0x6fdb1df6e06e690d,0x1eb07b7b4e09e10b,0xe1b0dfbb19199f1e,0xe0b3f8e0322df000,0x1e1b0df119e05e12,0x2d6f0afe06af9e0,0x1df1e0eb0e0fd1df,0xf8e05eba0df01cdf,0xe11e1df2c3e10e90,0x4f1e1eb07b7b3e01,0xdf01e2009fe2191d,0x12df006e207fe540,0xbd1df00e10095f09,0x7f8b4e1df005e2a0,0xf44e82e05e800bcb,0x3e0a12df000ea30d,0x2e00e31e020cf1df,0xe008fea30df001e4,0xe100e9ce01ea06f,0xc01b4e00cfe29e0,0x2fe01e4e0df117e0,0xe050df0b7e06e11,0xe0208b3e0b12df00,0xfe001fe050df8e17,0x3e308e3200ee114,0x1e20e07e2ae0c1e,0xe03e20e2b4e0221e,0xb2b40f2b30f1e2b4,0x220201e0c2021e02,0x3e3132df6e1df0e0,0xe0c1e54f002fcf00,0x2e20c12df0008f,0xe54f0013f0d12df,0xe1df000e2b2e01e2,0x4f00e7f56fae1df8,0xe54ff0f54f20f4e5,0xf02ea0020c01e0c3,0xfe0c1e54f029e1d,0xa5f029f001ea000,0xdf4e54f2e00e54f0,0x2e33ea9e35e220,0xe90e200e2232df2,0xfe307fe220df0e1,0x1e23ea5e3f12df0,0x23fb5f8afce1df0,0x370dfcc3e370df10,0x20e103ea2200e1fb,0x3e00cfe620df12fe,0xe02e88e00e2001ea,0xebde02e8ce01ea0,0x1df1e034f5e0231e,0x30020e07e720df5f,0xe0022df000eeb00,0x3f1e00e14e0bc08f,0xf1df0ee1df067f08,0xf110f100f1e11e00,0xf5e02034e01e720d,0x3fe720df8e10e09a,0xfe0122dfae022e00,0xe30ee40dfebee104,0xe74f100ebd6f00c,0xe302fee40df2ebb0,0xa35e1df5e3322dfb,0x100ebeb2d6f005e3,0xfb4b0df7d3e4b0df,0xfe20e100e31e00e1,0x4fe00cfe520df0e,0x21e0200ee1de05e1,0xdf60035e2432df0,0x422df0e0206ed8,0xbf0af1df3e0221e3,0xe01e24e068f016f3,0x1e2b7d0df1ed1e11,0xe20e00e21e00e100,0x1e26ea90df1c1e02,0xf3fd1df001f522df,0xcfa6f98f3af3bf1d,0xaf034f2e29e1df0f,0xf3004f17f18fa0f9,0x1e83e08ba0f8b3d6,0x1df6f1df015c8c4f,0x1fb825f1e84e27f,0xe44f1e028b9e00b0,0xe00e11e035e00b0a,0xe014f066f1e01e31,0xf1e10e02028b08b1,0xb0e13e011cbf1b4,0xdf2e07b7b0e00b0,0xafe5fe6f1e0b7eb2,0x1df08e1dfa6f9cf3,0x1df077f0bc9f0bae,0x1ff3fe3f0f1df0ee,0x31f8b02f1e8b1e0d,0x2029f1df8f1df08b,0xd2f1e8be3fbc23cf,0xb80df1e06e21fb8b,0xe27e00e1022ee06e,0xe217d0df1b2f1e11,0x1ebd0df11de00cf,0xafe203fe073f02fe,0xfe01ead0df11de00,0xe450dfbbce028f08,0x910e2f002df05e30,0x2fe3ee450df119,0xfe0ae1c1e08e20e1,0xe21e01eab02201,0x1f1eab0e2020220e,0x1df01e1cab50fab4,0x202002102df0026f,0xe008fe1c1edc2e02,0xacf00302df202df7,0x20e0abab3c3c0c1f,0xb3c3c00e20eab01e,0xfdbf55f3edbfaba,0xf1df01e1cdbfdbf6,0x1edc021c00ea0027,0xe00edbf6e000fe1c,0xefe20edbf1e2b2,0xd0df113e00c01b8e,0x3fe00e20bfe01ed,0xb8e0ce28e03e26e1,0x1e1e0df113e00c01,0xe25e03e26e11cfe0,0xdf1e00c01b8e002f,0xfe00e20bfe07e280,0xae2432df3e26e103,0x340df01e200e20e0,0x2df00a0e20007fe,0xe0ba1df7cf003bf8,0x5e23ea2e27ea0e12,0xfa0dfd0f3efa0df1,0x1b8e00cfe23e1fb,0xcfe07e080df1e00c,0xf000e750df0b6e11,0xbe1203bf7e0422d,0xe11cfe0ce750df4e,0xee50df05e30efe26,0x309f5e309f07fe3e,0xfe288fb872f8e8ce,0xdf11000c01bce00e,0xfe22e122fe01eed0,0x740df01e207e2003,0x69f00aaf3e007fe,0x8c76f008ba02df0,0x8ce2aff1df4e21e1,0x40df0b11fb821f8e,0x8b3e0712df7e00e6,0xe004fe640df7e120,0xdfce00efe22e120f,0xfe22e11efe08ea70,0xdf88000c01bce00e,0xce04ea0ffe01e3e0,0x3e00b0e0522df2e8,0x6e490dfbb0e02a0f,0x7f5e0d8f8b1df9e0,0x8b0a0f2e00b2e03c,0xcbf1c2f1e10e0202,0x2df9b4e00b00b2e1,0x12df1c2c1df9b11,0xcaff02df3c1df1c,0xafc6fa4f01e1df2c,0x2df202df0c6f8c7,0x2df0d7fd3f0b00b3,0xb2f7f202602df50,0xdf0e004f0af17f0b,0x71f9b61f9b8b1b02,0x15c547f581d02df1,0x8afce00e760df0b,0xe09e760df8e07e12,0xe00b3e0e6f2e11ff,0x312dfbb09b512df3,0xf5e011212df1bfbb,0xe034cf7e0d8fab1d,0xf4e10e5b014f1af0,0xb01eb20df1cbf137,0xba0f01e0b000b8,0x8feb20df1e5b2e,0xe01e107af8ca4f5e,0xf0b0b000b0ba19f2,0xd1fbcf3f0e5b02d9,0xfe211fb8be4f8e8b,0xfe36e090df05e304,0xdf5e302fe20e1004,0xe20e1002fe37e440,0xe480df5e35e26e34,0x5e33e20e1002fe37,0xe36eb90df05e35e2,0x5e302fe20e1002f,0xe1002fe36e880df,0xa000fe620df06fe2,0xe21ea00e82e0220e,0xe520df02fe20e802,0xf4e81e01e16e000f,0x2df0e01e31e01e44,0xb0be6f020e00b52,0xdf004fe44f1e5b00,0xf0e0f5f3329f0d12,0xf4fe6f122df0022d,0xb0be6f2020e048f,0x3e0bcf12f1ebcf00,0xbbb5e13302e5b002,0x822df04e3bbbb1b1,0xf1b04e311991094f,0xb1b922df1b1ebfeb,0xc0e1002fe3411df1,0x58fd22df05e31e9,0x1002fe3ee9c11991,0xdfbe304fe220df0e,0x32df0330ea5e3532,0xfc0f1e370df0b9f3,0xe103ea3300370d]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 125 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w25,w215,w260,w345,w422,w463,w500],[w30,w215,w260,w345,w422,w463,w500],[w36,w215,w260,w345,w422,w463,w500],[w46,w215,w260,w345,w422,w463,w500],[w52,w215,w260,w345,w422,w463,w500],[w57,w215,w260,w345,w422,w463,w500],[w73,w215,w260,w345,w422,w463,w500],[w86,w215,w260,w345,w422,w463,w500],[w92,w215,w260,w345,w422,w463,w500],[w162,w215,w260,w345,w422,w463,w500],[w171,w215,w260,w345,w422,w463,w500],[w176,w215,w260,w345,w422,w463,w500],[w206,w215,w260,w345,w422,w463,w500],[w210,w215,w260,w345,w422,w463,w500],[w213,w215,w260,w345,w422,w463,w500],[w215,w260,w323,w345,w422,w463,w500],[w215,w260,w341,w345,w422,w463,w500],[w215,w260,w345,w393,w422,w463,w500],[w215,w260,w345,w414,w422,w463,w500],[w215,w260,w345,w422,w444,w463,w500],[w215,w260,w345,w422,w460,w463,w500],[w215,w260,w345,w422,w463,w480,w500],[w215,w260,w345,w422,w463,w488,w500],[w215,w260,w345,w422,w463,w499,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 125) (nx := stop_x_8) (decHints stop_P 1197 [0xa9f0e22e940df3e2,0x8fe8030df7e230e2,0x200fe940df1e8ad0,0x5e21e8fc0dcdbd1e,0x1e397fe4f0e301e8,0xbf68febf0e3037f2,0x3b7f2e3d5f5e33ee,0xf1ff1f0e30630df3,0xeebf9cb0f80e30,0x199100d1d04e36d3,0x109e33d9e3eeebf1,0xfaa020ea87fa200e,0x3aa003f0302e240d,0xf1ff1f0ea021ea0,0xe240df2b0f80ea,0xf0a2240f200230f,0xdf02b9bf9bf2022,0xbf2e0a6c0ea0ee24,0x1eadd2ea2b2b9bf9,0x60df3e22b9bf9bf0,0x366f0e304fbe32e6,0xdf5e37e26e38e80e,0xe85e310fce37e660,0xaf6e32e560df8e21,0x8220fb0e318f0e31,0x37e560df5e306fe2,0x8e20e102e36c01fe,0xe3c9f1e302ea60df,0x220fb220a2e394f2,0xea60df05e304fe28,0x20e101e3dd02fe36,0x130df222ec40df3e,0x80e295f0e214f8e2,0x40df1e221f8e23ce,0x372f332f2e300fec,0xaa0e3201e85e20e8,0xa33aa5e3aa33aa33,0xd60df23aa33aa33a,0xb9920262f0a6e30e,0x2f6e37ed60df5e32,0x2b9902e31ea5e32,0x215fd0f0a2ff6f2,0x630dffd03efbf0c,0xa52f020b1f207f0a,0x11e3a0df8033057f,0x72f82f00efbfec8,0xa0df10fc05f00330,0x2e0eefbf113a0df3,0x31e01e133d30fd03,0xdf330130df332e10,0x5f0e3d1fbe32e650,0x650df88330fb0e36,0x245f02e321e300e,0x5e37e650df5e31e8,0x2aa1e20e10ce351f,0xaa2e2aa220322aa2,0x6fe2aa22aa22aa22,0xa0e200eed50df00,0x503ea2202b2b552e,0xcf030df60f50f85,0xa030d0f013f0305e,0xeda0df1e80a00e20,0x41fb2f00e0cf0e81,0x260f50f2e20021f2,0xe000fe0cf0e82ad2,0xf3e22e1021e01e16,0xf2e383f5e32ed40d,0xe371f0e3f4f0e361,0xed40df5e26e38e80,0xf3e20e1002fe300f,0x77f23f0e202eb40d,0xe248f3e2d4f31e2,0x40dfae2ce80e2c2f,0xe82e0220ea000feb,0xf3e20e802e21ea00,0xf5f43f0e202ea40d,0x2e267f2e299f31e2,0xe8d2fbe80cf2225f,0xfea40df5e847f6,0xdf24e81e01e16e0,0x2326f3b5f3300e14,0xb3f0330ea4e342f3,0xfe140df331199202,0xe335f0e3c5f6e305,0x8e3e2f6e38330fb0,0xe040dfbb0e103ea,0xd81f07e32363f330,0xfe040df33119910b,0x330fb330fbfae305,0xf0e10de375f32e08,0x222e3223221e130d,0xfb2f293fd2f220e3,0x208fe130df0e8241,0x316fa3f330e2330e,0x1fa5f8fbfb382f6d,0x1fc4f2ed0e2e5fa0,0x2da1f06f33fb9fa3,0x3eb60df8d0f12f4d,0x253f88f1fb60dfcc,0xdf24eb60df8230f,0x17fa200253f00eb3,0x2c3f0a10f2ea02a,0xdf117d0df7d0df2,0xa0300af03007feb3,0xa00e12e00ea80f0e,0x6f208aa0fbaa021e,0xe22e33e20e105ea3,0x8e770df2e20c6e3e,0xe3e3f3e340f0bfe3,0xfb1e2b0f81e3f0f0,0xe30efe2855822f1f,0xfe38e670df2e20c6,0xf0e3f3f6e380f04,0x455022fb0e280e30,0x245f293f21e030df,0x50f60f50f2247f3e,0xfe030df1e860f0cf,0xf2f81f62f22b3f08,0xda1f58f385f05f1d,0x3f85c5c811f92f38,0x8fe7fa56f220f2c,0xc2802fb4f22a9d22,0xea0df885c5c81e25,0xf88f1fea0dfc0f3e,0x16fa3f00e630df44,0xdf2f0033051f032f,0x5f027da1f73f200c,0xe630df11cbfcbf15,0xf3022f0e0e2f007f,0xe10fdfbf0fd03375,0xe303020a020a1e01,0xfe2811ecbf81e101,0xfe3eec50df05e30c,0x844550aa9e336f06,0x22fb0e2]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 24 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w215,w260,w345,w422,w463,w500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 24) (nx := stop_x_9) (decHints stop_P 44 [0xcdfc30f6d1ef40df,0xcc00f4d3d8d40f2d,0xdfb0ff1ff1fb0f1d,0xad9df0f6c00fef40,0xf1fb0fbdc0f10fdd,0xf0d7ded20fb0ff1f,0x1fb0fb0ff1ff1fb0,0xb0ff1ff]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18062250405643419913
def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [4, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127612__k13

theorem PEqualNP.Outside.V_meta_127612__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062250405643419913 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062250405643419913 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127612__k13.upper, PEqualNP.Outside.V_meta_127612__k13.lower⟩
