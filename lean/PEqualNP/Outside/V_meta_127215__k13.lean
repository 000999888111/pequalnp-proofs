import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127215__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 4919131752989213764
def w1 : Nat := 17361641481138401520
def w2 : Nat := 9838263505978427528
def w3 : Nat := 14757395258967641292
def w4 : Nat := 12297829382473034410
def w5 : Nat := 17216961135462248174
def w6 : Nat := 723401728380766730
def w7 : Nat := 18229723555195321596
def w8 : Nat := 17940362863843014904
def w9 : Nat := 14178673876263027908
def w10 : Nat := 18085043209519168250
def w11 : Nat := 17506321826814554866
def w12 : Nat := 12731870419501494448
def w13 : Nat := 17072280789786094828
def w14 : Nat := 3038287259199220266
def w15 : Nat := 12153149036796881064
def w16 : Nat := 3617008641903833650
def w17 : Nat := 5787213827046133840
def w18 : Nat := 2459565876494606882
def w19 : Nat := 11574427654092267680
def w20 : Nat := 3472328296227680304
def w21 : Nat := 5497853135693827148
def w22 : Nat := 18374966859414961920
def w23 : Nat := 18442521884633399280
def w24 : Nat := 67555025218437360
def w25 : Nat := 12252792698994076170
def w26 : Nat := 18420003542893920160
def w27 : Nat := 6845575888801652480
def w28 : Nat := 17364456273855836410
def w29 : Nat := 17316604797659443280
def w30 : Nat := 18062524867779689130
def w31 : Nat := 768438411859724970
def w32 : Nat := 12295014589755599520
def w33 : Nat := 6147507294877799760
def w34 : Nat := 1080880403494997760
def w35 : Nat := 12249977906276641280
def w36 : Nat := 18422818335611355050
def w37 : Nat := 47851476196393130
def w38 : Nat := 6124988953138320640
def w39 : Nat := 17294086455919964160
def w40 : Nat := 70369817935872250
def w41 : Nat := 868082074056920076
def w42 : Nat := 6076574518398440532
def w43 : Nat := 18442296759627559728
def w44 : Nat := 18446727516610621680
def w45 : Nat := 225176545447116
def w46 : Nat := 6075448601311466576
def w47 : Nat := 18226345803934399728
def w48 : Nat := 18442505391958978800
def w49 : Nat := 1080877156499721228
def w50 : Nat := 18226344979300678704
def w51 : Nat := 14699973487531969536
def w52 : Nat := 17361429550272098352
def w53 : Nat := 18446736347063384312
def w54 : Nat := 506373483220369408
def w55 : Nat := 1085086035472220160
def w56 : Nat := 18442514188052003056
def w57 : Nat := 18446612720724707464
def w58 : Nat := 1085094865924982792
def w59 : Nat := 18446462603027742720
def w60 : Nat := 17365863640149782776
def w61 : Nat := 10344636989198796936
def w62 : Nat := 2459791053040053998
def w63 : Nat := 17361654726817545468
def w64 : Nat := 4957412933946328268
def w65 : Nat := 17365863605790044400
def w66 : Nat := 15875430926332779600
def w67 : Nat := 5836471947981967440
def w68 : Nat := 14719114078010526788
def w69 : Nat := 18229498378649874480
def w70 : Nat := 225125005839552
def w71 : Nat := 18442240478376099840
def w72 : Nat := 6078826352572388444
def w73 : Nat := 278159262022908
def w74 : Nat := 14754017507706719424
def w75 : Nat := 3602876266761420
def w76 : Nat := 6291624682010466128
def w77 : Nat := 14699974363705298124
def w78 : Nat := 18446475848706886668
def w79 : Nat := 864916305201908940
def w80 : Nat := 18442465603381939392
def w81 : Nat := 228475080331212
def w82 : Nat := 17361658025352429564
def w83 : Nat := 17577817561837401072
def w84 : Nat := 12150897202622933152
def w85 : Nat := 18446740710750158064
def w86 : Nat := 1084258154755919628
def w87 : Nat := 219553831959921420
def w88 : Nat := 18432107379212156928
def w89 : Nat := 18374686483949813760
def w90 : Nat := 14771750482783227084
def w91 : Nat := 18230567928586042608
def w92 : Nat := 1080880455034605324
def w93 : Nat := 18374911660495260876
def w94 : Nat := 18442518637638122748
def w95 : Nat := 18442293461092675632
def w96 : Nat := 6291633478103490384
def w97 : Nat := 18229710309516177648
def w98 : Nat := 6147506195366171728
def w99 : Nat := 14757170082422194176
def w100 : Nat := 18442518586098515184
def w101 : Nat := 1148422286113506300
def w102 : Nat := 17361654675277937904
def w103 : Nat := 1080867260895068940
def w104 : Nat := 18442505443498586364
def w105 : Nat := 12297828798357482018
def w106 : Nat := 17361641532678009084
def w107 : Nat := 12295089682963820268
def w108 : Nat := 262697379753708
def w109 : Nat := 18446738511726902000
def w110 : Nat := 6151723921971302480
def w111 : Nat := 3689358749001268284
def w112 : Nat := 18226345855474007292
def w113 : Nat := 18446687779573189836
def w114 : Nat := 18442390561713326208
def w115 : Nat := 17365740013811105928
def w116 : Nat := 18374836017531226112
def w117 : Nat := 71776703193481352
def w118 : Nat := 1080872706913601536
def w119 : Nat := 4222159011381256
def w120 : Nat := 15914683491453522000
def w121 : Nat := 5787368359969479900
def w122 : Nat := 8608472841084956784
def w123 : Nat := 1085311212017667276
def w124 : Nat := 10304385483404249088
def w125 : Nat := 40251505794547848
def w126 : Nat := 17506335072493698814
def w127 : Nat := 18446729724223812338
def w128 : Nat := 940407897409257472
def w129 : Nat := 13245679143948
def w130 : Nat := 144693591355297294
def w131 : Nat := 2459579122173750830
def w132 : Nat := 15987163847729205456
def w133 : Nat := 83889301245004
def w134 : Nat := 17072196900484849824
def w135 : Nat := 18431202240624117960
def w136 : Nat := 71776119077928960
def w137 : Nat := 3673304496252531450
def w138 : Nat := 18432112893950166276
def w139 : Nat := 12153140206344118432
def w140 : Nat := 1080877104960113664
def w141 : Nat := 1085099281151364108
def w142 : Nat := 4222176191250444
def w143 : Nat := 17361657973812822000
def w144 : Nat := 18229723503655714032
def w145 : Nat := 3673303637259072050
def w146 : Nat := 18397429057341934656
def w147 : Nat := 18432195615020306496
def w148 : Nat := 3674993371882992384
def w149 : Nat := 18446550907555369040
def w150 : Nat := 18397292786619535440
def w151 : Nat := 57421771435671756
def w152 : Nat := 18397446718247459920
def w153 : Nat := 15914837423081446480
def w154 : Nat := 15875431527628201180
def w155 : Nat := 17361645930724521212
def w156 : Nat := 18082228416801733360
def w157 : Nat := 18082232866387853052
def w158 : Nat := 18446649520004508160
def w159 : Nat := 6196676063313986572
def w160 : Nat := 12249982355862760972
def w161 : Nat := 12250053549240676044
def w162 : Nat := 720591385249451532
def w163 : Nat := 12297904441321516782
def w164 : Nat := 18374967735588290508
def w165 : Nat := 5832254960111211772
def w166 : Nat := 17207386390636849856
def w167 : Nat := 18086450541453376240
def w168 : Nat := 17361654692457807092
def w169 : Nat := 224592429894724
def w170 : Nat := 17364469485175241982
def w171 : Nat := 18374950366740541440
def w172 : Nat := 18446463333172183210
def w173 : Nat := 18398625068295195652
def w174 : Nat := 48076068626287854
def w175 : Nat := 17316618008978848852
def w176 : Nat := 18398876083363901520
def w177 : Nat := 18445320184676413690
def w178 : Nat := 289369521805069324
def w179 : Nat := 18085032171453214960
def w180 : Nat := 18374911076379708484
def w181 : Nat := 14757245141270676548
def w182 : Nat := 868073243604157444
def w183 : Nat := 17361652519204354810
def w184 : Nat := 13889313184910721216
def w185 : Nat := 3472341541906824252
def w186 : Nat := 13889326430589865164
def w187 : Nat := 18229722679021993008
def w188 : Nat := 281406257299440
def w189 : Nat := 18446687728033582272
def w190 : Nat := 14757382013288497344
def w191 : Nat := 278107722415344
def w192 : Nat := 3655858983337212
def w193 : Nat := 17513640287879885580
def w194 : Nat := 18446475797167279104
def w195 : Nat := 12295577548299086498
def w196 : Nat := 17578407020329110540
def w197 : Nat := 18374699678089350144
def w198 : Nat := 18446742978492890880
def w199 : Nat := 18446479095702163200
def w200 : Nat := 17365598692207165440
def w201 : Nat := 1085102528146640640
def w202 : Nat := 18374699729628957708
def w203 : Nat := 71776170617536524
def w204 : Nat := 17365810674613076172
def w205 : Nat := 12586627115281854124
def w206 : Nat := 17216398176918761196
def w207 : Nat := 864704374335605772
def w208 : Nat := 16544214028044
def w209 : Nat := 18446515585744318512
def w210 : Nat := 264913582878960
def w211 : Nat := 18432388630850633676
def w212 : Nat := 216176080698999552
def w213 : Nat := 3746767223218188528
def w214 : Nat := 281251638476748
def w215 : Nat := 18432372086636605632
def w216 : Nat := 18446518678120772352
def w217 : Nat := 14771737443262513392
def w218 : Nat := 4919140583441976396
def w219 : Nat := 144689176128915978
def w220 : Nat := 18374910784321932288
def w221 : Nat := 17365863657329651964
def w222 : Nat := 18374911608955653312
def w223 : Nat := 18374964591672229104
def w224 : Nat := 12299236774536784558
def w225 : Nat := 12295014598345534114
def w226 : Nat := 12295012390732343456
def w227 : Nat := 12297754323624552038
def w228 : Nat := 1085236153169184904
def w229 : Nat := 876173328588
def w230 : Nat := 18085034379066405618
def w231 : Nat := 17361442795951242300
def w232 : Nat := 17361653850644216880
def w233 : Nat := 5497844305241064516
def w234 : Nat := 18446648042535757992
def w235 : Nat := 3688504376926679856
def w236 : Nat := 17361389813234666508
def w237 : Nat := 17294099650059500544
def w238 : Nat := 18442521936173006844
def w239 : Nat := 12295014624115337896
def w240 : Nat := 67555076758044924
def w241 : Nat := 1080867209355461376
def w242 : Nat := 18374742559042843392
def w243 : Nat := 18374743435216171980
def w244 : Nat := 224300372118528
def w245 : Nat := 280375465148160
def w246 : Nat := 18374951191374262464
def w247 : Nat := 18374687360123142348
def w248 : Nat := 3689345503322124336
def w249 : Nat := 12297688060869093922
def w250 : Nat := 11577326301751209198
def w251 : Nat := 83854941506628
def w252 : Nat := 5495601301519879236
def w253 : Nat := 18446639255032668330
def w254 : Nat := 14754004313567183040
def w255 : Nat := 4921383587163161676
def w256 : Nat := 18446650207199275680
def w257 : Nat := 1012199461189586444
def w258 : Nat := 1085097030588500480
def w259 : Nat := 18442428082547632800
def w260 : Nat := 3692723203043438640
def w261 : Nat := 18446518884279202608
def w262 : Nat := 18446740762289765628
def w263 : Nat := 12297827174859843752
def w264 : Nat := 12297829339523361440
def w265 : Nat := 14757311404026134664
def w266 : Nat := 14973554795452612800
def w267 : Nat := 18374963612419685388
def w268 : Nat := 71793642544500720
def w269 : Nat := 12153149002437142688
def w270 : Nat := 6076574501218571344
def w271 : Nat := 6075448618491335764
def w272 : Nat := 12150897236982671528
def w273 : Nat := 273744035641592
def w274 : Nat := 8574984534393648896
def w275 : Nat := 262705969688302
def w276 : Nat := 18374967881617178606
def w277 : Nat := 17149970090989514478
def w278 : Nat := 267121196069618
def w279 : Nat := 18446500132451983906
def w280 : Nat := 1085088243085410818
def w281 : Nat := 3399973773903864354
def w282 : Nat := 14757170958595522764
def w283 : Nat := 5497769246392582144
def w284 : Nat := 18446639212082995360
def w285 : Nat := 14757311369666396288
def w286 : Nat := 11574511543393512684
def w287 : Nat := 18446683364346808520
def w288 : Nat := 220761319065800
def w289 : Nat := 14468034567615334600
def w290 : Nat := 18446686903399861248
def w291 : Nat := 18070969245931993800
def w292 : Nat := 275951648832250
def w293 : Nat := 18446463479201071308
def w294 : Nat := 14482108531202509050
def w295 : Nat := 3617229403222899450
def w296 : Nat := 18084988019189401800
def w297 : Nat := 71776995251257548
def w298 : Nat := 12297679264776069666
def w299 : Nat := 18084822448200102450
def w300 : Nat := 14468089757945101050
def w301 : Nat := 14757174497648575492
def w302 : Nat := 18374967933156786170
def w303 : Nat := 18374691981507953920
def w304 : Nat := 57646071807790284
def w305 : Nat := 70644695842880250
def w306 : Nat := 14757394382794312704
def w307 : Nat := 18014674465325120250
def w308 : Nat := 18446617135951088780
def w309 : Nat := 154532923346060
def w310 : Nat := 10127624197330734220
def w311 : Nat := 18397485201154441040
def w312 : Nat := 12610271374108307200
def w313 : Nat := 14757240726044295232
def w314 : Nat := 18374774444880056320
def w315 : Nat := 71776462675312720
def w316 : Nat := 12649678472152395660
def w317 : Nat := 8309268101867795280
def w318 : Nat := 12659491613432581260
def w319 : Nat := 8319081243147980880
def w320 : Nat := 291612525526254604
def w321 : Nat := 75642964034764
def w322 : Nat := 14465782733441386688
def w323 : Nat := 275908699159280
def w324 : Nat := 12541590431802895884
def w325 : Nat := 6196760605450260720
def w326 : Nat := 71777149870080240
def w327 : Nat := 18446687487515413640
def w328 : Nat := 14738254668489084040
def w329 : Nat := 281105609588650
def w330 : Nat := 865830239882972164
def w331 : Nat := 13891565019084669128
def w332 : Nat := 18446727559560294650
def w333 : Nat := 264956532551930
def w334 : Nat := 913681716079365294
def w335 : Nat := 9857404096456984780
def w336 : Nat := 6125139362893061580
def w337 : Nat := 4919281870686178508
def w338 : Nat := 14468025737162571968
def w339 : Nat := 12587011257156897804
def w340 : Nat := 18446650250148948650
def w341 : Nat := 3746751529407685290
def w342 : Nat := 18432294880304474760
def w343 : Nat := 14771675569963632810
def w344 : Nat := 14757320200119158920
def w345 : Nat := 71776849222369450
def w346 : Nat := 18374873400926579200
def w347 : Nat := 13889322015363483848
def w348 : Nat := 868260890725363374
def w349 : Nat := 187647121205930
def w350 : Nat := 18429010879589711808
def w351 : Nat := 4539697694678990592
def w352 : Nat := 18446674533894045888
def w353 : Nat := 18374897590182395904
def w354 : Nat := 71776943711649984
def w355 : Nat := 18428941610357145792
def w356 : Nat := 13907046108447621312
def w357 : Nat := 18158790778715962368
def w358 : Nat := 18374967941746720764
def w359 : Nat := 18158791861047721212
def w360 : Nat := 868068828377776128
def w361 : Nat := 11719107999768421026
def w362 : Nat := 13892690936171643084
def w363 : Nat := 17581771474371280896
def w364 : Nat := 864704322795998208
def w365 : Nat := 18378344610675883788
def w366 : Nat := 3377751260921868
def w367 : Nat := 17510262536618963712
def w368 : Nat := 12297650565804591112
def w369 : Nat := 17578393774649966592
def w370 : Nat := 12297820552020271778
def w371 : Nat := 17578605705516269760
def w372 : Nat := 14973571339666640844
def w373 : Nat := 18378077429350272012
def w374 : Nat := 3390945400458252
def w375 : Nat := 936480493413534732
def w376 : Nat := 71776325236359216
def w377 : Nat := 18446743184651321136
def w378 : Nat := 3530593616420352048
def w379 : Nat := 3742548397101429744
def w380 : Nat := 14700027294882266352
def w381 : Nat := 18446479147241770764
def w382 : Nat := 18432123923426184972
def w383 : Nat := 93750546158916
def w384 : Nat := 264707424448704
def w385 : Nat := 17365019232399323388
def w386 : Nat := 264965122486524
def w387 : Nat := 18446730815145505776
def w388 : Nat := 268212117763056
def w389 : Nat := 3675205508907725808
def w390 : Nat := 12297818344407081120
def w391 : Nat := 3689557434188427504
def w392 : Nat := 14703351238792891404
def w393 : Nat := 18379132960513182732
def w394 : Nat := 14757183328101338124
def w395 : Nat := 18374967890207113200
def w396 : Nat := 67607801776582896
def w397 : Nat := 17361650311591164152
def w398 : Nat := 150117696964744
def w399 : Nat := 18374967151472738116
def w400 : Nat := 18374892092624255744
def w401 : Nat := 75058848482372
def w402 : Nat := 12297900026095135466
def w403 : Nat := 12297688095228832298
def w404 : Nat := 18374967684048682944
def w405 : Nat := 18374755753182379776
def w406 : Nat := 211930866303168
def w407 : Nat := 11574436484545030312
def w408 : Nat := 723392897928004098
def w409 : Nat := 18442521059999678256
def w410 : Nat := 1081091509727579904
def w411 : Nat := 12297829674530810606
def w412 : Nat := 18442508690493862896
def w413 : Nat := 17294100526232829132
def w414 : Nat := 14070312864972
def w415 : Nat := 922126094231669964
def w416 : Nat := 18446726485818470400
def w417 : Nat := 67779377130163452
def w418 : Nat := 224351911726092
def w419 : Nat := 18446463633819894000
def w420 : Nat := 1081092385900908492
def w421 : Nat := 211982405910732
def w422 : Nat := 11577242446809702570
def w423 : Nat := 18374702976624234240
def w424 : Nat := 17578658688232845552
def w425 : Nat := 16492674420480
def w426 : Nat := 18446686954939468812
def w427 : Nat := 18446744009285042160
def w428 : Nat := 14973342864586309632
def w429 : Nat := 12153711995340368042
def w430 : Nat := 18230514997409074380
def w431 : Nat := 2459574706947369514
def w432 : Nat := 18374963560880077824
def w433 : Nat := 71777201409687804
def w434 : Nat := 3038278428746457634
def w435 : Nat := 13889313236450328780
def w436 : Nat := 13889326379050257600
def w437 : Nat := 17197820837041467118
def w438 : Nat := 3526371491768709168
def w439 : Nat := 4899991454568432708
def w440 : Nat := 13835269989369692352
def w441 : Nat := 13892690884632035520
def w442 : Nat := 18230567980125650172
def w443 : Nat := 17149969068787297792
def w444 : Nat := 15924971278159633664
def w445 : Nat := 13474975696904305408
def w446 : Nat := 18446537661876225092
def w447 : Nat := 6872211557990727680
def w448 : Nat := 3689292520605548544
def w449 : Nat := 18014673391583296000
def w450 : Nat := 18446556061516125440
def w451 : Nat := 6125175870115086080
def w452 : Nat := 12297641735351828480
def w453 : Nat := 18374779942438196480
def w454 : Nat := 15987159432502824140
def w455 : Nat := 9838338564826909900
def w456 : Nat := 12250071364765024000
def w457 : Nat := 578721382704613384
def w458 : Nat := 18388477864458649392
def w459 : Nat := 14916149568230969088
def w460 : Nat := 14974187289516638208
def w461 : Nat := 3526372316402430192
def w462 : Nat := 3675217672255110912
def w463 : Nat := 14700029562624999168
def w464 : Nat := 720586935663331840
def w465 : Nat := 1080863910820577280
def w466 : Nat := 18229670572478745804
def w467 : Nat := 868294004923223244
def w468 : Nat := 18442520853841248000
def w469 : Nat := 1081144286285725440
def w470 : Nat := 11038065953290
def w471 : Nat := 17294102948594384640
def w472 : Nat := 6148820867675914240
def w473 : Nat := 17361376567555522560
def w474 : Nat := 18446744069414584320

def s0_T : Nat := 13021231110853801140
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,4,7],[0,3,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,128]
def s0_QM : List Nat := [1,8,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w3,w1],[w4,w5,w1],[w0,w4,w1],[w0,w3,w1],[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 17795682518166861558
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16,128]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 4 2 4 85 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_1 : List (List Nat) := [[w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w1,w7],[w6,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3761688987579986996
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32]
def s2_QM : List Nat := [1,2,8,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w3,w8],[w9,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w3,w1],[w0,w3,w1],[w3,w1,w10],[w6,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1736164148113840152
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,16]
def s3_QM : List Nat := [1,2,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s3_d_2 : List (List Nat) := [[w2,w5,w1],[w4,w3,w11],[w4,w12,w3],[w4,w13,w1],[w14,w3,w1],[w15,w3,w1],[w16,w4,w1],[w6,w17,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 8 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w4,w3,w1],[w4,w3,w5,w1],[w18,w4,w3,w1],[w19,w4,w3,w1],[w4,w3,w1,w10],[w6,w4,w3,w1],[w20,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 8) (nx := s3_x_2) (decHints s3_P 10 [581519483136]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 7 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 7) (nx := s3_x_3) (decHints s3_P 12 [451118976617130256]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 13599952493558414524
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,128]
def s4_QM : List Nat := [1,2,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_1 : List (List Nat) := [[w21,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w2,w3,w1],[w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8391460049216894068
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32,64]
def s5_QM : List Nat := [1,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 4 2 4 85 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 15625477333024561368
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [2,4,32]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 17711238736643814858
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,3,[2,1,0],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,4,[0,3,2],false),(3689348814741910323,4,[2,0,3],false),(12297829382473034410,4,[1,2,3],true),(71777214294589695,3,[2,1,0],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(1,1,2)]),(1,[(3,0,1)]),(0,[(2,0,2)]),(2,[]),(0,[(1,1,2)]),(1,[]),(0,[]),(3,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,7,8,10,12,13,14,15],[2,4,5,9,11])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,128,256,1024,4096,8192,16384,32768]
def s7_QM : List Nat := [4,16,32,512,2048]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 8 8 31 10 5 32 36319351833633 1125899906842623 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[6,3,1,2,5,8,9,10,7,0,4]]
def s7_d_3 : List (List Nat) := [[w6,w3,w22,w23],[w24,w6,w3,w22],[w25,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [553]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w6,w3,w1,w22],[w4,w3,w1,w22,w23],[w24,w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 22 [5356559186641752355,6309648]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 17 [5035094950067180000,554624]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 1446803456761533460
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w5,w10],[w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w4,w3,w10],[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12306]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 526929196703811408
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(0,[(2,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,6,9,10],[0,1,2,3,5,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,64,512,1024]
def s9_QM : List Nat := [1,2,4,8,32,128,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 12 12 2047 4 11 2048 8594130945 17592186044415 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,3,20,12,13,14,15,16,17,18,19,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s9_d_3 : List (List Nat) := [[w4,w3,w1,w26],[w27,w4,w3,w1],[w4,w3,w28,w22],[w4,w3,w29,w22],[w3,w1,w30,w22],[w31,w3,w1,w22],[w32,w3,w1,w22],[w33,w3,w1,w22],[w24,w34,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [6923]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 9 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w19,w4,w3,w1,w22],[w4,w3,w1,w10,w22],[w6,w4,w3,w1,w22],[w17,w4,w3,w1,w22],[w35,w4,w3,w1,w22],[w4,w3,w1,w22,w36],[w37,w4,w3,w1,w22],[w38,w4,w3,w1,w22],[w4,w3,w39,w1,w22],[w4,w3,w1,w22,w23],[w24,w4,w3,w1,w22],[w34,w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 9) (nx := s9_x_3) (decHints s9_P 42 [5408824257271251728,10044452142471381339,1301542117948496656,32]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 12 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 12) (nx := s9_x_4) (decHints s9_P 24 [2164710204891062288,57345763954397185]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 4985560861120677168
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,4,[0,1,3],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,5,8,14],[0,1,6,7,9,12,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,256,16384]
def s10_QM : List Nat := [1,2,64,128,512,4096,8192,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 4 8 256 16843009 4294967295 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1248]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 18317545087979290164
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false),(6148914691236517205,4,[3,1,2],false),(71777214294589695,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,5,9,10,11,12,14,15],[1,3,6,7,8])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,32,512,1024,2048,4096,16384,32768]
def s11_QM : List Nat := [2,8,64,128,256]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 31 8 5 32 35468117025 1099511627775 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,3,4,2,5,6]]
def s11_d_3 : List (List Nat) := [[w3,w10,w7,w22],[w40,w3,w1,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w3,w1,w10,w22],[w4,w3,w1,w7,w22],[w41,w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [14295498771]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 15 [2386381570578592736,33]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 6274735925705856788
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4,8,9,14],[0,1,3,5,6,11,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,256,512,16384]
def s12_QM : List Nat := [1,2,8,32,64,2048,8192,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 255 5 8 256 4311810305 1099511627775 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,3,2,4]]
def s12_d_3 : List (List Nat) := [[w42,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w4,w3,w1,w7,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 3 [320]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 14 [158243990122273248]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 6291550791393088540
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (23925738098196565,4,[4,1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (4919131752989213764,4,[3,4,2],true) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (723401728380766730,5,[3,4,1],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (57421771435671756,4,[0,2,4],true) := mkSlice (w := 2) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (1095216660735,4,[0,2,1],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (868082074056920076,3,[3,0,4],true) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,3,4,2],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (281470681808895,6,[0,3,2,1],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (14757395258967641292,6,[3,4,2,0],true) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (361700864190383365,3,[4,3,1],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(23925738098196565,4,[4,1,2],false),(6124988953138320640,4,[1,2,4],false),(4919131752989213764,4,[3,4,2],true),(723401728380766730,5,[3,4,1],false),(57421771435671756,4,[0,2,4],true),(3674993371882992384,3,[0,2,4],false),(1095216660735,4,[0,2,1],false),(868082074056920076,3,[3,0,4],true),(3689292520605548544,3,[0,2,3],false),(6148914691236517205,6,[1,3,4,2],false),(281470681808895,6,[0,3,2,1],false),(71777214294589695,5,[0,4,1,2],false),(1080880403494997760,3,[0,1,4],false),(280375465148160,4,[0,1,2],false),(14757395258967641292,6,[3,4,2,0],true),(18374966859414961920,6,[0,1,2,4],false),(361700864190383365,3,[4,3,1],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[(2,0,2),(1,1,2)]),(2,[(0,0,1),(1,3,2)]),(3,[]),(4,[]),(4,[(0,0,1)]),(1,[(2,0,2)]),(5,[]),(6,[(3,0,1)]),(0,[]),(1,[]),(4,[(0,0,2)]),(3,[(3,0,1),(3,3,2)]),(2,[(1,0,2)]),(7,[]),(3,[(1,1,2)]),(3,[(3,1,2)]),(6,[]),(8,[]),(9,[(2,0,2),(1,2,3)]),(9,[(2,0,2),(2,2,3)]),(10,[(1,2,3),(0,4,0)]),(1,[(1,1,2)]),(11,[]),(3,[(1,1,2),(0,3,0)]),(12,[]),(2,[(2,0,2)]),(3,[(3,1,2),(2,1,2)]),(10,[(2,0,3),(3,4,2)]),(4,[(3,0,1)]),(3,[(3,0,1)]),(3,[(1,0,1),(0,0,1)]),(2,[(0,0,1)]),(13,[]),(14,[(1,0,2),(1,1,2)]),(9,[(2,2,3),(3,4,0)]),(10,[(3,2,3),(2,2,3)]),(10,[(1,1,2)]),(15,[(1,1,2),(2,4,0)]),(6,[(0,0,1)]),(3,[(0,0,1)]),(3,[(0,0,2),(1,3,1)]),(14,[(1,0,2)]),(3,[(1,1,2),(2,3,0)]),(3,[(1,0,2),(2,3,1)]),(3,[(0,0,2)]),(3,[(3,0,2)]),(3,[(0,1,2)]),(4,[(3,0,2)]),(13,[(1,0,1)]),(2,[(2,0,2),(3,3,1)]),(14,[(1,2,3)]),(1,[(1,0,2)]),(9,[(2,0,2)]),(10,[(2,2,3)]),(14,[]),(16,[]),(9,[(1,2,3)]),(9,[(2,2,3)]),(2,[]),(3,[(2,1,2)]),(10,[(1,2,3)]),(14,[(2,1,2)]),(10,[(0,0,3)]),(10,[(2,0,3),(1,4,2)]),(14,[(1,1,2)]),(15,[(2,1,3)]),(10,[(1,0,3)]),(10,[(2,0,3)]),(3,[(2,0,1),(3,3,2)]),(0,[(0,0,1)]),(9,[(0,0,2)]),(10,[(0,0,2)]),(10,[(0,0,2),(1,4,3)]),(3,[(1,0,2)]),(10,[(1,0,2)]),(3,[(1,0,2),(0,3,1)]),(13,[(1,0,2)]),(3,[(2,0,1)]),(3,[(3,0,1),(1,3,2)]),(10,[(3,0,2)]),(13,[(3,0,2)]),(3,[(1,0,1)]),(15,[]),(10,[(3,2,3)]),(15,[(1,2,3)]),(3,[(2,0,2)]),(10,[(3,0,3)]),(10,[]),(15,[(1,1,2)]),(3,[(0,0,2),(3,3,1)]),(15,[(0,2,3)]),(10,[(0,2,3)]),(9,[]),(10,[(2,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,10,12,20,22,24,25,26,28,30],[0,1,5,6,7,8,9,11,13,14,15,16,17,18,19,21,23,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,1024,4096,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s13_QM : List Nat := [1,2,32,64,128,256,512,2048,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 95 95 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,4,10,17,23,7,16,14,9,18,33,25,66,83,55,42],[47,6,88,15,37,85,0,30,12,45,78,40,93,59,26,62],[65,82,13,53,46,61,89,60,24,84,56,51,34,75,74,80],[44,29,57,397,8,41,43,79,86,63,22,21,68,95,118,54],[72,96,98,99,107,123,125,166,329,403,467,1,97,106,108,127],[165,167,327,398,92,5,101,103,113,116,120,39,122,124,126,128],[131,132,145,149,157,168,173,175,279,308,310,19,102,104,105,109],[110,111,115,117,38,119,121,133,134,143,150,151,160,161,169,171],[174,254,259,261,275,280,362,438,449,475,100,112,114,129,130,136],[137,142,146,147,155,156,158,159,170,52,67,193,205,208,255,256],[268,276,277,299,307,309,311,328,333,367,378,396,399,434,440,451],[477,478,505,140,141,144,148,152,172,70,77,211,212,224,229,87],[236,237,238,239,240,241,247,248,249,250,252,260,263,266,272,273],[289,291,295,91,298,303,304,317,318,320,321,326,340,353,363,369],[379,380,381,387,388,391,393,400,407,424,427,430,439,443,446,473],[504,530,533,841,135,138,139,153,154,162,163,164,71,181,184,187],[188,191,197,199,201,204,206,207,209,213,214]]
def s13_d_3 : List (List Nat) := [[w32,w7,w43,w44],[w45,w46,w47,w48],[w45,w49,w4,w47],[w45,w4,w50,w48],[w49,w4,w51,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [48059]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 5 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w45,w4,w8,w23,w53],[w45,w54,w4,w8,w23],[w55,w4,w3,w56,w57],[w58,w4,w3,w56,w59],[w58,w4,w3,w60,w59],[w61,w4,w3,w56,w59],[w62,w4,w63,w22,w44],[w64,w17,w3,w65,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 2 [765983]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w4,w3,w66,w65,w59],[w67,w4,w3,w47,w59],[w45,w4,w68,w1,w48],[w45,w4,w3,w28,w48],[w45,w15,w63,w22,w44],[w45,w15,w23,w59,w44],[w45,w15,w23,w44],[w4,w63,w69,w22,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 7 [4818068274544863]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w45,w4,w69,w23,w44],[w4,w7,w22,w43,w44],[w70,w4,w7,w23,w44],[w32,w1,w7,w43,w59],[w4,w7,w43,w23,w44],[w45,w32,w7,w23,w44],[w45,w32,w1,w7,w71],[w45,w4,w47,w23,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 8 [11670720126716535311,4127]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w72,w3,w1,w71,w59],[w32,w3,w7,w71,w44],[w73,w32,w3,w1,w71],[w73,w4,w74,w1,w71],[w75,w4,w7,w23,w44],[w76,w3,w1,w47,w59],[w34,w4,w77,w1,w78],[w79,w34,w4,w1,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 4 [1056597]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_4 : List (List Nat) := [[w41,w32,w1,w80,w59],[w81,w41,w34,w4,w82],[w46,w3,w83,w47,w59],[w45,w84,w47,w22,w44],[w45,w84,w1,w22,w85],[w84,w3,w65,w47,w59],[w86,w46,w3,w47,w59],[w87,w46,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_4 : LevelN true s13_T 4 s13_d_4_4 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 3 [196726815]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_5 : List (List Nat) := [[w46,w3,w1,w47,w88],[w45,w46,w47,w22,w44],[w45,w46,w1,w47,w89],[w46,w3,w47,w48,w59],[w46,w90,w1,w47,w59],[w46,w3,w65,w47,w59],[w46,w3,w1,w91,w59],[w45,w92,w4,w47,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_5 : LevelN true s13_T 4 s13_d_4_5 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 5 [163469201259]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_6 : List (List Nat) := [[w45,w4,w1,w47,w93],[w45,w4,w1,w47,w48],[w45,w4,w47,w48],[w45,w4,w51,w63,w48],[w45,w4,w51,w1,w94],[w45,w4,w1,w50,w89],[w4,w51,w52,w1,w93],[w45,w4,w51,w1,w95]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_6 : LevelN true s13_T 4 s13_d_4_6 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 10 [17777413272473041845,8450416]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_7 : List (List Nat) := [[w45,w4,w51,w52,w48],[w45,w49,w4,w51,w1],[w96,w4,w3,w97,w59],[w98,w99,w3,w1,w100],[w45,w98,w3,w1,w100],[w32,w3,w1,w63,w71],[w4,w74,w1,w63,w71],[w101,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_7 : LevelN true s13_T 4 s13_d_4_7 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 4 [77176182543]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_8 : List (List Nat) := [[w49,w4,w3,w52,w22],[w92,w4,w3,w102,w59],[w103,w4,w3,w1,w59],[w45,w4,w3,w1,w104],[w45,w105,w3,w1,w48],[w45,w4,w3,w106,w48],[w34,w4,w3,w43,w44],[w45,w32,w3,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_8 : LevelN true s13_T 4 s13_d_4_8 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 3 [11131213969423]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_9 : List (List Nat) := [[w45,w4,w74,w1,w48],[w32,w3,w1,w43,w44],[w32,w107,w3,w1,w71],[w108,w32,w3,w1,w71],[w32,w3,w1,w71,w109],[w110,w32,w3,w1,w71],[w111,w4,w1,w23,w59],[w79,w34,w4,w112,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_9 : LevelN true s13_T 4 s13_d_4_9 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 4 [3681231089]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_10 : List (List Nat) := [[w34,w111,w4,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_10 : LevelN true s13_T 4 s13_d_4_10 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := (((s13_d_4_0 ++ s13_d_4_1) ++ (s13_d_4_2 ++ (s13_d_4_3 ++ s13_d_4_4))) ++ ((s13_d_4_5 ++ (s13_d_4_6 ++ s13_d_4_7)) ++ (s13_d_4_8 ++ (s13_d_4_9 ++ s13_d_4_10))))
set_option maxRecDepth 16384 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append (LevelN_append s13_l_4_0 s13_l_4_1) (LevelN_append s13_l_4_2 (LevelN_append s13_l_4_3 s13_l_4_4))) (LevelN_append (LevelN_append s13_l_4_5 (LevelN_append s13_l_4_6 s13_l_4_7)) (LevelN_append s13_l_4_8 (LevelN_append s13_l_4_9 s13_l_4_10))))
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 81 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w4,w3,w8,w97,w22,w59],[w4,w8,w23,w59,w113],[w45,w4,w8,w23,w59],[w45,w4,w8,w22,w44],[w45,w4,w1,w8,w22,w53],[w45,w54,w4,w1,w8,w22],[w4,w3,w8,w23,w59,w53],[w54,w4,w3,w8,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 60 [8970063251853047746,7739076099006555499,462581450857714539,17311612020314838672,1081138492996640544,17332982947588878294,96]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w4,w3,w1,w97,w22,w57],[w34,w4,w99,w3,w1,w57],[w58,w4,w99,w3,w1,w22],[w4,w3,w1,w63,w22,w57],[w45,w34,w4,w3,w1,w57],[w45,w58,w4,w3,w1,w22],[w4,w3,w1,w114,w59,w57],[w4,w3,w1,w114,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 15 [3300509903941075221,2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w4,w3,w1,w115,w59,w57],[w4,w3,w1,w115,w59],[w55,w4,w3,w1,w116,w57],[w117,w55,w4,w3,w1,w57],[w58,w4,w3,w1,w116,w59],[w117,w58,w4,w3,w1,w59],[w118,w58,w4,w3,w1,w59],[w119,w58,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 18 [2599123101662884020,9292176118020056847]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w4,w3,w1,w56,w59,w57],[w4,w3,w1,w56,w59],[w4,w3,w1,w60,w59,w57],[w2,w3,w120,w1,w22,w59],[w17,w2,w3,w97,w22,w59],[w121,w2,w3,w1,w22,w59],[w45,w121,w2,w1,w22,w59],[w45,w61,w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 20 [2146114903947985183,5779097728009246]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w45,w122,w4,w1,w22],[w45,w123,w2,w4,w1,w22],[w124,w61,w4,w3,w1,w59],[w125,w61,w4,w3,w1,w59],[w45,w4,w63,w11,w22,w59],[w45,w4,w1,w126,w22,w59],[w45,w34,w4,w11,w59],[w45,w55,w4,w11,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 23 [2382035926362831164,1225110069646348111]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w34,w4,w3,w11,w59,w127],[w128,w34,w4,w3,w11,w59],[w62,w4,w1,w63,w22,w59],[w129,w62,w4,w1,w22,w59],[w45,w130,w4,w1,w22,w59],[w45,w62,w4,w1,w23,w59],[w45,w34,w62,w4,w1,w59],[w45,w62,w4,w1,w22,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 4 [2986024800]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w45,w18,w4,w63,w22,w44],[w45,w131,w4,w1,w22,w59],[w45,w4,w132,w1,w22,w59],[w45,w4,w132,w1,w22,w44],[w133,w4,w134,w1,w22,w59],[w4,w3,w1,w22,w135,w59],[w4,w10,w47,w22,w59,w113],[w45,w4,w10,w47,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 8 [1444548133681756959,2993]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w136,w4,w3,w10,w47,w59],[w137,w4,w1,w22,w59,w113],[w45,w137,w4,w1,w22,w59],[w136,w137,w4,w3,w1,w59],[w4,w51,w3,w65,w10,w59],[w4,w3,w1,w22,w138,w59],[w139,w3,w10,w97,w22,w59],[w140,w141,w4,w3,w10,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 6 [288076924]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w142,w141,w4,w3,w10,w59],[w45,w4,w3,w143,w10,w22],[w4,w3,w10,w144,w22,w59],[w145,w4,w77,w1,w22,w59],[w4,w3,w1,w146,w59],[w4,w3,w1,w22,w147,w59],[w45,w148,w4,w1,w22,w149],[w136,w64,w17,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 9 [21931245859346]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w121,w35,w3,w1,w22,w59],[w35,w3,w1,w150,w59],[w17,w35,w3,w65,w59],[w4,w66,w1,w22,w59,w113],[w45,w4,w66,w1,w22,w59],[w136,w4,w3,w66,w1,w59],[w17,w4,w47,w22,w59,w113],[w45,w17,w4,w47,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 22 [4548121837490962434,13336215960403255473,2998]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_10 : List (List Nat) := [[w136,w17,w4,w3,w47,w59],[w67,w4,w51,w3,w1,w59],[w17,w4,w51,w3,w65,w59],[w151,w4,w3,w1,w150,w59],[w4,w3,w1,w152,w59],[w45,w4,w3,w1,w22,w150],[w45,w17,w4,w3,w143,w22],[w4,w3,w153,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_10 : LevelN true s13_T 5 s13_d_5_10 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 18 [15890999797435494975,12857981617271]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_11 : List (List Nat) := [[w17,w4,w3,w144,w22,w59],[w4,w3,w154,w1,w22,w59],[w4,w77,w154,w1,w22,w59],[w4,w3,w1,w155,w22,w59],[w64,w4,w3,w1,w65,w59],[w4,w3,w63,w156,w22,w59],[w4,w3,w1,w157,w22,w59],[w4,w3,w65,w156,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_11 : LevelN true s13_T 5 s13_d_5_11 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 16 [14637583076533580290,281778]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_12 : List (List Nat) := [[w4,w3,w1,w48,w158],[w159,w4,w3,w1,w22,w59],[w136,w35,w4,w3,w1,w78],[w160,w4,w3,w1,w22,w59],[w41,w161,w4,w1,w22,w59],[w162,w4,w3,w1,w22,w59],[w161,w4,w3,w1,w23,w59],[w161,w4,w3,w1,w22,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_12 : LevelN true s13_T 5 s13_d_5_12 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 16 [2536724928784103560,209426]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_13 : List (List Nat) := [[w35,w163,w3,w1,w164,w59],[w165,w4,w3,w1,w22,w59],[w35,w4,w3,w1,w43,w59],[w4,w3,w166,w1,w22,w59],[w4,w3,w1,w65,w167,w59],[w4,w3,w1,w168,w22,w59],[w169,w34,w4,w3,w1,w59],[w4,w68,w1,w63,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_13 : LevelN true s13_T 5 s13_d_5_13 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 8 [35696640]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_14 : List (List Nat) := [[w45,w34,w4,w68,w1,w59],[w45,w4,w68,w1,w89],[w4,w68,w3,w1,w48,w59],[w4,w3,w28,w22,w59,w78],[w41,w4,w3,w28,w89,w59],[w4,w3,w1,w170,w22,w59],[w45,w4,w3,w28,w22,w44],[w45,w4,w3,w1,w28,w89]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_14 : LevelN true s13_T 5 s13_d_5_14 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 18 [1386915312365016338,2446955582416093407]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_15 : List (List Nat) := [[w4,w3,w28,w171,w59,w44],[w4,w3,w28,w48,w59],[w4,w3,w1,w63,w22,w172],[w45,w34,w4,w3,w1,w172],[w4,w3,w1,w22,w173,w59],[w174,w34,w4,w3,w1,w59],[w174,w4,w3,w1,w22,w44],[w4,w3,w175,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_15 : LevelN true s13_T 5 s13_d_5_15 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 8 [22584359492]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_16 : List (List Nat) := [[w45,w4,w3,w1,w22,w176],[w45,w37,w4,w3,w1,w48],[w4,w3,w1,w48,w177,w59],[w178,w34,w4,w3,w179,w59],[w4,w3,w1,w180,w59],[w4,w181,w1,w63,w22,w59],[w45,w34,w4,w181,w1,w59],[w182,w4,w3,w183,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_16 : LevelN true s13_T 5 s13_d_5_16 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 13 [15914801597220254527,14474325]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_17 : List (List Nat) := [[w45,w4,w3,w183,w23,w59],[w84,w184,w3,w47,w22,w59],[w185,w4,w3,w63,w22,w59],[w45,w15,w1,w63,w22,w59],[w129,w45,w15,w1,w22,w59],[w45,w15,w1,w23,w59],[w45,w34,w15,w1,w59],[w45,w15,w1,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_17 : LevelN true s13_T 5 s13_d_5_17 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 37 [7714948080680892448,13165820783248150846,7402716095998660614,62239]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_18 : List (List Nat) := [[w45,w15,w1,w22,w44],[w45,w55,w15,w1,w22],[w15,w3,w23,w59,w44],[w15,w186,w1,w22,w59],[w42,w77,w1,w22,w59],[w4,w1,w63,w69,w22,w59],[w45,w4,w63,w7,w22,w44],[w129,w4,w1,w69,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_18 : LevelN true s13_T 5 s13_d_5_18 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 63 [17311661316626779904,1157256209997362691,67570766491682673,17357387465803325718,16077288956170092337,2139732529396118304,1005720053224914705,66]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_19 : List (List Nat) := [[w129,w45,w55,w4,w7,w22],[w45,w4,w1,w69,w23,w59],[w45,w34,w4,w1,w69,w59],[w45,w4,w1,w69,w22,w44],[w45,w4,w1,w187,w22,w59],[w70,w4,w1,w7,w22,w59],[w4,w1,w7,w22,w43,w59],[w45,w4,w7,w22,w23,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_19 : LevelN true s13_T 5 s13_d_5_19 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 18 [17671953359564758833,3891655843937086307,275]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_20 : List (List Nat) := [[w45,w188,w4,w1,w7,w22],[w70,w4,w1,w7,w23,w59],[w4,w1,w7,w43,w23,w59],[w45,w32,w1,w7,w23,w59],[w45,w4,w7,w23,w59,w44],[w45,w4,w7,w23,w44],[w45,w4,w1,w47,w23,w59],[w45,w4,w1,w7,w71,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_20 : LevelN true s13_T 5 s13_d_5_20 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 44 [6847511033575239787,230562126218000049,15420452655102518256,11183299265338688497,1747233047483691283,3]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_21 : List (List Nat) := [[w45,w188,w4,w1,w7,w23],[w4,w1,w7,w22,w59,w189],[w72,w3,w1,w23,w59],[w32,w3,w7,w23,w59,w44],[w73,w32,w3,w1,w23,w59],[w32,w3,w1,w7,w71,w59],[w4,w1,w7,w23,w59,w189],[w4,w74,w7,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_21 : LevelN true s13_T 5 s13_d_5_21 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 33 [18023190739515606705,18383506633098084259,17350749969371558561,1201814565960687491,72991]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_22 : List (List Nat) := [[w73,w4,w74,w1,w23,w59],[w4,w74,w1,w7,w71,w59],[w4,w190,w7,w23,w59,w44],[w4,w190,w7,w23,w59],[w4,w3,w47,w23,w59,w44],[w4,w3,w7,w71,w23,w44],[w188,w4,w3,w7,w23,w44],[w84,w3,w1,w47,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_22 : LevelN true s13_T 5 s13_d_5_22 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 37 [5895722085941055791,3760786980489729621,15933510468567695316,34945932127]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_23 : List (List Nat) := [[w4,w3,w1,w23,w59,w85],[w191,w4,w3,w1,w23,w59],[w73,w4,w3,w1,w71,w23],[w73,w188,w4,w3,w1,w23],[w75,w4,w1,w7,w23,w59],[w192,w4,w3,w1,w23,w59],[w185,w4,w190,w1,w22,w59],[w41,w84,w3,w47,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_23 : LevelN true s13_T 5 s13_d_5_23 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 11 [11598651546920023042,37]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_24 : List (List Nat) := [[w41,w46,w3,w47,w22,w59],[w4,w3,w1,w193,w59],[w4,w3,w1,w23,w194],[w41,w34,w195,w3,w1,w59],[w41,w34,w4,w3,w97,w59],[w4,w3,w1,w196,w22],[w45,w41,w4,w1,w197],[w32,w3,w1,w22,w59,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_24 : LevelN true s13_T 5 s13_d_5_24 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 30 [3995540817372872976,5857808844787357523,40]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_25 : List (List Nat) := [[w34,w4,w3,w23,w59,w78],[w32,w3,w1,w23,w59,w78],[w4,w74,w1,w23,w59,w78],[w34,w4,w3,w1,w78,w198],[w136,w34,w4,w3,w1,w78],[w34,w4,w3,w1,w78,w199],[w34,w4,w3,w1,w200,w78],[w201,w4,w3,w1,w22,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_25 : LevelN true s13_T 5 s13_d_5_25 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 13 [4921043795350582667,21295]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_26 : List (List Nat) := [[w4,w77,w1,w22,w78],[w4,w3,w1,w65,w22,w78],[w4,w3,w1,w202,w22,w78],[w136,w4,w3,w1,w197,w78],[w203,w4,w3,w1,w197,w59],[w41,w34,w4,w3,w63,w59],[w4,w190,w1,w63,w22,w59],[w129,w34,w4,w190,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_26 : LevelN true s13_T 5 s13_d_5_26 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 18 [4725776917942302037,1285]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_27 : List (List Nat) := [[w129,w34,w4,w3,w63,w59],[w41,w4,w1,w22,w80,w59],[w41,w32,w1,w23,w59,w113],[w41,w4,w1,w80,w23,w59],[w41,w4,w1,w80,w59],[w41,w4,w1,w204,w59],[w45,w41,w34,w4,w63,w59],[w45,w41,w55,w4,w63,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_27 : LevelN true s13_T 5 s13_d_5_27 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 11 [845900602580877808,112]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_28 : List (List Nat) := [[w45,w41,w4,w1,w22,w48],[w45,w41,w4,w1,w143,w22],[w41,w32,w3,w1,w89,w59],[w32,w205,w3,w1,w23,w59],[w41,w32,w206,w1,w23,w59],[w41,w32,w3,w1,w71,w59],[w41,w4,w1,w23,w59,w189],[w41,w4,w74,w1,w71,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_28 : LevelN true s13_T 5 s13_d_5_28 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 7 [5176695869921]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_29 : List (List Nat) := [[w207,w34,w4,w3,w1,w59],[w41,w34,w4,w77,w1,w59],[w208,w34,w4,w3,w1,w59],[w81,w41,w34,w4,w1,w59],[w81,w41,w34,w4,w1],[w79,w41,w34,w4,w1,w59],[w4,w77,w1,w22,w209],[w148,w46,w3,w1,w47,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_29 : LevelN true s13_T 5 s13_d_5_29 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 23 [12889595990637219588,1219828105443587540,155409]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_30 : List (List Nat) := [[w84,w1,w47,w22,w59,w113],[w45,w84,w1,w47,w22,w59],[w84,w3,w47,w22,w59,w44],[w210,w84,w3,w47,w22,w59],[w84,w3,w1,w22,w59,w85],[w191,w84,w3,w1,w22,w59],[w136,w84,w3,w1,w47,w59],[w46,w3,w1,w47,w211,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_30 : LevelN true s13_T 5 s13_d_5_30 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 24 [13055771724370919471,9597062965890987515,18248519660938446882,155]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_31 : List (List Nat) := [[w46,w1,w47,w22,w59,w113],[w45,w46,w1,w47,w22,w59],[w34,w46,w3,w47,w59],[w46,w3,w47,w22,w59,w44],[w212,w46,w3,w1,w47,w59],[w46,w3,w1,w22,w59,w85],[w191,w46,w3,w1,w22,w59],[w46,w3,w1,w47,w89,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_31 : LevelN true s13_T 5 s13_d_5_31 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 32 [6195216269552872764,1053118408608448648,11313869259675763807,3882097826766088]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_32 : List (List Nat) := [[w136,w46,w3,w1,w47,w59],[w45,w4,w1,w47,w164,w59],[w45,w4,w1,w47,w22,w44],[w45,w4,w47,w22,w44],[w45,w4,w1,w47,w22,w85],[w45,w4,w1,w47,w89],[w4,w3,w1,w47,w48,w59],[w4,w3,w47,w48,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_32 : LevelN true s13_T 5 s13_d_5_32 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 61 [10835497054454152127,3887619752256799729,5978830953495196767,13167324308255887667,3394164981610494907,13771590567502065943,1928532250]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_33 : List (List Nat) := [[w4,w3,w1,w65,w47,w59],[w4,w3,w65,w47,w59],[w4,w3,w1,w47,w91,w59],[w4,w3,w1,w102,w23,w59],[w45,w4,w51,w1,w63,w89],[w45,w4,w1,w50,w22,w59],[w45,w4,w51,w52,w1,w89],[w45,w92,w4,w51,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_33 : LevelN true s13_T 5 s13_d_5_33 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 23 [6864497327923487474,17883613248858719735,28693976189235639]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_34 : List (List Nat) := [[w45,w4,w51,w1,w23,w44],[w45,w4,w51,w1,w93],[w45,w4,w51,w1,w48],[w213,w4,w3,w1,w23,w59],[w4,w3,w1,w48,w100,w59],[w4,w3,w1,w65,w91,w59],[w214,w34,w4,w3,w1,w44],[w34,w4,w3,w1,w215,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_34 : LevelN true s13_T 5 s13_d_5_34 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 34 [12759123211245523727,8501810409971508219,17370026555698704463,9062485115482023]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_35 : List (List Nat) := [[w208,w214,w34,w4,w3,w1],[w45,w4,w1,w83,w22,w44],[w4,w3,w1,w23,w216,w44],[w45,w148,w4,w63,w22,w44],[w45,w148,w4,w52,w22,w44],[w45,w148,w4,w1,w23,w44],[w45,w4,w217,w1,w22,w44],[w218,w4,w1,w97,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_35 : LevelN true s13_T 5 s13_d_5_35 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 4 [21251]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_36 : List (List Nat) := [[w139,w4,w3,w97,w23,w59],[w219,w4,w3,w97,w23,w59],[w33,w3,w1,w220,w59],[w141,w4,w74,w1,w22,w59],[w141,w32,w3,w1,w23,w59],[w32,w3,w1,w80,w59],[w33,w3,w1,w80,w59,w113],[w33,w3,w1,w80,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_36 : LevelN true s13_T 5 s13_d_5_36 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 39 [15876633675559810333,6143463815745906728,15914633515205010056,580693]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_37 : List (List Nat) := [[w141,w4,w74,w1,w23,w59],[w4,w190,w1,w23,w59,w113],[w141,w4,w3,w23,w59,w44],[w4,w3,w1,w80,w59,w44],[w4,w3,w1,w80,w59,w189],[w70,w4,w3,w1,w80,w59],[w4,w3,w1,w204,w59,w44],[w34,w4,w190,w1,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_37 : LevelN true s13_T 5 s13_d_5_37 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 6 [169676850]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_38 : List (List Nat) := [[w34,w141,w4,w3,w59,w44],[w141,w4,w190,w1,w22,w59],[w140,w141,w4,w3,w59,w44],[w142,w141,w4,w3,w59,w44],[w4,w3,w1,w100,w59,w44],[w4,w3,w1,w221,w59,w44],[w4,w3,w1,w222,w59],[w4,w3,w1,w223,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_38 : LevelN true s13_T 5 s13_d_5_38 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 14 [308272557152408592]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_39 : List (List Nat) := [[w129,w140,w4,w3,w1,w59],[w142,w141,w224,w3,w1,w59],[w142,w141,w225,w3,w1,w59],[w142,w141,w4,w74,w1,w59],[w98,w3,w1,w22,w100,w59],[w98,w3,w1,w220,w100,w59],[w98,w3,w1,w220,w59],[w226,w3,w1,w100,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_39 : LevelN true s13_T 5 s13_d_5_39 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 27 [15890960639947468141,14395912101401384664,141447]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_40 : List (List Nat) := [[w98,w3,w1,w100,w59],[w4,w3,w1,w100,w59,w85],[w191,w4,w3,w1,w100,w59],[w227,w3,w1,w22,w59],[w45,w228,w4,w3,w1,w22],[w229,w4,w163,w3,w1,w89],[w4,w163,w3,w1,w93,w22],[w4,w3,w63,w230,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_40 : LevelN true s13_T 5 s13_d_5_40 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 19 [7367265054405541768,52688807115045809]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_41 : List (List Nat) := [[w45,w34,w4,w3,w230,w59],[w45,w55,w4,w3,w230,w22],[w4,w3,w231,w63,w22,w59],[w4,w3,w231,w22,w59],[w92,w4,w3,w63,w22,w59],[w105,w3,w1,w63,w22,w59],[w4,w3,w1,w232,w22,w59],[w45,w4,w3,w63,w23,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_41 : LevelN true s13_T 5 s13_d_5_41 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 7 [101195878]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_42 : List (List Nat) := [[w45,w34,w4,w3,w63,w44],[w45,w4,w3,w63,w22,w48],[w45,w4,w3,w1,w22,w94],[w233,w4,w1,w63,w22,w59],[w4,w3,w1,w63,w22,w234],[w32,w3,w1,w63,w22,w59],[w4,w74,w1,w63,w22,w59],[w34,w4,w3,w63,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_42 : LevelN true s13_T 5 s13_d_5_42 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 9 [1170024353455888]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_43 : List (List Nat) := [[w188,w4,w3,w1,w63,w22],[w32,w3,w1,w63,w23,w59],[w4,w74,w1,w63,w23,w59],[w235,w4,w1,w63,w23,w59],[w4,w3,w63,w23,w59,w44],[w4,w3,w1,w63,w71,w23],[w188,w4,w3,w1,w63,w23],[w34,w4,w3,w63,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_43 : LevelN true s13_T 5 s13_d_5_43 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 9 [10590881951260499842,0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_44 : List (List Nat) := [[w4,w3,w236,w63,w22,w59],[w4,w3,w237,w1,w238,w59],[w239,w3,w1,w63,w22,w59],[w240,w241,w4,w3,w1,w59],[w45,w34,w4,w190,w1,w59],[w4,w3,w52,w242,w22,w44],[w4,w3,w52,w1,w93,w22],[w45,w4,w3,w1,w22,w95]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_44 : LevelN true s13_T 5 s13_d_5_44 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 8 [18185280411305114463,243]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_45 : List (List Nat) := [[w45,w4,w3,w52,w22,w48],[w4,w3,w1,w102,w164,w59],[w4,w3,w1,w243,w59],[w244,w92,w4,w3,w1,w59],[w45,w245,w92,w4,w3,w1],[w45,w4,w3,w1,w246,w22],[w45,w4,w3,w1,w247],[w45,w34,w105,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_45 : LevelN true s13_T 5 s13_d_5_45 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 25 [17460264779945936113,6129798299770769188,805318618097]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_46 : List (List Nat) := [[w45,w105,w3,w1,w89],[w4,w3,w1,w106,w242,w59],[w45,w4,w3,w1,w106,w89],[w229,w45,w4,w3,w1,w48],[w70,w34,w4,w3,w1,w59],[w34,w4,w3,w1,w43,w59],[w4,w3,w1,w22,w43,w44],[w45,w34,w32,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_46 : LevelN true s13_T 5 s13_d_5_46 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 36 [1006192484081318843,3843184547965154736,17001316466033422543,13051156795492729857,48000]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_47 : List (List Nat) := [[w45,w32,w3,w1,w22,w44],[w45,w32,w3,w1,w89],[w45,w34,w4,w74,w1,w59],[w45,w4,w74,w1,w89],[w45,w34,w4,w3,w23,w44],[w45,w188,w34,w4,w3,w1],[w45,w4,w3,w1,w48,w23],[w70,w4,w3,w1,w23,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_47 : LevelN true s13_T 5 s13_d_5_47 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 41 [2264021690018229168,1518042636118375258,5904608275433876331,17300049223962727984,209]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_48 : List (List Nat) := [[w32,w4,w3,w1,w43,w59],[w32,w3,w1,w43,w59],[w4,w3,w1,w43,w23,w44],[w107,w4,w3,w1,w23,w59],[w45,w32,w4,w3,w1,w71],[w32,w107,w3,w1,w23,w59],[w45,w32,w3,w1,w23,w44],[w45,w32,w3,w1,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_48 : LevelN true s13_T 5 s13_d_5_48 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 41 [17449938894468805088,2442839075623223202,5746872533793060080,4569864604827473235,50399782232]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_49 : List (List Nat) := [[w45,w4,w74,w1,w23,w44],[w45,w4,w74,w1,w71],[w45,w235,w4,w1,w23,w44],[w45,w4,w190,w1,w23,w44],[w45,w248,w4,w1,w23,w44],[w45,w34,w249,w3,w1,w59],[w34,w250,w4,w3,w1,w59],[w251,w34,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_49 : LevelN true s13_T 5 s13_d_5_49 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 23 [7756703992190726927,12941992250909078379,48000]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_50 : List (List Nat) := [[w45,w34,w252,w4,w1,w59],[w45,w34,w4,w3,w1,w253],[w45,w34,w4,w190,w1,w44],[w45,w34,w248,w4,w1,w44],[w45,w4,w190,w1,w171,w22],[w45,w49,w4,w3,w1,w22],[w45,w4,w254,w1,w22,w48],[w32,w3,w1,w171,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_50 : LevelN true s13_T 5 s13_d_5_50 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 12 [2382905519077659154]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_51 : List (List Nat) := [[w32,w3,w1,w48,w59],[w34,w4,w3,w1,w59,w189],[w4,w74,w3,w1,w48,w59],[w255,w4,w3,w1,w71,w59],[w4,w3,w1,w71,w256],[w257,w32,w3,w1,w23,w59],[w108,w32,w3,w1,w23,w59],[w32,w3,w206,w1,w71,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_51 : LevelN true s13_T 5 s13_d_5_51 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 42 [10092462079933415560,5936291059454877896,873174103418874405,235270038224223]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_52 : List (List Nat) := [[w255,w32,w3,w1,w71,w59],[w32,w3,w1,w23,w59,w109],[w32,w3,w1,w156,w71,w59],[w32,w3,w1,w23,w256,w44],[w258,w32,w3,w1,w23,w59],[w32,w3,w1,w71,w256],[w32,w3,w1,w259,w59,w256],[w110,w32,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_52 : LevelN true s13_T 5 s13_d_5_52 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 37 [5692553193712842069,6170672572984754340,730369436526333832,55282]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_53 : List (List Nat) := [[w32,w3,w1,w71,w44],[w32,w3,w1,w48,w59,w44],[w4,w74,w3,w1,w71,w189],[w260,w4,w3,w1,w23,w59],[w4,w74,w3,w1,w71,w44],[w4,w3,w1,w23,w261,w44],[w4,w190,w1,w23,w59,w262],[w263,w3,w1,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_53 : LevelN true s13_T 5 s13_d_5_53 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 23 [14218091759282704128,15361815853197364128,732929]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_54 : List (List Nat) := [[w129,w248,w4,w1,w23,w59],[w75,w4,w3,w1,w23,w44],[w188,w4,w3,w1,w48,w44],[w34,w264,w3,w1,w59,w44],[w34,w4,w3,w1,w112,w59],[w34,w4,w77,w1,w112,w59],[w207,w34,w4,w77,w1,w59],[w252,w4,w3,w1,w200,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_54 : LevelN true s13_T 5 s13_d_5_54 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 15 [12835296874170743599,1250069426429]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_55 : List (List Nat) := [[w34,w4,w265,w3,w1,w59],[w81,w34,w4,w3,w1,w44],[w81,w34,w4,w3,w1,w82],[w208,w81,w34,w4,w3,w1],[w34,w4,w3,w266,w1,w59],[w79,w34,w4,w3,w1,w44],[w79,w34,w4,w1,w112,w59],[w207,w79,w34,w4,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_55 : LevelN true s13_T 5 s13_d_5_55 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 17 [15833267675648503552,15054715163983]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_56 : List (List Nat) := [[w79,w34,w4,w1,w44],[w34,w4,w190,w1,w59,w262],[w34,w263,w3,w1,w59,w44],[w129,w34,w248,w4,w1,w59],[w111,w4,w1,w22,w59],[w4,w3,w1,w267,w22,w59],[w268,w4,w3,w1,w59],[w269,w3,w1,w144,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_56 : LevelN true s13_T 5 s13_d_5_56 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 20 [15842275472447485263,3801877218007461683,3]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_57 : List (List Nat) := [[w270,w3,w1,w144,w22,w59],[w271,w77,w3,w1,w22,w59],[w272,w3,w1,w112,w22,w59],[w271,w3,w1,w112,w22,w59],[w272,w77,w1,w112,w22,w59],[w271,w77,w1,w112,w22,w59],[w271,w77,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_57 : LevelN true s13_T 5 s13_d_5_57 := levelStep_fast (nl := 81) (nx := s13_x_4) (decHints s13_P 11 [10660563145411207682,2367]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := (((((s13_d_5_0 ++ (s13_d_5_1 ++ s13_d_5_2)) ++ ((s13_d_5_3 ++ s13_d_5_4) ++ (s13_d_5_5 ++ s13_d_5_6))) ++ ((s13_d_5_7 ++ (s13_d_5_8 ++ s13_d_5_9)) ++ ((s13_d_5_10 ++ s13_d_5_11) ++ (s13_d_5_12 ++ s13_d_5_13)))) ++ (((s13_d_5_14 ++ (s13_d_5_15 ++ s13_d_5_16)) ++ ((s13_d_5_17 ++ s13_d_5_18) ++ (s13_d_5_19 ++ s13_d_5_20))) ++ (((s13_d_5_21 ++ s13_d_5_22) ++ (s13_d_5_23 ++ s13_d_5_24)) ++ ((s13_d_5_25 ++ s13_d_5_26) ++ (s13_d_5_27 ++ s13_d_5_28))))) ++ ((((s13_d_5_29 ++ (s13_d_5_30 ++ s13_d_5_31)) ++ ((s13_d_5_32 ++ s13_d_5_33) ++ (s13_d_5_34 ++ s13_d_5_35))) ++ ((s13_d_5_36 ++ (s13_d_5_37 ++ s13_d_5_38)) ++ ((s13_d_5_39 ++ s13_d_5_40) ++ (s13_d_5_41 ++ s13_d_5_42)))) ++ (((s13_d_5_43 ++ (s13_d_5_44 ++ s13_d_5_45)) ++ ((s13_d_5_46 ++ s13_d_5_47) ++ (s13_d_5_48 ++ s13_d_5_49))) ++ (((s13_d_5_50 ++ s13_d_5_51) ++ (s13_d_5_52 ++ s13_d_5_53)) ++ ((s13_d_5_54 ++ s13_d_5_55) ++ (s13_d_5_56 ++ s13_d_5_57))))))
set_option maxRecDepth 16384 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 (LevelN_append s13_l_5_1 s13_l_5_2)) (LevelN_append (LevelN_append s13_l_5_3 s13_l_5_4) (LevelN_append s13_l_5_5 s13_l_5_6))) (LevelN_append (LevelN_append s13_l_5_7 (LevelN_append s13_l_5_8 s13_l_5_9)) (LevelN_append (LevelN_append s13_l_5_10 s13_l_5_11) (LevelN_append s13_l_5_12 s13_l_5_13)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_14 (LevelN_append s13_l_5_15 s13_l_5_16)) (LevelN_append (LevelN_append s13_l_5_17 s13_l_5_18) (LevelN_append s13_l_5_19 s13_l_5_20))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_21 s13_l_5_22) (LevelN_append s13_l_5_23 s13_l_5_24)) (LevelN_append (LevelN_append s13_l_5_25 s13_l_5_26) (LevelN_append s13_l_5_27 s13_l_5_28))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_29 (LevelN_append s13_l_5_30 s13_l_5_31)) (LevelN_append (LevelN_append s13_l_5_32 s13_l_5_33) (LevelN_append s13_l_5_34 s13_l_5_35))) (LevelN_append (LevelN_append s13_l_5_36 (LevelN_append s13_l_5_37 s13_l_5_38)) (LevelN_append (LevelN_append s13_l_5_39 s13_l_5_40) (LevelN_append s13_l_5_41 s13_l_5_42)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_43 (LevelN_append s13_l_5_44 s13_l_5_45)) (LevelN_append (LevelN_append s13_l_5_46 s13_l_5_47) (LevelN_append s13_l_5_48 s13_l_5_49))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_50 s13_l_5_51) (LevelN_append s13_l_5_52 s13_l_5_53)) (LevelN_append (LevelN_append s13_l_5_54 s13_l_5_55) (LevelN_append s13_l_5_56 s13_l_5_57))))))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 463 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w41,w4,w3,w8,w22,w59],[w4,w99,w3,w1,w8,w22,w59],[w4,w1,w8,w22,w59,w113],[w45,w4,w3,w1,w8,w22,w59],[w45,w4,w1,w8,w22,w59],[w4,w3,w8,w23,w59],[w4,w3,w8,w22,w59,w44],[w4,w3,w1,w8,w22,w59,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 179 [16144560622021773056,11049018942511519122,12684125623439554739,11004745868878853064,1012618542673922955,7305220127824412886,17750528914626269393,10118293921492307264,7715218900009050427,5728845982073944422,157065571232101183,13915935998108361374,2395911368214851111,17431464459250761758,2531641189988062576,1007433580292853762,10804329635]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w4,w3,w1,w22,w59,w53],[w273,w4,w3,w1,w22,w59],[w54,w4,w3,w1,w8,w22,w59],[w17,w274,w3,w1,w22,w59],[w4,w99,w3,w1,w22,w57],[w45,w4,w3,w1,w22,w57],[w4,w3,w1,w23,w59,w57],[w34,w4,w3,w1,w59,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 188 [10020527422547559058,215155262523787534,18177130637571393056,70009241221588619,586075087113027407,2893608763217029152,17658961937414878546,5932688841511270691,7740282657176887797,11029131943541978412,6125461614223758111,10018451484467269648,9550004116093399586,144715547030815876,12721414473551770175,2263816]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w4,w3,w1,w22,w57,w44],[w55,w4,w3,w1,w22,w57],[w58,w4,w3,w1,w22,w59,w57],[w58,w4,w3,w1,w22,w59],[w4,w3,w1,w116,w59,w57],[w4,w3,w1,w116,w59],[w117,w4,w3,w1,w59,w57],[w17,w2,w99,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 165 [628451503366115840,144152750140919947,12817522038016660770,2932548555915659448,144165900700400016,2526277808700493841,3599290395764334658,11066227338998549387,14545731766196313537,5199442196728148989,4891223938600940062,17448040199740518900,11936040112804192947,3396525493003687417,10548737]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w17,w2,w1,w22,w59,w113],[w45,w17,w2,w3,w1,w22,w59],[w45,w17,w2,w1,w22,w59],[w2,w4,w3,w1,w97,w22,w59],[w34,w2,w4,w99,w3,w1,w59],[w2,w4,w1,w23,w59,w113],[w34,w2,w4,w1,w59,w113],[w2,w4,w3,w1,w63,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 108 [7271004893769265367,7453464740427211511,14468334782031555468,2316453363995844200,17302870461577937392,13118857604537385763,8596188837040343224,5434520161132514172,14714257837707801313,12403458869544617841,26114]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w45,w34,w2,w4,w3,w1,w59],[w45,w55,w2,w4,w3,w1,w22],[w45,w2,w163,w1,w22,w59],[w45,w2,w4,w1,w63,w22,w59],[w45,w2,w4,w1,w23,w59],[w45,w34,w2,w4,w1,w59],[w45,w2,w4,w1,w22,w44],[w45,w55,w2,w4,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 164 [17293841505867276290,13071253075800101682,7762996183636010584,2733495004349214,17730226754136244323,7753851341765503761,246408692254553782,7762906004836082432,16587808265281331563,10850885198588084226,7368436449246867702,997544559189609,3751743904313966691,3919904163347915757,7779]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w122,w4,w3,w1,w22,w59],[w61,w4,w3,w1,w22,w59],[w2,w4,w186,w1,w22,w59],[w275,w4,w3,w1,w22,w276,w59],[w4,w77,w5,w1,w22,w59],[w4,w3,w277,w1,w22,w59],[w45,w4,w1,w11,w22,w59],[w34,w4,w3,w11,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 180 [4765937810375974914,201760666928357378,4782550918610620448,3453418826834861860,6931093039215065267,12782910503073952566,2387506010270078566,1806821006263774642,12739298931876487698,2455095132830043324,2191864774225374976,4674567553334796561,2166759260217791472,4548090334064546338,300506937116]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w55,w4,w3,w11,w22,w59],[w4,w3,w1,w11,w22,w59,w127],[w4,w3,w1,w22,w59,w127],[w278,w4,w3,w1,w22,w59],[w128,w4,w3,w1,w11,w22,w59],[w4,w3,w1,w23,w59,w279],[w34,w4,w3,w1,w59,w279],[w4,w3,w1,w22,w279,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 153 [2650685318676696064,17312082220113854738,159724721646573523,2604372057227920642,8224259019399758455,661596437051746112,1161979449778857414,16312143842092625969,1229518029231046935,3611889263484231696,9316613094793494,2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w55,w4,w3,w1,w22,w279],[w280,w4,w3,w1,w22,w59,w279],[w280,w4,w3,w1,w22,w59],[w45,w62,w4,w1,w22,w59],[w45,w18,w4,w1,w63,w22,w59],[w129,w45,w18,w4,w1,w22,w59],[w45,w18,w4,w1,w23,w59],[w45,w34,w18,w4,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 125 [7364230327074099490,225182633781780624,7594760159178811696,7740469454922541841,9165126215662514961,7304576868716353528,8826881426304726319,13164320806831876799,7354777774634986342,1635617005232941931,28764399996376593]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := [[w45,w18,w4,w1,w22,w59,w44],[w45,w18,w4,w1,w22,w44],[w45,w55,w18,w4,w1,w22],[w4,w3,w132,w1,w22,w59,w44],[w4,w3,w132,w1,w22,w59],[w281,w4,w3,w1,w22,w59],[w18,w4,w186,w1,w22,w59],[w0,w4,w282,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelN true s13_T 6 s13_d_6_8 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 143 [25726308901384499,6871423646402965055,6626474491735139943,7261575086708044544,17438911883195608383,13862167752048492813,2306478681606877941,14073938097147483,7259840000471098883,8504101270414694,2707862136890156561,365166594564784417]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := [[w0,w4,w77,w1,w22,w59],[w133,w4,w3,w1,w22,w59],[w21,w4,w99,w1,w22,w59],[w45,w21,w4,w1,w22,w59],[w283,w21,w4,w1,w22,w59],[w133,w21,w4,w1,w22,w59],[w45,w4,w3,w1,w26,w59],[w45,w27,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelN true s13_T 6 s13_d_6_9 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 237 [3687799254624722465,12830433328267148729,2468084768835641901,8600674305475786612,8094662902427623017,9378752112401327961,5980784038831830391,7743801192704122882,13524844281798418795,9378752112432784987,152648384899290999,7740411785467289632,13524844694159997798,12835734365205037099,12805530006377117553,2601703334934640465,12817533024180634178,243494778772853009]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := [[w4,w99,w3,w1,w22,w284],[w45,w4,w3,w1,w22,w284],[w4,w285,w3,w1,w22,w59],[w4,w285,w3,w1,w22,w284],[w133,w4,w3,w1,w22,w284],[w4,w3,w134,w1,w22,w59],[w45,w286,w4,w3,w1,w22,w59],[w286,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelN true s13_T 6 s13_d_6_10 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 240 [9378752501905949186,148956730143379831,8144797860962351392,1854281720156323862,3487195694370285201,6445055688409490435,12711693632270130007,6591466069173994933,7351485513886236446,13526111465802048128,12812665877235857307,17727769390380752933,4626049286529839237,17430533027407795234,3544747701244428112,10668446976764281484,27328379262887427,7379366132639894635,2189531692448857019,48059]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_11 : List (List Nat) := [[w4,w3,w1,w22,w59,w287],[w288,w4,w3,w1,w22,w59],[w4,w289,w1,w22,w59,w113],[w45,w4,w289,w1,w22,w59],[w4,w289,w3,w1,w89,w22,w59],[w4,w3,w10,w47,w22,w59],[w137,w4,w3,w1,w22,w59],[w4,w3,w1,w10,w22,w59,w290]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_11 : LevelN true s13_T 6 s13_d_6_11 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 166 [10020527130498761218,2964534675122991243,4621262018723209814,12684231205798499362,11033409642510227640,10040321270975825494,7148711317801951595,6128594549778699550,9437429727614217912,10284509902479306559,153157581366625528,13600809250410676228,36305889314732174]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_12 : List (List Nat) := [[w4,w51,w1,w10,w22,w59,w113],[w45,w4,w51,w1,w10,w22,w59],[w136,w4,w51,w3,w1,w10,w59],[w86,w4,w3,w10,w22,w59],[w4,w3,w1,w291,w22,w59],[w292,w4,w3,w1,w22,w211,w59],[w4,w3,w1,w10,w22,w88],[w214,w4,w3,w1,w10,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_12 : LevelN true s13_T 6 s13_d_6_12 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 84 [14695795280540801071,12888163060851609019,16288694166785707552,2450525562471456945,17451382570649526333,5859378876096523685,17518488257650630865,10796148721296720909,3]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_13 : List (List Nat) := [[w214,w4,w3,w1,w10,w22],[w4,w3,w1,w10,w22,w59,w293],[w151,w4,w3,w1,w10,w89,w59],[w4,w294,w3,w1,w22,w59],[w4,w3,w1,w10,w22,w59,w216],[w45,w148,w4,w1,w10,w22,w59],[w292,w148,w4,w3,w1,w22,w59],[w4,w3,w10,w97,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_13 : LevelN true s13_T 6 s13_d_6_13 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 83 [5859378876096601513,1202319271600664097,2306441659002655264,4059165162899244034,3397321280050237520,5990405623971666729,821]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_14 : List (List Nat) := [[w295,w4,w3,w1,w22,w59],[w245,w4,w99,w3,w1,w10,w22],[w141,w4,w3,w10,w22,w59],[w4,w3,w1,w296,w22,w59],[w4,w3,w1,w10,w220,w59],[w297,w4,w3,w1,w10,w59],[w45,w298,w3,w1,w10,w22,w59],[w45,w4,w3,w1,w299,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_14 : LevelN true s13_T 6 s13_d_6_14 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 122 [4765936643469615106,3422487618773651457,8630580646937436791,8617832297888682379,2314867871715099138,9835976692410387339,15890965635161757575,16338252655072938056,11228355769907486901,319120643]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_15 : List (List Nat) := [[w4,w3,w1,w299,w22,w59],[w45,w4,w3,w1,w10,w89,w22],[w45,w245,w4,w3,w1,w10,w22],[w4,w300,w3,w1,w22,w59],[w4,w301,w3,w1,w22,w59],[w292,w4,w3,w1,w22,w302,w59],[w292,w4,w3,w1,w303,w22,w59],[w304,w4,w3,w1,w10,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_15 : LevelN true s13_T 6 s13_d_6_15 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 94 [16582289025292173826,1953349820836225601,76692044173874418,14742867645726720544,2468066811896267468,4826748686074707988,90463140930]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_16 : List (List Nat) := [[w305,w4,w3,w1,w22,w59],[w4,w306,w3,w1,w10,w22,w59],[w4,w282,w3,w1,w10,w22,w59],[w4,w3,w143,w10,w22,w59],[w4,w90,w1,w10,w22,w59],[w4,w77,w3,w1,w10,w22,w59],[w4,w77,w1,w10,w22,w59],[w4,w3,w65,w10,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_16 : LevelN true s13_T 6 s13_d_6_16 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 122 [4612814256156786692,13551446662848514,9222122658820261372,18105754397746402559,6688633943308078975,15212645871256411345,2458315996415734492,2516383808058240434,14640678598849998258,3223650318561717426,47330082]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_17 : List (List Nat) := [[w4,w3,w1,w307,w22,w59],[w4,w3,w1,w22,w59,w308],[w309,w4,w3,w1,w22,w59],[w310,w4,w1,w22,w59,w113],[w45,w310,w4,w1,w22,w59],[w310,w4,w3,w1,w89,w22,w59],[w4,w3,w1,w311,w59,w113],[w45,w4,w3,w1,w311,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_17 : LevelN true s13_T 6 s13_d_6_17 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 184 [2450522595991235762,8575419114435256523,5135600014854656016,7351372127366443586,8589277180271534656,216176589451327232,7167251302834730782,8697954068631672094,2196199329320937658,2821276191010353169,2427552372189308699,13141980585951457714,1953267089724101041]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_18 : List (List Nat) := [[w45,w4,w312,w3,w1,w59],[w4,w3,w1,w22,w211,w59,w149],[w148,w4,w3,w1,w22,w59,w149],[w4,w99,w3,w1,w22,w149],[w45,w4,w3,w1,w22,w149],[w4,w313,w3,w1,w22,w59],[w4,w3,w1,w314,w22,w59,w149],[w315,w4,w3,w1,w22,w59,w149]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_18 : LevelN true s13_T 6 s13_d_6_18 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 114 [1226773584317521922,3895916463761592598,6076567089140529485,13092271361656620319,76561586923311925,3919980063608086112,4765937812052771345,4941112164314976257,146]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_19 : List (List Nat) := [[w64,w17,w3,w1,w22,w59],[w45,w17,w35,w3,w1,w22,w59],[w17,w35,w3,w1,w89,w59],[w136,w17,w35,w3,w1,w59],[w4,w3,w66,w1,w22,w59],[w17,w4,w3,w47,w22,w59],[w17,w4,w3,w1,w22,w59,w290],[w17,w4,w51,w1,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_19 : LevelN true s13_T 6 s13_d_6_19 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 153 [11284895438918032540,11285015289644620834,15695528625585262445,15602900095264260294,2885801778438242502,13268206277806140594,598618302760033836,15418196607723694852,3783024697386730575,9608689117815550873,2895454932390439752,10283212954261819058,9233233603138863864,47482693885279]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_20 : List (List Nat) := [[w45,w17,w4,w51,w1,w22,w59],[w136,w17,w4,w51,w3,w1,w59],[w4,w316,w3,w1,w22,w59],[w86,w17,w4,w3,w22,w59],[w17,w4,w3,w1,w22,w88],[w214,w17,w4,w3,w1,w22,w59],[w214,w17,w4,w3,w1,w22],[w17,w4,w3,w1,w22,w59,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_20 : LevelN true s13_T 6 s13_d_6_20 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 130 [13064833912460625138,15560412661279297019,2450032964620005156,2826302542510555312,1300168866489311410,12829390992390692385,814361124167381264,11532349143331317539,12734386112220566025,8219644700195359520,17338876235061534898,136461]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_21 : List (List Nat) := [[w151,w17,w4,w3,w1,w89,w59],[w317,w4,w3,w1,w22,w59],[w17,w4,w3,w1,w22,w59,w216],[w45,w148,w17,w4,w1,w22,w59],[w4,w3,w120,w1,w22,w59],[w17,w4,w3,w97,w22,w59],[w245,w17,w4,w99,w3,w1,w22],[w4,w318,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_21 : LevelN true s13_T 6 s13_d_6_21 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 127 [2451084389976504353,3986609260111873024,361295241075456136,12767481876176224595,3676297187275317285,13065476542351811136,11597672519688737013,16076246814497251931,1224997790881501520,2193366285984875632]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_22 : List (List Nat) := [[w141,w17,w4,w3,w22,w59],[w17,w4,w3,w1,w220,w59],[w297,w17,w4,w3,w1,w59],[w45,w121,w4,w3,w1,w22,w59],[w121,w4,w3,w1,w22,w59],[w45,w17,w4,w3,w1,w89,w22],[w45,w245,w17,w4,w3,w1,w22],[w319,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_22 : LevelN true s13_T 6 s13_d_6_22 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 156 [10912530548352558967,9732692724246042487,8733685307823589192,802352629308426115,2815043477137219105,3531421008603953458,7350719231549968177,17754916995427738176,1274882692841104993,1968403928466550203,4616471166079478705,2103878774436898]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_23 : List (List Nat) := [[w4,w3,w1,w22,w150,w59],[w304,w17,w4,w3,w1,w22,w59],[w17,w4,w306,w3,w1,w22,w59],[w17,w4,w282,w3,w1,w22,w59],[w17,w4,w3,w143,w22,w59],[w67,w4,w3,w1,w22,w59],[w17,w4,w90,w1,w22,w59],[w17,w4,w77,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_23 : LevelN true s13_T 6 s13_d_6_23 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 155 [1006558934236066280,9278735605407487275,2903986405896372288,16071167516190245376,34636747134666416,5226703705993401601,17906927539919800571,1517141945557652749,2449995602445672450,796558945551387826,2815256834516110114,3229710767550025038,5781760785473725133,240931041513947]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_24 : List (List Nat) := [[w17,w4,w77,w1,w22,w59],[w17,w4,w3,w65,w22,w59],[w320,w4,w3,w1,w22,w59],[w321,w4,w3,w1,w22,w59],[w41,w64,w4,w1,w22,w59],[w64,w4,w3,w1,w23,w59],[w136,w64,w4,w3,w1,w59],[w4,w322,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_24 : LevelN true s13_T 6 s13_d_6_24 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 231 [5631148368097817307,3292935224615449307,2539103176093784878,1004904489572676299,2472481851139891739,11284953671795740949,86172026184733969,1224999048773808351,1409997292623434091,4904742503368098590,1557291442887458867,153127954751160913,3613314246594663699,4766007203924685889,2392849628340098324,91269366594580512,1247799845604819028,332117]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_25 : List (List Nat) := [[w320,w4,w3,w1,w156,w22,w59],[w45,w4,w3,w1,w156,w22,w59],[w34,w4,w3,w156,w59],[w4,w3,w1,w156,w22,w59,w109],[w4,w3,w1,w22,w59,w109],[w323,w4,w3,w1,w22,w59],[w4,w3,w1,w156,w89,w59],[w136,w4,w3,w1,w156,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_25 : LevelN true s13_T 6 s13_d_6_25 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 171 [6697421167932018976,5844338593114414928,4890960060086334225,2176893788883911470,10529486037358674557,352244033674543618,1248060251879637507,4827876066364506885,14015798249269474300,4919022608338565152,2608433024457786380,13989001837872816640,2067683066018808358,506742097]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_26 : List (List Nat) := [[w4,w3,w1,w23,w59,w158],[w4,w3,w1,w22,w158,w44],[w4,w3,w1,w89,w158],[w4,w324,w3,w1,w22,w59],[w35,w4,w3,w1,w22,w59,w78],[w129,w35,w4,w3,w1,w22,w59],[w45,w41,w35,w4,w1,w22,w59],[w136,w41,w35,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_26 : LevelN true s13_T 6 s13_d_6_26 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 148 [7801383626146448098,144961963195132931,13914212733038904354,20622664203776054,2531555714738033156,5102371936212885011,306246982882681668,1662172903596097808,2596026946396049097,1004375423270522356,17495169633887454524,21254]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_27 : List (List Nat) := [[w45,w161,w4,w3,w1,w22,w59],[w161,w4,w3,w1,w22,w59],[w45,w35,w163,w3,w1,w22,w59],[w35,w4,w3,w1,w63,w22,w59],[w45,w35,w4,w3,w1,w164,w59],[w45,w35,w4,w3,w1,w23,w59],[w45,w35,w4,w3,w1,w22,w44],[w325,w4,w3,w1,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_27 : LevelN true s13_T 6 s13_d_6_27 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 91 [1446835471113072948,153127613766503920,3536382196718453012,5842131948771537169,220101350279139109,10091991561676285391,14934275189218886146,1005256241773151319,57187811461484]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_28 : List (List Nat) := [[w325,w4,w3,w1,w22,w59],[w35,w4,w190,w3,w1,w22,w59],[w326,w35,w4,w3,w1,w59,w44],[w35,w4,w3,w1,w48,w59],[w35,w4,w3,w1,w65,w59],[w4,w3,w1,w22,w59,w327],[w4,w328,w1,w22,w59,w113],[w45,w4,w328,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_28 : LevelN true s13_T 6 s13_d_6_28 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 170 [153125893384249346,5386550634059874308,4704094138873959877,7850689219260597260,2166244617064933444,1007876460186317636,2171617636405879531,4914309873667362763,10018410272195412482,1261485780606929072,1779427847497812736,2522019090159243809,4304230756191219986,18245147]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_29 : List (List Nat) := [[w45,w329,w4,w3,w1,w22],[w330,w4,w3,w1,w22,w59],[w169,w4,w3,w1,w22,w59],[w41,w4,w68,w1,w22,w59],[w45,w4,w68,w1,w22,w59],[w34,w4,w68,w3,w1,w59],[w4,w68,w3,w1,w89,w59],[w41,w4,w3,w28,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_29 : LevelN true s13_T 6 s13_d_6_29 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 206 [12761989833283403777,7040030457289840235,3747069403545157636,6142914675980211033,14214767806180076784,12290727021214348979,401419669931565595,2531684807823348992,3535697487199007522,12235420040189515052,2454747687574204321,3524977112132093089,2615693214324191036,16253959522566070046,1305483286448074658,1202989221780856353,88575115968689]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_30 : List (List Nat) := [[w4,w331,w3,w1,w22,w59],[w330,w4,w3,w1,w28,w22,w59],[w45,w4,w3,w1,w28,w22,w59],[w4,w3,w28,w22,w59,w44],[w4,w3,w1,w28,w22,w59,w332],[w4,w3,w1,w22,w59,w332],[w333,w4,w3,w1,w22,w59],[w4,w3,w1,w28,w89,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_30 : LevelN true s13_T 6 s13_d_6_30 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 160 [2453054568146862594,833694465638203403,10307421143768805692,10515044990055484241,12683648171459542259,1007322191171357488,12736103514840441469,12327783306233120816,770186543559801851,2451384311652420363,840777850249415424,644225871235824158,10164052665055378073,9757652711164552]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_31 : List (List Nat) := [[w45,w4,w3,w1,w22,w172],[w34,w4,w3,w1,w59,w172],[w4,w3,w1,w22,w172,w44],[w334,w4,w3,w1,w22,w59],[w37,w4,w3,w1,w22,w59,w78],[w37,w41,w4,w3,w1,w89,w59],[w174,w4,w3,w1,w22,w59],[w37,w4,w3,w1,w63,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_31 : LevelN true s13_T 6 s13_d_6_31 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 173 [2675731201181823778,1248399986608775697,2427899424254325178,297817775025692210,18091363338487198468,6458760009364863747,11149280594008980149,2451084372611345186,8454196806358667520,16079864069011109749,19431641384770512,2594144104401281588,1968848956133126673,13615730624219107551,14542369406013544690,1066]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_32 : List (List Nat) := [[w45,w37,w34,w4,w3,w1,w59],[w45,w37,w4,w3,w1,w22,w44],[w45,w37,w4,w3,w1,w89],[w4,w3,w1,w22,w176,w59,w44],[w4,w3,w1,w22,w176,w59],[w37,w4,w3,w1,w171,w59,w44],[w37,w4,w3,w1,w48,w59],[w45,w335,w4,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_32 : LevelN true s13_T 6 s13_d_6_32 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 138 [14921563703622831602,13879479283152129532,5886764424411139989,13821308598408320275,83581665895190961,1519124864746332211,301794003349474810,4794530201665012228,9838343042397753220,11605785622769426655,445856441009717903,3537209268364396208,302784111358433]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_33 : List (List Nat) := [[w45,w336,w4,w3,w1,w22,w59],[w45,w38,w298,w3,w1,w22,w59],[w178,w4,w3,w1,w22,w59],[w41,w337,w4,w1,w22,w59],[w337,w4,w3,w1,w23,w59],[w34,w337,w4,w3,w1,w59],[w4,w338,w3,w1,w22,w59],[w178,w4,w3,w1,w179,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_33 : LevelN true s13_T 6 s13_d_6_33 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 140 [7301777565608469264,2314962792554185252,6991363432976372256,135677948733686374,4770211570747834801,7350474925790147395,5773653438770450688,4923035086928094470,4349163965032771587,12362710097]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_34 : List (List Nat) := [[w34,w4,w3,w179,w59],[w4,w339,w3,w1,w22,w59],[w4,w3,w1,w22,w340,w290],[w341,w4,w3,w1,w22,w59],[w214,w4,w3,w1,w22,w340],[w4,w3,w1,w22,w342,w59],[w4,w3,w343,w1,w22,w59],[w4,w344,w1,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_34 : LevelN true s13_T 6 s13_d_6_34 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 194 [14690827961710293472,2162259143724757967,4765935473931584002,15371668587213686384,4770346934714936634,16999683418067321892,3716633267956024368,6784068255988530867,818823201870139939,2963933716169478749,64123780189012032,2314854625542414397,4613097999089808211,13308138083707077156,390010761902824984]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_35 : List (List Nat) := [[w345,w4,w3,w1,w59,w113],[w4,w3,w1,w220,w59,w340],[w297,w4,w3,w1,w59,w340],[w45,w4,w344,w1,w22,w59],[w45,w4,w3,w1,w346,w59],[w45,w345,w4,w3,w1,w59],[w182,w4,w3,w1,w22,w59],[w41,w4,w181,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_35 : LevelN true s13_T 6 s13_d_6_35 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 223 [1007014811089472426,3858330346521856830,9454493276694393653,8348615712068702691,3612805282251261916,3616990938517983784,13622189356037772565,7749378843308197410,7085602992127284833,4689380121713479680,1593732283504989713,3683946838927479094,1016513556838155872,2306518338385636203,6166272538713634149,6422796418278236763,6274947567616]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_36 : List (List Nat) := [[w45,w4,w181,w1,w22,w59],[w4,w181,w3,w1,w23,w59],[w34,w4,w181,w3,w1,w59],[w41,w4,w3,w183,w22,w59],[w4,w347,w3,w1,w22,w59],[w182,w4,w3,w1,w183,w22,w59],[w45,w4,w3,w1,w183,w22,w59],[w4,w3,w183,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_36 : LevelN true s13_T 6 s13_d_6_36 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 159 [2688101365454021970,5860644457098198098,2314898293656621967,6561748085005201470,2488384497269588517,4604046059110914,1234514308088837553,11095763356467433954,12700753490689196546,16203947410133508200,16203759693291127302,16104023985706894231,1006501186614839008,8481496379849854]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_37 : List (List Nat) := [[w4,w3,w183,w22,w59,w44],[w348,w4,w3,w1,w22,w59],[w349,w4,w3,w1,w63,w22,w59],[w349,w45,w4,w3,w1,w23,w59],[w349,w45,w34,w4,w3,w1,w59],[w4,w3,w1,w22,w59,w78],[w129,w4,w3,w1,w22,w59],[w45,w41,w4,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_37 : LevelN true s13_T 6 s13_d_6_37 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 132 [9691103691313152,4765935473931591682,2657369299665498115,7485228135514906656,144713566962975264,4994774569413775479,6147976610469528135,13511032546009670,8295092537573508688,17950263]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_38 : List (List Nat) := [[w45,w4,w3,w1,w350,w59],[w45,w351,w4,w3,w1,w59],[w4,w99,w3,w1,w22,w352],[w45,w4,w3,w1,w22,w352],[w4,w190,w3,w1,w22,w59],[w4,w3,w1,w353,w22,w59,w352],[w354,w4,w3,w1,w22,w59,w352],[w4,w184,w3,w47,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_38 : LevelN true s13_T 6 s13_d_6_38 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 163 [12835734365194756098,1520839418543780113,4689402916490032305,1275047587020496902,7277876444798195217,5764910119402960640,6147947854297064709,454898888795908369,6437245856291897395,17720418002597914037,4905743879588515341,5842493826048659545]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_39 : List (List Nat) := [[w4,w184,w3,w97,w22,w59],[w4,w184,w3,w63,w22,w59],[w4,w3,w1,w22,w355,w59],[w4,w356,w3,w1,w22,w59],[w4,w184,w77,w1,w22,w59],[w45,w15,w1,w22,w59],[w15,w3,w1,w23,w59],[w34,w15,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_39 : LevelN true s13_T 6 s13_d_6_39 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 225 [231190278087763291,474683225275721312,4747088749412879376,54117979516571969,13596402605434703892,9575694583509180,14684901395908993547,15793475802969714869,2462819259386044942,1238168100786090459,18077694536403946603,14317472541861920269,10127587407347934904,17396095802212650091,11020325229933688424,2305884655012899601,17632913377248534654,16285027861870412120,9079785722493346066,16147250873295209090,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_40 : List (List Nat) := [[w15,w3,w1,w22,w59,w44],[w55,w15,w3,w1,w22,w59],[w42,w3,w1,w22,w59,w198],[w136,w42,w3,w1,w22,w59],[w45,w4,w1,w63,w7,w22,w59],[w129,w45,w4,w1,w7,w22,w59],[w45,w4,w1,w69,w22,w59],[w45,w4,w1,w7,w22,w164,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_40 : LevelN true s13_T 6 s13_d_6_40 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 150 [14398708568734858496,97977243040018661,1157143694454460413,13979448331166810642,3390635200203527364,11749312947558613007,2690508994691087,7790689421099008015,4546734641435929601,1819223424154403097,1266620678296301791,79163814109584561,6849400736207663327,16203792090062325267,1653066593874972507,10365312234366397214,3705088188399829246,481]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_41 : List (List Nat) := [[w229,w45,w4,w1,w7,w22,w59],[w45,w4,w1,w7,w22,w23,w59],[w45,w4,w1,w7,w23,w59],[w45,w34,w4,w1,w7,w59],[w45,w4,w1,w7,w22,w59,w44],[w45,w4,w1,w7,w22,w44],[w45,w55,w4,w1,w7,w22],[w45,w4,w1,w7,w22,w59,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_41 : LevelN true s13_T 6 s13_d_6_41 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 165 [17937862268487070406,3703350200148816095,360393538064355603,6994373754762869903,134909438270420662,7352679786962269794,1870684753331697743,2167552904237539345,76902460510605078,5404840347275008,1226595995024821744,17768502118261876224,1259657336325185380,4679443355380707603,10325734772121709659,1230444991706064489]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_42 : List (List Nat) := [[w4,w74,w1,w7,w22,w59],[w4,w3,w7,w22,w23,w59,w44],[w4,w3,w1,w357,w23,w59],[w4,w3,w1,w47,w22,w59],[w73,w4,w3,w1,w22,w23,w59],[w188,w4,w3,w1,w7,w22,w59],[w32,w3,w1,w7,w23,w59],[w4,w74,w1,w7,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_42 : LevelN true s13_T 6 s13_d_6_42 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 197 [134849264470724864,1806262383221799160,1927878419911081404,220975587663544836,2919233347515203659,4684308834702860328,338952240263087153,2464632568342070272,3600902419717382851,1043871078070487617,134963386529250336,16103883514466086409,3152565893398331905,13571310161451534978,5470673203953920768,18231098031938928896,2444293641981965638,52981063032458002]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_43 : List (List Nat) := [[w4,w3,w7,w23,w59,w44],[w4,w3,w1,w47,w23,w59],[w73,w4,w3,w1,w23,w59],[w4,w3,w1,w7,w71,w23,w59],[w188,w4,w3,w1,w7,w23,w59],[w73,w34,w4,w3,w1,w59],[w4,w190,w1,w7,w22,w59,w44],[w4,w190,w1,w7,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_43 : LevelN true s13_T 6 s13_d_6_43 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 182 [5621230110095036416,15032862663411368415,10732590087173786097,3592106351206937043,17504342762231101039,13743790803434758429,16466555178890306740,4201808919635137778,17322536315717157427,2159106714015834788,16109690286122290160,1287766458608921105,1398068711656471035,8039239739939492319,18428644618109128724,4689550262115200793,12758986228972462082,25214683823087124,6125015416747088732,2697879967626587]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_44 : List (List Nat) := [[w73,w4,w3,w1,w22,w44],[w4,w186,w1,w7,w22,w59],[w4,w3,w1,w63,w22,w59],[w73,w55,w4,w3,w1,w22],[w73,w4,w3,w1,w63,w22,w59],[w73,w4,w3,w1,w22,w358,w59],[w201,w4,w3,w1,w7,w22,w59],[w4,w77,w1,w7,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_44 : LevelN true s13_T 6 s13_d_6_44 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 133 [1265512663632328192,17356675464128194153,7374100523494934114,7304891601399063011,3460858057043625622,1802959793008218115,2315170214370165270,16077202035463732332,1277919557304976368,4589695266]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_45 : List (List Nat) := [[w4,w3,w1,w65,w7,w22,w59],[w4,w3,w1,w359,w22,w59],[w360,w361,w4,w3,w1,w22,w59],[w129,w361,w4,w3,w1,w22,w59],[w45,w41,w361,w4,w1,w22,w59],[w41,w4,w362,w1,w22,w59],[w41,w4,w3,w1,w47,w22,w59],[w41,w4,w3,w47,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_45 : LevelN true s13_T 6 s13_d_6_45 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 124 [1310637731982916786,144884991623561947,4765964838784510993,7327468423507689748,4686911375262381744,12758892018881597440,1490780881441726528,10671068485768273584,26759776039728405,21764985313]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_46 : List (List Nat) := [[w41,w4,w3,w1,w22,w194],[w41,w4,w3,w1,w363,w22],[w364,w4,w3,w1,w365,w59],[w4,w3,w1,w22,w194],[w364,w4,w3,w1,w23,w59],[w41,w195,w3,w1,w22,w59],[w41,w4,w74,w1,w22,w59],[w366,w4,w3,w1,w367,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_46 : LevelN true s13_T 6 s13_d_6_46 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 185 [6427781539326089944,1006643668727190803,4689432017762616741,16100775355435849041,16725827167614734369,2166763713542168129,4840879093828656964,11471869691966865920,3694133537786246213,9378812541258586562,6165627248119162261,2815033449789923807,6166752807018846578,152543292882311659,21764973137]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_47 : List (List Nat) := [[w366,w41,w34,w4,w3,w1,w59],[w4,w3,w1,w367,w23,w59],[w41,w4,w186,w1,w22,w59],[w41,w4,w3,w1,w97,w22,w59],[w41,w4,w3,w97,w22,w59],[w360,w4,w3,w1,w22,w78],[w360,w41,w34,w4,w3,w1,w59],[w129,w4,w3,w1,w22,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_47 : LevelN true s13_T 6 s13_d_6_47 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 119 [4949757388503768836,5405182755405660192,217024230444047936,6991363433399792485,7635014633076949862,3995630765784520027,6157957092138308955,8547662898755919733,535493927720787]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_48 : List (List Nat) := [[w45,w41,w4,w1,w22,w78],[w41,w4,w3,w1,w197,w59],[w203,w41,w4,w3,w1,w59],[w368,w4,w3,w1,w22,w59,w78],[w4,w99,w3,w1,w22,w78],[w45,w4,w3,w1,w22,w78],[w4,w3,w1,w22,w23,w59,w78],[w4,w3,w1,w23,w59,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_48 : LevelN true s13_T 6 s13_d_6_48 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 184 [8155585131145426263,1697232017577598833,16248355483113559057,5940829639091019669,6300730158704013655,2811777475535009623,1258493816516080936,1258007840997970289,1258598966442292487,11491369177738318193,2157842376058619223,8728503255048555394,12686771516022460535,2078568518989140]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_49 : List (List Nat) := [[w34,w4,w3,w1,w22,w59,w78],[w34,w4,w3,w1,w59,w78],[w4,w3,w1,w22,w78,w44],[w55,w4,w3,w1,w22,w78],[w4,w3,w1,w22,w78,w198],[w136,w4,w3,w1,w22,w78],[w4,w3,w1,w197,w22,w59,w78],[w4,w3,w1,w197,w59,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_49 : LevelN true s13_T 6 s13_d_6_49 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 146 [11094511621904223945,13987608120810162287,13434435648980066783,1186434689737556600,8102009236589934096,6311637029244729239,17678166756194912101,5284222736214652313,17430542418869900372,16089231844770255645,8228603813839520305,8174446180772124404,8750251212643963678,1938]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_50 : List (List Nat) := [[w4,w3,w1,w197,w59],[w203,w4,w3,w1,w22,w59,w78],[w203,w4,w3,w1,w59,w78],[w41,w4,w190,w1,w22,w59],[w41,w4,w3,w1,w63,w22,w59],[w41,w4,w3,w63,w22,w59],[w129,w4,w3,w1,w369,w22],[w129,w41,w34,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_50 : LevelN true s13_T 6 s13_d_6_50 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 128 [4747108681854648801,4747713494051447070,10912950827498182462,16698546030969312631,528904093938708657,6124903574032155909,5793431714384269312,7382973216175058479,2440798670398513157,8638737184908997972]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_51 : List (List Nat) := [[w129,w370,w4,w3,w1,w22,w59],[w129,w4,w190,w1,w22,w59],[w129,w4,w3,w1,w63,w22,w59],[w129,w4,w3,w63,w22,w59],[w129,w4,w3,w1,w23,w59],[w129,w34,w4,w3,w1,w22,w59],[w129,w34,w4,w3,w1,w59],[w45,w41,w4,w1,w369,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_51 : LevelN true s13_T 6 s13_d_6_51 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 92 [17507063670780552736,2976991872019692143,15444942237159739904,4766007029482804577,17707924074367429445,8599433506597598902,19203188006517]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_52 : List (List Nat) := [[w41,w34,w4,w99,w3,w1,w59],[w41,w4,w1,w371,w22,w59],[w41,w4,w1,w22,w23,w59,w113],[w41,w4,w1,w23,w59,w113],[w41,w34,w4,w1,w59,w113],[w45,w41,w34,w4,w3,w1,w59],[w45,w41,w55,w4,w3,w1,w22],[w45,w41,w298,w4,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_52 : LevelN true s13_T 6 s13_d_6_52 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 95 [10893662595944220163,17405053692532978144,8301454701748126493,17294121673732251467,7256630722474779421,5409231282134257995,1593719614991102945,300403135557638,1889731392881121]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_53 : List (List Nat) := [[w45,w41,w4,w1,w63,w22,w59],[w45,w41,w4,w63,w22,w59],[w45,w41,w4,w52,w22,w59],[w45,w41,w4,w1,w23,w59],[w45,w41,w34,w4,w1,w22,w59],[w45,w41,w34,w4,w1,w59],[w45,w41,w4,w1,w22,w44],[w45,w41,w55,w4,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_53 : LevelN true s13_T 6 s13_d_6_53 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 184 [7050941337422595686,6746274963848703589,795824686534819941,43722210463340405,13021231777942863920,7373368085336864438,1530678562968131173,14551130443466407985,7293424640114692102,29554885439710737,7473463218177179745,17293953617148057958,3703302922498475737,31854953]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_54 : List (List Nat) := [[w45,w41,w4,w1,w89,w22],[w45,w245,w41,w4,w1,w22],[w41,w32,w3,w1,w22,w59],[w41,w34,w4,w3,w23,w59],[w41,w4,w3,w1,w89,w23,w59],[w245,w41,w4,w3,w1,w23,w59],[w4,w3,w1,w83,w23,w59],[w41,w32,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_54 : LevelN true s13_T 6 s13_d_6_54 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 178 [8147411309555963187,1248045881749492449,16857280243437875537,5963352075566231825,6206487331122204674,17295278323840078538,1458607805245900281,16149366580851261730,2613623053779853393,2316350442043654047,16451900891973358928,5765260915857650996,2160135873781637760,10600898821930091828,22617650437]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_55 : List (List Nat) := [[w41,w4,w74,w1,w23,w59],[w41,w235,w4,w1,w23,w59],[w41,w4,w3,w1,w71,w23,w59],[w188,w41,w4,w3,w1,w23,w59],[w41,w34,w4,w3,w1,w59,w198],[w136,w41,w34,w4,w3,w1,w59],[w34,w86,w4,w3,w1,w59],[w41,w34,w4,w372,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_55 : LevelN true s13_T 6 s13_d_6_55 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 135 [2440795008659365920,17632912278579118169,5407504491726853149,12686657765881094417,3617330862751003988,8594287512552480245,3612794682580093781,4066509425411748466,306279967121023499,1229680420597052194,809803831160816820,4746692980777222416,11]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_56 : List (List Nat) := [[w41,w34,w4,w362,w1,w59],[w41,w34,w4,w3,w1,w59,w199],[w41,w34,w4,w3,w1,w200,w59],[w4,w3,w1,w22,w373,w59],[w374,w4,w3,w1,w22,w59],[w304,w41,w4,w1,w22,w59],[w41,w4,w3,w1,w22,w48,w59],[w41,w201,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_56 : LevelN true s13_T 6 s13_d_6_56 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 142 [1203271457824837812,17343644808406368267,17585168076632211997,809840750582788745,4620147997920206321,2604228543748968768,4688618847600058647,4611757834884293666,4904819578116313088,16074826001997174067,1432740552955141937,5287947]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_57 : List (List Nat) := [[w41,w4,w3,w1,w143,w22,w59],[w375,w4,w3,w1,w22,w59],[w207,w4,w3,w1,w22,w59],[w41,w4,w77,w1,w22,w59],[w41,w4,w3,w1,w65,w22,w59],[w4,w3,w1,w22,w209,w198],[w136,w4,w3,w1,w22,w209],[w376,w4,w3,w1,w22,w59,w209]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_57 : LevelN true s13_T 6 s13_d_6_57 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 183 [2306408063454757140,8234551612116443760,8464359286655894562,4766141360412688423,2257871238313895764,2139245146202168103,231190597328773649,5845985055814472960,12712541417452991026,12685233922679812352,4684029488458842432,968010805386346699,2067657033929247691,4683771174355999921,73995]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_58 : List (List Nat) := [[w4,w3,w1,w22,w209,w377],[w376,w4,w3,w1,w22,w209],[w378,w4,w3,w1,w22,w59],[w20,w4,w77,w1,w22,w59],[w46,w51,w3,w1,w47,w22,w59],[w46,w51,w3,w1,w22,w59],[w4,w51,w3,w1,w47,w23,w59],[w84,w3,w1,w47,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_58 : LevelN true s13_T 6 s13_d_6_58 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 204 [797149231628159852,12758991316899115489,12889806812778400528,2166425810096713488,2382598939667640779,9572488641061376,12772490023568220683,12831048984404544284,1234585659272598045,1219828097615892755,642763785396322833,9263535669906211051,11343873149177994632,16736625598522034411,1287904208995487410,18393228127355681838,17908670699590386973,2743219398857659677,17415196686764967970,1428027394]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_59 : List (List Nat) := [[w46,w3,w1,w47,w22,w59],[w4,w74,w3,w1,w47,w22,w59],[w4,w1,w47,w22,w59,w113],[w45,w4,w3,w1,w47,w22,w59],[w45,w4,w1,w47,w22,w59],[w34,w4,w3,w1,w47,w59],[w34,w4,w3,w47,w59],[w4,w3,w1,w47,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_59 : LevelN true s13_T 6 s13_d_6_59 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 217 [13768030791016155371,18321170384506887182,16999831337510597917,16973708906412187128,14203783508943302656,5899685953787482591,1302126627022564143,14037510990588999727,3679745121273060851,3536188906541461777,10109389358000878929,1410111641329186134,17371234913416621141,7749574685049049075,12623933142736589279,3546671650422513458,3550558286064607711,3766140343501997076,207463207458578920,306418797664022786,16399046547253105124,17487204476142181905,847860030262653844]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_60 : List (List Nat) := [[w4,w3,w47,w22,w59,w44],[w210,w4,w3,w47,w22,w59],[w4,w3,w1,w47,w22,w59,w85],[w4,w3,w1,w22,w59,w85],[w191,w4,w3,w1,w47,w22,w59],[w191,w4,w3,w1,w22,w59],[w4,w3,w1,w47,w89,w59],[w136,w4,w3,w1,w47,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_60 : LevelN true s13_T 6 s13_d_6_60 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 213 [13741585982442000863,17677299098747875806,3761407577285669780,4894079316338324372,12912803860944207540,5899492439607186238,4408805453067185036,649084123370734649,2178285629523235475,17648256985157870644,160340652130950938,2603935676242720,9405824142647703875,1460312043907309352,4999522545685099281,4921102554299261407,8511226263838602291,4844010485478613471,17448442350277690612,136027400161326365]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_61 : List (List Nat) := [[w45,w4,w3,w1,w22,w290],[w4,w3,w1,w23,w59,w290],[w210,w4,w3,w1,w22,w290],[w4,w3,w1,w102,w22,w59],[w244,w4,w3,w1,w23,w59],[w4,w51,w1,w23,w59,w113],[w4,w51,w3,w1,w63,w22,w59],[w45,w4,w163,w51,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_61 : LevelN true s13_T 6 s13_d_6_61 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 170 [4689444943940367789,4113212608265395120,2679677115895001569,3688680025956303137,6173781172610539066,4239087560715588659,76844878538881747,5711466222134248449,2307026097419845643,12804650406973337620,1662192933074580545,813959743842491923,12879287661603]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_62 : List (List Nat) := [[w45,w4,w51,w1,w63,w22,w59],[w45,w4,w51,w52,w1,w22,w59],[w45,w4,w51,w1,w164,w59],[w45,w4,w51,w1,w23,w59],[w45,w4,w51,w1,w22,w44],[w45,w4,w51,w1,w89],[w379,w4,w51,w3,w1,w59],[w4,w51,w3,w1,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_62 : LevelN true s13_T 6 s13_d_6_62 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 143 [15797205897757961388,2159811448367619573,3486313238052807382,1241276188600775091,3536762984503914929,2175717149423377259,11040489940574957329,7052402764717166905,10453720273696411186,16092398656520527547,12806880613522939233,12650070813920072171,8233481998082117908,8205361911434638100,38004466]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_63 : List (List Nat) := [[w213,w4,w3,w1,w22,w59],[w4,w380,w3,w1,w22,w59],[w4,w51,w3,w1,w48,w59],[w4,w51,w3,w1,w65,w59],[w34,w4,w3,w1,w211,w59,w44],[w34,w4,w3,w1,w88],[w214,w34,w4,w3,w1,w59],[w214,w34,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_63 : LevelN true s13_T 6 s13_d_6_63 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 206 [4765937810912976898,3634931811030220804,12971563332950688403,16947950584504451086,17681659083516035891,4921087619624101405,2464370890703692099,7052410661768238578,16377091500334783991,8205334509300953361,1301860048102170101,1004885535880258110,4747741868465369796,15058349695938077713,3594209353200115232,2727529775394812383,1234187997610553825,803279083606777362,481]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_64 : List (List Nat) := [[w4,w3,w1,w22,w59,w381],[w208,w86,w4,w3,w1,w22,w59],[w208,w4,w3,w1,w22,w59],[w86,w4,w3,w1,w22,w59,w44],[w214,w4,w3,w1,w22,w44],[w4,w3,w1,w22,w215,w59,w44],[w4,w3,w1,w22,w215,w59],[w4,w3,w1,w22,w382,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_64 : LevelN true s13_T 6 s13_d_6_64 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 164 [2314883241331393026,11748672209839849648,4927501125649743119,11143542310353128101,12840619060156501931,2308950917174569770,5860086717760930475,225497960733866673,12365411291041374386,3487789399050700357,12691894871595354928,810718350796661248,144308749553639435,12016221971067058]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_65 : List (List Nat) := [[w210,w214,w4,w3,w1,w22],[w383,w214,w4,w3,w1,w22],[w384,w214,w4,w3,w1,w22],[w208,w214,w4,w3,w1,w22],[w4,w3,w1,w385,w22,w59,w44],[w386,w4,w3,w1,w22,w59],[w151,w4,w3,w1,w63,w22,w59],[w151,w34,w4,w3,w1,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_65 : LevelN true s13_T 6 s13_d_6_65 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 160 [818857645642484491,802239629069717682,11682531717064735249,3323856454933614930,6710968013549605469,13191337018662234891,13407509806863976944,1919959861594760928,12325131772292342050,2356227831986511630,2450239749577904417,12757323423544380160,1315633909849985200,2362130]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_66 : List (List Nat) := [[w151,w4,w3,w1,w48,w59],[w45,w4,w1,w83,w22,w59],[w34,w4,w3,w1,w83,w59],[w34,w4,w3,w83,w59],[w4,w3,w1,w83,w22,w59,w44],[w364,w4,w3,w1,w83,w59],[w4,w3,w1,w22,w59,w387],[w388,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_66 : LevelN true s13_T 6 s13_d_6_66 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 174 [1273130125999817752,2184847476612237483,2158089885346130705,4918233653533021063,152704849048521537,6788124278681362690,2198285613176981988,9736203927029682659,4950779889255215875,2315752096539099211,2824392772706001488,2040985640043008,900995944248387]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_67 : List (List Nat) := [[w4,w3,w1,w23,w59,w216],[w4,w3,w1,w22,w216,w44],[w45,w148,w4,w163,w1,w22,w59],[w45,w148,w4,w1,w63,w22,w59],[w45,w148,w4,w52,w1,w22,w59],[w45,w148,w4,w1,w23,w59],[w45,w148,w4,w1,w22,w44],[w148,w4,w3,w1,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_67 : LevelN true s13_T 6 s13_d_6_67 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 120 [4763439586829540123,2529671712326753780,10889124551648887323,16069969663549965059,6138959283461640496,12903153072134495057,1232608821107176278,1562739121971213999,1374498966694018865,8205331004629120943,459381492153]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_68 : List (List Nat) := [[w4,w3,w217,w1,w22,w59,w44],[w4,w3,w217,w1,w22,w59],[w389,w4,w3,w1,w22,w59],[w45,w4,w3,w1,w63,w22,w59],[w45,w4,w3,w1,w23,w59],[w45,w34,w4,w3,w1,w59],[w45,w4,w3,w1,w22,w44],[w139,w4,w3,w1,w97,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_68 : LevelN true s13_T 6 s13_d_6_68 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 173 [5991517044820948911,3837071564638203955,32655770258513922,7166198113012761648,6931919445247071493,1975790582745930502,6994953551369095963,1378103964508822427,3896001881295619680,1225094561056121105,1384409459667887616,6573572876335445425,271707992199923]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_69 : List (List Nat) := [[w219,w4,w3,w1,w97,w22,w59],[w4,w190,w3,w1,w97,w22,w59],[w129,w4,w3,w1,w97,w22,w59],[w4,w3,w1,w97,w23,w59],[w4,w3,w97,w23,w59],[w34,w4,w3,w1,w97,w59],[w4,w99,w3,w1,w23,w44],[w34,w4,w99,w3,w1,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_69 : LevelN true s13_T 6 s13_d_6_69 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 164 [13043357464523382829,2315384250457310549,11170621549224221600,3756735711411364763,8205367007767015680,6581353738426774975,2112704022146947898,4841626554945188309,11183459225285802419,6557806598800286875,72079459817469599,11212562961596265904,16361890933647252224,13091965326658312625,3509377304117]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_70 : List (List Nat) := [[w390,w4,w99,w3,w1,w22,w44],[w391,w4,w3,w1,w22,w44],[w33,w3,w1,w22,w59,w113],[w4,w74,w1,w22,w59,w113],[w141,w4,w3,w1,w22,w23,w59],[w4,w3,w1,w220,w23,w59],[w4,w3,w1,w22,w80,w59],[w32,w3,w1,w23,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_70 : LevelN true s13_T 6 s13_d_6_70 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 190 [11759434309579660288,6532674334178273466,10018451484475968090,5886946342560724696,12800128530856885308,12831355264378466580,16108017154808488977,2160107691295445633,2179824699683509272,144707417327944519,12817562443874246129,1442471575025877364,13242766653254639984,16103882877781395640,13881161309495142705,3038152373612097287,334634]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_71 : List (List Nat) := [[w33,w3,w1,w23,w59,w113],[w4,w74,w1,w23,w59,w113],[w4,w3,w1,w23,w59,w113,w44],[w141,w4,w3,w1,w23,w59],[w4,w3,w1,w80,w23,w59],[w4,w3,w1,w80,w59],[w4,w392,w1,w22,w59,w113],[w4,w3,w1,w22,w393,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_71 : LevelN true s13_T 6 s13_d_6_71 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 235 [6532674334178807435,12155368271682259546,12872029253041226207,11759199118721580113,12836590080160895307,17300720763812911908,145822088517771194,2471108682419605536,1264256916201566283,2317026077838719663,9358389636641040320,12775324639221904566,11681796493815794452,14827902835787473435,12091543622896090231,1491169892877250891,16479035297367372107,2160223311776661776,3683399169829011384,149096053612746519,1445673171642486786,117845730340]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_72 : List (List Nat) := [[w24,w4,w3,w1,w220,w59],[w140,w4,w3,w1,w59],[w4,w3,w1,w204,w59],[w34,w4,w3,w1,w59,w113,w44],[w34,w141,w4,w3,w1,w59],[w4,w190,w1,w22,w59,w113],[w141,w4,w3,w1,w22,w59,w44],[w141,w4,w3,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_72 : LevelN true s13_T 6 s13_d_6_72 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 148 [1288956687815676392,2198285750690702449,13622014560092164579,2167142628978658108,1372345761078718943,439083584116544286,1491013299653918817,12711129641792962593,1383664770400510328,14625864169193183518,2066977408672814489,2157666085448973231,10513846848706801705,1998131609]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_73 : List (List Nat) := [[w4,w3,w1,w220,w59,w44],[w297,w4,w3,w1,w59,w44],[w4,w394,w1,w22,w59,w113],[w4,w3,w1,w395,w59,w113],[w210,w141,w4,w3,w22,w59],[w210,w4,w3,w1,w220,w59],[w210,w297,w4,w3,w1,w59],[w140,w141,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_73 : LevelN true s13_T 6 s13_d_6_73 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 194 [17406862525405627356,13200968888658113504,15839477831740546874,3508675030274981163,16213091358807896843,2316973874224307827,8075291919136565104,1956575605430385264,33662059878594423,16084398497972387272,3977653958775879313,13533917261128053278,3511313143258221344,12764522066555898635,17812828950234207412,8183567318248715226]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_74 : List (List Nat) := [[w142,w141,w4,w3,w1,w22,w59],[w142,w141,w4,w3,w1,w59],[w129,w141,w4,w3,w1,w22,w59],[w141,w4,w3,w1,w22,w59,w198],[w4,w3,w1,w22,w100,w59],[w4,w3,w1,w220,w100,w59],[w4,w3,w1,w100,w59],[w396,w4,w3,w1,w220,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_74 : LevelN true s13_T 6 s13_d_6_74 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 182 [1234288121878857908,16090122447714639681,12760020170979744401,12760885740793471252,17639666285792851124,2632427796397585882,2598929623784890408,5405978117619650849,9818466364166702144,1502264921321062020,3761759013801550145,16106998483706268462,15870564002540932753,12904133768351140664,4026485541348002580,1290335864543124979,5134404718097286174,4]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_75 : List (List Nat) := [[w4,w3,w1,w221,w59],[w45,w4,w3,w1,w397,w22,w59],[w398,w163,w3,w1,w22,w59],[w398,w4,w3,w1,w63,w22,w59],[w398,w45,w34,w4,w3,w1,w59],[w398,w45,w55,w4,w3,w1,w22],[w244,w4,w163,w3,w1,w22,w59],[w4,w163,w3,w1,w22,w164,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_75 : LevelN true s13_T 6 s13_d_6_75 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 87 [15137181136734786066,10511132296665480491,5766407846117875892,7301075926769046865,16203738595172504918,17304677993968443140,1373019566393735709,144433155452761005,24027]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_76 : List (List Nat) := [[w229,w4,w163,w3,w1,w22,w59],[w4,w163,w3,w1,w242,w22,w59],[w45,w4,w163,w3,w1,w89,w22],[w45,w245,w4,w163,w3,w1,w22],[w45,w4,w3,w1,w399,w59],[w45,w4,w3,w1,w400,w59],[w401,w298,w3,w1,w22,w59],[w298,w4,w3,w1,w63,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_76 : LevelN true s13_T 6 s13_d_6_76 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 117 [3521621712887318720,17699673318675383344,1950393100098292253,6941489593954557371,7401306125613800198,1974372939571769782,459388629580539419,1230346231882006804,6208807990595761686,7395437693312205542,6447616]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_77 : List (List Nat) := [[w129,w298,w4,w3,w1,w22,w59],[w45,w4,w3,w1,w230,w22,w59],[w45,w298,w4,w3,w1,w23,w59],[w45,w34,w298,w4,w3,w1,w59],[w45,w298,w4,w3,w1,w22,w44],[w45,w55,w298,w4,w3,w1,w22],[w45,w402,w3,w1,w22,w59],[w45,w403,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_77 : LevelN true s13_T 6 s13_d_6_77 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 97 [5964560337165219360,13164973950947171825,6970278793215959558,7210508669902063971,8433847167118300672,2689183990699859559,13220354641008873984,2191413929567479478,48059]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_78 : List (List Nat) := [[w45,w4,w394,w1,w22,w59],[w45,w4,w3,w1,w404,w59],[w45,w4,w3,w1,w405,w59],[w406,w4,w3,w63,w22,w59],[w244,w4,w3,w1,w63,w22,w59],[w4,w3,w1,w63,w22,w164,w59],[w229,w4,w3,w1,w63,w22,w59],[w4,w3,w1,w63,w242,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_78 : LevelN true s13_T 6 s13_d_6_78 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 131 [7743658518128886016,2689183440906051947,8192647713649938944,13436297836994410167,6922982631539435025,1373986108731364358,16097385010228697873,821509349726615969,14123871308683592731,7283123369738887012,457448224]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_79 : List (List Nat) := [[w45,w4,w3,w1,w63,w23,w59],[w45,w34,w4,w3,w1,w63,w59],[w45,w4,w3,w1,w63,w22,w44],[w45,w4,w3,w63,w22,w44],[w45,w55,w4,w3,w1,w63,w22],[w45,w4,w3,w1,w63,w89,w22],[w45,w245,w4,w3,w1,w63,w22],[w407,w4,w3,w1,w63,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_79 : LevelN true s13_T 6 s13_d_6_79 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 79 [8028142475649175638,7363941872267206411,2157434462675197792,16427326483215036922,519772093036228831,2158261272828550937,5883039979502952203,7183768082452650801,38]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_80 : List (List Nat) := [[w408,w4,w3,w1,w63,w22,w59],[w4,w186,w3,w1,w63,w22,w59],[w4,w3,w1,w63,w22,w23,w59],[w4,w3,w1,w63,w23,w59],[w34,w4,w3,w1,w63,w22,w59],[w34,w4,w3,w1,w63,w59],[w4,w3,w1,w63,w22,w59,w44],[w4,w3,w63,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_80 : LevelN true s13_T 6 s13_d_6_80 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 120 [16084131451142316511,2649511610730636465,2316646534185362498,12816966404752685040,7115622498563726841,14636118569209965391,4766150850438345183,3413763850970098767,1226733899596443710,6946305389043164912,6958177256763449441,6685952]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_81 : List (List Nat) := [[w210,w4,w3,w63,w22,w59],[w4,w3,w237,w1,w63,w22,w59],[w4,w3,w1,w63,w22,w238,w59],[w240,w4,w3,w1,w63,w22,w59],[w241,w4,w3,w1,w63,w22,w59],[w4,w3,w1,w63,w22,w59,w198],[w245,w4,w3,w1,w63,w22,w59],[w45,w4,w190,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_81 : LevelN true s13_T 6 s13_d_6_81 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 70 [17438103126222435926,18083301359124483101,2157862809128452575,3612804083329803564,17669034284746929316,5985621916211565990,94085440861461]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_82 : List (List Nat) := [[w129,w4,w3,w52,w22,w59],[w129,w45,w34,w4,w3,w1,w59],[w129,w45,w55,w4,w3,w1,w22],[w244,w4,w3,w52,w1,w22,w59],[w4,w3,w52,w1,w242,w22,w59],[w45,w4,w3,w1,w409,w59],[w45,w410,w4,w3,w1,w59],[w45,w4,w3,w52,w22,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_82 : LevelN true s13_T 6 s13_d_6_82 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 132 [6133453518924637525,7741534373372094101,15970291739134598928,12970842274769515834,6133905218421674305,7740411342986348128,1992690119418977051,3891220103327495777,1252300979551888897,17971996462088786230,7608180186676218909,2406]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_83 : List (List Nat) := [[w45,w4,w3,w52,w1,w89,w22],[w45,w245,w4,w3,w52,w1,w22],[w45,w4,w3,w1,w102,w22,w59],[w244,w4,w3,w1,w164,w59],[w45,w34,w4,w3,w1,w164,w59],[w45,w92,w4,w3,w1,w22,w59],[w45,w4,w3,w1,w22,w164,w44],[w45,w245,w4,w3,w1,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_83 : LevelN true s13_T 6 s13_d_6_83 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 106 [16129112054406323701,11892735709042906817,16069513851789071121,2455466445955745985,11249413187168231185,1446810800266875697,18083079920211276811,2159776278910197515,17381564815727598566,1950519201721076765,17415731269106254303,48157]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_84 : List (List Nat) := [[w45,w411,w3,w1,w22,w59],[w45,w105,w3,w1,w22,w59],[w45,w4,w3,w1,w106,w22,w59],[w229,w4,w3,w1,w242,w59],[w229,w45,w34,w4,w3,w1,w59],[w229,w45,w4,w3,w1,w89],[w45,w4,w3,w1,w242,w22,w44],[w4,w3,w1,w22,w412,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_84 : LevelN true s13_T 6 s13_d_6_84 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 177 [1955154902432161794,6147890363302852789,5933705930740228538,2427915968955936949,5964655639727813922,11439669838328699675,5814624031061549498,10498758302411916385,1407390393168687889,1856009788541948383,798241172404445521,1440058947693294049,15861098561390058995,1518112287663366623,3688813261277175281,1301893304801575185,3621743199606687042,35]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_85 : List (List Nat) := [[w4,w3,w1,w242,w23,w59],[w45,w4,w3,w413,w1,w22,w59],[w4,w3,w413,w1,w22,w59],[w414,w4,w3,w1,w22,w59],[w45,w415,w4,w1,w22,w59],[w45,w4,w3,w1,w22,w416],[w70,w4,w3,w1,w22,w59],[w4,w3,w1,w22,w43,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_85 : LevelN true s13_T 6 s13_d_6_85 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 194 [4693906516581286404,3685127686172200977,76578855109858064,2382791304055767142,2167394980656656896,12759896075381251606,1240203009977311510,1252001865780957952,9309983192723734,6075356014365115730,17418421361121294586,13068866534301113244,4629785207941247537,1947032898693878239,135466]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_86 : List (List Nat) := [[w45,w32,w3,w1,w22,w59],[w45,w33,w3,w1,w22,w59],[w45,w4,w74,w1,w22,w59],[w45,w34,w4,w3,w1,w23,w59],[w45,w34,w4,w3,w23,w59],[w45,w4,w3,w1,w22,w23,w44],[w45,w4,w3,w1,w89,w23],[w45,w245,w4,w3,w1,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_86 : LevelN true s13_T 6 s13_d_6_86 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 228 [12705976020144117954,13165083296614457777,13426727687765647798,18022182853691645425,6941456737578487069,13165913648648035078,7357656201185420897,6174961970516701622,1950400271911035419,11648925412638404939,17312031255207530975,3696643795149850052,5698389784868806417,2306477516763558718,12759175899209931539,17949994689722456854,8026811453114703133,5850705764423396094,10168549322110212945,12474392293472803611,1306636645173657361,1635282865444166419,1172984371995]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_87 : List (List Nat) := [[w45,w188,w4,w3,w1,w22],[w70,w4,w3,w1,w23,w59],[w4,w3,w1,w43,w23,w59],[w45,w32,w4,w3,w1,w23,w59],[w45,w32,w3,w1,w23,w59],[w45,w33,w3,w1,w23,w59],[w45,w4,w74,w1,w23,w59],[w45,w235,w4,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_87 : LevelN true s13_T 6 s13_d_6_87 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 236 [5918210516990370337,7740308635536937242,12615655139529583,1992028441856116050,12279048711947185947,2157716604597699099,1955495731688839950,17416776415735454546,11651394642621636125,2157822365049691634,2157855469868051453,1953160601208694094,13166925391612039714,6132525356627729254,13429204062856929189,5774179535031492513,7749377409332307461,7662120164751685227,12817018186366674459,13165909248890248025,17533975376412602801,2160069379140557643,2714296137268534158,1374078043671671058,12806722341817135539,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_88 : List (List Nat) := [[w45,w4,w3,w1,w23,w59,w44],[w45,w4,w3,w1,w23,w44],[w45,w55,w4,w3,w1,w23],[w45,w4,w3,w1,w71,w23],[w45,w188,w4,w3,w1,w23],[w417,w4,w3,w1,w22,w59],[w418,w4,w3,w1,w22,w59],[w45,w4,w392,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_88 : LevelN true s13_T 6 s13_d_6_88 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 208 [6465400290099069631,435706340082490187,16573329161320265343,17753364973651631601,1273988703666011677,6339302177528078815,1374629229110532977,16405037198613288603,12833892912211893745,13178059292762044086,1968936383034552753,12912198302228341215,2159961666733846969,11176334598762247643,1968529450910575387,14073893737324315,7039144927032272387,8593470648780922882,1234549454014514715,7357535383592201067,278]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_89 : List (List Nat) := [[w45,w4,w3,w1,w22,w419],[w45,w420,w4,w3,w1,w22,w59],[w420,w4,w3,w1,w22,w59],[w421,w4,w3,w1,w22,w59],[w45,w34,w4,w3,w1,w22,w44],[w45,w34,w420,w4,w3,w1,w59],[w34,w420,w4,w3,w1,w59],[w421,w45,w34,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_89 : LevelN true s13_T 6 s13_d_6_89 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 181 [13164022879605502720,1240286199169627750,3602916200011598612,801641842311697457,16216073236778139906,3132590551404723,2453054568082317488,797332714156003329,3536222911938629907,16226805086311015667,2383266988274946225,1165060199215608320,17745039124598103572,1172711919133]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_90 : List (List Nat) := [[w421,w34,w4,w3,w1,w59],[w45,w34,w422,w4,w3,w1,w59],[w45,w34,w4,w3,w1,w59,w44],[w45,w34,w4,w3,w1,w44],[w45,w34,w55,w4,w3,w1],[w45,w390,w4,w3,w1,w22,w44],[w45,w4,w190,w1,w22,w44],[w45,w248,w4,w1,w22,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_90 : LevelN true s13_T 6 s13_d_6_90 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 146 [87856133020786955,798000322392949291,16131363841592462097,1089308030468697825,5184540789207464883,18022825385641315121,1256028426545987590,3670960435913159654,12912683249154668318,14483691519198966073,10606956804278138517,17983420808209243641,3709723374548238109,16122356680190040467,4718654193]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_91 : List (List Nat) := [[w45,w4,w3,w1,w171,w22,w44],[w45,w326,w4,w3,w1,w22,w44],[w45,w4,w3,w1,w395,w59],[w45,w4,w3,w1,w423,w59],[w45,w123,w4,w3,w1,w22],[w45,w4,w3,w1,w93,w22],[w45,w4,w3,w1,w22,w48],[w45,w4,w3,w1,w143,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_91 : LevelN true s13_T 6 s13_d_6_91 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 187 [6686465645214642993,2427552363062503705,1953267474948125106,7039611884188965747,6995235089500157440,1240198199582463505,1256804675221942755,11664172622844014359,12777241403582649173,1184973565994291483,5900090384639008241,16075530558630654257,1996996648762208977,17518423181544766395,2167904736018886929,12078989643983230335,1290827943547706289,1211685813786]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_92 : List (List Nat) := [[w4,w3,w1,w424,w23,w59],[w34,w4,w3,w1,w424,w59],[w34,w32,w3,w1,w59],[w32,w3,w1,w22,w59,w44],[w32,w3,w1,w89,w59],[w4,w3,w1,w22,w59,w189],[w34,w4,w74,w3,w1,w59],[w4,w74,w3,w1,w89,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_92 : LevelN true s13_T 6 s13_d_6_92 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 256 [1157444674791681223,3004800221429078939,13911973608196932418,1377556197212815996,144652016088527665,9367496023213253352,272135584227647618,15122990596218322238,12369710519274519639,2306594148132527608,9808982959958009896,2197984902680463490,9159750491098182122,3075151684559751304,11610602380669612064,2635918805870421439,16213310824449686052,157272700667695649,1242728909770933313,12775379664222753259,12474401756221710612,2234239]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_93 : List (List Nat) := [[w4,w362,w3,w1,w23,w59],[w4,w3,w1,w23,w59,w199],[w425,w4,w3,w1,w23,w59],[w34,w4,w3,w23,w59,w44],[w188,w34,w4,w3,w1,w59],[w4,w3,w1,w171,w23,w59,w44],[w4,w3,w1,w171,w23,w59],[w425,w4,w3,w1,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_93 : LevelN true s13_T 6 s13_d_6_93 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 210 [1306624726319956482,12817538190706614528,12734072206843251472,3765302940195102752,3509203725018215179,4702321254112174128,16261240977009974081,2175242043110863937,5708278078458970676,2604263911246090590,17437977545765765123,3594439044312470000,4590237973751790366,9232454248307826163,4655316706788641822,3606146570523028254,835]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_94 : List (List Nat) := [[w188,w4,w3,w1,w22,w44],[w304,w4,w3,w1,w23,w59],[w4,w3,w1,w48,w23,w59],[w255,w4,w3,w1,w23,w59],[w4,w3,w1,w23,w59,w256],[w32,w4,w3,w1,w71,w59],[w32,w3,w206,w1,w23,w59],[w255,w32,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_94 : LevelN true s13_T 6 s13_d_6_94 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 260 [153293546133170432,192285424918115664,12763520318389109792,1374078448924977953,9159752885356103748,11217191175231443144,11177936767073273215,2450047270113006235,13990927170067070000,16334307300993213017,1560434324382295747,18024257557189371925,17645668518007586589,16114444618931875613,13982586960877857777,873911636189036576,5972349303811612154,16078470922981466706,14924357144501154096,2931264874658931200,24699575859081695,3009005239395962914,18383115918938101698,2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_95 : List (List Nat) := [[w32,w3,w1,w156,w23,w59],[w32,w3,w1,w23,w59,w256],[w32,w3,w1,w23,w59,w44],[w32,w3,w1,w71,w59],[w4,w74,w3,w1,w47,w23,w59],[w4,w74,w3,w1,w23,w59,w189],[w4,w3,w1,w23,w59,w189],[w4,w74,w3,w1,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_95 : LevelN true s13_T 6 s13_d_6_95 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 208 [1136451166104584704,207060033902510594,14567524256186347456,11674138549075559847,16114495390543261168,16285584712414667778,3310886809285754114,2160041854814253568,720587693495928158,3310403797865441978,2306594148124319616,206936823760351711,3312995712343608353,14141829869420061248,2160052882171190944,896266877822176383,2645038243593183914,5444902468160017681,18231097966300158626,15755208955763446813,9358281145655832330,11171547563102905531,2160042129373484671,18087264608428613600,631]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_96 : List (List Nat) := [[w4,w74,w3,w1,w71,w59],[w4,w3,w1,w23,w59,w261],[w235,w4,w3,w1,w23,w59,w44],[w4,w190,w3,w1,w23,w59,w44],[w4,w190,w3,w1,w23,w59],[w4,w3,w1,w23,w59,w44,w262],[w129,w4,w3,w1,w23,w59,w44],[w248,w4,w3,w1,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_96 : LevelN true s13_T 6 s13_d_6_96 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 137 [206913020070408674,11896998434061658793,12695068422206250917,1248816648739205674,363314023507303203,3310991328323625395,1865017037769776064,12546453100939643317,5793129962799956703,1153785879690714011,9358230789023554333,3310392214111476568,3167836752441962960,2114915224261621015,16505007497695]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_97 : List (List Nat) := [[w4,w3,w1,w71,w23,w44],[w188,w4,w3,w1,w23,w44],[w4,w3,w1,w48,w23,w59,w44],[w4,w186,w3,w1,w23,w59],[w75,w4,w3,w1,w23,w59],[w4,w3,w1,w22,w59,w426],[w136,w4,w362,w3,w1,w59],[w4,w3,w1,w22,w199,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_97 : LevelN true s13_T 6 s13_d_6_97 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 200 [14340270089234811916,17299134975704494272,11181927908961398829,7489488627153214379,12682735353321863690,18110657964971573183,17992479826243197867,1237911596071878701,7350778761406588059,16381111377080689232,1946980225674009009,12805623466549189410,16077342359086505457,8142797779419901970,8192736301129203975,4766008021011739105,12758894557107786276,18212534715691056,4]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_98 : List (List Nat) := [[w34,w4,w190,w3,w1,w22,w59],[w34,w4,w3,w1,w59,w44,w427],[w326,w34,w4,w3,w1,w59,w44],[w34,w4,w3,w1,w48,w59],[w34,w4,w3,w48,w59],[w34,w4,w3,w1,w143,w59],[w34,w4,w3,w143,w59],[w34,w4,w90,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_98 : LevelN true s13_T 6 s13_d_6_98 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 145 [17454181126528254132,9525688545569878123,4914627901771068436,208085316016284136,4485660012370388000,4747777047468605921,152703672052810907,16430011179675934978,16365660900322984967,2467429510637911569,3660631352880012818,506847538]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_99 : List (List Nat) := [[w34,w4,w77,w3,w1,w59],[w34,w4,w77,w1,w59],[w34,w4,w3,w1,w65,w59],[w422,w4,w3,w1,w200,w59],[w34,w252,w4,w3,w1,w59],[w34,w4,w3,w1,w59,w253],[w34,w4,w3,w1,w194],[w34,w4,w3,w1,w363]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_99 : LevelN true s13_T 6 s13_d_6_99 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 221 [12831320496518599700,1243118785961853485,2391995324889505204,12887933323466387761,3314001864486476589,12907947862670163777,793199558681374240,9530743000026673649,3711019078030594783,2383301623558163331,17375469021297917106,1059401590697648429,17432046728195732419,18087585584945233437,3310411667006833184,1130473539906695537,16227283482431464187,9097802715431640705,16221457780841768091,1978677]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_100 : List (List Nat) := [[w34,w4,w3,w428,w1],[w81,w34,w4,w3,w1,w59],[w81,w34,w4,w3,w1],[w34,w4,w3,w372,w1,w59,w44],[w34,w429,w3,w1,w59],[w4,w362,w3,w1,w200,w59],[w34,w4,w362,w3,w1,w59,w44],[w34,w4,w3,w1,w199,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_100 : LevelN true s13_T 6 s13_d_6_100 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 168 [1004498305924316641,4689406328757238980,16216635013440020482,2157571348604261554,16226671848609407396,16071972799565388721,1493472191515064594,2157753136991550238,12767133278602908084,1302136513198412018,2175579336322744962,3535661133861045272,3509160702613981969,3540122924779572036,3458965452593836811,18019016407781643]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_101 : List (List Nat) := [[w34,w4,w1,w430,w59],[w79,w34,w4,w3,w1,w59],[w79,w34,w4,w1,w59],[w34,w4,w3,w1,w200,w44],[w34,w4,w3,w1,w65,w59,w44],[w34,w4,w190,w3,w1,w59,w44],[w34,w4,w190,w3,w1,w59],[w34,w4,w3,w1,w59,w44,w262]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_101 : LevelN true s13_T 6 s13_d_6_101 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 175 [3594187845551109089,2598930895099519262,4643759953172050432,1277634277480350177,3535661900848290779,13524647315908718865,1360035607949852093,12912685529783410110,4448357670819279129,3509371865419407166,3462349691762783131,3463814768089968115,4620185293155999280,17505530093284225283,6582857489372102836,6582872876866629423,2512807510080485407,1796048219725569]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_102 : List (List Nat) := [[w129,w34,w4,w3,w1,w59,w44],[w34,w248,w4,w3,w1,w59,w44],[w34,w4,w186,w3,w1,w59],[w390,w4,w190,w3,w1,w22,w59],[w129,w390,w4,w3,w1,w22,w59],[w4,w190,w1,w22,w59,w262],[w4,w190,w3,w1,w171,w22,w59],[w431,w4,w190,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_102 : LevelN true s13_T 6 s13_d_6_102 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 71 [12898910627991483327,3761669169476476405,459423675205196574,13068322427197849872,3615812060491330053,3358751846007898847,17428743371617479348,20995]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_103 : List (List Nat) := [[w263,w3,w1,w22,w59,w44],[w326,w4,w3,w1,w22,w59,w262],[w4,w3,w1,w432,w59,w44],[w433,w4,w3,w1,w59,w44],[w129,w248,w4,w1,w22,w59],[w129,w4,w3,w1,w171,w22,w59],[w326,w248,w4,w3,w1,w22,w59],[w4,w3,w1,w171,w59,w427]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_103 : LevelN true s13_T 6 s13_d_6_103 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 132 [16075908492131117241,1822998624279068162,13996257739269435922,1087928907837851709,16101270491581854526,13631230388418032785,12253063894626053074,8415312551760408762,16136448021211617687,2534035936681497122,12360317759076378900,18064820133720406419,179524141]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_104 : List (List Nat) := [[w264,w3,w1,w22,w59,w44],[w425,w326,w4,w3,w1,w59],[w434,w4,w186,w3,w1,w22,w59],[w4,w254,w3,w1,w22,w48,w59],[w4,w254,w3,w1,w22,w59],[w374,w4,w3,w1,w22,w48,w59],[w425,w4,w3,w1,w48,w59],[w4,w3,w1,w144,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_104 : LevelN true s13_T 6 s13_d_6_104 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 150 [4347035332372932297,9994026383773712299,18064794672902079113,306776540251836973,16091661913389621859,4918213711713605105,5842013365236421633,9534425090554418449,1766326514560381972,2860031113150284830,5796746179734020831,1450796505206104101,209203]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_105 : List (List Nat) := [[w4,w435,w3,w1,w22,w59],[w4,w436,w3,w1,w22,w59],[w4,w77,w3,w437,w1,w22,w59],[w4,w77,w3,w1,w112,w22,w59],[w4,w3,w1,w112,w22,w59],[w438,w4,w77,w3,w1,w22,w59],[w4,w77,w437,w1,w22,w59],[w439,w4,w77,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_105 : LevelN true s13_T 6 s13_d_6_105 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 168 [3612080424327774722,3678089643200417792,1478035707535395,2316276640392126529,2688742995145253595,2317421825199288609,13559694006637702640,16121854966202302978,3153383079700697874,12835924919981253137,1377578039820606253,2223408420695683641,3292762142661260002,2395284101922]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_106 : List (List Nat) := [[w4,w440,w77,w1,w22,w59],[w4,w77,w1,w112,w22,w59],[w207,w4,w77,w1,w22,w59],[w438,w4,w77,w1,w22,w59],[w4,w441,w3,w1,w22,w59],[w4,w3,w1,w65,w442,w22,w59],[w207,w4,w3,w1,w65,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_106 : LevelN true s13_T 6 s13_d_6_106 := levelStep_fast (nl := 463) (nx := s13_x_5) (decHints s13_P 165 [15788984457406131634,17128664622872506914,3108292080388059314,6711172419823710939,18142006500798608859,13562892721396990253,2001247343847781052,17128092471160803618,15791124147731281232,2511633917926027995,4445570675804151218,12735538794734665139,2355384942930698272,14637227314745704626,17451936889911922955,7831079138233]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := ((((((s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2)) ++ (s13_d_6_3 ++ (s13_d_6_4 ++ s13_d_6_5))) ++ ((s13_d_6_6 ++ (s13_d_6_7 ++ s13_d_6_8)) ++ ((s13_d_6_9 ++ s13_d_6_10) ++ (s13_d_6_11 ++ s13_d_6_12)))) ++ (((s13_d_6_13 ++ (s13_d_6_14 ++ s13_d_6_15)) ++ (s13_d_6_16 ++ (s13_d_6_17 ++ s13_d_6_18))) ++ ((s13_d_6_19 ++ (s13_d_6_20 ++ s13_d_6_21)) ++ ((s13_d_6_22 ++ s13_d_6_23) ++ (s13_d_6_24 ++ s13_d_6_25))))) ++ ((((s13_d_6_26 ++ (s13_d_6_27 ++ s13_d_6_28)) ++ (s13_d_6_29 ++ (s13_d_6_30 ++ s13_d_6_31))) ++ ((s13_d_6_32 ++ (s13_d_6_33 ++ s13_d_6_34)) ++ ((s13_d_6_35 ++ s13_d_6_36) ++ (s13_d_6_37 ++ s13_d_6_38)))) ++ (((s13_d_6_39 ++ (s13_d_6_40 ++ s13_d_6_41)) ++ ((s13_d_6_42 ++ s13_d_6_43) ++ (s13_d_6_44 ++ s13_d_6_45))) ++ ((s13_d_6_46 ++ (s13_d_6_47 ++ s13_d_6_48)) ++ ((s13_d_6_49 ++ s13_d_6_50) ++ (s13_d_6_51 ++ s13_d_6_52)))))) ++ (((((s13_d_6_53 ++ (s13_d_6_54 ++ s13_d_6_55)) ++ (s13_d_6_56 ++ (s13_d_6_57 ++ s13_d_6_58))) ++ ((s13_d_6_59 ++ (s13_d_6_60 ++ s13_d_6_61)) ++ ((s13_d_6_62 ++ s13_d_6_63) ++ (s13_d_6_64 ++ s13_d_6_65)))) ++ (((s13_d_6_66 ++ (s13_d_6_67 ++ s13_d_6_68)) ++ ((s13_d_6_69 ++ s13_d_6_70) ++ (s13_d_6_71 ++ s13_d_6_72))) ++ ((s13_d_6_73 ++ (s13_d_6_74 ++ s13_d_6_75)) ++ ((s13_d_6_76 ++ s13_d_6_77) ++ (s13_d_6_78 ++ s13_d_6_79))))) ++ ((((s13_d_6_80 ++ (s13_d_6_81 ++ s13_d_6_82)) ++ (s13_d_6_83 ++ (s13_d_6_84 ++ s13_d_6_85))) ++ ((s13_d_6_86 ++ (s13_d_6_87 ++ s13_d_6_88)) ++ ((s13_d_6_89 ++ s13_d_6_90) ++ (s13_d_6_91 ++ s13_d_6_92)))) ++ (((s13_d_6_93 ++ (s13_d_6_94 ++ s13_d_6_95)) ++ ((s13_d_6_96 ++ s13_d_6_97) ++ (s13_d_6_98 ++ s13_d_6_99))) ++ ((s13_d_6_100 ++ (s13_d_6_101 ++ s13_d_6_102)) ++ ((s13_d_6_103 ++ s13_d_6_104) ++ (s13_d_6_105 ++ s13_d_6_106)))))))
set_option maxRecDepth 16384 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2)) (LevelN_append s13_l_6_3 (LevelN_append s13_l_6_4 s13_l_6_5))) (LevelN_append (LevelN_append s13_l_6_6 (LevelN_append s13_l_6_7 s13_l_6_8)) (LevelN_append (LevelN_append s13_l_6_9 s13_l_6_10) (LevelN_append s13_l_6_11 s13_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_13 (LevelN_append s13_l_6_14 s13_l_6_15)) (LevelN_append s13_l_6_16 (LevelN_append s13_l_6_17 s13_l_6_18))) (LevelN_append (LevelN_append s13_l_6_19 (LevelN_append s13_l_6_20 s13_l_6_21)) (LevelN_append (LevelN_append s13_l_6_22 s13_l_6_23) (LevelN_append s13_l_6_24 s13_l_6_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_26 (LevelN_append s13_l_6_27 s13_l_6_28)) (LevelN_append s13_l_6_29 (LevelN_append s13_l_6_30 s13_l_6_31))) (LevelN_append (LevelN_append s13_l_6_32 (LevelN_append s13_l_6_33 s13_l_6_34)) (LevelN_append (LevelN_append s13_l_6_35 s13_l_6_36) (LevelN_append s13_l_6_37 s13_l_6_38)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_39 (LevelN_append s13_l_6_40 s13_l_6_41)) (LevelN_append (LevelN_append s13_l_6_42 s13_l_6_43) (LevelN_append s13_l_6_44 s13_l_6_45))) (LevelN_append (LevelN_append s13_l_6_46 (LevelN_append s13_l_6_47 s13_l_6_48)) (LevelN_append (LevelN_append s13_l_6_49 s13_l_6_50) (LevelN_append s13_l_6_51 s13_l_6_52)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_53 (LevelN_append s13_l_6_54 s13_l_6_55)) (LevelN_append s13_l_6_56 (LevelN_append s13_l_6_57 s13_l_6_58))) (LevelN_append (LevelN_append s13_l_6_59 (LevelN_append s13_l_6_60 s13_l_6_61)) (LevelN_append (LevelN_append s13_l_6_62 s13_l_6_63) (LevelN_append s13_l_6_64 s13_l_6_65)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_66 (LevelN_append s13_l_6_67 s13_l_6_68)) (LevelN_append (LevelN_append s13_l_6_69 s13_l_6_70) (LevelN_append s13_l_6_71 s13_l_6_72))) (LevelN_append (LevelN_append s13_l_6_73 (LevelN_append s13_l_6_74 s13_l_6_75)) (LevelN_append (LevelN_append s13_l_6_76 s13_l_6_77) (LevelN_append s13_l_6_78 s13_l_6_79))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_80 (LevelN_append s13_l_6_81 s13_l_6_82)) (LevelN_append s13_l_6_83 (LevelN_append s13_l_6_84 s13_l_6_85))) (LevelN_append (LevelN_append s13_l_6_86 (LevelN_append s13_l_6_87 s13_l_6_88)) (LevelN_append (LevelN_append s13_l_6_89 s13_l_6_90) (LevelN_append s13_l_6_91 s13_l_6_92)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_93 (LevelN_append s13_l_6_94 s13_l_6_95)) (LevelN_append (LevelN_append s13_l_6_96 s13_l_6_97) (LevelN_append s13_l_6_98 s13_l_6_99))) (LevelN_append (LevelN_append s13_l_6_100 (LevelN_append s13_l_6_101 s13_l_6_102)) (LevelN_append (LevelN_append s13_l_6_103 s13_l_6_104) (LevelN_append s13_l_6_105 s13_l_6_106)))))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 855 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w4,w3,w1,w8,w22,w59],[w274,w4,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 199 [148339503189315040,1085913787346856046,17650169898209214711,5196631152218207200,4549761300734145532,298367891683158067,16430332262031311908,4764318158832288803,1377560671815602658,2613253549186105924,10033501767132033675,10018453223928662818,17985423732969617708,4550914948587362609,17116884732187244580,15127744813560541279,2266423877353767263,153733182987207214]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w17,w2,w3,w1,w22,w59],[w41,w2,w4,w3,w1,w22,w59],[w2,w4,w99,w3,w1,w22,w59],[w2,w4,w1,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 215 [2432515536253361152,2890749944025718562,8881083047306530690,1153493173385988064,17317149916670272016,1155552985251700768,2531322080209670624,6201269014805946448,3699022069469892955,2086593084934718722,2454551059369382671,16279837618593837537,1264152756918339762,14092828883092229727,11813197677161853635,4362647232744507569,1779537467402662145,4256336975207381775,4256204777629804017,3902523]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w45,w2,w4,w3,w1,w22,w59],[w45,w2,w4,w1,w22,w59],[w2,w4,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 195 [23118537744732709,1306331083252769360,1274995218767570478,1635202159638346067,13526090576062629435,17670739225413924534,6919698823933786433,14317048931575084720,13526199448187920232,9293396306195558627,3941509952521538667,7549923807118932169,13143392873019078251,14121430461790769910,13527524359791705814,2585335498358661227,16150436695624662926,17663949747232825382,530093487180626]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w34,w2,w4,w3,w1,w59],[w2,w4,w3,w1,w22,w59,w44],[w55,w2,w4,w3,w1,w22,w59],[w4,w3,w443,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 201 [135533364567443522,4576547688664891650,1877963666016667685,16181961322005658383,3723257747663351953,17983597319988592537,4470104775048991425,94958493317128233,17087272721648781614,2516736843903021279,17083193444388492000,16162293240589538805,432022517712136756,16056142238554779117,18305162217331180286,1459694337512457226,4918850297807115332,853835267]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w275,w4,w3,w1,w22,w59],[w4,w3,w5,w1,w22,w59,w198],[w136,w4,w3,w5,w1,w22,w59],[w4,w3,w1,w11,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 201 [16155452074722833888,864132656318379029,1269453329051922913,2027202651375399193,797736832042278944,225489026849969857,2792267030684901890,2454780792763653665,9156381129868229617,1302140703538858760,4691820397816648162,2459284211718430243,4256501491605241345,1504237466758132657,4692227574094235231,4062095094557867831,8481]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := [[w4,w3,w444,w1,w22,w59],[w4,w3,w1,w22,w59,w279],[w45,w18,w4,w1,w22,w59],[w18,w4,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 244 [16437611158867034594,16214124159181923361,2595220305182204993,4774981379998090308,2748921053244941124,441922458181058086,1418937009100110614,9160604470952932273,17370224606690079019,14698762949505910276,12889936698865160721,17756292580476967923,7718631785276006293,3558883396739501115,13144656773706232081,12783105163396559206,5748271760708178678,7715065358040764257,11178545051932942368,12775337933169745952,2171262923439273140]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := [[w34,w18,w4,w3,w1,w59],[w18,w4,w3,w1,w22,w59,w44],[w55,w18,w4,w3,w1,w22,w59],[w4,w445,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 187 [2314306912591614274,16169594009592798736,17149992228227060003,12920274405454901729,12924380126090836666,6640882210863995943,6849513710960770751,1221284833013798140,1221076932433613040,2162331192306749260,17662919899218005068,5484826618883084304,1102312814873207792,14042307421348300017,76279728605032676,5251219448412769534,1446187772917596996,13661364254]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := [[w4,w3,w1,w22,w59,w446],[w0,w4,w51,w3,w1,w22,w59],[w151,w0,w4,w3,w1,w22,w59],[w0,w4,w99,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 247 [4336003033764794336,13996083464894661321,14163707891647766547,1224981487783394370,5918928386674217024,10611626598510540267,9304753610057384501,1808495486297973483,1297077449054560789,2387470761586860577,12835840721963458817,6426989740943956416,4260724456376377635,127596331825959445,6131005871612899845,5910132505489216817,12710665970087186460,12778213736718667861,73255309651]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := [[w45,w0,w4,w3,w1,w22,w59],[w0,w4,w3,w1,w89,w22,w59],[w0,w4,w3,w1,w22,w59,w198],[w245,w0,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 241 [441356209418031110,1306332377728689408,3538451695926007342,2189137991898115222,2441265886576842069,72832801342349506,10318944263484490817,1161964747530318020,1228374442189589528,6251192142192517665,2459000811020231691,2316752509918662688,7782790536647497408,1490604616349508242,1230521810311839764,2454780728336649231,2388028837324922619,10529732249370360705]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := [[w136,w0,w4,w3,w1,w22,w59],[w4,w13,w1,w22,w59],[w21,w4,w3,w1,w22,w59],[w21,w4,w1,w22,w59],[w4,w3,w1,w26,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 155 [9009270180487170,3220181439039083042,16303572375877788192,2455091493064625329,2507135399259942066,4256500894553718930,143554514855662513,11742340477289095752,17692424295431528503,9790874506885252916,17493194273055441538,7927041781733010647,3399270704728367147,2384289325227]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := [[w27,w4,w3,w1,w22,w59],[w27,w4,w3,w1,w59],[w4,w3,w1,w22,w59,w284],[w4,w3,w1,w22,w284],[w447,w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 136 [4939888333464815072,4775012354165589028,4918568827125371970,162767166496841218,2486321108761908190,14486687990213783448,115457042712420242,2470262363702953214,1006592451476988488,2917772648091954219,2530468508076204072,68183180304434]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := [[w19,w4,w99,w3,w1,w22,w59],[w45,w19,w4,w3,w1,w22,w59],[w4,w289,w3,w1,w22,w59],[w4,w51,w3,w1,w10,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 238 [12744994486634961755,1419015770539580164,6509303842364257627,3870206367355842907,12695416843443118115,8656622563617034485,5832695567921516407,6246738298635579007,6580025137939522294,4256436523800987232,13488029514149000545,7352986181376995681,10101123958067083187,7282170312185853542,5932456081387928350,10650828060931347538,16094089217673870851,2316421741160733360,18354422681042626592,9224498505911928924,10281963726872567787,16099515593074742573,11435556603604115648,28547]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := [[w4,w3,w1,w10,w22,w211,w59],[w151,w4,w3,w1,w10,w22,w59],[w148,w4,w3,w1,w10,w22,w59],[w4,w99,w3,w1,w10,w22,w59],[w4,w3,w1,w10,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 290 [1519122657107292706,144682338012504589,17455180453883277885,4409059366135675917,2485128078732607711,586031049905455327,1856046133900608156,802241971313570338,11249465006092275890,9742719278858788,288376078770962978,13897977104611409024,2888238343089433995,2470467536612807181,4493187261674806580,411441440236570157,6569907637657492272,15082938618960055503,6571126875256578768,8614102857004559673,12745058958531633191,15046762540005690137,10016542901154271442,1912655241871558832,1165603206637787315,2346108776622397616,57471339816]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_13 : List (List Nat) := [[w45,w4,w3,w1,w10,w22,w59],[w448,w4,w3,w1,w10,w22,w59],[w4,w3,w1,w449,w22,w59],[w292,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_13 : LevelN true s13_T 7 s13_d_7_13 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 171 [410621151173148770,14916027545759928422,7543767018664681327,17561248100870219134,7120420614905465869,15050811577356890430,13874232692550995448,10376575893094075596,14245686214195732428,3255289723454213244,14713731403041484045,4485938465240768569,3766192655117976033,18165617641209737956,1005706097665826705,9214450397093020365,16149505222220242832,47813337]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_14 : List (List Nat) := [[w4,w3,w1,w10,w89,w22,w59],[w4,w3,w1,w10,w22,w59,w198],[w245,w4,w3,w1,w10,w22,w59],[w136,w4,w3,w1,w10,w22,w59],[w6,w4,w99,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_14 : LevelN true s13_T 7 s13_d_7_14 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 292 [14954204770506687106,17910482424521886740,9226752110901538204,15050890043969538060,14070003951076901903,12817951328483947216,2490232298931358496,2469872691144958162,2459000797480447028,9367525166171365408,16203946511980951565,13258667707294812290,1872248066952825007,10354384470351999483,156819510743220772,1004905115578868256,2480935823697219406,1007876130230886912,2507146761156567678,5529490026841361173,3252200560504610339,2436201498681695067,3554771351049949232,5827409819065268571,14716780790746034286,17430535631508810812,950247]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_15 : List (List Nat) := [[w45,w6,w4,w3,w1,w22,w59],[w310,w4,w3,w1,w22,w59],[w4,w3,w1,w311,w59],[w4,w312,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_15 : LevelN true s13_T 7 s13_d_7_15 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 163 [441960518635250213,7351491221302447104,10112470574116119168,3538451715248035505,16121685167788438422,13527439315277434448,8310392910869700576,18303607317290606815,16094423468714849542,7927906928403971040,17766597940970381355,12673167500049779320,3766291324479816768,1459519515663545412,919480629321758]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_16 : List (List Nat) := [[w4,w312,w3,w1,w59],[w4,w3,w1,w22,w59,w149],[w17,w35,w3,w1,w22,w59],[w17,w4,w51,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_16 : LevelN true s13_T 7 s13_d_7_16 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 165 [16155595204198485472,11022860246099489073,17356759916286159097,11389032919785666963,1005667849981648921,3315334381426611295,7862200694208978972,707800881755125458,494427760060672030,642863500105414782,4936086749659589380,4936555621142122773,13260851309468445587,10370523452758223662,5588387555495118991,8036932156335817255,4]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_17 : List (List Nat) := [[w17,w4,w3,w1,w22,w211,w59],[w151,w17,w4,w3,w1,w22,w59],[w148,w17,w4,w3,w1,w22,w59],[w17,w4,w99,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_17 : LevelN true s13_T 7 s13_d_7_17 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 263 [801117514062934539,16078044321770643476,2356071108665356545,2486587809232591934,2450485003753103371,2904551220323503394,9570278611558402,17447510152791048736,2670928289107959837,13992887663430066754,2422667367149603625,37300382719246340,9261373502731059330,8149130817831034760,8831334878721242146,3023928701384861571,2158585074119564167,6580063840879620272,10787019800909820251,17302868481946087647,5550208646655138608,8656622195771273051,2158580905970322807,208]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_18 : List (List Nat) := [[w17,w4,w3,w1,w22,w59,w113],[w45,w17,w4,w3,w1,w22,w59],[w448,w17,w4,w3,w1,w22,w59],[w17,w4,w3,w1,w89,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_18 : LevelN true s13_T 7 s13_d_7_18 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 285 [8854322569891248311,250285231138907927,13691470044393969415,2933769199790210936,15525684138043638215,17302257405722115700,465640937358598008,16203781674761264624,459467548799402089,17681478560100352552,7041253890178072077,12927089109664762097,7406437759398649703,2190112215558731510,6998021456436590191,8197237418982666609,8991255752601532167,8732786968004884241,5582067456614866547,4621353960027458679,883910626289615040,901577876133388978,9860904613306704066,463674060581785464,2904014892200394764]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_19 : List (List Nat) := [[w17,w4,w3,w1,w22,w59,w198],[w245,w17,w4,w3,w1,w22,w59],[w136,w17,w4,w3,w1,w22,w59],[w64,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_19 : LevelN true s13_T 7 s13_d_7_19 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 282 [801117513526063627,144715530065646388,127193752019284491,50228066573550082,9224542046693493506,9764367079670565627,9849686844177519071,2490806948260382720,9510356960573861812,8056972686639739643,18208616401557032887,2449960533783396637,1287786299997495836,2315377746969173502,2671139446935658498,2579240094325137986,5112199719240381131,2310366558194682658,288610743035708482,1306570631341425122,17997118705554821665,11465622771405563064,17456481232377496598,4761494242315092509,5381618]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_20 : List (List Nat) := [[w4,w3,w1,w156,w22,w59],[w4,w3,w1,w22,w59,w158],[w41,w35,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_20 : LevelN true s13_T 7 s13_d_7_20 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 200 [283665455238112,1558098072458878972,4612110558516486721,10233073395073762528,4332990592196386611,3324183346445147971,2468575592677796897,10478753877600645667,3536224090378740289,3693701502336115167,3675930099131333107,3477663203467326276,1676487244419973664,3315847080208118239,10877110247432921132,11461964177850056239,1153271212681543174,267116911980800]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_21 : List (List Nat) := [[w45,w35,w4,w3,w1,w22,w59],[w35,w4,w3,w1,w23,w59],[w34,w35,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_21 : LevelN true s13_T 7 s13_d_7_21 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 161 [16074898609601442881,13835219812110045729,4675574455265735208,1950362383606821343,7026211289895605009,1641835573787308305,14059658667861110558,12836387050325527025,17448227004739428932,16343002906845389993,2441021374347473201,4629751269616000547,5704353365361454,4847072631249039424,8446315197236036]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_22 : List (List Nat) := [[w35,w4,w3,w1,w22,w59,w44],[w35,w4,w3,w1,w89,w59],[w136,w35,w4,w3,w1,w59],[w4,w328,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_22 : LevelN true s13_T 7 s13_d_7_22 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 203 [13399109657892864771,4848247677143986995,2162605296678066675,3395326858801054333,2604263878983606302,4905233818635480991,4630896961242603999,2387226540940063556,3603411884005360264,2158424755571646770,145208395198383140,2469171210376574690,2157863183243813442,3355056533527471330,2175574185595751198,17886117517811859424,1288612098100184093,1720393402891230997,530]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_23 : List (List Nat) := [[w4,w3,w1,w22,w36,w59,w113],[w45,w4,w3,w1,w22,w36,w59],[w329,w4,w3,w1,w22,w59],[w4,w68,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_23 : LevelN true s13_T 7 s13_d_7_23 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 254 [12754759367118623115,1386569107944182040,10016296630660205342,4218520529969170609,2385501531714684952,1969236597052486144,12760979574593946040,13056891968174515894,3536235119862942449,1275000719180260891,248254448814207409,2609238571694458974,12264183801959170846,4765426483730805242,3364842173857341953,4324900581726675691,1161968356019336492,1527790164305494868,1518243114796315948,17375646101454845228,2390689138616222749,43]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_24 : List (List Nat) := [[w4,w3,w1,w28,w22,w59],[w4,w3,w1,w22,w59,w172],[w37,w41,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_24 : LevelN true s13_T 7 s13_d_7_24 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 189 [2157418715311828960,1205960867996314868,726519843501318699,2674561897849684000,800219416774097888,12854713639632196063,18099882219332053794,3756278213516440546,12295726537777532848,1932319232573788639,2160100895565687587,1130878087398161301,190332824931443626,16101816854052012611,1535758737428916817,2157312887317942587,4617281348700463332,16145408354873717794,415771457317765137]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_25 : List (List Nat) := [[w45,w37,w4,w3,w1,w22,w59],[w37,w34,w4,w3,w1,w59],[w37,w4,w3,w1,w22,w59,w44],[w37,w4,w3,w1,w89,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_25 : LevelN true s13_T 7 s13_d_7_25 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 247 [17417061458511208987,2157280434078227408,2168559233475544549,12978799197794933531,12905939263560998683,7744838623548268449,3536226562940711275,18021723584783834907,2383162883585454378,17488363425302966961,1446849563749156125,16074435630422573088,11148039310725357393,12300243186963385008,3076656987618496991,7052543741350574507,440783688959401458,16089877334909261077,2613213867161060449,5899481511017259307,2534165580171062054,2891383564109621281,11763705813533659331,9549146197530423201,572722339]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_26 : List (List Nat) := [[w335,w4,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w450],[w45,w38,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_26 : LevelN true s13_T 7 s13_d_7_26 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 142 [1306681738138755040,1459769088394924578,162771564312518430,16299110974842211582,2612725656312602642,8511222757885879362,2157224642418451746,1243596056907948678,7358302422500970929,1612688000596140385,1396504085927432545,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_27 : List (List Nat) := [[w337,w4,w3,w1,w22,w59],[w4,w3,w1,w179,w22,w59],[w451,w4,w3,w1,w22,w59],[w41,w452,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_27 : LevelN true s13_T 7 s13_d_7_27 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 233 [5963821862500042274,235064746333266399,7089270690959544636,5715846133102862946,2536463107344184171,3704126882022892463,18428729864396603954,7052608557760173597,15683103987277769,16303931017540095490,289431193766462513,4910054047549244452,5035592024062026756,4918568638981751326,2514167701809938913,16135360014979985957,3612735465895131489,13923756504558522051,10655540156499185502,1017571720192]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_28 : List (List Nat) := [[w452,w4,w3,w1,w23,w59],[w34,w452,w4,w3,w1,w59],[w4,w51,w3,w1,w22,w59,w340],[w4,w3,w1,w22,w211,w59,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_28 : LevelN true s13_T 7 s13_d_7_28 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 199 [16157492842248413216,2585107830816136741,16293462701864760094,2314342097500713794,16082672247783824944,287683296152783969,3603444979753762307,12623079851367215922,3459890637946172212,5860083763717988331,4846772525271301809,2459000727528190530,4404891324015350563,2580760295385583648,11684504700272590146,164132844462109151,48365600]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_29 : List (List Nat) := [[w151,w4,w3,w1,w22,w59,w340],[w148,w4,w3,w1,w22,w59,w340],[w4,w3,w1,w22,w59,w340,w113],[w45,w4,w3,w1,w22,w59,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_29 : LevelN true s13_T 7 s13_d_7_29 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 260 [3036024462491394050,2459418532807450147,11284931399444996899,2421883996468789434,16358161272769887780,2161115394235122499,5860083143292367447,4849769719879515601,10029772221938782786,13308289739615970099,7430368434643776312,10048068099968276657,1779339223515203767,2159818458522165643,7544595291695100551,626036769797478585,3487478473697525858,12683825478474896162,3703704051492723811,7017161232313711507,1276118903121372731,27840411163]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_30 : List (List Nat) := [[w4,w344,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w340,w198],[w245,w4,w3,w1,w22,w59,w340],[w4,w3,w1,w346,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_30 : LevelN true s13_T 7 s13_d_7_30 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 192 [10616200735174508512,2159808425487836444,2708332013961016679,6021348024446559010,7785376592576000337,3756700494666427403,2450524596694033443,11791446576431498242,4612321820206448560,1842503462617592576,2464014027441811963,18303230042311902019,4905566664912028686,2613271150544683489,876885060]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_31 : List (List Nat) := [[w4,w3,w1,w346,w59],[w345,w4,w3,w1,w59],[w4,w181,w3,w1,w22,w59],[w4,w3,w1,w183,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_31 : LevelN true s13_T 7 s13_d_7_31 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 160 [97655547871899616,194265158425785470,8205468224400306750,5917830112455846647,16310671923264991776,5963821790564918706,14075017544310568879,2158680233966568707,17666561787428363239,17879433316113643293,2893642980799485981,10015935374828826592,9378781166504177964,9010315284917293,3007430699114272,11303383336084040]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_32 : List (List Nat) := [[w4,w3,w1,w453,w22,w59],[w349,w41,w4,w3,w1,w22,w59],[w349,w45,w4,w3,w1,w22,w59],[w349,w4,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_32 : LevelN true s13_T 7 s13_d_7_32 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 227 [4764316109094798818,2586231824197751266,4909455775245803028,4774981104583319092,10552646539171484228,16093916396815743733,5845112123189431921,4148714807706902549,5908890937397741824,1824855463445936898,6349502590882255163,10376454508542800233,4337567915809190690,3691029981714672444,11205483261024484412,2471106341926321019,7502416574499266034,16150717684166566880,701015488877764134,505536544]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_33 : List (List Nat) := [[w349,w34,w4,w3,w1,w59],[w349,w4,w3,w1,w22,w59,w44],[w4,w454,w1,w22,w59],[w455,w4,w3,w1,w22,w59],[w455,w4,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_33 : LevelN true s13_T 7 s13_d_7_33 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 145 [2416216591747418178,2342861151974580097,16085792305681800752,17334388570409941889,274160663162642602,4365054117230422302,1175404469285827296,16154747755610968862,1707484599461097503,11936002509719679925,4170389859790729699,250929666078400542,31655678]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_34 : List (List Nat) := [[w456,w4,w3,w1,w22,w59],[w41,w4,w3,w1,w22,w59],[w4,w3,w1,w350,w59],[w351,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_34 : LevelN true s13_T 7 s13_d_7_34 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 129 [4939887233936410080,16221473619643221028,8363212958744215041,4002944152128197202,4257342076818046944,3449846725014028789,338191409858355888,4775018333876661118,16155612754563957060,16149367584297599087,14030160969]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_35 : List (List Nat) := [[w351,w4,w3,w1,w59],[w4,w3,w1,w22,w59,w352],[w4,w184,w51,w3,w1,w22,w59],[w151,w4,w184,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_35 : LevelN true s13_T 7 s13_d_7_35 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 179 [16155595204198482400,10793178864131174717,10561468449804908892,215611588149371129,2973662043384158495,5974904515639500617,1161976073123064577,3765328912768374084,1254566950927930201,6142370106980765952,12831054414399714577,4698286217757728,795775672641456913,834032424106803473,49839431343608083]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_36 : List (List Nat) := [[w4,w184,w99,w3,w1,w22,w59],[w45,w4,w184,w3,w1,w22,w59],[w4,w184,w3,w1,w89,w22,w59],[w4,w184,w3,w1,w22,w59,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_36 : LevelN true s13_T 7 s13_d_7_36 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 248 [6125740309085533621,6129704014943948303,3842012346590631258,12754288543626757715,5860222245420273840,13137007122528144987,2159001397376898647,16578050054397388425,1952294727761534804,3918855015250046742,2189788549012152699,869207926720479761,11033239696036663564,4905030363891634192,13866038724154659315,13984118619530903808,4689666684564015910,3472478942482539019,12732013743924453552,12685233534303671568,18742348814608]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_37 : List (List Nat) := [[w245,w4,w184,w3,w1,w22,w59],[w136,w4,w184,w3,w1,w22,w59],[w15,w3,w1,w22,w59],[w42,w3,w1,w22,w59],[w45,w4,w1,w7,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_37 : LevelN true s13_T 7 s13_d_7_37 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 249 [1446974555042066433,2355682780295323904,3111903853176402683,1233899522306032658,12682922704904511995,57188566125378736,13339087099265092363,3220655422651022512,5526517949102628555,13050513289626853171,16148802778009746608,12754689045978685889,2158266220222226691,10511138580002374089,1301718271721070350,88686272369065474,3182389008053170558,2158246625693926918,16074391201854981706,4259949918583387809,4279458807196629900,9364028352119254113,2157621840454545723,16117376608955463338,4256239967020457377,189189214769937]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_38 : List (List Nat) := [[w4,w3,w1,w7,w22,w23,w59],[w4,w3,w1,w7,w23,w59],[w34,w4,w3,w1,w7,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_38 : LevelN true s13_T 7 s13_d_7_38 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 166 [1576309057659212512,4476474536936476672,12816980730223595183,1306362826308141312,1306362829761942708,1999879794117776196,13694255360192064700,410354704834486091,1491189506888453038,115437677292112715,5404321472696026288,1852304019673977727,12817133599180409675,1170392610090253258,16076126902104953872,2157753284203253393,16073649512556528042,72881]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_39 : List (List Nat) := [[w4,w3,w1,w7,w22,w59,w44],[w55,w4,w3,w1,w7,w22,w59],[w4,w3,w1,w357,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_39 : LevelN true s13_T 7 s13_d_7_39 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 183 [43594506967565024,17711709417901188544,10382417117185039133,13883522336311418352,10793293452816395066,13948065290702008799,4470880068581821845,873123054439476396,12398745240149438636,5489326905932730188,14609677519452938719,1337942945219786,5524847657687908524,4908503448099610540,4747108681852920836,2167432174440169540,2157756402988483603,3766192243240879131,13028]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_40 : List (List Nat) := [[w73,w4,w3,w1,w22,w59],[w4,w3,w1,w7,w22,w59,w198],[w136,w4,w3,w1,w7,w22,w59],[w457,w41,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_40 : LevelN true s13_T 7 s13_d_7_40 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 237 [1158467106988492329,7555303996458939312,1230629017730544656,10857073443613315387,1241605068144488806,2157621909162499569,13970074164852135627,2387231890740449554,12755249934012117356,124998108533698064,1806860599437422780,13960101192527909681,17418848121122963739,2387115043770625053,13586267099950555409,2157729039638114785,13932664871278330154,1273413969383735579,2373487028017828284,9132408650929489,23327881153357829,89]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_41 : List (List Nat) := [[w41,w361,w4,w3,w1,w22,w59],[w364,w41,w4,w3,w1,w22,w59],[w364,w4,w3,w1,w22,w59],[w41,w4,w3,w1,w22,w365,w59],[w366,w41,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_41 : LevelN true s13_T 7 s13_d_7_41 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 253 [17879994705784107008,1936679420890160157,12453102728343925,82489810859552775,15861099321646715584,1295943748565254623,8147390364727975417,5851745211392007665,4629775480371101205,2158154693950575682,16437718495383381037,2167432174467358257,3333195081754559507,2157630012985071395,14228937566275643165,1157555993648498434,1700087373491107671,6111911550732227905,2979508771616529909,1667019130094167452,1228174049005720031,6448343181066717963]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_42 : List (List Nat) := [[w41,w4,w3,w1,w367,w22,w59],[w4,w3,w1,w367,w22,w59],[w360,w41,w4,w3,w1,w22,w59],[w41,w4,w3,w1,w22,w59,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_42 : LevelN true s13_T 7 s13_d_7_42 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 204 [8161668314982483320,360658735177997809,8144484077799477527,307404217747853793,4630229411715875876,4630036735445581890,3766290348140397627,15371317916325897246,15122899254477848664,16092968366541759738,16111404825431071169,6438773445684059345,8617517935171819509,8320249126970007033,18239008181209541771,8074987602673121040,2159284091615146325,29982]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_43 : List (List Nat) := [[w4,w3,w1,w22,w59,w78],[w129,w41,w4,w3,w1,w22,w59],[w129,w4,w3,w1,w22,w59],[w41,w4,w3,w1,w369,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_43 : LevelN true s13_T 7 s13_d_7_43 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 243 [10058498996491040633,16108136437399638495,8727536870848144097,8422258618834745721,16095335065349199623,10920699096903677665,8105038831267996127,14537089606445920369,16275813210858069502,2373923975307599358,3843399578035548639,2158683402110418949,7374487525080031039,17974681247538659807,10832677066745288551,2157330196992221013,2159335150519800447,9193063252926222255,6260833503204935670,6426168644705283782,16127141736242607465,14381565829888699889,8589336076236050044,2193411884124675577,2159888823633557264,6156830885343686895,5]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_44 : List (List Nat) := [[w41,w4,w51,w3,w1,w22,w59],[w151,w41,w4,w3,w1,w22,w59],[w41,w4,w99,w3,w1,w22,w59],[w41,w4,w1,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_44 : LevelN true s13_T 7 s13_d_7_44 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 262 [4621344198427303602,10611626598543200592,2157506886464438581,1806242522549313500,5157057784570201,1229501458777456642,12851516407481958421,3860451373706645776,6175931616085478225,218659122847109583,4476007877350330709,2257805003337315189,1154432575790249224,6030666638344393045,8271161898636009297,10896760114410342283,8698904144300078903,1421089693047638193,2318774377800305424,1227209429846515479,12948149349283631472,3899891]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_45 : List (List Nat) := [[w45,w41,w4,w3,w1,w22,w59],[w45,w41,w4,w1,w22,w59],[w41,w4,w3,w1,w22,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_45 : LevelN true s13_T 7 s13_d_7_45 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 225 [23453684143066453,5700980923480167724,7549832949379694677,16275893815504212246,12948242808958564180,4268026734356354579,6129768726213438965,3310251713914863739,7313896333778028128,14199351676523578079,3823058609321670248,16111061547164710229,7982162664583741169,18087264699881051753,16135391424070205485,1359970471285542402,5919965167307972688,5918086258732517154,16155922720989337378,5426838916799061844,4274286981727737013,73956527396946655,6828936075620199920,89]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_46 : List (List Nat) := [[w41,w4,w3,w1,w23,w59],[w41,w34,w4,w3,w1,w22,w59],[w41,w34,w4,w3,w1,w59],[w41,w4,w3,w1,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_46 : LevelN true s13_T 7 s13_d_7_46 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 220 [8237730166689020384,2158752671381280703,10233887954616039359,5428164742572146763,16091927576613229279,3310673955286989314,3105025327784392081,2829404143448494629,16083551822854348587,12759012221025908705,1805943574087274771,12695069972810359020,17415751747135860992,15123036069085430061,17813283546056626871,4025969538349633053,1359825271325266400,3310429597434560271,18383113137057423378,13847992722405731825,17974775111307853313,5877535440461471261,16789585300651997401,1518541966970727921,1430572155929529]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_47 : List (List Nat) := [[w41,w55,w4,w3,w1,w22,w59],[w41,w4,w3,w1,w89,w22,w59],[w41,w4,w3,w1,w22,w59,w198],[w245,w41,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_47 : LevelN true s13_T 7 s13_d_7_47 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 237 [1376094624856961845,16135398260641940448,12820712262595431137,16146901139377744915,14196155184089924806,13889664819254013438,2462890052865297440,2964566215351262997,3170828892364354603,1241654364139020048,1081673066269123295,5900051060218995423,4688441492098912657,5995799504590550050,3194955627232372531,5859558670120038480,1807670641693496031,5855042840844899669,1667140011246223386,1233901618242851088,4476507322525631012,656984666926034425]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_48 : List (List Nat) := [[w136,w41,w4,w3,w1,w22,w59],[w4,w3,w1,w458,w59],[w4,w3,w459,w1,w22,w59],[w4,w3,w459,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_48 : LevelN true s13_T 7 s13_d_7_48 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 152 [17677317390825116242,5853295585851183661,6126498778487860725,4976983136710472209,6692876727351387427,12762275499288081205,10471363011747431772,16146444394672697312,2599777698901529111,2167429069245898820,4944393032620591328,2162872747216356404,135165387804326675]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_49 : List (List Nat) := [[w4,w3,w1,w22,w59,w209],[w4,w3,w1,w22,w209],[w4,w3,w460,w1,w22],[w20,w4,w3,w1,w22,w59,w198],[w136,w20,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_49 : LevelN true s13_T 7 s13_d_7_49 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 197 [4256248247935373280,77603191708651835,1085862487880959230,2512798762549784052,1418980357910290478,14319073657559008,2162256815100466142,12759015967659397937,2512886628979188032,3531387398586052892,12817538182384649923,797331820801732624,2387245211122139665,17369027088632033281,2382697827188876077,4693350374945399243,1382918596191121683,1202774122500788683,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_50 : List (List Nat) := [[w4,w51,w3,w1,w47,w22,w59],[w4,w3,w1,w47,w22,w59],[w461,w4,w51,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w290]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_50 : LevelN true s13_T 7 s13_d_7_50 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 294 [3665792144520005764,16955687439270358515,4688843230127895616,3766226645225320772,2175770969492348739,16971199381433817140,9289549868679991183,12918720697565384370,15861098896445846414,13840327133494165983,16074274238819991851,16436787201115552050,17636991095654579138,13777320376901292845,15757944075595262,16074523492569792747,4842569025750692418,9810602364694250207,16952746439178407602,5224316588221416116,4688586084557979713,1744075324170449220,3809779172525340817,3616445606092813123,3311011265396183440,3311061697436004724,3473282662702203780,3765911176587920095,4918813993574544451]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_51 : List (List Nat) := [[w244,w4,w3,w1,w22,w59],[w4,w51,w1,w22,w59,w113],[w45,w4,w51,w3,w1,w22,w59],[w45,w4,w51,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_51 : LevelN true s13_T 7 s13_d_7_51 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 238 [16086929629885236292,16725827155468241474,2166763713542168129,3333195081690832708,5705054617850355219,1815759057464794646,16361889994751480718,1346894125040102929,1957681845132767763,16959785298654675234,1785133080988791380,1592641351874580923,5861350327590974238,3594216741016908769,12932985435734597563,5971596371735810610,2167095852008338192,18136207766570189619,12911242964890759478,3545231427609236273,3698263654986306271,229986243817181491]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_52 : List (List Nat) := [[w4,w51,w3,w1,w23,w59],[w34,w4,w51,w3,w1,w59],[w4,w51,w3,w1,w22,w59,w44],[w210,w4,w51,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_52 : LevelN true s13_T 7 s13_d_7_52 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 257 [3364842108931409956,2535159538582205163,17362563989680096290,4157996000812904683,1556903254586573535,14136219998444727061,7290750846258982389,289607180181779435,3333424466381504996,3596157357735822403,16123781617989796894,1388308545549520178,12843897238273069918,16132788812051114798,17957035055931146034,4140265980782978093,3310516619408521518,2604263857752060773,12700202345765221049,1248696676992081726,4518310142469161781,4818828717888432899,3691054895926870832,136211021972780923]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_53 : List (List Nat) := [[w4,w51,w3,w1,w89,w59],[w136,w4,w51,w3,w1,w59],[w34,w4,w3,w1,w211,w59],[w86,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_53 : LevelN true s13_T 7 s13_d_7_53 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 271 [16365590561103839716,4273429249937118273,3333020095170753764,5971566484996961249,3688978283864736841,5971546825847149330,5913861979350774570,4765426547231426290,5995473367671778803,2599736081560711505,1446800149871411476,1297742626993345042,3320353721239720450,5971558782177648928,1230262449367756987,802224459153756895,2309010775347430352,2500098130048839970,445292669574003201,4405595836066652895,3324221532429009119,2571856039514460733,3108242479914816178,12854081528315900194,2171296]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_54 : List (List Nat) := [[w4,w3,w1,w22,w211,w59,w44],[w210,w4,w3,w1,w22,w211,w59],[w4,w3,w1,w22,w88],[w214,w4,w3,w1,w22,w59],[w214,w4,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_54 : LevelN true s13_T 7 s13_d_7_54 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 293 [4405596020957425789,12327783042615847737,803380095217259231,12332021999377526963,12336312517079513011,12333866612715447007,15135203250713013753,2453128325821571251,144714078500241586,277728624426027787,12685245089907437579,12902262286213909248,12831379186130137271,3637551870398418723,1374356702665879867,12953810416893563195,2452784088757647287,16116870839312389050,1288664041091277154,4476753018399695794,1418980929438162426,1230531708117393969,3313140611878560434,1234568641613003318,18019248628729618978,2387500053498074669,12817953666731490081,12831513048641518355,3844993314]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_55 : List (List Nat) := [[w4,w51,w3,w1,w22,w59],[w4,w3,w1,w385,w22,w59],[w4,w3,w1,w22,w59,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_55 : LevelN true s13_T 7 s13_d_7_55 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 204 [9404098840491197508,2878930615588299236,4747132949758215236,4918691935144717889,12870198261325906403,11717291045789110816,2585384086726051553,17343663580207849762,1234585669612582445,2441450373631783168,17477359587254479649,2450277273142714397,12831059551216460033,11601572812059513122,4693335832203960849,572698914]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_56 : List (List Nat) := [[w45,w151,w4,w3,w1,w22,w59],[w151,w34,w4,w3,w1,w59],[w151,w4,w3,w1,w22,w59,w44],[w210,w151,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_56 : LevelN true s13_T 7 s13_d_7_56 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 259 [6467769622696370715,1963769369031913778,1229958903057617442,1274819071960617395,1950361133551545105,156254969427532433,84197371248120322,1243628194850017586,1302280543146221844,17536475069097388482,231882650205021741,12367917752797323999,13947976465356335907,6459176386789229225,3509161617893536081,804651480400968243,2453055526119940107,811550705174231490,13835263323332981282,13416417560082711353,795783294643909424,2979]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_57 : List (List Nat) := [[w151,w4,w3,w1,w89,w59],[w4,w3,w1,w83,w22,w59],[w4,w3,w1,w22,w59,w216],[w45,w148,w4,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_57 : LevelN true s13_T 7 s13_d_7_57 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 294 [3107785302222185138,1302123798531809761,3648551302225632498,3310502935344005601,5843458053087773174,9817973083133677016,2379890105507175732,4256820500614091015,5150980177836584437,8277390109083529951,16086981047544464243,3312211905853211762,1006643681114207079,2513926910038112444,1387412240986219267,17528312884779749681,16395123491025942317,4847055188398043905,4194052071246480436,12046554763294334907,3687905151654768117,3545195417227594801,13523460528127815955,8277388645874471583,1239401886037258556,12563]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_58 : List (List Nat) := [[w148,w4,w3,w1,w23,w59],[w34,w148,w4,w3,w1,w59],[w148,w4,w3,w1,w22,w59,w44],[w210,w148,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_58 : LevelN true s13_T 7 s13_d_7_58 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 241 [13784115680653626148,11187703103896636231,12831488939000278515,15144235704381529380,12836581312451359533,4907923997293482770,4909682478021795636,3117644209610556420,17600139106292335844,4917964063832479533,16221457780841858115,16071855569680347445,3690826197508305778,3761727443727299707,15934822933768139487,8277393752630443474,3707363986257301853,9430316635177239107,8149025881499828993,14483055505994803,3690521980827644924,3371831]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_59 : List (List Nat) := [[w45,w4,w3,w1,w22,w59],[w4,w3,w1,w97,w22,w59],[w462,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_59 : LevelN true s13_T 7 s13_d_7_59 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 224 [16070588612508780069,2428584141509685890,7183550115306803739,12782195832836436270,16227367832253898579,3310457129196958001,1259660273136415560,17358480199455289619,12855575668487576508,4205007845143535365,2158857749427369395,14848236227441610669,4225227166885011205,18061736858109470643,12915341726660147245,12913001705698964919,289431172523514631,4946082775848731684,2198285707731264516,1289188455510984772,4747713517939006996,814]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_60 : List (List Nat) := [[w4,w99,w3,w1,w23,w59],[w34,w4,w99,w3,w1,w59],[w4,w99,w3,w1,w22,w44],[w245,w4,w99,w3,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_60 : LevelN true s13_T 7 s13_d_7_60 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 231 [6103702420182833955,11212619861222628955,11212559237093374387,65781273200329439,13381225500666207024,13381519727972928345,3312874592027077044,3547163716358478808,12912349216901382449,1081852379626811673,3783832095179518234,6562043944300109616,3679778656386751985,10391968570576634591,3311172340042914907,6354007017689537528,17849931236717591299,10640376139850909997,17535847266079840537,3738446436474546221,16713387211984315873,1382074029538013807,77028353518932451]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_61 : List (List Nat) := [[w4,w3,w1,w22,w23,w59,w113],[w4,w3,w1,w23,w59,w113],[w24,w4,w3,w1,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_61 : LevelN true s13_T 7 s13_d_7_61 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 222 [10028570522401447519,17366445420262886204,5412794875681771565,1674797268748918689,12799636106361442350,2643967102547784009,2388476664305328929,1234818289354481937,10583314507280894795,14463793519720638646,1490774081784822199,10583260190073637707,13022638507211967256,16112490894035360532,5404683561181346194,3311475837386789599,5425450090030386105,13207712102224147634,1286109683628739448,1157724241049897751,1161965588657860976,5116371850738471191,4980866106863089]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_62 : List (List Nat) := [[w34,w4,w3,w1,w59,w113],[w4,w3,w1,w22,w59,w113,w44],[w210,w4,w3,w1,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_62 : LevelN true s13_T 7 s13_d_7_62 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 213 [1198765729136294369,1949796554899526673,9310005527855019806,1238540414412198145,1158395573019402545,1477988903160844305,10032903999180027337,3691042612507872060,10583205244855050137,17334513532572151289,16110276823165262381,11640166737235326882,1155586000009395105,8698574518468057369,12039029600588075287,8102111455294956255,628123539373821969,8320175148832618247,13383059783451439159,16100565531067545399,486818]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_63 : List (List Nat) := [[w141,w4,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w113,w198],[w4,w3,w1,w220,w22,w59],[w4,w3,w1,w220,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_63 : LevelN true s13_T 7 s13_d_7_63 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 258 [8205847860276654636,8116295007308029456,4695882989097856498,544121014104060140,17837593709920325947,3209918724852281373,4256943657958053771,1704944458100838715,7651041421854745311,13919269590400642551,14462021718003279358,3320053293074452787,8805296892596163354,3680023921018736915,16232118890465014241,9530747264159719041,2599777780839433348,16086932503756280548,16088145256125580210,2613270738634035090,10341303886887007300,9831884878243929984,12770858417052652467,17704458599133352883,8803960071625403181,224214688479]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_64 : List (List Nat) := [[w297,w4,w3,w1,w59],[w398,w45,w4,w3,w1,w22,w59],[w45,w4,w163,w3,w1,w22,w59],[w401,w45,w4,w3,w1,w22,w59],[w45,w298,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_64 : LevelN true s13_T 7 s13_d_7_64 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 273 [12889040634755355362,17454581206977948455,4297163149339652632,17916128151207547825,2158729199633488429,1274995219207419639,2474335666995142549,14231982189572912725,10760713297893701299,13527629304061177333,17467428859832098661,3314001571768982517,10028403861950226411,7580084969433683558,1289775180225926806,4818682498511870747,17722441679574085118,2693929790627246566,16076550078175598182,3212839144382378946,7351376262212157542,2191333622987566672,6642235875244664405,14042061107822915855,3705148835643926631,7550499040018503345,10112466910497059249,10980303161258734955,13911544187417653961,18069250516842628035,3302644141505581]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_65 : List (List Nat) := [[w406,w45,w4,w3,w1,w22,w59],[w45,w4,w3,w1,w63,w22,w59],[w4,w3,w1,w63,w22,w59],[w129,w45,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_65 : LevelN true s13_T 7 s13_d_7_65 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 253 [17755120670920314198,13120797447151873069,7048941652824370673,16097366314014285305,7454876901396865746,3311643151826244894,17751723836255987371,7379976881492536621,6714291806004915696,14510375849800684255,206976062584163432,3725499296276033015,12440963069996110764,3312347907611184204,16112422474671644557,4256266896633699282,3313755283124900575,17090583231878868957,11753814910451970146,17756478828976610806,5700980923479918877,448882547591359990,12415533765622579935,16108663361063018316,17739166499175623409,17717969508424957485,16347974830315171373,16080914867588095816,12410592299837705186,7696056789110749888,17721152115529114886,16275891481568421933,8643926487413515860,10585145972564357599,16093963276599141877,5849525227762]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_66 : List (List Nat) := [[w45,w4,w3,w52,w1,w22,w59],[w244,w45,w4,w3,w1,w22,w59],[w45,w4,w3,w1,w22,w164,w59],[w229,w45,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_66 : LevelN true s13_T 7 s13_d_7_66 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 256 [17737477665709842438,3314617299874350804,4496690239914052399,16097384695134926355,4682462539771934978,5705482067310284663,1419678650376066587,17755145623069686582,1590363412383104813,1231200079048216972,1406771449111522803,16074806319403314677,1247809019121310450,3310763519465820435,816509287868343787,1445956891442339605,1984991991879349937,1526143396926584347,1239388411045565211,3310622599543648691,1274829975219003343,1385879095718391290,1953435436262824769,278971608583102348,12889057015910588849,1203970927284662879,13164322993617576475,17416283095610039798,1951188797583077437]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_67 : List (List Nat) := [[w45,w4,w3,w1,w242,w22,w59],[w4,w3,w1,w242,w22,w59],[w45,w4,w3,w39,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_67 : LevelN true s13_T 7 s13_d_7_67 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 188 [7867213588271476216,1518910584777551349,5842682863145845727,1373933319503417681,3320085577274058014,4918467690090402067,2166762794626597440,296696701116490820,8087886467455532532,4910124483401888836,4463068412377187395,1874587153623544192,6995798046936555520,6997190702651874838,1477988892293337873,1231306998986039089,4406]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_68 : List (List Nat) := [[w45,w4,w3,w1,w22,w23,w59],[w45,w4,w3,w1,w23,w59],[w45,w24,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_68 : LevelN true s13_T 7 s13_d_7_68 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 250 [4973414546152824834,17605170942298505951,2457786986127519805,7715194193315176987,1985068951758036843,1431893312934970335,1953195742681492208,1242414835257176907,1951801447177458097,4463369681768682463,13048018402532244033,13236953534181538321,434075332574683569,15194870327573856991,17656009524541009399,10465790634149773629,7579359484774256203,1953349743141969710,11216247816978513398,5449406081994192054,1431945786330004981,17993210597029296574,11182787470114627901,4465800626260874207,2584962497612061458,6062934831770218931,3602914893602479899,1973052811797095939,2584874532776030646,11651718430917243158,7740415837931512799,1612677555235795814,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_69 : List (List Nat) := [[w45,w34,w4,w3,w1,w22,w59],[w45,w34,w4,w3,w1,w59],[w45,w4,w3,w1,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_69 : LevelN true s13_T 7 s13_d_7_69 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 245 [1554372928877753409,17299205787764794335,3311343149877509677,4905178864427381439,1238790275069993233,17731159027350692123,16226780631538988317,1431883083084075825,1230345899494732131,4466765849364919315,7546676127107112930,16070588638818070624,2157491262413732050,3531734639727150815,16082703854241518353,1598568904961102722,7185526148722767345,13847992722413723121,4463405739429204785,3710122300253615651,43186815114600336,5877479434184473267,7595246415207708889,8878762251989194380,1521903174011271097,7161061919413892025,1952233024686371707,418225]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_70 : List (List Nat) := [[w45,w4,w3,w1,w22,w44],[w45,w210,w4,w3,w1,w22,w59],[w45,w55,w4,w3,w1,w22],[w45,w4,w3,w1,w89,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_70 : LevelN true s13_T 7 s13_d_7_70 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 263 [436422262056312937,17500822869506642655,454931705764903174,17710058058899233049,17727889928977835540,11286547729118282557,14509530571055366879,11031940287870479861,2584856445516463601,1043466487779811168,469286894041510879,27023304564630448,3460567587789275958,6202495993400986379,10609902061464044255,9430391840804115995,3919088489084427877,12889156668326656379,17321745543834132588,3722841239219846445,1043448841907698486,4558470975023579871,14283838219027958893,16153836831142190580,3896244772439499574,1996532993630614495,17401678018915464467,1315119197057041213,18138477158570269617,17306755991957004646,15221591563947604449,4266265539297]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_71 : List (List Nat) := [[w45,w4,w3,w1,w22,w59,w198],[w45,w245,w4,w3,w1,w22,w59],[w45,w245,w4,w3,w1,w22],[w4,w3,w1,w424,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_71 : LevelN true s13_T 7 s13_d_7_71 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 268 [13100458877889173186,1459466670121818944,1960955568539704098,1288892829989073691,3580840236964589851,12800428476376120113,1382534382993154482,2500242143736684539,1232316251776291905,13516177362568747546,11038782150258268435,1234315136451423763,16091697624188641211,17234696438472990162,13496758341423993362,1688774668506083809,1590860757200985950,2845374223085550353,13601744763340624076,16214947705425827639,18027372406912400179,8625290779408462653,8105128309306310963,51581744]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_72 : List (List Nat) := [[w4,w463,w3,w1,w22,w59],[w448,w4,w3,w1,w23,w59],[w34,w448,w4,w3,w1,w59],[w415,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_72 : LevelN true s13_T 7 s13_d_7_72 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 212 [16437718493385983044,11818611196943408689,4747132949489779780,4920820392292271124,11169219211286168035,2248386495822666514,12227856397795105691,14757298382892022195,12942108631023536807,12797876964642867988,4159552616880454073,13394058309141117363,16073380158782860825,14731803456944803907,2296886627493885900,16073649522790765632,4904776266005158403,1446919926009688545]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_73 : List (List Nat) := [[w34,w4,w3,w1,w22,w59],[w34,w4,w3,w1,w59],[w4,w3,w1,w22,w59,w416],[w32,w3,w1,w22,w59],[w33,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_73 : LevelN true s13_T 7 s13_d_7_73 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 168 [2162855113709077984,4918053801828824132,16153076919327539521,1446814379671766084,3310495234251817648,3545248886110945608,11546652274845287391,3765928704617734161,13842976471737578562,730077919911747617,14567774987756953388,16080949858167438834,4463834699568972099,2499585617405588020,720925523116532402,582101886]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_74 : List (List Nat) := [[w4,w74,w3,w1,w22,w59],[w34,w4,w3,w1,w23,w59],[w34,w4,w3,w23,w59],[w4,w3,w1,w22,w23,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_74 : LevelN true s13_T 7 s13_d_7_74 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 259 [16943985595751918370,17316941600318697138,3108627321188221741,4917360375339483648,6891034187127602677,5409423671059403231,2382707527739694869,17415060928547721771,17362605829090599997,4158076165359879345,13537991147905369055,30381829317213682,1373926782683832107,46229997183177695,3653613310293717808,2540944983848132612,12691181889779343392,3108349143883649570,16108815407689453058,3313165768121581745,6058431826907281895,13691384860901713,16089596389960462384,4464240078184381507,12356534541671251940,2861961370276854443,9433203371]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_75 : List (List Nat) := [[w4,w3,w1,w89,w23,w59],[w245,w4,w3,w1,w23,w59],[w188,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_75 : LevelN true s13_T 7 s13_d_7_75 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 236 [698692094367154706,12836177988722754594,1359824042893388578,12971842408266970131,11182766776448316089,4465794300096936369,11212613166536104725,3110618597147914931,4818642832598385307,13784005849556208411,18095777912252469176,12838392695176769458,2462083692573471535,11764600012506012209,12752824368697127931,12257138817537548815,12143213451845883,12896954398957744898,2161643363607182127,4466069117085923659,11796121438458622833,2531756615015547871,690]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_76 : List (List Nat) := [[w32,w4,w3,w1,w23,w59],[w32,w3,w1,w23,w59],[w33,w3,w1,w23,w59],[w4,w74,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_76 : LevelN true s13_T 7 s13_d_7_76 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 193 [2683567182086021152,11178536068219807968,9816628256571424,11618715061146869792,3324874642717417482,6043556182250312671,16071702560915972135,11723470920938812849,4463835451089130207,16081123457306209044,16153143038538623571,4465199044766081717,2500108151038151361,12849415289030372130,3364799297210215214,17669868000653943338,16112563027893570544,13439090889104161875,2645604056639163225,10583260476491309611,6070274730845527896,4463835703003707947,723694325]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_77 : List (List Nat) := [[w235,w4,w3,w1,w23,w59],[w4,w3,w1,w23,w59,w44],[w55,w4,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_77 : LevelN true s13_T 7 s13_d_7_77 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 171 [13784112382115597090,11174192305014524695,1340748099842465611,3108084842665682098,1359888398331555282,12775342916441418520,7196595944521856180,6043705364919270001,6043549232454106633,9430426664568535742,161565622476025341,7196530369248878491,4466429396994880692,11186389811055315814,16116895856079903488,12777802404158093411,10232912328907808554,7196641820468165043,12227891582169291530,17359603182990306272,2726789642392125,60877235]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_78 : List (List Nat) := [[w4,w3,w1,w71,w23,w59],[w188,w4,w3,w1,w23,w59],[w4,w392,w3,w1,w22,w59],[w4,w3,w1,w23,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_78 : LevelN true s13_T 7 s13_d_7_78 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 205 [11178510559921053890,4463828452996297248,878935450611032741,13381052735529071071,17490208223175226553,17359603236664964413,11174906193002046013,11202209265771322160,3110630694308723123,16114478679357252251,12254218327761332243,2171502147464301562,2462114067052999419,16081228067493323442,12297556735668763154,3149210152145724383,12878777589010659995,2171879886340955689,5926162916481381697,10583200815895535671,149207988868210525,13380953305088273262,12817291821100576244,142114]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_79 : List (List Nat) := [[w4,w3,w1,w22,w59,w419],[w4,w362,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w199]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_79 : LevelN true s13_T 7 s13_d_7_79 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 202 [4466069117084946400,118540408592180082,4837502763898438398,2166251280997023778,4866635556627122632,1301826170183024964,1883594333598253378,4702058470189424446,13344519138386723297,13914106610290070576,3615884945558891654,1387412258093543984,1270646159046807857,7196527028936630068,4842569373609631294,4914043204249076532,4]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_80 : List (List Nat) := [[w425,w4,w3,w1,w22,w59],[w34,w4,w3,w1,w22,w59,w44],[w34,w4,w3,w1,w89,w59],[w34,w4,w3,w1,w59,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_80 : LevelN true s13_T 7 s13_d_7_80 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 244 [1460314462069457988,2180278910492494404,13782209006223102435,14059678583906059336,4495682263987534133,12917241459042974515,7124612344488788663,16077679007155221310,3666110682656414961,4805468204626619952,9431663704694190659,16430262031384580836,4749078869254095873,4918459787840602180,2827684440117100865,4908418110613569012,4842533025554252611,3606018543119835875,16073540733147165234,1347159249109850898,307426758974516785]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_81 : List (List Nat) := [[w245,w34,w4,w3,w1,w59],[w136,w34,w4,w3,w1,w59],[w464,w34,w4,w3,w1,w59],[w34,w422,w4,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_81 : LevelN true s13_T 7 s13_d_7_81 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 208 [5206231805350380004,5133527707082309956,13250773453621261279,16221457780841860674,3545038801832398391,17830840760135007729,230412823275145021,4463420397869801956,14637018971036066518,3310650617555004594,4630228312192528833,5269738247294304580,289044281099043652,5035057437734875876,17528999318801957600,16105190129957644093,9423568881502260083,233607944420229171,7681]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_82 : List (List Nat) := [[w364,w34,w4,w3,w1,w59],[w34,w4,w3,w372,w1,w59],[w212,w34,w4,w3,w1,w59],[w34,w4,w362,w3,w1,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_82 : LevelN true s13_T 7 s13_d_7_82 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 214 [3311343388552594404,15509820003203604419,4485935210510103012,2175775310865125135,4702905987520083425,1159745160008650260,4915746272733659153,1229550997158698516,2266400439314223839,17514807080127815454,4901042630618196029,1670259597978910200,9098190727917236959,16365660899786404929,4747147233463590417,1245038447334539540,1157724274820374292,4918926688823920670,16073649504816009473,17522977366060441379,51075133]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_83 : List (List Nat) := [[w465,w34,w4,w3,w1,w59],[w34,w4,w3,w1,w59,w199],[w425,w34,w4,w3,w1,w59],[w34,w4,w3,w1,w200,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_83 : LevelN true s13_T 7 s13_d_7_83 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 227 [1460314463680070628,4847059838157709124,16443849177973016622,2177456464659488273,5207251004643619892,9712131418890650676,3310439310804968203,16082656845810970882,136067029033623331,5206232011558105779,16088896313080693060,3739267487426168179,4747777047468605921,16074494180484658227,4914346605193409667,230751811182203267,1234794562189460355,9817270460498514227,221011814687194611,12123111729271356915,4473651]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_84 : List (List Nat) := [[w34,w4,w3,w1,w59,w44],[w34,w55,w4,w3,w1,w59],[w4,w1,w466,w22,w59],[w467,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_84 : LevelN true s13_T 7 s13_d_7_84 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 137 [397406600192537056,17525339994616120287,17596320705803429949,17513089417535797309,16074259607339395117,16129710220180927027,16131645373530709635,4827862099946377363,3472308512266339123,10655289330764210238,3692373226857300737,12768233877374435331,5941426721871966483,12673185681283167282,8887773730094871344,507109427]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_85 : List (List Nat) := [[w467,w4,w1,w22,w59],[w4,w3,w1,w468,w59],[w469,w4,w3,w1,w22,w59],[w469,w4,w3,w1,w59],[w390,w4,w3,w1,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_85 : LevelN true s13_T 7 s13_d_7_85 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 136 [18303609079641814496,12912421577383076614,4926377457098962871,4918568822829761556,16232121034223320579,4746851474787835393,12771610633111994689,2164362648560459799,562950610018286259,16138699774188456222,14092853108455371827,180853234604125699,0]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_86 : List (List Nat) := [[w470,w4,w3,w1,w22,w59,w44],[w4,w190,w3,w1,w22,w59,w44],[w4,w190,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w44,w262],[w129,w4,w3,w1,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_86 : LevelN true s13_T 7 s13_d_7_86 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 267 [264493271663962377,272815882707675502,563108293875665198,11050590704901249883,554949544617457584,3359036468853145691,13805020763303261151,13356489288282529685,6582386423978598293,5787804185870935387,6581423655622106203,400077051267496223,2685559020625363679,17709588619124360485,16110190996852962619,4464575343576962210,10789925280181777718,14463509857304125275,546025823110678707,1808557255766378761,10923454774001262489,10478238032013949356,4231575913353526769,12817131803739290027,3312847763067689375,17983906488869117790,10824751307770404381,13348099307664398742,17047979432393139167,7033374457337]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_87 : List (List Nat) := [[w248,w4,w3,w1,w22,w59,w44],[w4,w3,w1,w22,w59,w44,w198],[w245,w4,w3,w1,w22,w59,w44],[w4,w3,w1,w171,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_87 : LevelN true s13_T 7 s13_d_7_87 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 228 [13453100338862686300,16211155131167707962,16815539670191230156,10655403576461049330,17976523168036568571,3947261672470157632,5861769901054371522,3678089847893633841,2603982519978885891,3076011541283418795,736965261579715074,12330860307441466019,18099881414031000386,4964087411729045907,563019992185061955,3515073266148842995,10655361953298594140,4463920108629384981,12336204071403992004,14065925712556667698,0]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_88 : List (List Nat) := [[w4,w3,w1,w171,w22,w59],[w4,w3,w1,w22,w59,w44,w427],[w425,w4,w3,w1,w22,w59,w44],[w326,w4,w3,w1,w22,w59,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_88 : LevelN true s13_T 7 s13_d_7_88 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 210 [16430296941295731169,4702114535691924609,16430392856501371198,280382286645706225,14009691581284885508,12326233294000450598,11149427879620250288,12962216456249139115,12874423444442790329,4558733176057412282,16404987510562751299,18123605486294416881,3739181698363506616,11808318600411758515,12347932831713590064,3688452130659859209,14640273077039790580,6382690666834537145,12955474308028535775,16110267237011239740,213692579]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_89 : List (List Nat) := [[w4,w394,w3,w1,w22,w59],[w4,w3,w1,w395,w59],[w4,w3,w1,w423,w22,w59],[w4,w3,w1,w423,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_89 : LevelN true s13_T 7 s13_d_7_89 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 103 [8310392910869774304,6293591226206474367,11387347457153838583,3108093984690771436,16184691580293275547,1460308663295746743,18303158043121214484,4914628015921841157,4463405954396839988,224218972579]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_90 : List (List Nat) := [[w4,w3,w1,w22,w59,w44],[w210,w4,w3,w1,w22,w59,w198],[w210,w245,w4,w3,w1,w22,w59],[w4,w186,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_90 : LevelN true s13_T 7 s13_d_7_90 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 221 [1043484551070928864,11013862817755661023,4839878928749534721,1228111292699509419,219326396781773621,49572787947440900,3678089643832685369,12968963988158197808,2284165017093997058,18105651563001557905,4250044151937826867,4485500840155426819,6193863604070975013,13128932115327612102,15408205082336304695,1706921649507676264,13785731624184329141,5995231950495101796,7472343960605320159,739]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_91 : List (List Nat) := [[w4,w3,w471,w1,w22,w59],[w304,w4,w3,w1,w22,w59],[w4,w3,w1,w22,w48,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_91 : LevelN true s13_T 7 s13_d_7_91 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 234 [16437716711983301089,4747150335255256625,2179817305343779102,2176439992170332736,1460328467372520164,1302736643150516496,16249287875916600386,3751861670135259009,1459520519343782011,1176529205170738241,13913893125827834644,9386028567751608448,875950962967453176,1523024888317086768,17651346303060467521,5349696999042001469,4465232698223567583,17585454000918249939,12913021035631355709,95665254171881671,13005045526882934596,38486136271671]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_92 : List (List Nat) := [[w245,w4,w3,w1,w22,w59],[w4,w306,w3,w1,w22,w59],[w201,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_92 : LevelN true s13_T 7 s13_d_7_92 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 203 [1460314462069457988,1302141604982989828,16437596731562295938,16437633157337202193,17461038509933666867,2464087894803739176,2598633294763339826,1247867718399639838,1309176483026244066,3472876887602172643,2856371991054856736,3472330503602844450,12856693652715484211,16094772087950093856,12838394621187896866,215595495970]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_93 : List (List Nat) := [[w4,w282,w3,w1,w22,w59],[w4,w3,w1,w143,w22,w59],[w4,w90,w1,w22,w59],[w4,w77,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_93 : LevelN true s13_T 7 s13_d_7_93 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 293 [17924593565135077665,11763706383893536269,1459194939854570552,4917387707678999058,3549295284605502481,13329266806872949674,2932157816538795519,10354699700291141883,9961392928089644979,16114340441613249041,8349479897183559219,4916518651688116036,11718424071832797354,12831488936940667691,3327335349773983523,12836298061071987323,4463386853889479442,16078450046218515303,2502859146351741347,16221387849913754101,11808162392165561058,11808317474082536954,4274219597783253260,17684542760807167283,1288646470545809965,2500081735693964083,1301883029416263153,33]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_94 : List (List Nat) := [[w4,w77,w1,w22,w59],[w4,w3,w1,w65,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_94 : LevelN true s13_T 7 s13_d_7_94 := levelStep_fast (nl := 855) (nx := s13_x_6) (decHints s13_P 134 [4103599762276236786,4463955304919408114,12961108205440851962,2500117348584989234,2500403480251284979,1007877002322125491,2363019821974336110,2462099228524154034,12839190524758536907,17387058903298018251,3311008538387503933,2459945590544081573,4139897888907078435,3612497268403124147,3515912400279270367,10656854580]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_7 : List (List Nat) := ((((((s13_d_7_0 ++ s13_d_7_1) ++ (s13_d_7_2 ++ (s13_d_7_3 ++ s13_d_7_4))) ++ ((s13_d_7_5 ++ (s13_d_7_6 ++ s13_d_7_7)) ++ (s13_d_7_8 ++ (s13_d_7_9 ++ s13_d_7_10)))) ++ (((s13_d_7_11 ++ (s13_d_7_12 ++ s13_d_7_13)) ++ (s13_d_7_14 ++ (s13_d_7_15 ++ s13_d_7_16))) ++ ((s13_d_7_17 ++ (s13_d_7_18 ++ s13_d_7_19)) ++ (s13_d_7_20 ++ (s13_d_7_21 ++ s13_d_7_22))))) ++ ((((s13_d_7_23 ++ (s13_d_7_24 ++ s13_d_7_25)) ++ (s13_d_7_26 ++ (s13_d_7_27 ++ s13_d_7_28))) ++ ((s13_d_7_29 ++ (s13_d_7_30 ++ s13_d_7_31)) ++ (s13_d_7_32 ++ (s13_d_7_33 ++ s13_d_7_34)))) ++ (((s13_d_7_35 ++ (s13_d_7_36 ++ s13_d_7_37)) ++ (s13_d_7_38 ++ (s13_d_7_39 ++ s13_d_7_40))) ++ ((s13_d_7_41 ++ (s13_d_7_42 ++ s13_d_7_43)) ++ (s13_d_7_44 ++ (s13_d_7_45 ++ s13_d_7_46)))))) ++ (((((s13_d_7_47 ++ (s13_d_7_48 ++ s13_d_7_49)) ++ (s13_d_7_50 ++ (s13_d_7_51 ++ s13_d_7_52))) ++ ((s13_d_7_53 ++ (s13_d_7_54 ++ s13_d_7_55)) ++ (s13_d_7_56 ++ (s13_d_7_57 ++ s13_d_7_58)))) ++ (((s13_d_7_59 ++ (s13_d_7_60 ++ s13_d_7_61)) ++ (s13_d_7_62 ++ (s13_d_7_63 ++ s13_d_7_64))) ++ ((s13_d_7_65 ++ (s13_d_7_66 ++ s13_d_7_67)) ++ (s13_d_7_68 ++ (s13_d_7_69 ++ s13_d_7_70))))) ++ ((((s13_d_7_71 ++ (s13_d_7_72 ++ s13_d_7_73)) ++ (s13_d_7_74 ++ (s13_d_7_75 ++ s13_d_7_76))) ++ ((s13_d_7_77 ++ (s13_d_7_78 ++ s13_d_7_79)) ++ (s13_d_7_80 ++ (s13_d_7_81 ++ s13_d_7_82)))) ++ (((s13_d_7_83 ++ (s13_d_7_84 ++ s13_d_7_85)) ++ (s13_d_7_86 ++ (s13_d_7_87 ++ s13_d_7_88))) ++ ((s13_d_7_89 ++ (s13_d_7_90 ++ s13_d_7_91)) ++ (s13_d_7_92 ++ (s13_d_7_93 ++ s13_d_7_94)))))))
set_option maxRecDepth 16384 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) (LevelN_append s13_l_7_2 (LevelN_append s13_l_7_3 s13_l_7_4))) (LevelN_append (LevelN_append s13_l_7_5 (LevelN_append s13_l_7_6 s13_l_7_7)) (LevelN_append s13_l_7_8 (LevelN_append s13_l_7_9 s13_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_11 (LevelN_append s13_l_7_12 s13_l_7_13)) (LevelN_append s13_l_7_14 (LevelN_append s13_l_7_15 s13_l_7_16))) (LevelN_append (LevelN_append s13_l_7_17 (LevelN_append s13_l_7_18 s13_l_7_19)) (LevelN_append s13_l_7_20 (LevelN_append s13_l_7_21 s13_l_7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_23 (LevelN_append s13_l_7_24 s13_l_7_25)) (LevelN_append s13_l_7_26 (LevelN_append s13_l_7_27 s13_l_7_28))) (LevelN_append (LevelN_append s13_l_7_29 (LevelN_append s13_l_7_30 s13_l_7_31)) (LevelN_append s13_l_7_32 (LevelN_append s13_l_7_33 s13_l_7_34)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_35 (LevelN_append s13_l_7_36 s13_l_7_37)) (LevelN_append s13_l_7_38 (LevelN_append s13_l_7_39 s13_l_7_40))) (LevelN_append (LevelN_append s13_l_7_41 (LevelN_append s13_l_7_42 s13_l_7_43)) (LevelN_append s13_l_7_44 (LevelN_append s13_l_7_45 s13_l_7_46)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_47 (LevelN_append s13_l_7_48 s13_l_7_49)) (LevelN_append s13_l_7_50 (LevelN_append s13_l_7_51 s13_l_7_52))) (LevelN_append (LevelN_append s13_l_7_53 (LevelN_append s13_l_7_54 s13_l_7_55)) (LevelN_append s13_l_7_56 (LevelN_append s13_l_7_57 s13_l_7_58)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_59 (LevelN_append s13_l_7_60 s13_l_7_61)) (LevelN_append s13_l_7_62 (LevelN_append s13_l_7_63 s13_l_7_64))) (LevelN_append (LevelN_append s13_l_7_65 (LevelN_append s13_l_7_66 s13_l_7_67)) (LevelN_append s13_l_7_68 (LevelN_append s13_l_7_69 s13_l_7_70))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_71 (LevelN_append s13_l_7_72 s13_l_7_73)) (LevelN_append s13_l_7_74 (LevelN_append s13_l_7_75 s13_l_7_76))) (LevelN_append (LevelN_append s13_l_7_77 (LevelN_append s13_l_7_78 s13_l_7_79)) (LevelN_append s13_l_7_80 (LevelN_append s13_l_7_81 s13_l_7_82)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_83 (LevelN_append s13_l_7_84 s13_l_7_85)) (LevelN_append s13_l_7_86 (LevelN_append s13_l_7_87 s13_l_7_88))) (LevelN_append (LevelN_append s13_l_7_89 (LevelN_append s13_l_7_90 s13_l_7_91)) (LevelN_append s13_l_7_92 (LevelN_append s13_l_7_93 s13_l_7_94)))))))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 370 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := [[w2,w4,w3,w1,w22,w59],[w4,w3,w5,w1,w22,w59],[w18,w4,w3,w1,w22,w59],[w0,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 218 [2027199395975512514,2742448846715077120,34652329275759644,8138004646917685819,9259668771147219458,2239409551301736482,2234699659697324988,18303666835390271234,1418980357983706114,8863087021605910240,4545608779269664768,13980846437527460902,15128201526307987457,2860280277692957122,144680465963540508,4256940832654561282,9507395815200997179,14042260066509271280,17294088582200004097,3449822452168786099,4261236177890906864,3405270178571991823,9716]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := [[w19,w4,w3,w1,w22,w59],[w4,w3,w1,w10,w22,w59],[w6,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 118 [3410053813153019104,18248337253076782598,8871534222719967387,2926778774397389503,9790874552309104514,4264356338399576706,17825092270368749151,68675361029455749,1389784761107120,13970330961180359807,3098478484421083137,9259365769760849920,9080041003182061602,10280]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := [[w17,w4,w3,w1,w22,w59],[w35,w4,w3,w1,w22,w59],[w4,w3,w1,w22,w36,w59],[w37,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelN true s13_T 8 s13_d_8_2 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 223 [3120444094464373728,17293863187935792223,13807481268699398379,7060535160417000975,17861351977166109231,3110628549430292439,49784863300719044,14136238222141682112,2317017467264753457,12838356244813061120,4628308370793701378,3238652503900894242,4830023597314596672,3133953045959025615,770360738951904480,2297018119727233838,2163987901514416,12876385256152608991,12686271672897708978,17488236213716544754,16149951912206273549,3170569471054064418,1005087953462689903,270461353464039980,2500198125088850143,43]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_3 : List (List Nat) := [[w38,w4,w3,w1,w22,w59],[w452,w4,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w340],[w349,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_3 : LevelN true s13_T 8 s13_d_8_3 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 215 [9081157762649666528,15998949717668003868,10091987546222747691,2027114346867621377,2017785195213765404,3107978523590705375,144678188509766322,495308513608238,4014874620741734188,3677101946348597024,8056087476491387442,10306760094617951474,3449822383568783281,16071015903033882544,17305976612795123920,2027114346290654477,53214102587325212,2432506869744459548,144130378823807531,8871530248735436290,14391290546390692544,17871003641041456626,9405680058635394573,2]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_4 : List (List Nat) := [[w472,w4,w3,w1,w22,w59],[w4,w184,w3,w1,w22,w59],[w4,w3,w1,w7,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_4 : LevelN true s13_T 8 s13_d_8_4 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 146 [1004830749007000800,1004302903969812302,2163891728205742190,2178018424720145059,17488850084990848992,16203843767032122893,12716758023828078602,10320958366982024707,10347292686327280567,1153963776654904826,22251863470748640,3170920126173151681,266750570397434560,17356656613828714798,18126711113476160278,17356607496479772872,4268025624005676827,1419160608614625659,57611855]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_5 : List (List Nat) := [[w41,w4,w3,w1,w22,w59],[w20,w4,w3,w1,w22,w59],[w4,w51,w3,w1,w22,w59],[w4,w3,w1,w22,w211,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_5 : LevelN true s13_T 8 s13_d_8_5 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 261 [126384322335851631,11490074639180118784,1870684753238487728,17482850736860037599,1115714159794696221,7999431836004757512,4251414338495762176,2158277561686405179,1287829329490689008,16070936283202688242,10456778501029819921,18163544723967054303,16081032672333320477,152558414623280657,8871530660470845920,4259860143195162271,16074510212054127537,1261080223049073953,3110651227686273327,16070016834376355636,585995119945709089,17623181223436465076,1288062415844914073,17901548189063916347,2157985208679252509,3593795483844488162,1339525408866825265,2030601297840776114,1421486493064671746,12766318125150572859,3391820890427728563,18061390193926210238,12831338847043022834,17357632190052545202,47460225356573]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_6 : List (List Nat) := [[w151,w4,w3,w1,w22,w59],[w148,w4,w3,w1,w22,w59],[w4,w99,w3,w1,w22,w59],[w4,w3,w1,w22,w59,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_6 : LevelN true s13_T 8 s13_d_8_6 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 313 [2157981905820066482,2311106109885186739,12766346630436891435,3174802987974336807,17302250776603512622,11464523334141750033,11506470407107191069,3107802884173658622,4806098488326652356,12971408938307023792,4918457681233255923,17902644401332007739,4047906978523165793,12948177767292449083,3116864904736518450,15059033536558444719,3587029671024476995,6898373538919216368,8897762295014204919,16103468896005633971,3653399170887924545,8715507288562856747,12948890897213529915,2158259341432140007,4013687981322253284,1954345842020135803,1391379763695956913,13236853977272992975,4256939840715624899,16406914188755377979,1419673174843570096,1392139110343332319,13137527144684433839,8439169214332339127,13353699662985764337,12876137761104797171,268599554817203699]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_7 : List (List Nat) := [[w45,w4,w3,w1,w22,w59],[w448,w4,w3,w1,w22,w59],[w4,w3,w39,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_7 : LevelN true s13_T 8 s13_d_8_7 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 188 [2157458546097934815,16072919484433559781,7052397451552948321,17681658821948167923,3131723519161917337,4543634589997359583,9201125889666695665,17631838651257174008,10339011361094295388,1005350068233768433,2440735033960554351,2158277138041675260,18108827996457237332,7052590965762154298,16089936990605928190,8205412522748523121,8583287433776799220,12762140319604130171,12948278966379090867,8205297598233555203,3399156763956296505,4014874519780258504,1025435000450036027,13237023723848966523,12611117582275129655,16148587832981863942,8205277108132346610,4847527049230483471,3]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_8 : List (List Nat) := [[w4,w3,w1,w22,w23,w59],[w4,w3,w1,w23,w59],[w24,w4,w3,w1,w22,w59],[w34,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_8 : LevelN true s13_T 8 s13_d_8_8 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 245 [194217926972015106,3107484300680567840,10304271275708590848,2500309361397622523,12837543666003159851,12616022891720026914,17489921752114593955,396843444949953434,3110622306866233354,17488236545108028079,16204496971442063389,2157271545639058162,8054951827331968952,16129352699298742023,16107967872774304337,12616817321979870833,268210653538153148,1013075917793255168,3449892554572685056,2158158667389739696,3108242269195340502,12787113645286890562,3988311428381507,12959939610023263040,12684019873481756807,16073355879067160050,2157755224053515793,8551860033156339,17305926658598416171,2158237000370522397,56609402938848425]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_9 : List (List Nat) := [[w34,w4,w3,w1,w59],[w4,w3,w473,w1,w22,w59],[w4,w3,w1,w22,w59,w44],[w210,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_9 : LevelN true s13_T 8 s13_d_8_9 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 177 [10511376370096771551,3034847401451593215,16085201996127860911,3744358120866837665,2165651690154394608,12674288171496607488,12612227260719556337,17337202633136012814,3722845083350903325,910253976790989691,16175522538131152670,3526355831012329397,12703543975413150432,14961484628967157767,16784915931655434241,14339074129546644047,8205370633417252731,16080086740810550000,2158753964809761713,16071129733591481179,8863219308644137105,2158208813167824702,18279877734034431899,16068847575912663837,16077291839359421873,18306374921952821169,15059931287029669634,16175565496271363963,555208481531475897]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_10 : List (List Nat) := [[w55,w4,w3,w1,w22,w59],[w4,w3,w1,w89,w22,w59],[w4,w3,w1,w22,w59,w198],[w245,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_10 : LevelN true s13_T 8 s13_d_8_10 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 301 [13238246564584882627,17849934392877333299,13969940314232173524,229131896893669381,18154255289152439050,16072919581960737053,66132332312015729,3391634808407882619,14413801726577246083,3782164636419178561,12977704926125701243,16087900670349359895,12788872896574460465,8943576771409157623,3127782869456076923,17848952485307817460,13005035845708909597,14695881043109620535,2432562810721579762,1287859045755136800,9592090178034474491,2500232395592397279,12186163497078600491,2500064259679962355,2500477643720351536,4807805766590444075,4258610027532912668,13970060816362181556,12876771528878698316,4994366365473116546,1005296473001437995,16083499143357395247,4717272079003488337,13779767872953429803,8875243237112236017]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_11 : List (List Nat) := [[w136,w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_11 : LevelN true s13_T 8 s13_d_8_11 := levelStep_fast (nl := 370) (nx := s13_x_7) (decHints s13_P 81 [12745945729279730354,17014019823729647091,12829943841623622111,17472606676060340914,17492810628487049827,16083052605976255245,5917163738635891696,3709694177766971123,4014875269196358322,8464091521715]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_8 : List (List Nat) := (((s13_d_8_0 ++ (s13_d_8_1 ++ s13_d_8_2)) ++ (s13_d_8_3 ++ (s13_d_8_4 ++ s13_d_8_5))) ++ ((s13_d_8_6 ++ (s13_d_8_7 ++ s13_d_8_8)) ++ (s13_d_8_9 ++ (s13_d_8_10 ++ s13_d_8_11))))
set_option maxRecDepth 16384 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append (LevelN_append (LevelN_append s13_l_8_0 (LevelN_append s13_l_8_1 s13_l_8_2)) (LevelN_append s13_l_8_3 (LevelN_append s13_l_8_4 s13_l_8_5))) (LevelN_append (LevelN_append s13_l_8_6 (LevelN_append s13_l_8_7 s13_l_8_8)) (LevelN_append s13_l_8_9 (LevelN_append s13_l_8_10 s13_l_8_11))))
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 42 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w4,w3,w1,w22,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 42) (nx := s13_x_8) (decHints s13_P 42 [17874629626972664335,4549757258983743476,6049529683329884659,17815982827792365119,4607739043088187361,3673546563949368059,17667399178294326303,19696375683628898]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def stop_T : Nat := 504684117853501560
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,3,19),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[4,2,1,3,5],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[4,2,1,3,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[3,5,6,20,45,46,57,58],[1,2,7,19,25,26,28,37,50,59,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,32,64,1048576,35184372088832,70368744177664,144115188075855872,288230376151711744]
def stop_QM : List Nat := [2,4,128,524288,33554432,67108864,268435456,137438953472,1125899906842624,576460752303423488,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w4,w3,w1,w22,w59,w474]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [196576]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17942059955856050055
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 9]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 3) (p2 := 7) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127215__k13

theorem PEqualNP.Outside.V_meta_127215__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17942059955856050055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17942059955856050055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127215__k13.upper, PEqualNP.Outside.V_meta_127215__k13.lower⟩
