import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127204__k13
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
def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccc
def w2:=0xff00ff00ff00ff00
def w3:=0xf0f0f0f0f0f0f0f0
def w4:=0xffffffff00000000
def w5:=0xffff0000ffff0000
def w6:=0xa0a0a0a0a0a0a0a
def w7:=0xcc00cc00cc00cc00
def w8:=0xffffccccffffcccc
def w9:=0xffffffffffff0000
def w10:=0xffffaaaaffffaaaa
def w11:=0xeeeeeeeeeeeeeeee
def w12:=0xfcfcfcfcfcfcfcfc
def w13:=0xffffffffaaaaaaaa
def w14:=0x5555555500000000
def w15:=0xfafafafafafafafa
def w16:=0x5555444455554444
def w17:=0xff000000ff00
def w18:=0xfff0fff0fff0fff0
def w19:=0xcccc0000cccc
def w20:=0xffaaffaaffaaffaa
def w21:=0xffffcccc
def w22:=0xffccffccffccffcc
def w23:=0x5555555555550000
def w24:=0xffffaaaa
def w25:=0xa0a0a0a0a0a0a0a0
def w26:=0xffffffffcccccccc
def w27:=0xf0f0a0a0f0f0a0a
def w28:=0xff00cc00ff00cc00
def w29:=0x33ff33ff22aa22aa
def w30:=0xaaaa8888aaaa8888
def w31:=0xffffffff0a0a0a0a
def w32:=0xffff00000000
def w33:=0x4444444444444444
def w34:=0xe0e0e0e0e0e0e0e
def w35:=0xffffccccffff0000
def w36:=0xffffcccc00000000
def w37:=0xfa00fa00fa00fa
def w38:=0xfc00fc00fc00fc
def w39:=0xffffaaaaffff0000
def w40:=0xffffccccaaaa8888
def w41:=0xf0f0f0f0a0a0a0a
def w42:=0x3333333333330000
def w43:=0xee00ee00ee00ee
def w44:=0x3333222233332222
def w45:=0x3333333300000000
def w46:=0x5555555544444444
def w47:=0xffeeffeeffeeffee
def w48:=0xfffafffafffafffa
def w49:=0xfffcfffcfffcfffc
def w50:=0x3333333322222222
def w51:=0xaa00aa00aa00aa00
def w52:=0xcccccccccccc0000
def w53:=0xf5f5f5f500000000
def w54:=0xffff0a0affff0a0a
def w55:=0xeeee0000eeee
def w56:=0xf000f000f000f0
def w57:=0x5550555055505550
def w58:=0x8888888888888888
def w59:=0xffff8888ffff8888
def w60:=0xffffffffffffaaaa
def w61:=0xee00ee00ee00ee00
def w62:=0xfefefefefefefefe
def w63:=0xffffaaaa00000000
def w64:=0xeeeeeeee
def w65:=0xaaaa0000aaaa
def w66:=0xffff0000aaaa
def w67:=0xffff0000cccc
def w68:=0xf0e0f0e0f0e0f0e
def w69:=0x3232323232323232
def w70:=0x3322332233223322
def w71:=0x3332333233323332
def w72:=0x5454545454545454
def w73:=0x5500550055005500
def w74:=0x5544554455445544
def w75:=0x5554555455545554
def w76:=0xaaaaffffaaaaaaaa
def w77:=0xf5f5f5f5f5f5f0f0
def w78:=0xff00ff00cc00cc00
def w79:=0xffff5555ffff0000
def w80:=0xcccccccc
def w81:=0x33ff33ff020a020a
def w82:=0xaaaaaaaa00000000
def w83:=0xcccceeeecccceeee
def w84:=0xffff3333ffff0000
def w85:=0xaaaaaaaa
def w86:=0xf0a0f0a0f0a0f0a
def w87:=0xf0c0f0c0f0c0f0c
def w88:=0x3330333033303330
def w89:=0x44cc44cc44cc44cc
def w90:=0x5050505050505050
def w91:=0xaaaaaaaaaaaa0000
def w92:=0xcccc8888cccc8888
def w93:=0xcccccccc00000000
def w94:=0xcececececececece
def w95:=0xf5f5f4f4f5f5f4f4
def w96:=0xf5f5f5f5f0f0f0f0
def w97:=0xfc00fc00fc00fc00
def w98:=0xcc00cc00cc00cc
def w99:=0x2222222222222222
def w100:=0x3300330033003300
def w101:=0xff00ff00aa00aa00
def w102:=0xffffccccffff8888
def w103:=0xffffeeeeffffeeee
def w104:=0xaa00aa00aa00aa
def w105:=0xcc00cc44cc44cc
def w106:=0xf000f000f000f00
def w107:=0x3333333302020202
def w108:=0x33ff33ff33ff22aa
def w109:=0xaaaaaaaaeeeeeeee
def w110:=0xaaaaeeeeaaaaeeee
def w111:=0xfa00fa00fa00fa00
def w112:=0xffff0000ffffcccc
def w113:=0xffff4444ffff4444
def w114:=0xffffeeeeaaaaaaaa
def w115:=0xffff0a0a
def w116:=0xffffeeee
def w117:=0xffff00000a0a
def w118:=0xc0c0c0c0c0c0c0c
def w119:=0x5555555555554444
def w120:=0x5f5f5f5f5f5f0a0a
def w121:=0xaaaaaaaa88888888
def w122:=0xbbbbbbbbaaaaaaaa
def w123:=0xddddddddcccccccc
def w124:=0xf4f4f4f4f4f4f4f4
def w125:=0xf5f5f5f5f5f50000
def w126:=0xf5f5f5f5f5f5a0a0
def w127:=0xff50ff50ff50ff50
def w128:=0xffff0000ffffaaaa
def w129:=0xffffaaaacccc8888
def w130:=0xfffff5f5ffff0000
def w131:=0xffffffff44444444
def w132:=0xffffffffffff0a0a
def w133:=0xffffffffffffcccc
def w134:=0x444400004444
def w135:=0x555500000000
def w136:=0x135f135f020a020a
def w137:=0x2a2a2a2a2a2a2a2a
def w138:=0x3333020233330202
def w139:=0x4c4c4c4c4c4c4c4c
def w140:=0x5555444455550000
def w141:=0x5f5f4e4e5f5f4e4e
def w142:=0x5f5f5f5f4e4e4e4e
def w143:=0xaaa8aaa8aaa8aaa8
def w144:=0xb0b0b0b0b0b0b0b0
def w145:=0xc0c0c0c0c0c0c0c0
def w146:=0xccc8ccc8ccc8ccc8
def w147:=0xcccccccc88888888
def w148:=0xccccffffcccccccc
def w149:=0xeee0eee0eee0eee0
def w150:=0xeeeeeeee00000000
def w151:=0xeeeeeeeeaaaaaaaa
def w152:=0xf0e0f0e0f0e0f0e0
def w153:=0xf3f0f3f0f3f0f3f0
def w154:=0xf5f0f5f0f5f0f5f0
def w155:=0xf5f5f5f5f4f4f4f4
def w156:=0xfac8fac8fac8fac8
def w157:=0xfca8fca8fca8fca8
def w158:=0xffff00ccffff00cc
def w159:=0xffff2222ffff2222
def w160:=0xffffa0a0ffffa0a0
def w161:=0xffffffff0000aaaa
def w162:=0xffffffff0000cccc
def w163:=0xffffffffaaaa8888
def w164:=0xcececece
def w165:=0xffff8888
def w166:=0x2222ffffaaaa
def w167:=0x44440000cccc
def w168:=0x4444ffffcccc
def w169:=0xcece0000cece
def w170:=0xdddd0000cccc
def w171:=0xeeee0000cccc
def w172:=0xffaa0000ffaa
def w173:=0xffff0000eeee
def w174:=0xcc00ccc4ccc4cc
def w175:=0x300030003000300
def w176:=0x500050005000500
def w177:=0xa0affff0a0a0a0a
def w178:=0x1100110011001100
def w179:=0x135f135f135f020a
def w180:=0x22aa22aa22aa22aa
def w181:=0x3030303030303030
def w182:=0x33ff33ff33ff020a
def w183:=0x5050555050505550
def w184:=0x555544445555cccc
def w185:=0x55554444ffffcccc
def w186:=0x5555555500004444
def w187:=0x5555777700000000
def w188:=0x5555777755550000
def w189:=0xa0f0a0f0a0f0a0f0
def w190:=0xaaaa8888aaaa0000
def w191:=0xaaaaeeee0000cccc
def w192:=0xafaaafaaafaaafaa
def w193:=0xbb00bb00bb00bb00
def w194:=0xbbaabbaabbaabbaa
def w195:=0xc4c4c4c4c4c4c4c4
def w196:=0xcc80cc80cc80cc80
def w197:=0xcc88cc88cc88cc88
def w198:=0xcccc0808cccc0808
def w199:=0xccfcccfcccfcccfc
def w200:=0xcececece0a0a0a0a
def w201:=0xcfcccfcccfcccfcc
def w202:=0xdcdcdcdcdcdcdcdc
def w203:=0xddccddccddccddcc
def w204:=0xeecceecceecceecc
def w205:=0xeeeeeeeecccccccc
def w206:=0xeeeeeeeeeeee0000
def w207:=0xf0f000f0f0f000f0
def w208:=0xf0f0fff0f0f0fff0
def w209:=0xf5f5f4f4f5f5f0f0
def w210:=0xff00ff000a000a00
def w211:=0xffa0ffa0ffa0ffa0
def w212:=0xffff00aaffff00aa
def w213:=0xffff3333aaaa2222
def w214:=0xffff3333ffff2222
def w215:=0xffff888800000000
def w216:=0xffffaaaa33332222
def w217:=0xffffaaaaffff8888
def w218:=0xffffc4c4ffffc4c4
def w219:=0xffffcccc0a0a0808
def w220:=0xffffeeee00000000
def w221:=0xffffeeeeffff0000
def w222:=0xffffeeeeffffaaaa
def w223:=0xffffeeeeffffcccc
def w224:=0xffffffff22222222
def w225:=0xffffffff88888888
def w226:=0xffffffffeeeeeeee
def w227:=0xcccceeee
def w228:=0xffffcece
def w229:=0x22220000aaaa
def w230:=0x333300000000
def w231:=0x333355550000
def w232:=0x550000005500
def w233:=0x555500004444
def w234:=0x5555ffffaaaa
def w235:=0x5f0000005f00
def w236:=0x777700000000
def w237:=0xaa000000aa00
def w238:=0xaaaa0000eeee
def w239:=0xaaaacccceeee
def w240:=0xbbbb0000aaaa
def w241:=0xcc000000cc00
def w242:=0xcccc0000eeee
def w243:=0xccccaaaaeeee
def w244:=0xeeee0000aaaa
def w245:=0xfdfd0000cccc
def w246:=0xffa00000ffa0
def w247:=0xfff00000fff0
def w248:=0xffff0000cece
def w249:=0xe000e000e000e
def w250:=0x32003200320032
def w251:=0x54005400540054
def w252:=0xfe00fe00fe00fe
def w253:=0x302030203020302
def w254:=0x30f030f020a020a
def w255:=0x3fc03fc03fc03fc
def w256:=0x504050405040504
def w257:=0x5fa05fa05fa05fa
def w258:=0xa0a0a0a0e0e0e0e
def w259:=0xa0a0a0acececece
def w260:=0xa0a0e0e0a0a0e0e
def w261:=0xa0acece0a0acece
def w262:=0xb0a0b0a0b0a0b0a
def w263:=0xb0b0b0b0a0a0a0a
def w264:=0xd0c0d0c0d0c0d0c
def w265:=0xe0e0e0e0a0a0a0a
def w266:=0xf0f0e0e0f0f0a0a
def w267:=0xf0f4e4e0f0f4e4e
def w268:=0xf0f5f5f0f0f0a0a
def w269:=0x1110111011101110
def w270:=0x11ee11ee11ee11ee
def w271:=0x2322232223222322
def w272:=0x3130313031303130
def w273:=0x3333222233330000
def w274:=0x33332222ffffaaaa
def w275:=0x3333666633336666
def w276:=0x3333bbbb0000aaaa
def w277:=0x33ff33ff000022aa
def w278:=0x3b3b3b3b0a0a0a0a
def w279:=0x4444555544444444
def w280:=0x4544454445444544
def w281:=0x5150515051505150
def w282:=0x5555111155550000
def w283:=0x5555dddd0000cccc
def w284:=0x5f005f005f005f00
def w285:=0x7700770077007700
def w286:=0x7777777700000000
def w287:=0x7777777777770000
def w288:=0x8800880088008800
def w289:=0x88cc88cc88cc88cc
def w290:=0xa0a0ffa0a0a0ffa0
def w291:=0xa8a8a8a8a8a8a8a8
def w292:=0xa8fca8fca8fca8fc
def w293:=0xaa22aa22aa22aa22
def w294:=0xaaaa8888ffffcccc
def w295:=0xaaaaaaaacccccccc
def w296:=0xaaaaaaaaffffcccc
def w297:=0xaaaaaaaaffffeeee
def w298:=0xaaaaffaaaaaaffaa
def w299:=0xaafeaafeaafeaafe
def w300:=0xafaeafaeafaeafae
def w301:=0xbbbabbbabbbabbba
def w302:=0xbbbbbbbbbbbb0000
def w303:=0xbbbbbbbbbbbbaaaa
def w304:=0xc8c8c8c8c8c8c8c8
def w305:=0xc8fac8fac8fac8fa
def w306:=0xcc00cc00cc00ff00
def w307:=0xcc00ee00cc00ee00
def w308:=0xcc44cc44cc44cc44
def w309:=0xcccc4444cccc4444
def w310:=0xcccc44cccccc44cc
def w311:=0xcccc8888cccc0000
def w312:=0xcccc8888ffffaaaa
def w313:=0xcccccccc08080808
def w314:=0xccccccccaaaaaaaa
def w315:=0xcccccccceeeeeeee
def w316:=0xcccceeee00000000
def w317:=0xcccceeee0000aaaa
def w318:=0xccfeccfeccfeccfe
def w319:=0xce00ce00ce00ce00
def w320:=0xcececececece0000
def w321:=0xcfcecfcecfcecfce
def w322:=0xcfcfcece0f0f0a0a
def w323:=0xd0d0d0d0d0d0d0d0
def w324:=0xdddcdddcdddcdddc
def w325:=0xdddddddddddd0000
def w326:=0xe0eee0eee0eee0ee
def w327:=0xe4e4e4e4e4e4e4e4
def w328:=0xeaeaeaeaeaeaeaea
def w329:=0xecececececececec
def w330:=0xeeaaeeaacc00cc00
def w331:=0xeeaaeeaaeeaacc00
def w332:=0xefeeefeeefeeefee
def w333:=0xf000f000f000f000
def w334:=0xf0a0f0a0f0a0f0a0
def w335:=0xf0f0a0f0f0f0a0f0
def w336:=0xf0fef0fef0fef0fe
def w337:=0xf2f2f2f2f2f2f2f2
def w338:=0xf3f2f3f2f3f2f3f2
def w339:=0xf5f4f5f4f5f4f5f4
def w340:=0xf5f5c4c4f5f5c4c4
def w341:=0xf5f5e4e4f5f5e4e4
def w342:=0xf5f5f5f5c4c4c4c4
def w343:=0xf5f5f5f5e4e4e4e4
def w344:=0xf5f5f5f5f5f5c4c4
def w345:=0xf5f5f5f5f5f5f4f4
def w346:=0xfaaafaaafaaafaaa
def w347:=0xfbfafbfafbfafbfa
def w348:=0xfcccfcccfcccfccc
def w349:=0xfcfcccfcfcfcccfc
def w350:=0xfcfcfcfcf0f0f0f0
def w351:=0xfdfcfdfcfdfcfdfc
def w352:=0xfdfdfdfdcccccccc
def w353:=0xfeaafeaafeaafeaa
def w354:=0xfeccfeccfeccfecc
def w355:=0xfef0fef0fef0fef0
def w356:=0xff00a000ff00a000
def w357:=0xff00cc00aa008800
def w358:=0xff0aff0aff0aff0a
def w359:=0xff0cff0cff0cff0c
def w360:=0xff0eff0eff0eff0e
def w361:=0xff32ff32ff32ff32
def w362:=0xff54ff54ff54ff54
def w363:=0xfffefffefffefffe
def w364:=0xffff00f0ffff00f0
def w365:=0xffff00fcffff00fc
def w366:=0xffff0a0a33330202
def w367:=0xffff0a0acccc0808
def w368:=0xffff33330a0a0202
def w369:=0xffff3333ffff0202
def w370:=0xffff5555cccc4444
def w371:=0xffff5555ffff4444
def w372:=0xffffaaaaffffeeee
def w373:=0xffffbbbbffffaaaa
def w374:=0xffffcccc55554444
def w375:=0xffffccccaaaaaaaa
def w376:=0xffffccccffff0808
def w377:=0xffffceceffffcece
def w378:=0xffffffffc4c4c4c4
def w379:=0xffffffffcececece
def w380:=0xffffffffffff8888

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14]]
def s2_d_2:=[[w6,w90,w1],[w118,w181,w0],[w137,w1,w3],[w69,w0,w3],[w139,w0,w3],[w72,w1,w3],[w58,w11,w3],[w291,w1,w3],[w0,w144,w1],[w0,w304,w3],[w0,w1,w323],[w0,w1,w337],[w0,w1,w124],[w0,w329,w3],[w1,w328,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 15 = s2_d_2.length := rfl
def s2_d_3:=[[w6,w0,w1,w3],[w118,w0,w1,w3],[w99,w0,w1,w3],[w181,w0,w1,w3],[w33,w0,w1,w3],[w90,w0,w1,w3],[w58,w0,w1,w3],[w25,w0,w1,w3],[w0,w145,w1,w3],[w0,w1,w11,w3],[w0,w1,w3,w15],[w0,w1,w3,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 18 [0x3b52b2081b1a0b10,0x674923]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 12 = s2_d_3.length := rfl
def s2_d_4:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [0x410b860a75392]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 1781200831592798392
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,128,2048,4096]
def s3_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0xafe0]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 12948046500200494
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1080317444951510782
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s5_QM : List Nat := [1,256,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16484084485886
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s6_QM : List Nat := [1,256,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 16782920098433788136
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128]
def s7_QM : List Nat := [1,2,4,16]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 641772739575154920
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,64,128,2048]
def s8_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,9,10]]
def s8_d_2:=[[w56,w137,w1],[w56,w139,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3:=[[w56,w6,w0,w1],[w56,w118,w0,w1],[w56,w25,w0,w1],[w56,w0,w145,w1],[w137,w1,w3,w2],[w139,w0,w3,w2],[w0,w1,w3,w358],[w0,w1,w3,w359]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [0x3223]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 8 = s8_d_3.length := rfl
def s8_d_4:=[[w56,w0,w1,w3],[w6,w0,w1,w3,w2],[w118,w0,w1,w3,w2],[w58,w0,w1,w3,w2],[w25,w0,w1,w3,w2],[w0,w145,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 8) (nx := s8_x_3) (decHints s8_P 19 [0x584130a209362500,0x671]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 6 = s8_d_4.length := rfl
def s8_d_5:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 6) (nx := s8_x_4) (decHints s8_P 18 [0x45481e013171416,606]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9851774511022115000
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,2048,32768]
def s9_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12298392341016521388
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 17220338886723170042
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s11_QM : List Nat := [1,4,256,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 12 4 16 18764998447377 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 16918030148870662856
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 17213583384201326306
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s13_QM : List Nat := [1,4,8,16,256,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 16927605898718408672
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,4,[2,0,3,4],false) := mkSlice (w := 2) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (281470681808895,4,[3,2,1,0],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,3,2,4],false),(14757395258967641292,4,[2,0,3,4],false),(71777214294589695,4,[0,2,1,4],false),(18374966859414961920,4,[4,2,1,0],true),(281470681808895,4,[3,2,1,0],false),(217020518514230019,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(4,[]),(1,[]),(2,[]),(5,[]),(6,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,12,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s14_QM : List Nat := [1,2,4,8,16,4096,65536,262144,1048576,16777216,67108864,268435456]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 7 7 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s14_d_5:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 10 [0x1256124300]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 1799215504984381688
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,2048,4096]
def s15_QM : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x8fe0]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 17219775928179683064
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s16_QM : List Nat := [1,2,4,256,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,3,2,4,5,6,7,8,9,10]]
def s16_d_2:=[[w70,w0,w18],[w74,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3:=[[w100,w0,w1,w18],[w70,w0,w3,w2],[w73,w0,w1,w18],[w74,w1,w3,w2],[w0,w1,w153,w2],[w0,w1,w154,w2],[w0,w1,w20,w18],[w0,w1,w22,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 4 [0x4242]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 8 = s16_d_3.length := rfl
def s16_d_4:=[[w100,w0,w1,w3,w2],[w73,w0,w1,w3,w2],[w0,w1,w11,w3,w2],[w0,w1,w3,w2,w20],[w0,w1,w3,w2,w22],[w0,w1,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 8) (nx := s16_x_3) (decHints s16_P 19 [0xa59a619431508207,2]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 6 = s16_d_4.length := rfl
def s16_d_5:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 6) (nx := s16_x_4) (decHints s16_P 21 [0x731e041611e03151,0xe080023]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 137361884610822632
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(3689348814741910323,5,[0,2,3],false),(1085102592571150095,5,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(1,0,1)]),(1,[(1,1,2)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(0,[(3,0,2)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(1,[(2,1,2)]),(1,[(3,0,2)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(2,[(3,0,2)]),(2,[(3,1,2)]),(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(1,[(3,0,1)]),(2,[(2,0,2)]),(2,[(2,1,2)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2),(3,0,3)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(0,[(2,0,2),(3,0,2)]),(0,[(2,1,2),(3,1,2)]),(1,[(2,1,2),(3,1,2)]),(2,[(1,0,2),(3,1,3)]),(2,[(1,1,2),(3,0,3)]),(1,[(2,0,2),(3,0,2)]),(2,[(2,0,2),(3,0,2)]),(2,[(2,1,2),(3,1,2)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(0,[(0,0,2),(1,3,1)]),(0,[(0,1,2),(1,0,3)]),(0,[(1,0,2),(0,1,3)]),(0,[(1,1,2),(0,0,3)]),(1,[(0,1,2),(1,0,3)]),(1,[(1,0,2),(0,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,6,7,8],[0,1,2,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,64,128,256]
def s17_QM : List Nat := [1,2,4,16,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 52 52 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,74,85,57],[13,14,52,53,54,69,78,86,87,16,17,18,19,55,56,58],[59,60,62,66,177,15,24,25,61,63,70,77,80,81,114,119],[22,23,32,64,65,67,68,71,72,73,75,76,84,91,94,95],[108,109,111,112,113,118,20,21,27,28,29,30,79,82,83,89],[90,100,104,115,116,117,120,132,137,141,181,183,184,188,192,193],[199,202,204,26,31,33,34,35,36,37,88,92,93,96,97,98],[101,103,106,107,110,121,136,140,163,170,173,189,194,195,200,205],[206,207,208,209,210,38,39,40,41,42,99,102,105,129,130,131],[133,134,135,138,139,142,160,168,171,178,179,180,182,185,186,187],[191,196,197,198,201,43,44,45,46,47,48,49,50,51,122,123],[124,125,126,127,128,143,144,145,146,147,148,149,150,151,152,153],[154,155,156,157,158,159,161,162,164,165,166,167,169,172,174,175],[176,190,203]]
def s17_d_3:=[[w43,w68,w0,w1],[w43,w0,w12,w18],[w43,w1,w15,w18],[w43,w15,w12,w2],[w37,w71,w0,w3],[w37,w0,w12,w22],[w37,w11,w3,w22],[w37,w11,w12,w2],[w38,w75,w1,w3],[w38,w1,w15,w20],[w38,w11,w3,w20],[w38,w11,w15,w2],[w255,w0,w1,w3],[w257,w0,w1,w3],[w86,w0,w146,w2],[w87,w143,w1,w2],[w68,w0,w1,w61],[w68,w0,w1,w2],[w270,w0,w1,w3],[w70,w0,w152,w2],[w88,w143,w3,w2],[w71,w0,w3,w111],[w71,w0,w3,w2],[w74,w1,w152,w2],[w57,w146,w3,w2],[w75,w1,w3,w97],[w75,w1,w3,w2],[w0,w149,w12,w2],[w0,w156,w12,w2],[w1,w149,w15,w2],[w1,w15,w157,w2],[w11,w3,w156,w2],[w11,w3,w157,w2],[w11,w15,w2,w49],[w11,w12,w2,w48],[w15,w12,w2,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 12 [0x221100102021]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 36 = s17_d_3.length := rfl
def s17_d_4:=[[w249,w0,w1,w3,w2],[w250,w0,w1,w3,w2],[w251,w0,w1,w3,w2],[w43,w106,w0,w1,w3],[w43,w178,w0,w1,w3],[w43,w0,w1,w3,w47],[w43,w0,w1,w3,w18],[w43,w0,w11,w3,w22],[w43,w0,w3,w12,w2],[w43,w1,w11,w3,w20],[w43,w1,w3,w15,w2],[w37,w176,w0,w1,w3],[w37,w100,w0,w1,w3],[w37,w0,w1,w3,w22],[w37,w0,w1,w3,w48],[w37,w0,w1,w15,w18],[w37,w0,w1,w12,w2],[w37,w1,w11,w3,w2],[w37,w1,w3,w15,w20],[w38,w175,w0,w1,w3],[w38,w73,w0,w1,w3],[w38,w0,w1,w3,w20],[w38,w0,w1,w3,w49],[w38,w0,w1,w15,w2],[w38,w0,w1,w12,w18],[w38,w0,w11,w3,w2],[w38,w0,w3,w12,w22],[w252,w0,w1,w3,w2],[w253,w0,w1,w3,w2],[w256,w0,w1,w3,w2],[w262,w0,w1,w3,w2],[w264,w0,w1,w3,w2],[w34,w106,w0,w1,w2],[w34,w0,w1,w62,w2],[w34,w0,w11,w12,w2],[w34,w0,w3,w2,w22],[w34,w1,w11,w15,w2],[w34,w1,w3,w2,w20],[w86,w0,w1,w2,w18],[w86,w0,w1,w2,w48],[w86,w1,w11,w3,w2],[w86,w1,w15,w2,w20],[w87,w0,w1,w2,w18],[w87,w0,w1,w2,w49],[w87,w0,w11,w3,w2],[w87,w0,w12,w2,w22],[w68,w0,w1,w11,w2],[w68,w0,w1,w3,w2],[w68,w0,w1,w2],[w68,w0,w1,w2,w20],[w68,w0,w1,w2,w22],[w68,w0,w1,w2,w47],[w269,w0,w1,w3,w2],[w271,w0,w1,w3,w2],[w272,w0,w1,w3,w2],[w69,w100,w0,w3,w2],[w69,w0,w1,w2,w18],[w69,w0,w3,w62,w2],[w69,w0,w15,w12,w2],[w69,w1,w3,w2,w20],[w69,w11,w3,w15,w2],[w70,w0,w3,w2,w22],[w70,w0,w3,w2,w47],[w70,w1,w3,w15,w2],[w70,w11,w3,w2,w20],[w88,w0,w1,w15,w2],[w88,w0,w3,w2,w22],[w88,w0,w3,w2,w49],[w88,w0,w12,w2,w18],[w71,w0,w1,w3,w2],[w71,w0,w3,w15,w2],[w71,w0,w3,w2],[w71,w0,w3,w2,w20],[w71,w0,w3,w2,w18],[w71,w0,w3,w2,w48],[w280,w0,w1,w3,w2],[w281,w0,w1,w3,w2],[w72,w73,w1,w3,w2],[w72,w0,w1,w2,w18],[w72,w0,w3,w2,w22],[w72,w1,w3,w62,w2],[w72,w1,w15,w12,w2],[w72,w11,w3,w12,w2],[w74,w0,w3,w12,w2],[w74,w1,w3,w2,w20],[w74,w1,w3,w2,w47],[w74,w11,w3,w2,w22],[w57,w0,w1,w12,w2],[w57,w1,w3,w2,w20],[w57,w1,w3,w2,w48],[w57,w1,w15,w2,w18],[w75,w0,w1,w3,w2],[w75,w1,w3,w12,w2],[w75,w1,w3,w2],[w75,w1,w3,w2,w22],[w75,w1,w3,w2,w18],[w75,w1,w3,w2,w49],[w292,w0,w1,w3,w2],[w143,w1,w3,w2,w49],[w0,w299,w1,w3,w2],[w0,w300,w1,w3,w2],[w0,w301,w1,w3,w2],[w0,w305,w1,w3,w2],[w0,w146,w3,w2,w48],[w0,w1,w318,w3,w2],[w0,w1,w321,w3,w2],[w0,w1,w324,w3,w2],[w0,w1,w326,w3,w2],[w0,w1,w61,w3,w47],[w0,w1,w149,w3,w2],[w0,w1,w11,w355,w2],[w0,w1,w332,w3,w2],[w0,w1,w152,w2,w47],[w0,w1,w3,w336,w2],[w0,w1,w3,w338,w2],[w0,w1,w3,w339,w2],[w0,w1,w3,w111,w48],[w0,w1,w3,w156,w2],[w0,w1,w3,w347,w2],[w0,w1,w3,w97,w49],[w0,w1,w3,w157,w2],[w0,w1,w3,w351,w2],[w0,w1,w3,w2,w360],[w0,w1,w3,w2,w361],[w0,w1,w3,w2,w362],[w0,w1,w3,w2,w363],[w0,w1,w153,w15,w2],[w0,w1,w154,w12,w2],[w0,w1,w111,w15,w18],[w0,w1,w15,w2,w49],[w0,w1,w97,w12,w18],[w0,w1,w12,w2,w48],[w0,w1,w62,w2,w18],[w0,w201,w11,w3,w2],[w0,w203,w3,w12,w2],[w0,w61,w11,w3,w22],[w0,w11,w3,w2,w49],[w0,w11,w12,w2,w18],[w0,w3,w15,w354,w2],[w0,w3,w97,w12,w22],[w0,w3,w12,w2,w47],[w0,w3,w62,w2,w22],[w0,w15,w12,w2,w22],[w0,w12,w2,w22,w18],[w192,w1,w11,w3,w2],[w194,w1,w3,w15,w2],[w1,w61,w11,w3,w20],[w1,w11,w3,w2,w48],[w1,w11,w15,w2,w18],[w1,w3,w111,w15,w20],[w1,w3,w15,w2,w47],[w1,w3,w12,w353,w2],[w1,w3,w62,w2,w20],[w1,w15,w12,w2,w20],[w1,w15,w2,w20,w18],[w11,w3,w15,w2,w22],[w11,w3,w12,w2,w20],[w11,w3,w2,w20,w22],[w11,w15,w12,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 36) (nx := s17_x_3) (decHints s17_P 259 [0xb27bc2fc4f0c2ffc,0xf9d9b2c28b2c28b9,0xd2f3cd4f04b4c1d2,0xe2f8d4c5c14b5c1,0xec0e2fe4f6c0dc7c,0xabbc192f07cec0dc,0x92f1d2f8c0020210,0xbdbc2bc0e2fad002,0x101202bcc27b27b,0xcc01a4f2c2fcd0,0xb3c13cedcc1e4fdd,0x4ffd00b4f201020b,0x7d0d4f00f007d10c,0xcbcadddbb6c06c0d,0xbdfc7dbc8c2b00fc,0xabd6f311f02d107f,0xf9ded7dccabcdfd2,0xd0d12b031d2f6f31,0xbb1227f321f10f8,0x1100ab2bbbbb2bab,0x3b2200311cb003b,0x322dbe6f11f8bcb0,0x11cb221e121d4bdb,0xdb317f22db2d9b3b,0xb31f4c3b00221fdc,0x202112100110f7cc,0x5ccb100102cdb200,0xec3b]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 159 = s17_d_4.length := by decide +kernel
def s17_d_5:=[[w43,w0,w1,w11,w3,w2],[w43,w0,w1,w3,w2],[w37,w0,w1,w3,w15,w2],[w37,w0,w1,w3,w2],[w38,w0,w1,w3,w12,w2],[w38,w0,w1,w3,w2],[w175,w0,w1,w3,w12,w2],[w176,w0,w1,w3,w15,w2],[w34,w0,w1,w11,w3,w2],[w34,w0,w1,w3,w2],[w106,w0,w1,w11,w3,w2],[w86,w0,w1,w3,w2],[w86,w0,w1,w3,w2,w20],[w87,w0,w1,w3,w2],[w87,w0,w1,w3,w2,w22],[w178,w0,w1,w11,w3,w2],[w69,w0,w1,w3,w15,w2],[w69,w0,w1,w3,w2],[w100,w0,w1,w3,w15,w2],[w70,w0,w1,w3,w2],[w70,w0,w1,w3,w2,w20],[w88,w0,w1,w3,w2],[w88,w0,w1,w3,w2,w18],[w72,w0,w1,w3,w12,w2],[w72,w0,w1,w3,w2],[w73,w0,w1,w3,w12,w2],[w74,w0,w1,w3,w2],[w74,w0,w1,w3,w2,w22],[w57,w0,w1,w3,w2],[w57,w0,w1,w3,w2,w18],[w0,w192,w1,w3,w2],[w0,w194,w1,w3,w2],[w0,w1,w201,w3,w2],[w0,w1,w203,w3,w2],[w0,w1,w61,w11,w3,w2],[w0,w1,w11,w3,w62,w2],[w0,w1,w11,w3,w2,w47],[w0,w1,w11,w3,w2,w18],[w0,w1,w3,w153,w2],[w0,w1,w3,w154,w2],[w0,w1,w3,w111,w15,w2],[w0,w1,w3,w15,w62,w2],[w0,w1,w3,w15,w2,w22],[w0,w1,w3,w15,w2,w48],[w0,w1,w3,w97,w12,w2],[w0,w1,w3,w12,w62,w2],[w0,w1,w3,w12,w2,w20],[w0,w1,w3,w12,w2,w49],[w0,w1,w3,w62,w2],[w0,w1,w3,w2,w20,w22],[w0,w1,w3,w2,w20,w47],[w0,w1,w3,w2,w20,w18],[w0,w1,w3,w2,w20,w48],[w0,w1,w3,w2,w22,w47],[w0,w1,w3,w2,w22,w18],[w0,w1,w3,w2,w22,w49],[w0,w1,w3,w2,w47],[w0,w1,w3,w2,w18,w48],[w0,w1,w3,w2,w18,w49],[w0,w1,w3,w2,w48],[w0,w1,w3,w2,w49],[w0,w1,w15,w12,w2],[w0,w1,w15,w2,w18],[w0,w1,w12,w2,w18],[w0,w11,w3,w12,w2],[w0,w11,w3,w2,w22],[w0,w3,w12,w2,w22],[w1,w11,w3,w15,w2],[w1,w11,w3,w2,w20],[w1,w3,w15,w2,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 159) (nx := s17_x_4) (decHints s17_P 1062 [0x3c4b5cdceb30110,0x4b27be8f21001011,0x4c0ed0f6c0eeb7c4,0xc8cadfcfb302202c,0x200218b78f10220e,0x9df0fbd0efbab58c,0xb0c31221f0ff0f8d,0x109b28f0cd2b00fb,0xfd0c0d72b2112122,0x1f01f0c0cdded01f,0x6b550bcd3ac771b0,0xcbf2fb0f20110ec3,0xf363b10010110a3b,0xfb0f41fab0f37b39,0x66f10fa82fdba82,0xf26ba8f3d3f3126f,0x11d88f103302c310,0xb6b6b03f2002520f,0x3f2300b51f92f0b0,0x33102d38f00b20f1,0x1bac23f2112740f1,0x3f2311b30f1bacbc,0x203c35b4491b40f3,0x860f93fc0f80f102,0x49f31001660f0220,0xa2fc0f70f8c0f38b,0xf076fa2f50f83f88,0x3f15b58f3e3f32e5,0xdf8f243d03308d38,0xf95b81f95b100121,0x93d91f130990fa4,0x21133174d071f48f,0xa0f76d6da1fcc712,0xf0122174db1f1327,0x6c1fe0f6c1f55f65,0xf39b59f301100220,0xf45f25f66b2f6e0,0x32f5f136fb2f35fe,0xdd31c25f008f3f3f,0x22d09f203304d1f,0x5f4b3fb4f441c011,0xe1f4d1f85f0311c7,0x2200330171f98f15,0x5d95f5c3f55d7d50,0xb66f335e1fa5f032,0x115fd3f1330b0b6,0x76f991e3200200b5,0x221fe3f20940335b,0xd3f0ac26f331001,0x11b71331b1b3387f,0xf1e3404044332112,0x10231ff3f2331c36,0xb46f1086f01a6f01,0xc0fe0f63b5fac8fe,0xa34bb5f5b1c423ba,0x2f04f052f34f543f,0x7b9cb8f4c3212f12,0x97f0e3f06de5f71f,0x5512213e3717177,0xf1f3f15df5f33505,0x6f02b6f02201e373,0x3c5ffb06f20869f9,0x464f1b0f60f8b2f6,0x32f1f142f14f062f,0xf85d52d8b9c19f9d,0x6f679f38cc5f6b37,0xd5f0c16f2156f12c,0x74f082fa2f8c1f63,0x202f132f9072f44f,0xb7f61d9b9c29fed3,0xfc1f632bd5fac6d7,0x2f3ba842f60f8672,0xb3f084f311f9c3a1,0xb3d9b3f104090f1,0x1f2c3f054f1eb53f,0xf0b57f9c3f20505,0x5f1b90fd1f42fb2,0x130f2a0f124f0d0f,0xc40f1ba0fd7f4217,0xd9932fd1f4462f20,0xf63ff4f29c2d8f23,0x1f67f7e1f54beb61,0xf30f4d7e7f50f0f5,0xb02fe1f5552f101,0x7f77fa3f19c168f1,0x1f722f8cfb20f0b4,0x7fa7f09c018f01bf,0x2b0c40f1b4d7c7ff,0x55f0060226694f86,0x14f2293f1181644f,0xfdf1fbd02f100108,0x5f0050554f22534f,0x6fa1ff1f50f12fa,0xf704f22300303ad3,0x24f2295f02f35f12,0x300f316fb1f11717,0x6694fa6112231131,0xcb22a674f65f0060,0x4f116c32f200202,0x484f464f110d22fa,0x346fdb42f85f0040,0x1123f22f3003035c,0x5f32f45f42f1b14f,0x33f221b21b24f117,0x11322323bb356f,0x4f80f11818894fa8,0x2f211212f2f22a86,0xab52fa34f007c6,0xf91f1191984f974f,0x11313dc386f41f72,0x2f0b44f0003f52f3,0xb54f0081f62f70f7,0x3fc396f13f220b20,0x32232]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 70 = s17_d_5.length := rfl
def s17_d_6:=[[w106,w0,w1,w3,w2],[w100,w0,w1,w3,w2],[w73,w0,w1,w3,w2],[w0,w1,w11,w3,w2],[w0,w1,w3,w15,w2],[w0,w1,w3,w12,w2],[w0,w1,w3,w2,w20],[w0,w1,w3,w2,w22],[w0,w1,w3,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 70) (nx := s17_x_5) (decHints s17_P 361 [0x10f31300e321f303,0xc6b7c6b1e23210e3,0xe21e31e21e31e2a,0x3100e331f3030e23,0x5b4e120e351f3231,0xe134e11e36d5bfc,0x310e33b3130301e3,0xe03be020e320f32,0x14e05e35d1c0d1c,0x13e0b1f2e04d0010,0xb2a0e1a1f2e191f1,0xf2f3cb2adc6c61fd,0xca41fa3ad8b7b50f,0x3f0020027e04d007,0x3f180e290f220e0a,0xc830f8abbd1861f1,0xf303f0e23d220e0f,0x1f1135c2c9b70f40,0x3f060e290f220e19,0x643f600ffd0661f3,0xe1a0f1121124e10d,0xf4f323f0e281f223,0xb1f0034c4b3c80f,0x43f930036e0a3f2e,0xf05f193953f30b9,0xb30b63f3cddd195,0xe0ec8d20b70f71f2,0x1b430f40e1a1f110,0x450f15f043453f3,0x1136e1a0f11bb11f,0xf83f21b31b73f33,0x541f50e19d8c21b8,0x53563f30e23d227,0x1f221d2d0570f60f,0xf93f173773f30e28,0x232233e2ed2b1780,14]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 9 = s17_d_6.length := rfl
def s17_d_7:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 9) (nx := s17_x_6) (decHints s17_P 24 [0x9b04c0203c0102c0,0xb26c28b15c1214b1,7]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 137623568378294248
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18446462603027742720,8,[0,1,2,3],false) := mkSlice (w := 16) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(18446462603027742720,8,[0,1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,6,7,8,9,10,11,13,14,15,19,21,22,23,24],[0,1,2,4,12,16,17,18,20,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,64,128,256,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608,16777216]
def s18_QM : List Nat := [1,2,4,16,4096,65536,131072,262144,1048576,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_8:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x18fe0]) s18_cfg (LevelN_nil true s18_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 48414434739880108
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,128]
def s19_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 4095 4 12 4096 68736258049 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 6755502521843736
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4],[0,1,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16]
def s20_QM : List Nat := [1,2,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 16383 2 14 16384 16385 268435455 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0xcfe0]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 27178553055416
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,128,2048,4096]
def s21_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x22fe0]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 200976200024851146
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,64,128,512]
def s22_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3]]
def s22_d_3:=[[w98,w0,w1,w3],[w6,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 4 [0x2130]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 786453085251308266
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,32,64,128,512,2048]
def s23_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 48693710693400236
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (281470681808895,6,[0,3,1,2],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_15 : SliceProp true s24_R s24_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s24_B s1_B s1_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(281470681808895,6,[0,3,1,2],false),(6148914691236517205,5,[1,3,2,4],false),(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(1085102592571150095,4,[1,0,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(56294136361779,4,[0,2,3],false),(3472328296227680304,3,[0,3,4],false),(1095216660735,3,[0,1,2],false),(2459565876494606882,3,[2,3,4],false),(4919131752989213764,3,[4,2,3],true),(723401728380766730,3,[1,3,4],false),(13889313184910721216,3,[0,3,4],false),(93823560602965,3,[3,1,2],false),(71776119077928960,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_15
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(8,[]),(0,[]),(2,[]),(3,[]),(1,[]),(9,[]),(7,[]),(4,[]),(6,[]),(11,[]),(10,[]),(12,[]),(0,[(2,2,3)]),(2,[(2,1,3)]),(1,[(1,2,3)]),(13,[]),(15,[]),(1,[(1,1,3)]),(1,[(3,1,3)]),(1,[(1,1,3),(1,2,3)]),(1,[(3,1,3),(1,2,3)]),(14,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(1,0,1)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(1,[(1,0,3),(2,4,1)]),(1,[(1,2,3),(1,0,3)]),(1,[(1,2,3),(3,0,3)]),(1,[(1,3,1),(3,0,4)]),(1,[(2,3,1),(1,4,2)]),(1,[(3,0,3),(1,4,2)]),(1,[(1,0,3),(1,2,3),(2,4,1)]),(1,[(1,2,3),(1,3,1),(3,0,5)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,7,9,10,11,12,13,14,15,18,19,21,23],[0,1,4,6,8,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,128,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608]
def s24_QM : List Nat := [1,2,16,64,256,65536,131072,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 36 36 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,3,6,5,4,2,7,10,12,11,36,37,38,9,13],[14,8,41,42,43,44,15,40,45,47,48,49,50,51,39,53],[16,17,18,19,20,21,46,52,59,60,22,23,24,25,26,27],[28,29,30,31,32,33,34,35,54,55,56,57,58,61]]
def s24_d_3:=[[w17,w183,w12,w2],[w17,w57,w12,w2],[w17,w0,w12,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 3 = s24_d_3.length := rfl
def s24_d_4:=[[w17,w56,w0,w12,w2],[w17,w38,w0,w3,w12],[w17,w90,w0,w12,w2],[w17,w183,w1,w3,w2],[w17,w57,w1,w3,w2],[w17,w0,w1,w3,w127],[w17,w0,w199,w3,w2],[w17,w0,w202,w3,w2],[w17,w0,w207,w12,w2],[w17,w0,w3,w97,w12],[w17,w0,w3,w349,w2],[w17,w0,w208,w12,w2],[w17,w0,w15,w12,w2],[w17,w0,w12,w2,w18],[w37,w0,w12,w2,w5],[w57,w12,w2,w5],[w0,w3,w12,w2,w365],[w0,w12,w2,w127,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 3) (nx := s24_x_3) (decHints s24_P 13 [0x1bac0b2b1b0b2b9c,0x2b11bcdbd]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 18 = s24_d_4.length := rfl
def s24_d_5:=[[w17,w56,w0,w1,w3,w2],[w17,w90,w0,w1,w3,w2],[w17,w0,w298,w1,w3,w2],[w17,w0,w1,w207,w3,w2],[w17,w0,w1,w3,w208,w2],[w17,w0,w1,w3,w15,w2],[w17,w0,w1,w3,w2,w20],[w17,w0,w1,w3,w2,w18],[w17,w0,w3,w12,w2],[w172,w0,w1,w3,w2],[w247,w0,w1,w3,w2],[w56,w0,w12,w2,w5],[w37,w0,w1,w3,w2,w5],[w38,w0,w3,w12,w2,w5],[w90,w0,w1,w2,w18,w5],[w90,w0,w12,w2,w5],[w57,w1,w3,w2,w5],[w0,w1,w3,w2,w127,w5],[w0,w1,w3,w2,w364],[w0,w199,w3,w2,w5],[w0,w202,w3,w2,w5],[w0,w3,w97,w12,w2,w5],[w0,w3,w348,w2,w5],[w0,w15,w12,w2,w5],[w0,w12,w2,w18,w5],[w1,w3,w346,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 18) (nx := s24_x_4) (decHints s24_P 146 [0xc2b37b79b0b78b7c,0x8cfcfbeb3c5bab7b,0x2bfb77abeb0ccb5b,0x44a9441bdb0b0c77,0xb0bac00100d00a11,0x5c1b17cc105d1c43,0x7d8aa81104c80102,0xb4c1cb8d112c112b,0x8b9d0e0844003b47,0xdb101899bad05c00,0xc0e18a1100330300,0x1e12c1a11fb6d1,0x330300110c9c]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 26 = s24_d_5.length := rfl
def s24_d_6:=[[w17,w0,w1,w3,w2],[w56,w0,w1,w3,w2,w5],[w106,w0,w1,w3,w2,w5],[w90,w0,w1,w3,w2,w5],[w73,w0,w1,w3,w2,w5],[w0,w1,w333,w3,w2,w5],[w0,w1,w3,w15,w2,w5],[w0,w1,w3,w2,w20,w5],[w0,w1,w3,w2,w18,w5],[w0,w3,w12,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 26) (nx := s24_x_5) (decHints s24_P 318 [0xc3cb3734b35b32b3,0x5b7b5b74b4b70e43,0x4b7ab4b735b8b31b,0x5030b9b3374b34b,0x10e06100ed6b002,0xeb01d094400dd3b0,0x121510b8c06c32e0,0xe3010114131003e,0xc0e06100fd6b0010,0x52020025403b0304,0x51b4d01c002c0825,0x4535220110156b12,0x20f05033a9225252,0xe060110f06b00202,0x102330030403013,0xfb1396e1dc11250e,0x1e25257b3d13b141,0x10106b151a925525,0x5db3b554458b2d22,0xec11cc15112121c1,0xb7c006c1e10303e1,0x1dc101bc3b114419,0x17897989881182c0,0xf10101eb0ec1066,0xb0ebb71bb1710c10,122]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 10 = s24_d_6.length := rfl
def s24_d_7:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 10) (nx := s24_x_6) (decHints s24_P 27 [0x2cb29b23c28b21e6,0x1bab7b8e6db66424,0x40b5e42b]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 162695019067736642
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(71777214294589695,5,[1,2,0],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,6,9],[0,2,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,64,512]
def s25_QM : List Nat := [1,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8191 3 13 8192 67117057 549755813887 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0xcfe0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 937608540804288
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,8,[1,2,3,4],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,8,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[6,7,10,12,14,16,17],[0,1,2,3,4,5,8,9,11,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,128,1024,4096,16384,65536,131072]
def s26_QM : List Nat := [1,2,4,8,16,32,256,512,2048,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_8:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x1afe0]) s26_cfg (LevelN_nil true s26_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 166072770328658510
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,64,512]
def s27_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_3:=[[w98,w0,w1,w3],[w6,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 2 = s27_d_3.length := rfl
def s27_d_4:=[[w0,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 2) (nx := s27_x_3) (decHints s27_P 4 [0x2130]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 11907891320213034
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (281470681808895,6,[1,3,0,2],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (264913582878960,5,[1,3,0],false) := mkSlice (w := 4) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (12297829382473034410,4,[2,3,4,1],true) := mkSlice (w := 1) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (225176545447116,3,[3,0,2],false) := mkSlice (w := 2) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (280375465148160,3,[1,0,2],false) := mkSlice (w := 8) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false),(281470681808895,6,[1,3,0,2],false),(14757395258967641292,5,[0,3,2,4],false),(264913582878960,5,[1,3,0],false),(12297829382473034410,4,[2,3,4,1],true),(1085102592571150095,4,[0,1,3,4],false),(18374966859414961920,4,[1,0,2,4],false),(868082074056920076,3,[0,3,4],false),(225176545447116,3,[3,0,2],false),(280375465148160,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(6,[]),(2,[]),(5,[]),(9,[]),(7,[]),(1,[(0,1,2)]),(2,[(2,1,3)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(1,[(0,0,1)]),(1,[(2,1,2)]),(0,[(0,1,2)]),(1,[(2,0,2)]),(3,[(3,1,2)]),(8,[]),(0,[(0,0,1)]),(0,[(2,1,2)]),(0,[(3,0,1)]),(3,[(0,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(2,1,2)]),(0,[(0,0,2),(3,4,1)]),(0,[(2,1,2),(3,4,0)]),(1,[(0,2,0),(3,4,1)]),(1,[(0,2,1),(3,4,0)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,9,10,11,14,17,19,21],[0,2,4,6,7,8,12,13,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,512,1024,2048,16384,131072,524288,2097152]
def s28_QM : List Nat := [1,4,16,64,128,256,4096,8192,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 28 28 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,0,2,3,4,5,7,6,28,42,8,32,29,31,33,34],[35,36,9,30,37,40,41,11,12,15,38,43,44,46,47,48],[49,51,13,14,39,45,52,53,55,56,60,10,16,17,18,19],[20,21,22,23,24,25,26,27,50,54,57,58,59,61,62,63],[64,65,66,67,68,69,70]]
def s28_d_3:=[[w0,w196,w2,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 1 = s28_d_3.length := rfl
def s28_d_4:=[[w235,w25,w0,w1,w2],[w17,w104,w25,w0,w1],[w17,w89,w51,w0,w3],[w17,w89,w0,w3,w2],[w17,w25,w51,w0,w1],[w17,w189,w0,w1,w2],[w17,w51,w0,w204,w3],[w17,w0,w144,w1,w2],[w17,w0,w193,w1,w3],[w17,w0,w310,w3,w2],[w17,w0,w1,w335,w2],[w246,w25,w0,w1,w2],[w180,w25,w1,w2,w5],[w89,w25,w0,w2,w5],[w89,w0,w3,w2,w5],[w25,w290,w0,w1,w2],[w25,w0,w196,w2,w5],[w25,w0,w1,w356,w2],[w25,w0,w1,w2,w212],[w25,w0,w1,w2,w158],[w51,w0,w1,w3,w158],[w0,w1,w2,w211,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 1) (nx := s28_x_3) (decHints s28_P 4 [0x808]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 22 = s28_d_4.length := rfl
def s28_d_5:=[[w232,w17,w0,w1,w3,w2],[w237,w17,w0,w1,w3,w2],[w241,w17,w0,w1,w3,w2],[w17,w104,w0,w1,w3],[w17,w33,w0,w1,w3,w2],[w17,w73,w0,w1,w3,w2],[w17,w58,w0,w1,w3,w2],[w17,w25,w0,w1,w2],[w17,w51,w0,w1,w3],[w17,w51,w0,w1,w3,w2],[w17,w0,w7,w1,w3,w2],[w172,w0,w1,w3,w2],[w104,w25,w0,w1,w2,w5],[w104,w0,w7,w1,w3,w5],[w98,w33,w0,w3,w2,w5],[w98,w25,w0,w1,w2,w5],[w98,w51,w0,w1,w3,w5],[w180,w0,w1,w3,w2,w5],[w89,w51,w0,w3,w2,w5],[w89,w0,w1,w3,w2,w5],[w89,w0,w3,w2,w5],[w284,w25,w0,w1,w2,w5],[w285,w0,w1,w3,w2,w5],[w288,w0,w1,w3,w2,w5],[w58,w25,w0,w1,w2,w5],[w58,w0,w7,w3,w2,w5],[w289,w0,w1,w3,w2,w5],[w25,w51,w0,w1,w2,w5],[w25,w0,w7,w1,w2,w5],[w25,w0,w1,w2,w211,w5],[w25,w0,w1,w2,w160],[w189,w0,w1,w2,w5],[w51,w0,w7,w1,w3,w5],[w51,w0,w204,w3,w2,w5],[w293,w0,w1,w3,w2,w5],[w0,w144,w1,w2,w5],[w0,w193,w1,w3,w2,w5],[w0,w308,w1,w3,w2,w5],[w0,w197,w1,w3,w2,w5],[w0,w197,w3,w2,w5],[w0,w1,w334,w2,w5],[w0,w1,w3,w2,w212],[w0,w1,w3,w2,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 22) (nx := s28_x_4) (decHints s28_P 125 [0x5251d5db9ba56fb0,0x3b06b25b0eb1b625,0x55001b0b1e080c26,0x22ba5d0b8b4b22,0xb34c03c91b02c1e1,0xbd802bcd9dbb8b3a,0x71c5cab10bbb719,0x118ac0045c74009c,0x411ad94b913b8d44,0x211221e16b95b7d4,0x24c6d3c00eb2c2]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 43 = s28_d_5.length := rfl
def s28_d_6:=[[w17,w0,w1,w3,w2],[w104,w0,w1,w3,w2,w5],[w98,w0,w1,w3,w2,w5],[w33,w0,w1,w3,w2,w5],[w73,w0,w1,w3,w2,w5],[w58,w0,w1,w3,w2,w5],[w25,w0,w1,w2,w5],[w51,w0,w1,w3,w2,w5],[w0,w7,w1,w3,w2,w5],[w0,w1,w3,w2,w20,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 43) (nx := s28_x_5) (decHints s28_P 311 [0xa4b4e05a58b5851b,0xb226b9b1e05b00ba,0x621e0a22fb1e03b2,0xf52011400260f232,0x552112ebab0022a0,0x3230f1122b51e2bb,0x22b0f520224002,0x253230e21c3d0c93,0x140f411001130e12,0x1130e1018c150f12,0xed130e10b8c9334d,0x1db16110f4110011,0x411333bdb22e10,0x33107b7b0dd226c4,0x4b7b7b33cc2dbc1,0xf005c4fd474740e,0x1ab1dc171bc0e00,0x205b5e070c7ec101,0x44c3c2c0e320f6c2,0x2210ddc066011400,0xc16c6b69b661cfc1,0x422bbfc7cec3cc1a,0x2337c0cbcb033400,0xf52e120e1fbcb32,0x190f143131180f17,0x9c51100122120101,1]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 10 = s28_d_6.length := rfl
def s28_d_7:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 10) (nx := s28_x_6) (decHints s28_P 22 [0x9b5b1e04b02b333b,0xde038b36b5e00b1b,8]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 2938075458727978
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s25_B s25_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,12,13,14,17,19],[0,2,4,6,7,8,9,10,11,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,4096,8192,16384,131072,524288]
def s29_QM : List Nat := [1,4,16,64,128,256,512,1024,2048,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x1efe0]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 13017315732766510
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,5,[1,3,2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,17,18,19,21],[0,4,6,7,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,32,256,512,1024,2048,4096,8192,131072,262144,524288,2097152]
def s30_QM : List Nat := [1,16,64,128,16384,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5:=[[w0,w1,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x5e0]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def stop_T : Nat := 1395836943573075020
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,3,11),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,5,4,1,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,9,[2,4,5,0,1],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[5,1,4,0,2],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,8,[1,5,3,0,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1080880403494997760,8,[0,4,5,1],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,4,1,3,0],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294967295,7,[1,3,0,4,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (361700864190383365,6,[5,4,1,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757395258967641292,6,[3,2,0,4,5],true) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18446744069414584320,6,[4,1,3,0,2],false) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (5787213827046133840,6,[5,4,1,3],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17294086455919964160,6,[4,5,1,0],false) := mkSlice (w := 12) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (16557098929935,6,[0,5,1,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (280375465148160,6,[1,0,5,2],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (252645135,6,[0,4,1,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4278255360,6,[1,0,4,2],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14355442858917939,6,[4,5,0,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,5,0,2],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4222189076152335,6,[0,5,1,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12297829382473034410,5,[4,5,1,3,2],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (16711935,5,[1,0,4,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (281470681743360,5,[0,1,2,3],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (360293467831665920,5,[4,5,1],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (5764695485306654720,5,[4,5,1],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (16492674420480,5,[0,5,1],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (251662080,5,[0,4,1],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (723401728380766730,4,[4,5,1,3],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (844437815230467,4,[0,4,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,3,4,5],true) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (57421771435671756,4,[2,0,4,5],true) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (67555025218437360,4,[5,1,4,0],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (187647121205930,4,[5,1,3,2],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (225176545447116,4,[0,3,5,2],true) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (14757170082422194176,4,[5,0,2,3],false) := mkSlice (w := 18) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (18374686483949813760,4,[5,0,2,1],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (2863311530,4,[4,1,3,2],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3435973836,4,[4,0,3,2],true) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,1,3,0],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (71777214277877760,4,[1,4,0,2],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (18374966855136706560,4,[4,0,2,1],false) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (216176080698999552,4,[0,4,5],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (289360691352306692,3,[3,4,5],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (1407396358717445,3,[5,1,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (14355223815585792,3,[5,0,2],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (361700864106168320,3,[4,1,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (14355442855575552,3,[4,0,2],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (4629771061636907072,3,[3,4,5],true) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (11038065953290,3,[5,1,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (57420895262343168,3,[5,0,2],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (3674937296789962752,3,[5,0,2],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (168430090,3,[4,1,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (5787213825698693120,3,[4,1,3],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (202116108,3,[3,4,0],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (13369548,3,[2,4,0],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (3674993371027341312,3,[4,0,2],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (16557098926080,3,[0,1,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (1095216660480,3,[1,0,2],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,9,[0,5,4,1,3],false),(18374966859414961920,9,[2,4,5,0,1],false),(71777214294589695,8,[5,1,4,0,2],false),(281470681808895,8,[1,5,3,0,2],false),(1080880403494997760,8,[0,4,5,1],false),(17361641481138401520,7,[5,4,1,3,0],false),(4294967295,7,[1,3,0,4,2],false),(361700864190383365,6,[5,4,1,3],false),(14757395258967641292,6,[3,2,0,4,5],true),(18446744069414584320,6,[4,1,3,0,2],false),(5787213827046133840,6,[5,4,1,3],false),(17294086455919964160,6,[4,5,1,0],false),(16557098929935,6,[0,5,1,3],false),(280375465148160,6,[1,0,5,2],false),(252645135,6,[0,4,1,3],false),(4278255360,6,[1,0,4,2],false),(14355442858917939,6,[4,5,0,2],false),(3674993371882992384,6,[4,5,0,2],false),(4222189076152335,6,[0,5,1,4],false),(12297829382473034410,5,[4,5,1,3,2],false),(16711935,5,[1,0,4,2],false),(281470681743360,5,[0,1,2,3],false),(360293467831665920,5,[4,5,1],false),(5764695485306654720,5,[4,5,1],false),(16492674420480,5,[0,5,1],false),(251662080,5,[0,4,1],false),(723401728380766730,4,[4,5,1,3],false),(844437815230467,4,[0,4,5],false),(13889313184910721216,4,[0,3,4,5],true),(57421771435671756,4,[2,0,4,5],true),(67555025218437360,4,[5,1,4,0],false),(187647121205930,4,[5,1,3,2],false),(225176545447116,4,[0,3,5,2],true),(14757170082422194176,4,[5,0,2,3],false),(18374686483949813760,4,[5,0,2,1],false),(2863311530,4,[4,1,3,2],false),(3435973836,4,[4,0,3,2],true),(17361641477096079360,4,[4,1,3,0],false),(71777214277877760,4,[1,4,0,2],false),(18374966855136706560,4,[4,0,2,1],false),(216176080698999552,4,[0,4,5],false),(289360691352306692,3,[3,4,5],true),(1407396358717445,3,[5,1,4],false),(14355223815585792,3,[5,0,2],false),(361700864106168320,3,[4,1,3],false),(14355442855575552,3,[4,0,2],false),(4629771061636907072,3,[3,4,5],true),(11038065953290,3,[5,1,3],false),(57420895262343168,3,[5,0,2],false),(3674937296789962752,3,[5,0,2],false),(168430090,3,[4,1,3],false),(5787213825698693120,3,[4,1,3],false),(202116108,3,[3,4,0],true),(13369548,3,[2,4,0],true),(3674993371027341312,3,[4,0,2],false),(16557098926080,3,[0,1,3],false),(1095216660480,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_56
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(9,[]),(16,[]),(6,[]),(19,[]),(21,[]),(14,[]),(33,[]),(15,[]),(28,[]),(22,[]),(3,[]),(31,[]),(5,[]),(41,[]),(26,[]),(35,[]),(13,[]),(11,[]),(12,[]),(43,[]),(36,[]),(10,[]),(25,[]),(20,[]),(24,[]),(27,[]),(0,[]),(45,[]),(2,[]),(4,[]),(37,[]),(18,[]),(44,[]),(16,[(2,2,3)]),(23,[]),(32,[]),(34,[]),(29,[]),(56,[]),(47,[]),(17,[]),(50,[]),(53,[]),(46,[]),(3,[(2,3,4)]),(30,[]),(52,[]),(20,[(2,1,3)]),(21,[(2,0,2)]),(15,[(2,0,2)]),(39,[]),(3,[(0,0,2)]),(3,[(2,3,4),(0,0,2)]),(3,[(2,1,3)]),(16,[(2,1,2)]),(7,[(3,1,2)]),(42,[]),(7,[(2,0,1)]),(4,[(1,1,3)]),(22,[(3,0,2)]),(2,[(1,0,3)]),(2,[(1,2,3)]),(16,[(2,0,2)]),(11,[(3,0,2)]),(3,[(1,0,3)]),(3,[(2,0,3)]),(3,[(0,0,3)]),(22,[(1,0,2)]),(2,[(2,3,4)]),(3,[(0,0,2),(2,1,3)]),(51,[]),(2,[(1,0,2)]),(16,[(0,1,2)]),(22,[(2,1,2)]),(2,[(1,0,3),(2,3,4)]),(2,[(2,3,4),(1,5,0)]),(22,[(1,0,1)]),(2,[(1,0,2),(2,3,4)]),(48,[]),(54,[]),(3,[(0,1,3)]),(4,[(1,2,3)]),(40,[]),(55,[]),(4,[(1,1,2)]),(2,[(1,3,2),(3,4,5)]),(3,[(2,3,4),(2,0,3)]),(1,[(1,2,3)]),(11,[(1,0,1)]),(38,[(2,2,3)]),(4,[(1,3,1),(3,0,4)]),(16,[(2,2,3),(2,1,2)]),(15,[(3,1,2)]),(2,[(1,0,2),(1,1,2)]),(2,[(1,1,2),(1,2,3)]),(2,[(1,2,0),(3,3,5)]),(2,[(1,3,0),(3,4,5)]),(1,[(1,1,3)]),(4,[(3,1,3)]),(7,[(0,0,2)]),(13,[(3,1,2)]),(2,[(1,1,2),(2,3,4)]),(2,[(1,2,3),(2,3,4)]),(2,[(2,3,4),(1,5,2)]),(7,[(0,2,0),(1,4,1)]),(2,[(1,0,2),(1,1,2),(2,3,4)]),(0,[(3,1,3)]),(2,[(1,1,2)]),(2,[(3,2,3)]),(10,[(3,1,2)]),(16,[(0,0,2)]),(4,[(1,1,2),(1,1,3)]),(3,[(0,0,1)]),(4,[(1,0,3)]),(6,[(0,2,3)]),(7,[(0,0,1)]),(23,[(2,1,2)]),(2,[(1,1,2),(1,2,0),(3,3,6)]),(3,[(3,0,3)]),(13,[(2,0,1)]),(16,[(0,0,1)]),(0,[(1,3,1),(3,0,5)]),(1,[(1,1,2),(3,3,5)]),(16,[(2,2,3),(2,0,2)]),(0,[(1,0,1)]),(2,[(3,0,3)]),(3,[(3,0,1)]),(10,[(3,0,2)]),(20,[(1,1,2)]),(56,[(2,1,2)]),(4,[(1,0,2),(3,3,4)]),(4,[(1,3,2),(3,0,4)]),(49,[]),(4,[(1,0,2)]),(12,[(0,0,2)]),(14,[(3,1,2)]),(15,[(1,1,2)]),(22,[(2,0,1)]),(0,[(1,3,1),(3,2,5)]),(1,[(1,1,4),(1,1,3)]),(1,[(1,3,1),(2,5,2)]),(1,[(1,3,4),(2,5,1)]),(3,[(1,3,0),(2,5,4)]),(1,[(1,4,1),(1,1,2),(3,3,6)]),(1,[(1,4,1),(3,3,5),(1,1,2)]),(4,[(1,3,1),(3,0,4),(1,1,2)]),(7,[(0,1,2)]),(7,[(2,1,2)]),(13,[(1,1,2)]),(16,[(3,1,2)]),(20,[(2,0,2)]),(24,[(3,0,2)]),(25,[(2,0,2)]),(25,[(3,0,1)]),(0,[(1,0,2),(3,3,5)]),(0,[(2,3,1),(1,5,2)]),(3,[(0,0,2),(2,0,3)]),(3,[(2,3,4),(3,0,3)]),(3,[(3,3,0),(1,5,4)]),(4,[(1,3,1),(2,4,2)]),(4,[(1,3,2),(3,1,4)]),(16,[(3,2,1),(1,4,3)]),(1,[(1,3,2),(1,4,1),(0,6,5)]),(2,[(1,1,2),(1,2,3),(2,3,4)]),(2,[(2,3,4),(1,5,2),(1,1,2)]),(3,[(2,3,4),(0,0,2),(2,0,3)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(4,[(1,0,1)]),(10,[(0,0,2)]),(11,[(3,0,1)]),(11,[(3,1,2)]),(12,[(2,1,2)]),(13,[(3,0,1)]),(14,[(0,0,2)]),(16,[(2,0,1)]),(20,[(3,1,2)]),(21,[(2,1,3)]),(22,[(3,0,1)]),(22,[(3,1,2)]),(23,[(1,0,1)]),(23,[(2,0,1)]),(23,[(3,0,2)]),(23,[(3,1,2)]),(25,[(3,1,2)]),(35,[(2,0,1)]),(0,[(1,0,1),(1,0,2)]),(0,[(1,0,1),(1,2,3)]),(0,[(1,0,1),(3,2,3)]),(0,[(1,0,2),(1,5,1)]),(0,[(1,0,2),(2,5,1)]),(0,[(1,0,3),(2,5,1)]),(0,[(1,0,3),(2,5,2)]),(0,[(1,1,2),(1,0,1)]),(0,[(1,1,2),(1,0,2)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,3),(1,0,1)]),(0,[(1,2,1),(0,3,5)]),(0,[(1,2,1),(3,0,5)]),(0,[(1,2,1),(3,3,5)]),(0,[(1,2,3),(1,0,2)]),(0,[(2,3,1),(1,5,0)]),(0,[(2,3,2),(1,5,0)]),(1,[(1,2,3),(1,1,4)]),(1,[(1,2,4),(1,2,3)]),(1,[(1,3,4),(2,5,2)]),(2,[(1,1,2),(0,3,5)]),(2,[(1,1,2),(3,3,5)]),(3,[(0,0,1),(0,1,3)]),(3,[(0,0,1),(1,3,5)]),(3,[(0,0,2),(0,0,3)]),(3,[(0,0,2),(0,1,3)]),(3,[(2,3,4),(3,0,5)]),(3,[(3,3,1),(1,5,4)]),(4,[(1,0,1),(2,4,2)]),(4,[(1,0,2),(1,0,1)]),(4,[(1,0,2),(1,1,3)]),(4,[(1,0,2),(3,1,3)]),(4,[(1,1,2),(1,0,2)]),(4,[(1,1,2),(3,0,4)]),(4,[(1,1,3),(1,0,1)]),(10,[(0,2,0),(1,4,1)]),(14,[(0,2,0),(1,4,1)]),(0,[(1,0,1),(1,2,3),(1,0,2)]),(0,[(1,0,2),(1,3,2),(2,5,1)]),(0,[(1,1,2),(1,0,1),(1,0,2)]),(0,[(1,1,2),(1,0,1),(1,2,3)]),(0,[(1,3,2),(1,2,1),(0,3,6)]),(0,[(1,3,2),(1,2,1),(3,0,6)]),(0,[(1,3,2),(1,5,1),(3,0,6)]),(1,[(1,3,1),(1,4,1),(2,6,2)]),(2,[(1,1,2),(3,3,5),(1,6,4)]),(2,[(2,3,4),(1,1,2),(0,3,6)]),(2,[(2,3,4),(1,1,2),(3,3,6)]),(3,[(2,3,4),(0,0,2),(0,0,3)]),(4,[(1,0,1),(1,3,1),(2,4,2)]),(4,[(1,0,2),(1,1,3),(1,0,1)]),(4,[(1,1,2),(1,0,2),(1,0,1)]),(4,[(1,1,2),(1,0,2),(1,1,3)]),(4,[(1,3,1),(1,1,2),(3,0,5)]),(2,[(2,0,3)]),(10,[(0,1,2)]),(10,[(2,0,1)]),(12,[(2,0,2)]),(21,[(3,0,1)]),(23,[(0,0,1)]),(24,[(3,1,2)]),(25,[(3,0,2)]),(38,[(0,2,3)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(1,0,3)]),(0,[(1,0,1),(3,2,5)]),(0,[(1,0,2),(0,3,5)]),(0,[(1,0,2),(1,0,3)]),(0,[(1,0,2),(1,3,5)]),(0,[(1,0,3),(1,5,1)]),(0,[(1,1,3),(1,0,2)]),(0,[(1,3,2),(1,5,1)]),(0,[(2,3,2),(1,5,1)]),(0,[(3,0,3),(1,5,1)]),(0,[(3,0,3),(1,5,2)]),(0,[(3,1,3),(1,0,2)]),(1,[(1,1,2),(1,1,3)]),(1,[(1,1,2),(3,4,5)]),(1,[(1,3,1),(1,5,2)]),(1,[(1,3,2),(3,1,5)]),(1,[(1,3,4),(1,5,1)]),(2,[(1,0,3),(1,2,3)]),(2,[(1,2,3),(2,0,3)]),(2,[(1,3,2),(2,5,0)]),(2,[(2,3,0),(1,5,2)]),(2,[(2,3,2),(1,5,0)]),(2,[(2,3,4),(2,0,3)]),(2,[(2,3,4),(3,5,0)]),(3,[(0,0,1),(0,0,2)]),(3,[(0,3,0),(3,5,1)]),(3,[(0,3,1),(1,5,0)]),(3,[(1,3,0),(0,5,1)]),(3,[(1,3,0),(0,5,2)]),(3,[(2,0,3),(0,1,3)]),(3,[(2,3,4),(0,0,3)]),(3,[(2,3,4),(3,0,1)]),(3,[(3,0,1),(2,1,3)]),(4,[(1,0,1),(1,4,2)]),(4,[(1,0,2),(2,3,4)]),(4,[(1,0,2),(3,1,4)]),(4,[(1,0,3),(2,4,1)]),(4,[(1,1,2),(1,0,1)]),(4,[(1,1,2),(3,3,4)]),(16,[(3,2,0),(1,4,3)]),(20,[(1,1,2),(2,1,3)]),(0,[(1,0,1),(0,3,5),(1,6,2)]),(0,[(1,0,1),(1,3,2),(0,6,5)]),(0,[(1,0,1),(2,3,2),(3,2,5)]),(0,[(1,0,1),(2,3,2),(3,3,5)]),(0,[(1,0,1),(2,3,2),(3,6,5)]),(0,[(1,0,1),(3,3,5),(1,6,2)]),(0,[(1,0,2),(1,3,1),(0,5,6)]),(0,[(1,0,2),(1,3,2),(0,3,5)]),(0,[(1,0,2),(1,3,2),(1,5,1)]),(0,[(1,0,2),(1,3,5),(2,6,1)]),(0,[(1,0,2),(2,3,1),(1,6,2)]),(0,[(1,0,3),(1,2,1),(0,5,6)]),(0,[(1,0,3),(1,5,1),(3,2,6)]),(0,[(3,0,3),(1,5,2),(1,2,1)]),(2,[(1,1,2),(3,3,5),(1,2,0)]),(2,[(1,2,0),(3,3,5),(1,6,4)]),(2,[(1,2,3),(2,3,4),(2,0,3)]),(2,[(1,3,2),(3,4,5),(2,5,0)]),(2,[(2,3,4),(1,2,0),(3,3,6)]),(2,[(2,3,4),(1,2,0),(3,5,6)]),(3,[(0,0,1),(2,0,3),(0,1,3)]),(3,[(0,0,2),(3,3,0),(1,6,4)]),(4,[(1,0,1),(1,0,2),(3,3,5)]),(4,[(1,0,1),(1,3,1),(1,4,2)]),(4,[(1,0,1),(1,4,2),(3,3,5)]),(4,[(1,0,2),(2,3,1),(3,1,4)]),(4,[(1,0,2),(3,3,4),(1,1,2)]),(4,[(1,0,2),(3,3,4),(1,3,1)]),(4,[(1,0,2),(3,3,4),(2,3,1)]),(4,[(1,0,2),(3,3,4),(2,3,4)]),(4,[(1,3,1),(3,0,4),(1,0,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,6,10,14,25,38,41,54,56,57,60],[7,9,11,12,22,24,27,29,36,40,45,46,55,59,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,64,1024,16384,33554432,274877906944,2199023255552,18014398509481984,72057594037927936,144115188075855872,1152921504606846976]
def stop_QM : List Nat := [128,512,2048,4096,4194304,16777216,134217728,536870912,68719476736,1099511627776,35184372088832,70368744177664,36028797018963968,576460752303423488,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 325 325 65535 11 16 65536 (ofL [281479271743489,4503668347895824,1099528405248]) (ofL [1152921504606846975,1152921504606846975,72057594037927935]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,8,1,3,6,5,2,10,15,11,7,9,4,21,13,29],[17,24,16,27,22,18,35,32,34,25,20,26,12,23,40,14],[41,51,44,43,19,46,49,36,48,54,37,45,50,31,53,64],[61,33,75,56,59,69,57,62,106,60,63,78,55,28,30,66],[92,73,83,67,38,71,68,70,93,79,325,326,58,327,328,329],[76,77,88,91,74,86,97,371,95,96,113,115,330,331,334,335],[336,372,374,424,72,87,100,107,332,333,337,340,344,354,360,368],[382,387,85,98,101,132,339,342,343,345,347,350,351,359,363,364],[369,370,373,381,386,47,81,82,119,338,341,346,355,356,357,358],[362,365,366,367,379,384,385,388,389,398,400,401,468,103,104,105],[111,133,161,348,349,352,353,361,375,380,383,399,409,415,439,441],[442,444,446,447,460,467,65,80,110,112,117,118,125,376,378,391],[394,395,397,402,407,411,413,414,416,417,419,420,430,438,443,445],[451,453,454,456,461,469,478,485,512,571,108,114,120,122,123,130],[377,390,392,393,396,405,408,410,412,418,422,423,425,426,428,433],[434,435,436,440,448,449,450,452,455,457,462,466,471,475,476,480],[482,484,506,515,519,522,526,558,569,572,597]]
def stop_d_3:=[[w136,w0,w8,w9],[w136,w1,w10,w9],[w136,w10,w8,w4],[w179,w0,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4:=[[w21,w6,w16,w7,w9],[w6,w81,w0,w8,w9],[w6,w29,w0,w8,w9],[w6,w182,w0,w8,w4],[w6,w108,w0,w8,w4],[w6,w16,w306,w4,w9],[w179,w0,w1,w5,w4],[w29,w25,w0,w8,w9],[w29,w25,w1,w10,w9],[w29,w25,w10,w8,w4],[w108,w25,w0,w8,w4],[w120,w0,w7,w8,w4],[w0,w7,w126,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 6 [0xf31f21f01ff0f31f,49]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 13 = stop_d_4.length := rfl
def stop_d_5:=[[w115,w6,w0,w7,w8,w4],[w24,w6,w14,w7,w1,w5],[w24,w6,w0,w7,w8,w4],[w24,w27,w0,w7,w8,w4],[w24,w14,w0,w7,w3,w8],[w24,w0,w7,w3,w36,w8],[w21,w6,w16,w7,w5,w4],[w21,w6,w16,w1,w2,w9],[w21,w6,w0,w7,w8,w9],[w21,w16,w0,w7,w3,w9],[w21,w16,w7,w3,w10,w4],[w166,w0,w7,w3,w8,w4],[w231,w0,w1,w3,w2,w40],[w168,w0,w7,w3,w10,w4],[w19,w117,w6,w0,w7,w4],[w19,w66,w6,w0,w7,w4],[w19,w6,w81,w0,w5,w4],[w19,w6,w29,w0,w5,w4],[w32,w6,w81,w0,w1,w5],[w32,w6,w29,w0,w1,w5],[w105,w6,w50,w0,w5,w4],[w174,w6,w107,w0,w5,w4],[w6,w42,w16,w2,w4,w9],[w6,w81,w0,w1,w5,w9],[w6,w81,w0,w5,w8,w4],[w6,w29,w0,w1,w5,w9],[w6,w29,w0,w5,w8,w4],[w6,w182,w0,w1,w5,w4],[w6,w108,w0,w1,w5,w4],[w6,w16,w7,w1,w4,w9],[w6,w16,w7,w8,w4,w9],[w6,w16,w52,w2,w4,w9],[w6,w16,w1,w28,w4,w9],[w6,w14,w0,w7,w8,w9],[w6,w14,w7,w1,w10,w9],[w6,w14,w7,w10,w8,w4],[w6,w14,w1,w2,w5,w129],[w6,w23,w0,w7,w8,w4],[w6,w30,w7,w8,w4,w9],[w6,w30,w1,w28,w4,w9],[w6,w30,w1,w2,w36,w9],[w6,w0,w7,w53,w8,w9],[w6,w0,w7,w125,w8,w4],[w6,w0,w7,w79,w8,w4],[w6,w0,w7,w36,w8,w9],[w6,w0,w7,w8,w130,w4],[w6,w0,w7,w8,w4,w132],[w6,w0,w7,w8,w4,w60],[w6,w0,w7,w8,w31,w9],[w6,w0,w7,w8,w13,w9],[w6,w0,w1,w2,w219,w9],[w6,w0,w1,w2,w40,w9],[w81,w0,w1,w94,w5,w4],[w29,w0,w1,w3,w10,w9],[w29,w0,w3,w10,w8,w4],[w29,w0,w3,w8,w9],[w108,w0,w3,w8,w4],[w16,w14,w52,w3,w2,w9],[w16,w23,w7,w3,w8,w4],[w16,w23,w1,w3,w28,w4],[w184,w0,w7,w3,w4,w9],[w23,w30,w7,w3,w8,w4],[w23,w30,w1,w3,w28,w4],[w23,w0,w7,w77,w8,w4],[w188,w0,w7,w3,w8,w4],[w120,w0,w7,w1,w5,w4],[w120,w0,w1,w2,w8,w4],[w25,w0,w1,w2,w40,w9],[w25,w1,w2,w10,w40,w4],[w0,w7,w1,w126,w5,w4],[w0,w7,w3,w40,w8,w9],[w0,w7,w3,w8,w114,w9],[w0,w7,w95,w8,w4,w9],[w0,w7,w77,w8,w4,w9],[w0,w1,w3,w2,w375,w102],[w0,w1,w95,w28,w4,w9],[w0,w1,w126,w2,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 13) (nx := stop_x_4) (decHints stop_P 57 [0x1f12f4b1ef0f0c0c,0x41f31f21f21f01f0,0xdf0f0df1f0dff0f,0x2f31f52f073f0cfe,0xe2f921fdc01f41ff,0x1fd2fabab4b4b32f,0x1df41f42f332b2b2,0x52f52f22f84b4ba3,0xdfdcabf2f0abf0df,0x81ff2ffa0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 77 = stop_d_5.length := rfl
def stop_d_6_0:=[[w164,w6,w0,w7,w1,w5,w4],[w64,w6,w0,w7,w1,w5,w4],[w115,w6,w0,w7,w1,w5,w4],[w115,w6,w0,w1,w2,w8,w4],[w24,w6,w14,w1,w2,w5],[w24,w6,w0,w7,w1,w5,w4],[w24,w6,w0,w1,w2,w8,w4],[w24,w27,w0,w7,w1,w5,w4],[w24,w27,w0,w1,w2,w8,w4],[w24,w44,w0,w3,w2,w8,w4],[w24,w14,w0,w7,w1,w3,w5],[w24,w14,w0,w1,w3,w2,w8],[w24,w0,w7,w3,w10,w8,w4],[w24,w0,w7,w3,w8,w4],[w24,w0,w1,w3,w2,w36,w8],[w24,w0,w1,w3,w2,w35],[w21,w6,w16,w1,w2,w5,w4],[w21,w6,w0,w7,w1,w5,w4],[w21,w6,w0,w7,w5,w8,w4],[w21,w6,w0,w1,w28,w5,w4],[w21,w6,w0,w1,w2,w8,w9],[w21,w16,w0,w7,w3,w5,w4],[w21,w16,w0,w1,w3,w2,w9],[w21,w16,w1,w3,w2,w10,w4],[w21,w0,w7,w1,w3,w10,w4],[w21,w0,w7,w3,w10,w8,w4],[w21,w0,w7,w3,w8,w9],[w21,w0,w1,w3,w28,w10,w4],[w21,w0,w1,w3,w2,w63,w10],[w21,w0,w1,w3,w2,w39],[w228,w6,w0,w1,w2,w5],[w116,w6,w0,w1,w2,w5],[w116,w27,w0,w1,w2,w5],[w166,w0,w1,w3,w2,w8,w4],[w230,w0,w1,w3,w2,w102,w13],[w167,w0,w7,w3,w39,w4],[w168,w0,w1,w3,w2,w10,w4],[w234,w0,w1,w3,w2,w5],[w19,w117,w6,w0,w1,w2,w4],[w19,w66,w6,w0,w1,w2,w4],[w19,w66,w0,w7,w3,w4],[w19,w6,w107,w0,w2,w5,w4],[w19,w6,w50,w0,w2,w5,w4],[w19,w6,w14,w0,w7,w5,w4],[w19,w6,w0,w7,w53,w5,w4],[w19,w6,w0,w7,w5,w4,w31],[w19,w6,w0,w7,w5,w4,w13],[w19,w41,w0,w7,w5,w4],[w19,w29,w0,w3,w5,w4],[w19,w0,w7,w3,w39,w4],[w19,w0,w7,w96,w5,w4],[w169,w6,w0,w7,w1,w5,w4],[w170,w6,w0,w1,w2,w5,w4],[w171,w0,w7,w3,w5,w4],[w55,w6,w0,w7,w1,w5,w4],[w245,w6,w0,w1,w2,w5,w4],[w32,w6,w0,w7,w1,w5,w31],[w32,w6,w0,w7,w1,w5,w13],[w32,w29,w0,w1,w3,w5],[w117,w6,w0,w7,w1,w5,w4],[w66,w6,w0,w7,w1,w5,w4],[w67,w6,w14,w0,w1,w2,w5],[w67,w6,w0,w7,w1,w5,w4],[w67,w6,w0,w1,w53,w2,w5],[w67,w14,w0,w7,w1,w3,w5],[w248,w6,w0,w1,w2,w4],[w173,w6,w0,w1,w2,w4],[w105,w6,w0,w1,w5,w4,w13],[w105,w41,w0,w1,w5,w4],[w105,w50,w0,w3,w5,w4],[w174,w6,w0,w1,w5,w4,w31],[w254,w29,w0,w1,w5,w4],[w6,w177,w0,w7,w1,w5,w4],[w6,w138,w0,w1,w2,w4,w9],[w6,w44,w0,w1,w2,w4,w9],[w6,w107,w0,w1,w210,w5,w4],[w6,w50,w0,w1,w101,w5,w4],[w6,w42,w0,w2,w8,w4,w9],[w6,w81,w0,w1,w5,w4],[w6,w81,w0,w1,w5,w4,w31],[w6,w29,w0,w1,w5,w4],[w6,w29,w0,w1,w5,w4,w13],[w6,w33,w123,w2,w5,w4],[w6,w16,w7,w1,w5,w4],[w6,w16,w7,w5,w8,w4],[w6,w16,w1,w28,w5,w4],[w6,w16,w1,w2,w8,w4,w9],[w6,w16,w1,w2,w4,w9],[w6,w14,w0,w7,w1,w5,w9],[w6,w14,w0,w7,w5,w8,w4],[w6,w14,w0,w1,w2,w8,w9],[w6,w14,w7,w1,w5,w10,w4],[w6,w14,w1,w2,w5,w10,w26],[w6,w14,w1,w2,w5,w131],[w6,w14,w1,w2,w10,w8,w4],[w6,w14,w1,w2,w10,w9],[w6,w186,w1,w2,w5,w4],[w6,w46,w7,w1,w5,w4],[w6,w46,w1,w78,w5,w4],[w6,w46,w1,w2,w5,w4],[w6,w23,w0,w7,w1,w5,w4],[w6,w23,w0,w1,w2,w8,w4],[w6,w119,w1,w2,w5,w4],[w6,w141,w1,w2,w5,w4],[w6,w142,w1,w2,w5,w4],[w6,w30,w7,w5,w8,w4],[w6,w30,w1,w28,w5,w4],[w6,w30,w1,w2,w5,w36,w4],[w6,w30,w1,w2,w8,w4,w9],[w6,w121,w1,w78,w5,w4],[w6,w0,w76,w7,w1,w5,w4],[w6,w0,w7,w1,w53,w5,w9],[w6,w0,w7,w1,w125,w5,w4],[w6,w0,w7,w1,w5,w84,w4],[w6,w0,w7,w1,w5,w79,w4],[w6,w0,w7,w1,w5,w130,w4],[w6,w0,w7,w1,w5,w4,w132],[w6,w0,w7,w1,w5,w4,w60],[w6,w0,w7,w1,w5,w31,w9],[w6,w0,w7,w1,w5,w13,w9],[w6,w0,w7,w1,w54,w4,w9],[w6,w0,w7,w1,w10,w4,w9],[w6,w0,w7,w1,w8,w4,w9],[w6,w0,w7,w53,w5,w8,w4],[w6,w0,w7,w5,w36,w8,w4],[w6,w0,w7,w5,w8,w4,w31],[w6,w0,w7,w5,w8,w4,w13],[w6,w0,w7,w54,w8,w4],[w6,w0,w7,w10,w8,w4],[w6,w0,w7,w8,w4,w9],[w6,w0,w198,w2,w54,w8,w4],[w6,w0,w92,w2,w10,w8,w4],[w6,w0,w52,w2,w8,w4,w9],[w6,w0,w1,w320,w2,w5,w4],[w6,w0,w1,w206,w2,w5,w4],[w6,w0,w1,w53,w2,w8,w9],[w6,w0,w1,w125,w2,w8,w4],[w6,w0,w1,w28,w8,w4,w9],[w6,w0,w1,w2,w5,w366,w4],[w6,w0,w1,w2,w5,w367,w4],[w6,w0,w1,w2,w5,w368,w4],[w6,w0,w1,w2,w5,w213,w4],[w6,w0,w1,w2,w5,w84,w31],[w6,w0,w1,w2,w5,w84,w13],[w6,w0,w1,w2,w5,w369,w4],[w6,w0,w1,w2,w5,w214,w4],[w6,w0,w1,w2,w5,w216,w4],[w6,w0,w1,w2,w5,w129,w4],[w6,w0,w1,w2,w5,w219,w4],[w6,w0,w1,w2,w5,w40,w4],[w6,w0,w1,w2,w112,w54,w4],[w6,w0,w1,w2,w112,w10,w4],[w6,w0,w1,w2,w113,w4,w9],[w6,w0,w1,w2,w79,w8,w4],[w6,w0,w1,w2,w218,w4,w9],[w6,w0,w1,w2,w36,w8,w9],[w6,w0,w1,w2,w376,w4,w31],[w6,w0,w1,w2,w102,w4,w13],[w6,w0,w1,w2,w8,w130,w4],[w6,w0,w1,w2,w8,w4,w132],[w6,w0,w1,w2,w8,w4,w60],[w6,w0,w1,w2,w8,w31,w9],[w6,w0,w1,w2,w8,w13,w9],[w6,w76,w7,w1,w5,w4],[w34,w0,w1,w2,w221,w4],[w34,w76,w1,w2,w5,w4],[w27,w0,w7,w1,w5,w63,w4],[w27,w0,w7,w10,w8,w4],[w27,w0,w1,w2,w5,w220],[w27,w0,w1,w2,w35,w4],[w266,w0,w1,w2,w35,w4],[w41,w29,w0,w1,w5,w4],[w41,w0,w7,w5,w8,w4],[w41,w0,w1,w2,w102,w4],[w267,w0,w1,w2,w5,w4],[w268,w0,w1,w2,w5,w4],[w44,w0,w1,w3,w2,w13,w9],[w42,w16,w0,w3,w2,w4,w9],[w42,w23,w0,w3,w2,w8,w4],[w275,w0,w3,w2,w5,w4],[w277,w0,w1,w3,w5,w4],[w29,w0,w1,w11,w3,w5,w4],[w29,w0,w1,w3,w5,w10,w4],[w29,w0,w1,w3,w5,w8,w4],[w29,w0,w1,w3,w5,w9],[w29,w0,w3,w5,w8,w4],[w108,w0,w1,w3,w5,w4],[w16,w14,w1,w3,w2,w9],[w16,w23,w1,w3,w2,w8,w4],[w16,w141,w1,w2,w5,w4],[w16,w91,w1,w3,w2,w4,w9],[w16,w0,w7,w1,w3,w4,w9],[w16,w0,w7,w3,w8,w4,w9],[w16,w0,w52,w3,w2,w4,w9],[w16,w0,w1,w3,w28,w4,w9],[w16,w7,w3,w10,w8,w4],[w16,w1,w3,w28,w10,w4],[w16,w1,w3,w2,w39,w4],[w16,w1,w96,w2,w5,w4],[w184,w0,w1,w3,w2,w4,w9],[w185,w0,w7,w3,w5,w4],[w14,w0,w7,w1,w3,w10,w9],[w14,w0,w7,w3,w10,w8,w4],[w14,w0,w7,w3,w8,w9],[w14,w0,w52,w3,w2,w8,w9],[w14,w0,w1,w3,w2,w5,w129],[w46,w142,w1,w2,w5,w4],[w23,w30,w1,w3,w2,w8,w4],[w23,w0,w7,w1,w3,w8,w4],[w23,w0,w7,w1,w77,w5,w4],[w23,w0,w7,w3,w8,w4],[w23,w0,w7,w3,w8,w4,w9],[w23,w0,w1,w3,w28,w8,w4],[w23,w0,w1,w77,w2,w8,w4],[w23,w1,w3,w2,w59,w4],[w119,w1,w345,w2,w5,w4],[w187,w0,w7,w3,w5,w8],[w188,w0,w1,w3,w2,w8,w4],[w141,w0,w1,w2,w5,w4],[w142,w0,w1,w2,w5,w4],[w120,w0,w1,w2,w5,w4],[w30,w0,w7,w3,w8,w4,w9],[w30,w0,w1,w3,w28,w4,w9],[w30,w0,w1,w3,w2,w36,w9],[w30,w7,w3,w10,w8,w4],[w30,w1,w3,w28,w10,w4],[w30,w1,w3,w2,w5,w114,w4],[w30,w1,w3,w2,w10,w36,w4],[w91,w0,w7,w3,w8,w4,w9],[w0,w296,w1,w3,w2,w5],[w0,w191,w7,w3,w5,w4],[w0,w7,w1,w94,w5,w4,w31],[w0,w7,w1,w3,w5,w40,w4],[w0,w7,w1,w3,w10,w13,w9],[w0,w7,w1,w77,w5,w4,w9],[w0,w7,w3,w5,w40,w8,w4],[w0,w7,w3,w5,w8,w114,w4],[w0,w7,w3,w5,w8,w163],[w0,w7,w3,w128,w8,w4],[w0,w7,w3,w79,w8,w4],[w0,w7,w3,w63,w10,w8,w4],[w0,w7,w3,w39,w8,w4],[w0,w7,w3,w39,w223,w4],[w0,w7,w3,w10,w36,w8,w4],[w0,w7,w3,w10,w8,w4,w13],[w0,w7,w3,w36,w8,w9],[w0,w7,w3,w8,w4,w60],[w0,w7,w3,w8,w13,w9],[w0,w7,w95,w5,w8,w4],[w0,w7,w96,w5,w8,w4],[w0,w52,w1,w77,w2,w5,w4],[w0,w1,w322,w2,w5,w4],[w0,w1,w331,w3,w5,w4,w9],[w0,w1,w3,w357,w5,w40,w4],[w0,w1,w3,w28,w5,w40,w4],[w0,w1,w3,w28,w5,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 1614 [0x5b81ff0ffbf0f90c,0xcb80df01f57b005,0x1f81f21ffb21f01f,0x1f01f4b731df31f3,0xb131fee0df4b41f4,0x112af4b884b4baba,0x1f4b21fee0df4b4b,0xdf2b2b3b0df0e4b4,0xb4b12f4b12f4bee0,0xd2f22f3b12b115b5,0xe2f9f0df22f8b0c7,0x1fe2fd2fa81f8b0c,0xb1b32f842f22f888,0x34b142f32fd2fcb3,0x19babab4b9b4b42f,0x10e2b32f1e2fdc0e,0x43bdb4b834b112b1,0x11557750e7871188,0xe10b07f4b44af52f,0x4f2b12b2b6c0e5d0,0x3f55b3f7b71155e,0x2b2b12b0e12b1122,0x8b8b1e2b03ff31df,0x3f0cf4f8b5dcd0df,0x3f0cc3f8bab0dfb,0x4b3c4e4b0c0c7799,0xb3c4bc3f241df1e,0x12b2b6c0e5d21121,0xfb7f0c0c770b0b2b,0x5d2210b70c0e890d,0xf970c2b12b2b6c0e,0x3c3c4beb13f6b9d3,0xf96b3c3c13fa90df,0x73f003f380df6bb3,0xf997750e787870c8,0xb8b4b4be3f8baf0d,0x4b720df4b4b3c4b8,0xd05f8b99e3f341df,0xb9c9cbc4b7d7d4b7,0xb996b3c4b4b3c4b4,0xf3fc2fe3f8b905f8,0xcbc7d5af7d7dbc7d,0xcd3f86ff4f96f99b,0xbc0e7da90df7d8bb,0x14fbcbc380df7d99,0x8ba90df13f04fc3f,0x8773b778b77557bc,0xf7ad870c80e718f,0xf23f18f718f718f5,0xc82e7ce0df877a0d,0xdf7a0df50f70e80,0xf15f718f990df799,0xe788778722f77a0d,0x5f7a0df35fad50f1,0x5bd2f5b390df35f1,0xf23f3b3b5b5c5b8c,0x3b3bf3f25f0e390d,0xd0df45f924fdd0df,0xdf45f833f0c43fb,0xcad0dfbc45f3ba5e,0x1df73f01f24f33f0,0x3b3b0e8558c6f863,0x521df33ffb2e0df,0x3bdb4e0df3bdb8,0x1f8800f24fdb0e3b,0xb3b0ed0f57b00db1,0xf873b3bcb5b81f3,0x7d0fd0f7d0f6b87d,0xf7752e7887787d0f,0x831df55f48f55f6a,0xe87877b7b7557757,0x7555c8c73b77ad73,0xdf1e73e87877b7b,0xfad8871e80c2e7be,0x34f75d7be0dfbe0d,0x1f1e71e81e7de0df,0x5fddde0df44f11f1,0xe7dd65f44f34f5b6,0x785f75f6b1e71e81,0xc1fa6f8b64f43f0c,0xf86f762fb6f8b58f,0xc77972f04f6b774,0x6b6b8b0c23f9924f,0xb54f0cbb75f0c64f,0xbbdc0cc1f74f96fb,0xdf870c62f72f14f,0xe86a0df770c776a,0x1f0e70c6a0dfad77,0xc0c885a0df88f0fc,0x33f0e80c885a0df0,0xf62f0e80c5a0dfad,0xf74fc2fc2f0c0c21,0x4fc2fc2f85fc1f75,0x55f62f45f72f15f3,0xbe2f54f1ec2f0c0c,0x125f880df0c0c8bb,0xfbca75f5b5caa5c1,0xcec35f44f931df85,0xc6f0a008b8b81fb,0xf8b98b00d6f8b98b,0x5a53b5b073f0e028,0x65faa5b7b5bc43f5,0x450df8b6bbc54f5b,0xb450df8bd0f1e0df,0xb0c81fc1fabc64f7,0x5c8b0c81f62f06f8,0x72f3bdcd6f81f74f,0x6b1ebc6b6b28f81f,0xdf380df6b0ebc6b,0x17c13b3b5b5caa38,0x2b2b8812b0e1551e,0x12b2b1e10c2b2b18,0xb1aa3b0e15531f1e,0x7d4b4b112b1aa112,0x4b3c4b4b994b4b7d,0xd3c3c0e73c873c4b,0xb8b4b4b74b71e3c0,0x12b100b4f2e4b448,0x431dfdc110013b3e,0xdf8d4fbb0df9bf3f,0x2b3c0e7d33554bb0,0x1df4beb08f7d332b,0xab338f08f7d95fc3,0x8f04f041df3e4bab,0xeb4b4be6f3c4b3c3,0xdfabab4b4b3c3ceb,0xc4b4b3c95f14f141,0xe2b333c4be6f4b3,0x1184f11b6fe31df1,0xb9b7c9ba11df2e3b,0x8575a5ff6f9b53f9,0x8441df1e83b1e858,0xb13b2b3b5b3b3b8,0xd4b9b0c78f9b23f1,0x25f32ff6f9b15f34,0xf34d4b9b0cf5f53f,0x181188ab8a5f9b35,0xf0e181e12b2b182b,0x13b3b882b4e18842,0xb73b777c7551e12b,0x838ab8b5f1b2b3b5,0xb9b887c7c87c1e83,0x33fab180d0b924f9,0xdf3e9b7c4b9b41f,0xb0e7c9b9b45fdc6d,0xc6f53f3d0df7c7c9,0xe83b1e853b857504,0xdf2b83363f94f42,0xf8d4fd4f11c5f966,0xabe7f4d882f0dfc5,0xf6f94f55f2f0dfab,0xf660dfd4fd4f4b4b,0xb0ce5fd4fd4f660d,0xf63fe7f4d814bab9,0xdb531dfc5f8a0fa5,0xc1e89b9b0e7511db,0xfd5f86c0e80e7c87,0x1e83b1e805072b0d,0x3b5b3b3b88ad8855,0x3b551e83b1e80507,0xaf0e7b3b7b7b0088,0x4b00f3b3b48f00f6,0x4b94f9b34fd5f19b,0x63f9b44f2b0df19b,0x8818188ab65f41b4,0x818190e12b2b182b,0xb5f122b71b2b0e18,0x840e8664ba0f9bab,0x280b0b6c0e5d889b,0xaf9fc91f5d91ffc2,0xf94b324bab36b8b5,0xab3e5f90b38f0f0d,0xa0df3dc868f4bab3,0xb5e83c29afab178f,0x9883c3c80e3c83c9,0xe82b4b4b84b3c89,0x31812b2b182b0e81,0x1a0f143fdc114b13,0x82b2b12b2b12b2b1,0x8188e4f14bab1331,0x31812b2b182b8811,0x8811818811ab1311,0x19b3e1812b2b182b,0xf2bfe0df12f52f0e,0xf54fdcab14b0d895,0x112babab2b2b9b9a,0xdf2b2b0e19b19b2b,0xb10e2b1a0f62fd31,0x30e1884f12b112b2,0x72f1f0df4b4b14b3,0xe4b690df2e4b9b9b,0xbab4b68f1e4be6f1,0xf0c788788ae0dfa,0x7f0e7990dfae0df5,0xd0d78b31df78f7b,0xb9b76c0e71e7c0e7,0xe7b771e2b005b119,0x30b92b4b2b2b5b70,0xb3e84bab30b30e4b,0x4e4b2e8999]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w0,w1,w3,w78,w217,w4],[w0,w1,w3,w2,w10,w40,w4],[w0,w1,w3,w2,w40,w102,w4],[w0,w1,w3,w2,w40,w8,w9],[w0,w1,w3,w2,w40,w9],[w0,w1,w3,w2,w8,w114,w9],[w0,w1,w341,w2,w5,w4],[w0,w1,w209,w2,w5,w35,w4],[w0,w1,w209,w2,w35,w4],[w0,w1,w95,w28,w5,w4],[w0,w1,w95,w2,w8,w4,w9],[w0,w1,w343,w2,w5,w4],[w0,w1,w155,w78,w5,w4],[w0,w1,w126,w2,w5,w4],[w0,w1,w344,w2,w5,w4],[w0,w1,w77,w2,w8,w4,w9],[w0,w83,w3,w2,w35,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 110 [0xaf481140e180e488,0xf44b4f90f3042b88,0xb1b28f7afb4f4b68,0x4f2f44b4f2e4b441,0xd70040beb9af3bdc,0x21dfaa3b5b73b77a,0x88783b5b0eb90df4,0x31dff5fa4fa4f3e7,0x7005bcb5bf5f78fb,0xf58f003e788787,0xe707000f3b3b06f,0xdddc5b5b81fe5f5b,0x3131]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 273 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w85,w19,w0,w7,w3,w5,w4],[w85,w0,w7,w3,w5,w8,w4],[w85,w110,w1,w3,w2,w5,w4],[w80,w6,w0,w1,w2,w5,w54,w4],[w80,w6,w0,w1,w2,w5,w10,w4],[w80,w27,w0,w1,w2,w5,w4],[w80,w0,w83,w3,w2,w5,w4],[w227,w0,w83,w3,w2,w5,w4],[w164,w6,w0,w1,w2,w5,w4],[w64,w55,w0,w1,w3,w2,w5,w4],[w64,w6,w0,w1,w2,w5,w4],[w64,w34,w0,w1,w2,w5,w4],[w64,w14,w0,w1,w3,w2,w5],[w64,w0,w7,w1,w3,w5,w4],[w64,w0,w1,w61,w3,w5,w4],[w115,w6,w0,w1,w2,w5,w4],[w165,w0,w1,w3,w2,w5,w59,w4],[w165,w0,w1,w3,w2,w59,w4],[w24,w135,w0,w1,w3,w2,w5],[w24,w6,w0,w1,w2,w5,w4],[w24,w27,w0,w1,w2,w5,w4],[w24,w44,w0,w1,w3,w2,w5,w4],[w24,w14,w0,w1,w3,w2,w5],[w24,w0,w7,w1,w3,w5,w10,w4],[w24,w0,w7,w1,w3,w5,w4],[w24,w0,w93,w1,w3,w2,w5],[w24,w0,w1,w3,w2,w10,w8,w4],[w24,w0,w1,w3,w2,w10,w9],[w24,w0,w1,w3,w2,w8,w4],[w21,w6,w0,w1,w2,w5,w8,w4],[w21,w6,w0,w1,w2,w5,w4],[w21,w16,w0,w1,w3,w2,w5,w4],[w21,w82,w0,w1,w3,w2,w5],[w21,w0,w7,w1,w3,w5,w4],[w21,w0,w7,w3,w5,w8,w4],[w21,w0,w1,w3,w28,w5,w4],[w21,w0,w1,w3,w2,w10,w8,w4],[w21,w0,w1,w3,w2,w10,w4],[w21,w0,w1,w3,w2,w8,w9],[w116,w0,w1,w3,w2,w5],[w116,w0,w1,w3,w2,w5,w10],[w229,w0,w1,w3,w2,w35,w4],[w134,w27,w0,w1,w2,w5,w4],[w134,w44,w0,w3,w2,w5,w4],[w167,w0,w1,w3,w2,w39,w4],[w135,w27,w0,w1,w2,w5,w4],[w233,w0,w1,w3,w2,w5,w4],[w236,w0,w1,w3,w2,w59,w4],[w65,w67,w0,w1,w3,w2,w4],[w65,w0,w1,w3,w2,w35,w4],[w65,w109,w1,w3,w2,w5,w4],[w238,w0,w1,w3,w2,w5,w4],[w239,w0,w1,w3,w2,w5,w4],[w240,w0,w1,w3,w2,w5,w4],[w19,w66,w0,w1,w3,w2,w4],[w19,w6,w14,w0,w1,w2,w5,w4],[w19,w6,w0,w7,w5,w4],[w19,w6,w0,w1,w53,w2,w5,w4],[w19,w6,w0,w1,w2,w5,w4,w31],[w19,w6,w0,w1,w2,w5,w4,w13],[w19,w41,w0,w1,w2,w5,w4],[w19,w50,w0,w3,w2,w5,w4],[w19,w14,w0,w7,w3,w5,w4],[w19,w82,w0,w7,w3,w5,w4],[w19,w0,w7,w3,w5,w4,w13],[w19,w0,w1,w3,w2,w39,w4],[w19,w0,w1,w96,w2,w5,w4],[w242,w0,w1,w3,w2,w5,w4],[w243,w0,w1,w3,w2,w5,w4],[w169,w6,w0,w1,w2,w5,w4],[w170,w0,w1,w3,w2,w5,w4],[w244,w0,w1,w3,w2,w5,w4],[w171,w0,w1,w3,w2,w5,w4],[w55,w32,w0,w1,w3,w2,w4],[w55,w6,w0,w1,w2,w5,w4],[w55,w34,w0,w1,w2,w5,w4],[w55,w0,w7,w1,w3,w5,w4],[w55,w0,w1,w61,w3,w5,w4],[w55,w0,w1,w150,w3,w2,w5,w4],[w55,w0,w1,w3,w2,w10,w4],[w32,w6,w0,w7,w1,w5,w4],[w32,w6,w0,w1,w2,w5,w31],[w32,w6,w0,w1,w2,w5,w13],[w32,w34,w0,w1,w2,w5,w4],[w32,w0,w7,w1,w3,w5,w13],[w32,w0,w1,w3,w2,w59,w4],[w32,w0,w1,w124,w2,w5,w4],[w117,w6,w0,w1,w2,w5,w4],[w66,w6,w0,w1,w2,w5,w4],[w66,w0,w7,w1,w3,w5,w4],[w66,w0,w1,w3,w2,w10,w4],[w67,w6,w0,w1,w2,w5,w4],[w67,w14,w0,w1,w3,w2,w5],[w67,w0,w7,w1,w3,w5,w4],[w173,w0,w1,w3,w2,w4],[w105,w0,w1,w3,w5,w4,w13],[w6,w259,w0,w1,w2,w5,w4],[w6,w261,w0,w1,w2,w5,w4],[w6,w177,w0,w1,w2,w5,w4],[w6,w138,w0,w1,w2,w5,w54,w4],[w6,w138,w0,w1,w2,w5,w4],[w6,w44,w0,w1,w2,w5,w10,w4],[w6,w44,w0,w1,w2,w5,w4],[w6,w45,w0,w7,w1,w5,w4],[w6,w45,w0,w1,w2,w5,w31],[w6,w45,w0,w1,w2,w5,w13],[w6,w107,w0,w1,w2,w5,w4],[w6,w107,w0,w1,w2,w5,w4,w31],[w6,w50,w0,w1,w2,w5,w4],[w6,w50,w0,w1,w2,w5,w4,w13],[w6,w42,w0,w1,w2,w5,w4],[w6,w42,w0,w1,w2,w5,w4,w9],[w6,w278,w0,w1,w2,w5,w4],[w6,w33,w14,w1,w2,w5,w4],[w6,w33,w0,w1,w2,w5,w4,w9],[w6,w16,w0,w1,w2,w5,w4],[w6,w16,w1,w2,w5,w8,w4],[w6,w16,w1,w2,w5,w4],[w6,w14,w0,w7,w1,w5,w4],[w6,w14,w0,w1,w2,w5,w8,w4],[w6,w14,w0,w1,w2,w5,w26],[w6,w14,w0,w1,w2,w5,w9],[w6,w14,w1,w2,w5,w10,w4],[w6,w46,w0,w1,w2,w5,w4],[w6,w46,w1,w2,w5,w4],[w6,w46,w1,w2,w5,w4,w26],[w6,w23,w0,w1,w2,w5,w4],[w6,w30,w1,w2,w5,w8,w4],[w6,w121,w1,w2,w5,w4,w26],[w6,w0,w109,w1,w2,w5,w4],[w6,w0,w110,w1,w2,w5,w4],[w6,w0,w76,w1,w2,w5,w4],[w6,w0,w122,w1,w2,w5,w4],[w6,w0,w195,w1,w2,w5,w4,w9],[w6,w0,w7,w1,w94,w5,w4],[w6,w0,w7,w1,w11,w5,w4],[w6,w0,w7,w1,w53,w5,w4],[w6,w0,w7,w1,w5,w54,w4],[w6,w0,w7,w1,w5,w10,w4],[w6,w0,w7,w1,w5,w8,w4],[w6,w0,w7,w1,w5,w4,w31],[w6,w0,w7,w1,w5,w4,w13],[w6,w0,w7,w1,w5,w4,w26],[w6,w0,w7,w1,w5,w4,w9],[w6,w0,w7,w5,w8,w4],[w6,w0,w198,w1,w2,w5,w54,w4],[w6,w0,w92,w1,w2,w5,w10,w4],[w6,w0,w313,w1,w2,w5,w4,w31],[w6,w0,w147,w1,w2,w5,w4,w13],[w6,w0,w52,w1,w2,w5,w4,w9],[w6,w0,w1,w148,w2,w5,w4],[w6,w0,w1,w319,w94,w5,w4],[w6,w0,w1,w200,w2,w5,w4],[w6,w0,w1,w94,w2,w5,w4,w9],[w6,w0,w1,w123,w2,w5,w4],[w6,w0,w1,w61,w11,w5,w4],[w6,w0,w1,w151,w2,w5,w4],[w6,w0,w1,w11,w2,w5,w4,w9],[w6,w0,w1,w340,w2,w5,w4],[w6,w0,w1,w53,w2,w5,w8,w4],[w6,w0,w1,w53,w2,w5,w26],[w6,w0,w1,w53,w2,w5,w9],[w6,w0,w1,w342,w2,w5,w4],[w6,w0,w1,w125,w2,w5,w4],[w6,w0,w1,w352,w2,w5,w4],[w6,w0,w1,w28,w5,w8,w4],[w6,w0,w1,w210,w5,w4,w31],[w6,w0,w1,w101,w5,w4,w13],[w6,w0,w1,w78,w5,w4,w26],[w6,w0,w1,w2,w5,w112,w4],[w6,w0,w1,w2,w5,w54,w4,w26],[w6,w0,w1,w2,w5,w84,w4],[w6,w0,w1,w2,w5,w113,w4],[w6,w0,w1,w2,w5,w79,w4],[w6,w0,w1,w2,w5,w10,w4,w26],[w6,w0,w1,w2,w5,w218,w4],[w6,w0,w1,w2,w5,w36,w8,w4],[w6,w0,w1,w2,w5,w35,w4],[w6,w0,w1,w2,w5,w8,w4,w31],[w6,w0,w1,w2,w5,w8,w4,w13],[w6,w0,w1,w2,w5,w377,w4],[w6,w0,w1,w2,w5,w103,w4],[w6,w0,w1,w2,w5,w130,w4],[w6,w0,w1,w2,w5,w4,w162],[w6,w0,w1,w2,w5,w4,w131],[w6,w0,w1,w2,w5,w4,w378],[w6,w0,w1,w2,w5,w4,w379],[w6,w0,w1,w2,w5,w4,w226],[w6,w0,w1,w2,w5,w4,w132],[w6,w0,w1,w2,w5,w4,w60],[w6,w0,w1,w2,w5,w4,w133],[w6,w0,w1,w2,w5,w31,w26],[w6,w0,w1,w2,w5,w31,w9],[w6,w0,w1,w2,w5,w13,w26],[w6,w0,w1,w2,w5,w13,w9],[w6,w0,w1,w2,w54,w8,w4],[w6,w0,w1,w2,w54,w4,w9],[w6,w0,w1,w2,w10,w8,w4],[w6,w0,w1,w2,w10,w4,w9],[w6,w0,w1,w2,w35,w4],[w6,w0,w1,w2,w8,w4,w9],[w6,w76,w1,w2,w5,w4],[w258,w0,w109,w1,w2,w5,w4],[w260,w0,w110,w1,w2,w5,w4],[w263,w0,w122,w1,w2,w5,w4],[w265,w0,w1,w151,w2,w5,w4],[w34,w0,w7,w1,w5,w4],[w34,w0,w1,w61,w5,w4],[w34,w0,w1,w150,w2,w5,w4],[w34,w0,w1,w2,w5,w4,w9],[w27,w44,w0,w1,w2,w5,w4],[w27,w45,w0,w1,w2,w5,w4],[w27,w0,w7,w1,w5,w10,w4],[w27,w0,w7,w1,w5,w4],[w27,w0,w92,w1,w2,w5,w4],[w27,w0,w93,w1,w2,w5,w4],[w27,w0,w1,w2,w5,w63,w4],[w27,w0,w1,w2,w5,w103,w4],[w27,w0,w1,w2,w5,w4,w26],[w27,w0,w1,w2,w5,w4,w60],[w27,w0,w1,w2,w10,w8,w4],[w27,w0,w1,w2,w10,w4,w9],[w41,w45,w0,w1,w2,w5,w13],[w41,w50,w0,w1,w2,w5,w4],[w41,w0,w7,w1,w5,w4],[w41,w0,w7,w1,w5,w4,w13],[w41,w0,w147,w1,w2,w5,w4],[w41,w0,w1,w101,w5,w4],[w41,w0,w1,w2,w5,w8,w4],[w99,w76,w1,w3,w2,w5,w4],[w273,w0,w1,w3,w2,w39,w4],[w44,w33,w0,w3,w2,w5,w4],[w44,w0,w1,w3,w2,w5,w4,w13],[w44,w0,w1,w3,w2,w4,w9],[w44,w0,w3,w2,w10,w8,w4],[w274,w0,w1,w3,w2,w5,w4],[w45,w0,w7,w1,w3,w5,w13],[w45,w0,w1,w3,w101,w5,w13],[w45,w0,w1,w3,w2,w5,w161],[w50,w33,w0,w3,w2,w5,w4],[w50,w0,w1,w3,w101,w5,w4],[w42,w33,w0,w3,w2,w5,w4],[w42,w14,w0,w1,w3,w2,w5],[w42,w14,w0,w1,w3,w2,w5,w9],[w42,w23,w0,w1,w3,w2,w5,w4],[w42,w0,w1,w3,w2,w5,w13],[w42,w0,w1,w3,w2,w10,w4],[w42,w0,w3,w2,w8,w4,w9],[w276,w0,w1,w3,w2,w5,w4],[w29,w0,w1,w3,w5,w4],[w29,w0,w1,w3,w5,w4,w13],[w33,w23,w1,w3,w2,w5,w4],[w33,w0,w148,w3,w2,w5,w4],[w33,w0,w123,w3,w2,w5,w4],[w279,w0,w1,w3,w2,w5,w4],[w282,w0,w1,w3,w2,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 273) (nx := stop_x_6) (decHints stop_P 8412 [0x34b4b36c4b34b4b3,0x4bab11ab0c4b5d0c,0x5d5d4b4b880b0b1e,0x83c3882e4b5d4b4b,0xb81332df10e87783,0xb5e83c3c88228aba,0x4b84b0e80e3c83c9,0x5b5511335b5b884b,0x7b3b3b1e4b1b1b5b,0xc1df7b7b8bfb2cf0,0xf558b3b3cf05cbaf,0x5077b7b7cba73f1c,0x113b2b992b5b5b05,0x115b2b2b77aa113b,0x22b03b3b02b2b5b,0x23b113b2b992b077,0x2b2b7721b22dbdb2,0x92b077022b03b3b0,0x21e3b223b113b2b9,0x3b3b2b2b770e22b2,0x8ba00a055007b7b0,0xcb773bcb8c3b8b99,0x77da0dff0f1e7bdb,0xb11b63b6cb5ccb8c,0x55007b7b03b3b623,0xb5b3b5b998ba00a0,0xf557b7b5bcb553bc,0xb3bcb5b775b0df01,0x98b2002055070073,0x85b5b223b113b5b9,0x563b3bcb5b1e2558,0x5220e645b667b1e0,0xb55454b0e5180df7,0x1e239930b330b9b9,0x1fdc22ab11ab9779,0xb29b2e4b24b9b4b0,0x1e293394b9b77224,0xe23b113b97793993,0x775b4b1e2555b5b1,0xfb5cb003b7b03b3b,0xb998b8b778b00cb5,0xb11dbcb7b7ba00a8,0xfb80df21f1e7b2b2,0xb8c81f1dcb8c1d31,0x111bb0f004b8ccbc,0xc2c0311304bdb016,0xbdb11f7f4b399302,0xb4bcbcb444b4b44d,0x55f544b114b2b2b4,0x55452b57b0e510e5,0x55b007b7b0141154,0x998b5b778b05b5fb,0x7b7b5bcb55a00a5b,0x12f41f5b555b5bdb,0x1dcb5b1d22fb80df,0x70075bcbcb5b81f,0xb5b992b5b112b055,0xd7b7b5b5b553b003,0xe2f7b0dfd2f555b1,0xb5b7b0df1d2b5b1d,0xdf9b5b2265b2112,0x656132f5b644b43,0xb566005b667b6806,0xe5db5542b57b0e52,0xdf42f5454b41f7b0,0x1ab4b447b452fa80,0xe1d2f9d0dff2f0b,0x2334b4b30babab0b,0x4b110b110b977932,0xb42f4b12f9d0df4b,0x4be4f3c4b2b2b3e4,0x6114bb80df2b2b4b,0xb665b5b553667221,0x3f45b2b5b7b5b5b7,0xf2f042b440e2b440,0x11dfe2f3e0df32f,0x45b5b441441c444b,0xe42b12b1cb3e11e,0x442af44ab843341c,0x4b4b52f422f3e0df,0xcbcb42b444b4be4f,0x42bb4f1e4b43e0df,0x3ff4fdba8bfb4b3f,0xb7b077e3f76f13fd,0x8b998ba77a055007,0xcbcbdbcb77a8bbba,0x7776fc3f88dbdb77,0x851b0861dcbcb76f,0x886ff4f864dbcb3b,0x656a22df86f3f05f,0x1b0df2b0e877221e,0x9b98840e84423f48,0x929b2e23abab394b,0xdc4b0e20b330b977,0xe4b24b883c96fc3f,0x770e29b4b224b9b2,0x783abab383c9b811,0xbab339b3abab9b87,0xf23c04fd3fdc0e29,0x3c3b0df22e3c8805,0xf9b124b772dc889b,0x84b9b80e29b19b14,0xb9b3abab387781e2,0x3fdc22ab339b3aba,0xb77883e2883ca6f1,0xf3419b4b9b19b0e4,0x4b9e0dfa6f804f86,0xf7f42b442c410044,0xdf96f4844dbdb44,0xf42bdb492fdb149e,0x3fdc441b1449b4b6,0x1e41114f2b1f3f1e,0x21e644114b12bcb1,0x75f21df81e29e61e,0x8be254545858525f,0xe540e546567e4787,0x1df5841252140e11,0xb552b1435f5755f2,0x3311fcf113dd1542,0x441b11310b3a1dda,0x112b115b11dddd1b,0xb59510e53f1df7b5,0x2b151555b55b5152,0x2e58f1df1513b3e1,0x550e311315590df8,0xb1012c011015b051,0xebd1b441b112b10,0x5330d4e133f2b16c,0x515151d554f1df7b,0x3b0e1555b5152b59,0x300554c750322355,0x40e51b661b45350b,0x19d044144140e155,0xe13193012c031130,0xe244b2e11e9df7f0,0x642b11710e214450,0x1344118488455416,0xb3a1dda3311fcf1,0xd1b441b330e15331,0xb344112b11551ddd,0xb443b3b6655333b3,0x3066042bdb4842b2,0x5310b30170310e01,0x140e1553b3b06605,0xb0e03b3066044144,0x645630b0b3077033,0x1442b2b40e3b0220,0x12210022042b9b44,0x1b55310b30170e0,0xb1e12b1553b3b1b0,0x551262623b13b113,0x224166412b7b1441,0x2b144f821df33144,0xadb5058bdb51165f,0x8bbb8b43fbdeb0df,0xc98b8bbb8bbb8bbb,0x8bbb8becbbbb0c90,0xc8b1ebb8b0e0cbb,0x54f5d64f5d0cecec,0xcecec0c8b1ebb8b,0xbbbb0c43f5dc1f5d,0xcbb8bbb8bbb0c8b,0xfacba8bcbaec0cec,0xdf7b7b8bacb07b54,0xb0c8b75f8b64f1d1,0xcf558bacb0534ff,0xc8b85f8bc1f980df,0x55077b7b744ffb0,0xfb4664474b994b44,0x44b4b62f4b4b74fb,0x24b18155244b0e47,0x21df40e2330e2662,0xbfc3fc3144185f9,0xd34b4b6c8d9b9b0b,0x6cd6fb7f6c0c36c8,0x6c6cab11ab0c0c6c,0x4b5d4b6c43fab0df,0xa0f6c8b0df6c2e8d,0x36c3b22df6cfc36c,0x91f34b4b880b0bfc,0x16cab0c6c5d0c36c,0x5d6c6cabab6c172f,0x91f5d91f6c4b4b0e,0xb3c4b0b0b4b4b91f,0xcd0df0e4b34b34b4,0x34e4b6c0e4b5dc1f,0xf4b74f4b4b34b34b,0x7f0c4b0c4b0c8b0d,0xab4bab3c4b62f4bb,0x5b04b4b65f4b1ab1,0x2b10b1012c04401,0xebd1b441b002112,0x711220e172f2b16c,0xeba77a3b3b055033,0x1bcbcb1b77eb0b0b,0x6cd6f6c3a0dffbfb,0x3307c7c3b773b6c,0x310b30170240e022,0x2bd441bdbd366322,0x304414410e24222b,0x30b0b30770300303,0xb5b45b5b36630220,0x7b04b448c44841e4,0x5c0e05cfb055007b,0xacbcba778b998b3b,0xc0e5d28f1e7b5c5c,0x5508c5c5d5c5c775,0xb22310b301701e20,0x2185af980df1b661,0x10e310db112b711e,0x10b30170310e0130,0x5513b3b1b001b553,0x10e0220330112b11,0x661b22310b301702,0x2238f2b26c0ebd1b,0xe12626212b710e21,0xb117122115511660,0x12b13b3b5b5b3b12,0x3bfb055007b3b01,0xba553b998b3b3b0e,0x5f553b7b3b5cacb3,0xb5d3b3b773b0e5d9,0xe022055070015b3,0xe3b13b1223b19121,0xe2122c7f2553b10,0x213193933113b13b,0xb14b12291711e23,0x2bfc195f121df22b,0x210e22b22b12b2b2,0x3212e2933119b2b2,0xb3b13b1229171319,0xe22b2553b3b0e23,0xb1b213b3b10e212b,0x503b3b121b3b1b63,0x2203b113b100101,0xe5225112b11e5440,0x76b78f755b52b570,0x96b6b8e1df6bf6b9,0xb8b776b8b6bbc6b9,0x6b84fbcbc1e6bec6,0xb0ebc0e6b53fbcbc,0xe06b0c6b6becec6,0xa5cacba6baa700aa,0xb84f1ea6b6b9d5ca,0xaa0e03b3b6b5c6,0x3b2ea3ba3ba6baa8,0x1811e3b6b53faa3b,0x2210015ae1df5107,0xb5caa3b0e18b1911,0xbeb90b5b2e13b3b5,0x3c0b4b0b0b6b0b80,0xbeb1e0b53f6bebeb,0x6b3c3cf6f3c2eeb6,0x3113019d0abab3c,0x100611603193012c,0x5506160e11e9db0f,0xb39937b777b37730,0xb2b3b3baa3b3b2b5,0x5c00aa05b3b5b3b2,0x98b8b778b005c5a5,0x15c5ca00a7b7b8b9,0xa0dfa5f1e7b2b2b1,0xbcb5cca0df34f5cc,0x8b03b5a53b00aa0c,0xa00a553b998b3b77,0x1d3b553b3b7b3b5c,0x4f3b4b0dfb5f3b1d,0x10b13bcb3b4b0df4,0xe191713223312b39,0x5f021df2b2b0b190,0xe2b12b2b12b3c1b,0x4504b113c65f1e1,0x11e51e0660411414,0x5652b0e59d57b50e,0xbaafb055007b7b06,0xfa8bcba778b998b3,0x1d88c5f1d7773f73,0xf1d772a0df63f94f,0xb1b00db4cbcb2a0d,0xdb6c6c1e64eb2c41,0x6cd5f8494f980df4,0xb391fc17c440d48,0x312291711e232131,0x1863f2a0df2b20b3,0xb2b12b2b22bd5f3c,0x544b17122b211e22,0xf81e21e65e41e245,0xe65858548f75231d,0xbebeb5e67878be21,0xb0b4b34b30b34b4,0xbeb5b0df7aff11df,0x4b34b4b3c4b0eeb4,0xdf4b58f4b4b34b3,0xb0df8b4b8b4b8b9b,0xdf3b0df4b8af4b9,0x1e7b4b4b2b4b2b3b,0xcb7bcb7bcb7b7b8b,0x3b7b998ba00a0550,0x7bbbb0cb703bcb7b,0xb7b7b8b1e7b8b8b7,0xfb05508c7b5c7bb,0xba05c707b998b3b0,0x8b8b5c772ebbacb7,0xa5c7b7b6b9d7b1ea,0xb7b778b00a5a5a0a,0xfa00a05c7b07b996,0xb0746f9110aa6b78,0x550778770707b778,0xb0076d8b77991e70,0x7d0df0e787a7cba3,0x6f96f0df7d0dfe5f,0x78770705588b03b3,0xd8b7799775505507,0xe755a7cba3b0076,0x2e7f90df07ff90df,0x770fbb79781e7bb8,0xe8bb6b70c729f0e,0x6b0e7bb7bbbb76b,0x7a00aa6b0e70ea0a,0xa8caaa7f61f6b0ea,0x2ea006b8c1e76b7a,0xa16f51f6b0ea8a00,0x5b5b1e86b8aa5ba,0x991e705507787a0a,0xa3b7a9f76d8b77,0xcb775f0e77d787a,0xf7b778b0a61f97ba,0x5507787a0a07df5,0x1df76d8b77997755,0xe77d755a00a3b76d,0xb0a51f9dccb785f0,0x78770707d06f5588,0xd8b77991e705503e,0x72e87a7fba3baa76,0xcb7c11df0e7321df,0xcb788f8bafbe0f6b,0x700550aa7b0e71ea,0xa3b77b77b79707,0xf551e05050776b7a,0xaf5b553b59005582,0x3b590e598f70e5e,0xb99883b3b0e9d0f0,0x5fbdd1df5c0df3b3,0x5888b503b5bdb858,0x59505700e58f12df,0x585758a585053b08,0x8ad8585853b53b58,0xe83e7873b5b3b3b8,0x73b0e717f50f7070,0x7caf750fadad3b1e,0x1fa8f771f50f7ad7,0x2df3bf87f4f75b7,0x73b77b77b77b2e72,0x3b5858585757b77b,0x50fbaf50f85853b5,0xf73b3b50f750fad7,0xad3b718f75b3b771,0x3b5b50fad5b3b71f,0x6b95b71f3bdaf71f,0xb96b0e9bc99780df,0xf6b8b776b8b6bbc6,0xfd0f99bc990c6b37,0xf6b0ebc2e96b99d8,0xb0df6bb8f8843fc8,0x50f8fdb575fbb9fd,0xdfa8a827f9bcc8f8,0xb0e8a8a8a00aa7c0,0xbaa0e800808e8f86,0xadb94f0e8311df86,0x3ba003bdbaa3c0df,0x6b3b3bdbdba3b0ea,0xb03b03b3b09f3b3b,0x3b883b27f6bb8f0c,0xe0cb0df50aa0e6b,0xf00fb1e53b0e5005,0xbe8f5d0f3bf8f9d8,0x9f5b3b000e95995,0xdf5841f5b0e53b3b,0x5859505a00e58022,0x858575805803b53b,0xdf0e8585853b53b5,0x7b77b2e7312dfda1,0x85757b77b73b77b7,0xf85853b53b58585,0xf73b766fd0f7fafd,0xf66f3b7cb75b7d0,0xbcb3b5bcbcb5b3bd,0xe7070e83e7875b3,0x6f770bf7d0f1e75b,0x7b7cb1d773b66f76,0x58b571e57b122df5,0x5db055b005a08b59,0xf00f1bf5b53b5db5,0x70701e700f3b3b2b,0x719fad78871f70e8,0x1fadad1e7880df0e,0xf7bd97977fa1df71,0x7db70b1dfb11df4b,0x782f72e8707077aa,0x775bf711f1e7cb0e,0xb57b7cb1d771d979,0x53b5db558b558b57,0x3b53b5958b500a5b,0x8b5b88bbbb05b505,0xbb558b558b57b57b,0x5958b500fb5b53b5,0x3b1ebb55b5a03b50,0x9d55a5a5a8b0e3b8,0x53b53b56b56b59d5,0x505956b5758b5a5a,0x50ea6b6bf500a03b,0x505a53b5870e5a5a,0x500a53b53b595807,0xbfd1df7b0cb886b8,0xe7bb9778b77b77bf,0x79799bb7c22df114,0xbb0e7bbbb9797997,0xf0f76b728f70cbb7,0xe799bb8b2e7bb977,0xb0e7bbbb97979790,0x1f76b795f70cbb7b,0xc976b76b99bc9970,0xebc6b8bbc6b6e9b,0x7754f9bf78b76b6b,0x6b7bf770c6b8bf6b,0xc90c79711946f99,0x46f8bec46f6e946f,0x8b7eccbfec746f8b,0x47f6bec49f0e78b7,0xc0c1e936f996b21f,0xd8f90c90c1e936f0,0x6f8b36f8bec36f99,0x78b78b8ec69fec83,0xb12f57f6bec77f99,0xe87788bb8e7bb876,0xbb70cbaf78779790,0x7bbbb70c70c70cbb,0xec87f78b7bb7bb0e,0x2df961f997c3f76b,0xe961f6b96b7979c2,0x61f6d61f8b1e61f6,0xf391df491df61f8b,0x39f78b78b7764fbb,0x977a5f0c47f0c84f,0x9951f6b6b1e951f9,0xf996b96b0e9380df,0x8b51f6d51f8b1e51,0x1f59faaf691df51f,0xc53f67f78b78b88c,0x7bb8799b5f0c57f0,0x78779790e878bb6e,0x76b76bbbbb76bfaf,0xb63f770c1e76b7bb,0xc49fe0fe0f6b6b78,0xb1df747f77bf39fe,0xf67fec77fe0fe0f5,0xf6b6b1bf957f9b8,0x8be0f8be0fe0fece,0xbecec79fec87fe0f,0xc0e6b0c6b0c78b78,0x726f26f70c0c80c0,0xec0c7cbfec7bb26f,0x6f26f89bf7bbf2e7,0xc869fec8bb26f82,0x59f817f87719f8ec,0xec0cbbedec0cc8f8,0xbb26fbb26fbb0e0c,0xfecec0c79fec0c0e,0xdbf7701017d3f7ab,0x73b018f880df7b7b,0x1df961f7b0a5589f,0xf8b7b7bcb7a05c1e,0x951fd0f0b0df450d,0xdf8b55cb7a03b5cf,0x8bcbebf7fba11450,0x505087a7707077aa,0xaa1d76b6b0e70ea8,0x71d73b799776d6b7,0x30e77b77977973ea,0x97977997b7977b11,0xc75c75c9797bb1e7,0x7bbb7b8b0ea78c78,0x5c7b5c7b6b7b6baa,0xb07b08b50501ea7b,0x7b96d6b7ba70e6bb,0xa00a3b5c7b3b7b99,0xe0f7bb015c1cb6ba,0xa7cb7ac1dffb8c6b,0x7098f7557707077a,0xaa775586b82f7505,0x5af73b799776d6b7,0x9758b50e7570aa07,0x3b50e7978b5590e5,0x55b55b53b53b9597,0x53b6b1e58ba5aa5a,0x5a80e6bbb0508b5a,0xa53b53b599556d6b,0x7bbdb6c0df6ba500,0xb5bc1df5b5b6be0f,0x7b777b7b2e7875c,0xad7707071f750507,0xa07b707977b75c77,0xbf7b07b05c8ca7b7,0x9bccba7afb3e1df9,0x70a800a70ea797f,0x1df76b70ea0e7a70,0xbcbacbaac5f0e741,0xb7bf005b5ba3b00c,0xcba3b0ea775c97f6,0x7b77b2e787aa1e6b,0xa03af750507077b,0x7077b73b7977b77a,0xbcb1e7bcb7b7b07b,0x8b77b5050cb7bcb7,0x7b5c99f00f5b1df7,0x5c03bfb00aa08b99,0x87aa707077aa00f,0x7aa77aa82f750507,0x7e6f73b799776d6b,0x1df70e83e7870aa0,0xe7ecbb7caf7877fa,0x8b970cbbbb1e70c0,0x9713f7bcecfbf8b7,0x97b97b0e97b997b9,0x7b8b8ccb68f61f3e,0x7b5c5ccb2e9f5f7b,0x596b50e950e95c7b,0xb5bcb7af51f1e595,0x50e3b950e906f558,0xbf70e83e787593b5,0x1e76b0e70bf78775,0xe8b78b1d771d976b,0xd3cf7b07b01d2cf0,0xbbbb1d1d50501d01,0xb98bbbbb7a7a8b8b,0xacb7acbcb8b8b98,0xb770d1df77946f7b,0xa7f7b07b08c8caa7,0x29fa16f50505b5ba,0xe6b7fb73b770e6b,0x803b83b85ea96b9,0x3b5053b03b553b3b,0x83b3b88bb83b871f,0xb3bbb3b70703b03b,0xb8a3bdd1df559893,0x553b07b03b7b0ea3,0x3b3bb9f6b37f5050,0x5596b93b6b3b78b7,0x6f50e8f73f0aa0aa,0x1875758d1df3b893,0x507088707077331,0x77bb0e7bb771f75,0xb9778bbbbb770707,0xdfacb7a5cfd1df77,0xfbbb6bbcabf5b0b1,0xcdd8cdd0ea7cb4cf,0x5bdd5bdd7b07b08,0xb8bbb8b0e6bbb505,0xa96b92e6b78b78bb,0xb961f7bbbbf7b07e,0xfa7fb6cf6e1df0cb,0xb59f50dc77b79d1d,0xf7e1df0cbb951f7b,0x87755ad1dfa8fbc9,0x7ad771f750507077,0x979776d78b0e75c7,0x5fcb77aa75c8c75c,0x71f55b42df5757a1,0x56d58b5773b77ad7,0x55aa53b5b53b9595,0x7b07b7baa525f5b,0x1df6b8bf50500e7b,0xb90e6b78b78b5c3e,0xbcb8b8b0aa01ea96,0x50cb0dbcb7b07b0c,0xb8b1ebb5a1dfcb50,0x96dcb2e8ba3bafb8,0xb1da7a1dcb9cb98b,0x5585b880801e88b8,0xe882f850580eaf5b,0xb3b83b9895ba0a01,0x8707077337787555,0xa01e782f75050708,0x77b8c773b9778ba0,0xe782f75050707787,0xfb73b979776d78b1,0xf57577cb6af75c77,0x58b50e782f55052d,0x3b55fb53b959556d,0xb2b117b7b55b48f5,0x6cf00f47f50500e7,0xb8b00f5c77b78b5c,0xcb7b5c97b97b96d7,0x53b252df57b57b7b,0x3bc9f00f57f0e55b,0x56d58b00f3b7558b,0x1e78755b53b9595,0x701e8352df770707,0x78b1e7ba1df75050,0x7aa7cb71d979776d,0x70a87070aa4b0e,0xa4fcbcbaa77cb1e7,0xaa700701d0e761f7,0xb0aacbcb4b4bcb5c,0x9f00a3bdbdbcb00c,0xf5c775c6e1df00f3,0xbcb3bcba4fcbcb00,0x2ea3b00fb0aacb3,0xbaa88cb1e8080aa0,0x1d0e851f811fcbc,0xb000ea3bcbaa8008,0xf67f3b0cb0aa1e3,0xb00f3b883b7e1df0,0xb0aa1e3bcb11f3b3,0xfb72b711873b00f,0xcbfad77007088707,0xa4f0c0c1e7dbf0e7,0x1f6cf700707746f7,0xfb2b2b11fbfbcb73,0xb5bcb00cb0cbcbfb,0xf8c00f49f00dbcb5,0xa8ccba4f8cbc77e5,0xb0e8fbfba00a0acb,0xf8f88080fb800fbf,0x3b8889f0e869fad8,0x8836f811f0c0c3b,0xbfbdb822fc9f8008,0xe5b005bdbfb5bfb5,0xb00db009f5b3b3b0,0xbc8807f5b00f77f5,0xa0a5ba5bdb11f5b,0xbbbbb8b0ea3b3ba0,0x1ea8cdd8cdd1e6b8,0x5b6b5b6b5bbb5b8b,0xbbb6b1ea5bdd5bdd,0x6b1eabb8bbb8b3e6,0x1df8c8cfbfb5ea1e,0x5b4bf99f6cf97f6e,0x27f7e1dfdafa8f5b,0xf79fc2f87f2bfc9f,0x8bebf8bfbfbc2ff1,0xf1fbce0ffbfbc88f,0xabbae3faa4cf0c0c,0xd7b9d0eafbfba8ba,0xc7b3b7b6b7b6b7b9,0xb56b51d51d1ea3b5,0xdf6b5a5a53b53b56,0xa3b1d1d3b1e6b8e1,0xb555ea3b6b6b3b1e,0x9b5b53b559b55057,0xb53b53b59c58b575,0x58b5b5b0e9b55b55,0x5b53b558b55057b5,0x3b53b59c58b5758b,0xbbb3b1ebb55b55b5,0x5870e505a558b0e3,0x53b53b585857585a,0x5aa5a55886b85a5a,0x58b5a53b6b1e58b0,0xbb6b5abb0e6bbb75,0xa5a53b53b59c9c55,0x97bb879978976ba5,0x9bb9878781171e29,0x9b9cc9cc1191e28b,0xb9bbbbb1bb18b292,0x19b2e2bb1e29b8bb,0x97871e29955971fc,0x59593e287873b117,0xb113bbe259595159,0xa13b13b5b8bbb5b3,0x20e505022880707a,0xb8b995b1e27c2020,0xdf3b5b19e1df15b3,0x3b3b720df5b22090,0x3b5b181170ecb1aa,0xb17c2122e150503b,0x70113b1e15b19118,0x1991155055071870,0x5b12b11001a2f2b1,0xaa1771f90df2e155,0xf2b11991e1055077,0x2e1c7f10e5b2e1a2,0x2b9191cc2b2b995b,0x2b2b11910c0e192b,0xec6e1ce1df112b11,0x979c971d2f1be1df,0x71179c9c7a2f9c79,0xa2fcc99c79c79117,0x90c1192b1192bcc9,0xb1a2f12b0e9cc9cc,0xc11a2f2ba2f2bec2,0xc10c12b12b1ec1e,0x50507b101078b8b1,0xe00e1912b55110e,0x7aa12b4e12b15b11,0x7b4c5b7042df5b7b,0x2b995b2b5b505077,0xb3b5b1ee1df15b3b,0xb5b15b5b11e2b11f,0xe50507b7b0707aa2,0x2b15b8f0dfbe1df0,0xb2b5b92b95b2b5b1,0x15b5b105b3b05b03,0x12b171f558b571e5,0x5195955a2f52b52e,0xf5b55de1df5b53b1,0xdcb7110e7aa535,0x2f12b1e15b0e1505,0x7b5512b1e191911a,0xb13b1552e10e51a5,0x855b5195955a2f52,0x2b110101fb00810e,0xa2f12b2b6e1ce1df,0xb92f1e2f11001011,0x3b3b15b001fb5b5,0x15b112b12b4e1001,0x60ea2ca13b100101,0xa4483f6b0ea6600a,0x70e64b0e6b4b6a6,0x9977660550778707,0x5560061e483f4b77,0x9979c976644774b7,0x9c2e79c9c783f9c7,0xc983fcc9979c79c7,0xb9cc9cc94b7794bc,0x4b83f3c4b0e96b94,0x74b6b4b4b6b83f3c,0x4b76b762f4b1f1df,0xc4b4b996b4b4b6b7,0xe6b96b94b4b1e9c,0x1df1e4b83f3e4b99,0x3c4b74b71e4b3c0f,0x78b8b993c4b4b3c,0xb1e60e50507b7b07,0x4b44b994b983f4b4,0x4b0e0661e42f1df4,0x964b4b0e6441e4b6,0xb4b7bcb7b4b99559,0x95959591e61e4997,0xb4b83f4b1e654545,0x61e41e61e44b8af4,0x505040d1e747875e,0xe4744771f1df3c7,0x749797783f74b4ad,0x1e1dc552b14660e4,0xdfdc331b1b11eb2b,0x801104800e17b5f0,0x11eb2b110b0b1101,0xe11e810e811b441b,0x80202529b12b1184,0x90df80e5223231e2,0xb3b5b53b580e515,0x2b78dc2b26261beb,0x2b11445f1df680df,0xdc5b0e11b1b2b1e1,0xb0e12b9b5f1df07f,0xe81411e1f2b1e19,0x2f2e12b0e18180e1,0x5b7005b622605503,0xb0335b30b0b304c7,0xb5b2b0e5b2662305,0xb2b5b2b2b8c2e2b5,0xbfc0dfeb0b90b5b5,0x8eb4b0b0b4b0b880,0x84b0eeb8eb1e0b0e,0x6b6690b4b1e8334b,0xdf60b44cdeb1e0b,0xb634beb60b5b5b79,0x866006460b666b66,0x886144211df2b1e1,0x6a0e63114b11b641,0x3b231e280202520e,0x556651857d80e522,0x9cb4b96635535858,0xe61e4334b0e0b4b3,0xe4b7b7b06fa3f551,0x28020282664458f1,0xea0df1e82232331e,0xb1e82b0e8661182b,0xb1bebeb2e8660089,0xe87c7e89b9b8661,0x669b1b4eb0bd11df,0x24b1f00f2b5302b2,0x7f1df612b84872b,0x661b1bcdeb2e8660,0x644884b0e86842e8,0x11fd2b1e1844003e,0x12b110e8440e8144,0x4144d1f2b2e1441e,0xf49b46f1df188fdc,0x412b40e12b487f1d,0xe01221002200e41,0x30032152310b3017,0xd4b0e14b13b13b3b,0xd30e4b34bebeb4bc,0x3c4b9af08f4ba3f7,0x4beb4b4beb4b3c4b,0x7d7da3f7d4b7d7cf,0x3c7dbf1df3c7daaf,0xd4b08f4beb4b4beb,0xf4bef1dfcf1df4b7,0x8f3ceb4b4beb3c74,0xbebeb4b4beb3c7d0,0xb4bf6feb4bdf1df4,0x3f3ebeb1e4b0b0be,0xeeb4beb7d691dfa,0xa3f4b7d08f5e4b3c,0x4b0f1df4b08f4b4b,0x624b4b3c4b4b3c3c,0x25665510e52b5262,0x3b1e2b7b7b330e52,0x222b3b3b7b3b3b2b,0xb1b110b0baa88a28,0x232232825b0e8001,0xe5001b1ba0e5250e,0x22328253b5898f70,0x554c75002200e23b,0xb661b3543350b300,0x3554422545855221,0x50b300554c750322,0x1e52b1b661b02203,0x8fcfce50dffc5b51,0x4b3b3b7b3b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w140,w0,w1,w3,w2,w5,w35,w4],[w140,w0,w1,w3,w2,w5,w4],[w140,w0,w1,w3,w2,w35,w4],[w16,w14,w1,w3,w2,w5,w4],[w16,w82,w1,w3,w2,w5,w4],[w16,w0,w7,w1,w3,w5,w4],[w16,w0,w7,w3,w5,w8,w4],[w16,w0,w1,w3,w28,w5,w4],[w16,w0,w1,w3,w2,w8,w4,w9],[w16,w0,w1,w3,w2,w4,w9],[w16,w0,w1,w95,w2,w5,w4],[w16,w1,w3,w2,w10,w8,w4],[w185,w0,w1,w3,w2,w5,w4],[w14,w0,w7,w1,w3,w5,w10,w4],[w14,w0,w7,w1,w3,w5,w26],[w14,w0,w7,w1,w3,w5,w9],[w14,w0,w7,w3,w5,w8,w4],[w14,w0,w52,w1,w3,w2,w5,w9],[w14,w0,w1,w3,w78,w5,w26],[w14,w0,w1,w3,w2,w5,w10,w26],[w14,w0,w1,w3,w2,w5,w162],[w14,w0,w1,w3,w2,w5,w131],[w14,w0,w1,w3,w2,w5,w133],[w14,w0,w1,w3,w2,w10,w8,w4],[w14,w0,w1,w3,w2,w10,w9],[w14,w0,w1,w3,w2,w8,w9],[w186,w0,w1,w3,w2,w5,w4],[w46,w0,w7,w1,w3,w5,w4],[w46,w0,w1,w3,w78,w5,w4],[w46,w0,w1,w3,w2,w5,w4],[w46,w0,w1,w155,w2,w5,w4],[w23,w58,w1,w3,w2,w5,w4],[w23,w0,w7,w1,w3,w5,w4],[w23,w0,w7,w1,w3,w5,w4,w9],[w23,w0,w52,w1,w3,w2,w5,w4],[w23,w0,w1,w3,w2,w8,w4],[w23,w0,w1,w3,w2,w8,w4,w9],[w23,w0,w1,w77,w2,w5,w4],[w23,w1,w3,w2,w10,w4,w9],[w119,w0,w1,w3,w2,w5,w4],[w119,w1,w3,w2,w5,w4],[w187,w0,w1,w3,w2,w5,w8],[w283,w0,w1,w3,w2,w5,w4],[w287,w0,w1,w3,w2,w5,w4],[w190,w0,w1,w3,w2,w5,w35,w4],[w190,w0,w1,w3,w2,w35,w4],[w30,w0,w7,w3,w5,w8,w4],[w30,w0,w1,w3,w28,w5,w4],[w30,w0,w1,w3,w2,w5,w36,w4],[w30,w0,w1,w3,w2,w8,w4,w9],[w30,w1,w3,w2,w10,w8,w4],[w294,w0,w1,w3,w2,w5,w4],[w82,w0,w7,w3,w5,w8,w4],[w121,w0,w1,w3,w78,w5,w4],[w91,w0,w7,w1,w3,w5,w4,w9],[w91,w0,w52,w1,w3,w2,w5,w4],[w91,w0,w1,w3,w2,w8,w4,w9],[w91,w1,w3,w2,w10,w4,w9],[w0,w295,w1,w3,w2,w5,w26],[w0,w297,w1,w3,w2,w5,w4],[w0,w191,w1,w3,w2,w5,w4],[w0,w76,w7,w1,w3,w5,w4],[w0,w122,w7,w1,w3,w5,w4],[w0,w302,w1,w3,w2,w5,w4],[w0,w303,w1,w3,w2,w5,w4],[w0,w7,w1,w11,w3,w5,w4,w13],[w0,w7,w1,w3,w5,w128,w4],[w0,w7,w1,w3,w5,w159,w4],[w0,w7,w1,w3,w5,w84,w4],[w0,w7,w1,w3,w5,w79,w4],[w0,w7,w1,w3,w5,w63,w10,w4],[w0,w7,w1,w3,w5,w39,w4],[w0,w7,w1,w3,w5,w10,w4,w13],[w0,w7,w1,w3,w5,w8,w4,w13],[w0,w7,w1,w3,w5,w4,w161],[w0,w7,w1,w3,w5,w4,w224],[w0,w7,w1,w3,w5,w4,w60],[w0,w7,w1,w3,w5,w13,w26],[w0,w7,w1,w3,w5,w13,w9],[w0,w7,w1,w3,w39,w4],[w0,w7,w1,w3,w10,w8,w4],[w0,w7,w1,w3,w10,w4,w9],[w0,w7,w1,w3,w8,w4,w9],[w0,w7,w1,w96,w5,w4],[w0,w7,w205,w3,w5,w4],[w0,w7,w3,w5,w36,w8,w4],[w0,w7,w3,w5,w8,w4,w13],[w0,w7,w3,w10,w8,w4],[w0,w7,w3,w8,w4,w9],[w0,w307,w83,w3,w5,w4],[w0,w311,w1,w3,w2,w39,w4],[w0,w92,w1,w3,w2,w5,w63,w4],[w0,w92,w3,w2,w5,w103,w4],[w0,w92,w3,w2,w10,w8,w4],[w0,w312,w1,w3,w2,w5,w4],[w0,w93,w83,w3,w2,w5,w4],[w0,w314,w1,w3,w2,w5,w13],[w0,w52,w3,w2,w8,w4,w9],[w0,w1,w317,w3,w2,w5,w4],[w0,w1,w200,w2,w5,w4],[w0,w1,w94,w2,w5,w4,w31],[w0,w1,w325,w3,w2,w5,w4],[w0,w1,w327,w11,w2,w5,w4],[w0,w1,w330,w3,w5,w4],[w0,w1,w206,w3,w2,w5,w4],[w0,w1,w11,w3,w2,w221,w4],[w0,w1,w3,w28,w5,w8,w4,w13],[w0,w1,w3,w28,w10,w8,w4],[w0,w1,w3,w28,w8,w4,w9],[w0,w1,w3,w2,w5,w213,w4],[w0,w1,w3,w2,w5,w84,w13],[w0,w1,w3,w2,w5,w214,w4],[w0,w1,w3,w2,w5,w370,w4],[w0,w1,w3,w2,w5,w371,w4],[w0,w1,w3,w2,w5,w215,w59,w4],[w0,w1,w3,w2,w5,w63,w60],[w0,w1,w3,w2,w5,w216,w4],[w0,w1,w3,w2,w5,w129,w4],[w0,w1,w3,w2,w5,w10,w220],[w0,w1,w3,w2,w5,w372,w4],[w0,w1,w3,w2,w5,w373,w4],[w0,w1,w3,w2,w5,w374,w4],[w0,w1,w3,w2,w5,w40,w8,w4],[w0,w1,w3,w2,w5,w40,w4],[w0,w1,w3,w2,w5,w8,w114,w4],[w0,w1,w3,w2,w5,w8,w163],[w0,w1,w3,w2,w5,w222,w4],[w0,w1,w3,w2,w128,w8,w4],[w0,w1,w3,w2,w112,w10,w4],[w0,w1,w3,w2,w159,w4,w9],[w0,w1,w3,w2,w84,w10,w4],[w0,w1,w3,w2,w113,w10,w4],[w0,w1,w3,w2,w113,w4,w9],[w0,w1,w3,w2,w79,w10,w4],[w0,w1,w3,w2,w79,w8,w4],[w0,w1,w3,w2,w215,w59,w4],[w0,w1,w3,w2,w59,w4,w9],[w0,w1,w3,w2,w59,w4,w380],[w0,w1,w3,w2,w63,w10,w8,w4],[w0,w1,w3,w2,w63,w10,w9],[w0,w1,w3,w2,w39,w8,w4],[w0,w1,w3,w2,w39,w223,w4],[w0,w1,w3,w2,w217,w4,w26],[w0,w1,w3,w2,w10,w36,w8,w4],[w0,w1,w3,w2,w10,w35,w4],[w0,w1,w3,w2,w10,w8,w4,w13],[w0,w1,w3,w2,w10,w4,w133],[w0,w1,w3,w2,w10,w13,w9],[w0,w1,w3,w2,w36,w8,w9],[w0,w1,w3,w2,w35,w222,w4],[w0,w1,w3,w2,w102,w4,w13],[w0,w1,w3,w2,w8,w4,w60],[w0,w1,w3,w2,w8,w13,w9],[w0,w1,w3,w2,w103,w4,w9],[w0,w1,w124,w2,w5,w4,w9],[w0,w1,w95,w2,w5,w8,w4],[w0,w1,w96,w2,w5,w8,w4],[w0,w1,w155,w2,w5,w4,w26],[w0,w1,w77,w2,w5,w4,w9],[w0,w316,w83,w3,w2,w5,w4],[w109,w1,w3,w2,w5,w10,w4],[w110,w1,w3,w2,w5,w4,w13],[w76,w1,w11,w3,w2,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 273) (nx := stop_x_6) (decHints stop_P 5705 [0x5151104334ac42df,0xb300554c75032235,0x1b661b050e350350,0x3b3b7b3b2e4d12e5,0xc5ba3413113b5b4d,0xb0b3aa5b5bd42df8,0xe5b1b441bdd5b30,0x4d8c8c3b2e4d15b1,0x660e5262623b5b4d,0x52b0e5b02df75225,0xb3b9b9b7c9b80e51,0xf5b3b7c5b7b7b883,0x72265651e83b3bd9,0x581acf184d2b0e87,0x225b5b3b3b887c85,0x79c789282e23ab83,0x4d0b4b80b9330e98,0xb811baf78781e288,0x4d2824d4d80d24d9,0x322e90df402df4d2,0xc887d32df7883ab8,0x89b2883383abab80,0x17f787882d0df83c,0x9b81e2881802df18,0x970dfe90df50f80d,0x2df24d8288970df2,0x883e205f2e90df50,0x3ab830c887e42df7,0x84b89b83383abab8,0xf18890fcaf787822,0x4d881e29b881902d,0xbf42dfe90df9cf4d,0x2df9b1a8f34d49bf,0xb290df9cf502df10,0xcbcb5b44115bf3f5,0x1b3b1b1b3b2b0e5b,0xf8c0e5b11470df5b,0x9f5b3b3b5b5b2bda,0x290df402df5b8cfd,0x3b3b6f1df602df0e,0x3b585850858570e5,0x71f70e57585853b5,0xb3b8850f8583b558,0xdf2b11814883b5b3,0x1902df12b86e1802,0x7700220022086f2e,0x300830b0b80b3380,0xdf7c2e81b221b038,0x7c1e87f0df0e8d02,0x110bab19cc9b9b7c,0xcfcc9f02df9d8fab,0xb30b30b80b42f0bb,0xb0b0b992e80b80e0,0xb8d0e80e0bebeb8e,0xbeb4b0bd5f0e80b0,0x8f6b6d0df0bab3e0,0xbeb0b0b99a0fbcfb,0xf012dfa0f9b1eeb6,0x9b0b0b6b6b889ba0,0x32df79b839b7c33c,0x32df19bab0c89b7e,0x889b229babab9b14,0xb9ba0ff02dfc8fdc,0xb7c9b2e7c9b89b89,0x9ba0f9b6c9b0d889,0x3d0df889b9b012df,0x12df841ba92fdb3b,0x91f60b80e0b33661,0xb866860e0b8660e8,0x1df0da4e8f466460,0xb8b330e6212df8f0,0xdbdb6db44338bdbd,0x64cb1b649b6c8d00,0x6640e6eb6eb4b42c,0xaf80e5856580e533,0x861b68860605458e,0x2df69b89b664665b,0xe60e86006040e8a2,0xd6466eb6eb2c680,0xf02df0f8fdb11c48,0xb3b3b44852f04af8,0x3bdb3bdb3b1c1b41,0xdb0443bdb09fdb0e,0x889b3b00fbcf3b00,0x3beb2c2c3bcb3b3b,0x9b441b001b0db11f,0x4f9b9b1b1b9b1b9b,0x9f9b3b3b9b27fdcc,0x449b9b012df7c9bd,0xb9bebcb9b9b112df,0x3223661b1b9b9be,0x41b350b300554c75,0xf7b0e5db506601b5,0x40e8d665454b5a1d,0xb3224665b4b447b,0xb99879c7891e230b,0x82288d0b330b811a,0xd28d84bfc8faf787,0xf7883e28d28d8d80,0x430b0b36b887152d,0xf7878222e60b681e,0xe281e6448430df0b,0x554c750022022681,0x206604545350b300,0x2266545882f70e52,0x3b585850858570e5,0x3af70e57585853b5,0xbdb22110e8553b58,0x2b1b12df12b5533d,0x12b2bdb3e2b0e62b,0xdf932233b1fb1f31,0x10e9ed0df79c7612,0xdf2b2b0babab0b91,0xf00f4b4b111bfed0,0xb1fb1fa0f0eb1f00,0xa0f712dfa0f512df,0xb0b1ab6bf22dfa0f,0x213812df114b19a,0xb112b158bf32df31,0xe0dfa12df8330e45,0x2b44e7f4dabab887,0xf412df2bf7e0df2b,0xdfd4f512df44102d,0xbcb44d4f190df712,0xdf4bb1f912df4bc,0x49b1b5bfb452df19,0x4b7f1df812df445b,0x507b5db570e55b5b,0xb55b53b53b5db59c,0x612df5b53b1e5db5,0xdf3b3ba12df6b0df,0x45b43b445b5b6b0,0x414142bdb40e1411,0x554c7500220220e,0xe206600540350b30,0xba1df7558e0df851,0x53e21e6545458585,0x5858e0df85c12df7,0x87800fe21e645458,0xb9b5e61e41e61e47,0x880801e89b1b81b9,0x8611df0e8d12df7c,0xbeb8eb7c7c80803e,0x23066086c0b80b80,0xbdb0b33db077032,0xbdb06601b221b30b,0xbdb9b9bfcfc4b4bd,0x660fcdbdb6c4b4bd,0xb30b0b3077032230,0xb6002b01b2b1b002,0xbdb2bdbdb2bdb062,0xe2bdb2e2bdb2bdb4,0x45433430b2b2b4b0,0xddda34131100e11b,0xb5b33dd0e0bdd3ad,0x1b1bdd40af4dd1b5,0x21ee7f5b115bdddd,0x80e30e877838ab32,0x8232df3c8828abab,0x7881d0dfd12df9b8,0xe281522df1819f78,0xf1d0dfad80d9b880,0x22df25d298821d0d,0xab387783e25d0df2,0x4b88abab80e38838,0x87822eb9b88442df,0x22df18890ffa1df7,0x1f11f881e29b8816,0x402af5d0df322df1,0x822df0b1df1b41b0,0x5b422dfdd80722df,0xdf9b4bfe12df49b4,0x2df322df222df412,0x2df2b1881818dd42,0x1622df12b005e152,0x22306601822df001,0xb331b30b0b307703,0xb881edb009b22801,0xbdbdb9b9bdb889b9,0xf10e8778387c3889,0x80e288abab81632d,0x889b4e89b8d02df8,0xb9b86c0e80e7c87c,0x30b0b387783e2889,0x682e61e4542df484,0x430df5bf7878220b,0x42df681e281e6448,0xa0f0babab12b12b1,0x313010922df114b1,0x1612b01613a20df,0xf9b4c02df12babdd,0xdf4b922df448cf10,0x5bdb0e42bdbdd470,0x2b2c0400e1440e14,0x68a6644104041944,0x1b61b0b861baa338,0xe50e646691f60ba6,0x4c75500532230e60,0x62051b451b30b530,0x665b7b6869b9b022,0x36c4b4b0ebd30304,0x28030b0b30770300,0xf6cfc1b661b00fc2,0xfc0dfc880efcb22d,0x6b6b11ebeb114b4b,0xb0b118e1df6b6bf,0xc7996b32233ebeb3,0xbeb3e0b911999c73,0x20b0b3c3c0b0eeb6,0x8eb30b0b88228eb2,0x11899c7879981e23,0xeb8eb20b30b0b3ab,0xb1e820200b24b2eb,0xe0b83077002203b3,0xb8366331b1b0e380,0x5022058551e2882,0x315330b5304c7550,0x7cf39dc222b23663,0x7923234b0bcc9238,0x2b11e9110b11e92b,0x332df112b3132b19,0xb0e1711991232311,0x931311e9214b10b4,0xe292b3132b192b29,0x227119712312e211,0xc129f6b14b10bfc1,0xb2b20b0b4bfc119f,0x2e210e22b3132b12,0x310b2271190b2231,0x119a0f137f6b30b1,0x3132b12b2b10ba0f,0x311432df110b2b2b,0xb10b10b117119232,0xe1df6b2b1532df10,0x99110e9114b1ab1b,0x112b92b10b0b9911,0x1632df0e12b3132b,0x11923132123172f1,0x10b10b10b1171199,0xfbf1df2bad0df10b,0xb1abccfcc9cc9dc,0xdf3690df1ab10b4b,0xb782323884b4bcf1,0x24b2d22df0b8ab14,0xb94b990b90b5e94b,0xdf4b4b34b34b31e4,0xe92323114b3c9f1,0xe920e10b10b11797,0xe4b94b290b30b32,0x3e24b2299b34b39b,0x221ab1ab11797977,0x1a0f57fe11df2b2b,0x13130e2b12b2b12b,0x11e9f11ff1df12b3,0xb119c17119192323,0xb89890b0b2e84b14,0xe80e0b1e4b84b0b0,0xb1e80b0b834b34b0,0xf4b4b393393c0e84,0xb0b3cccf67fdd0d,0xdf5e4b0b0b4b94b9,0x4b4becf3c0e4bdf1,0x4bab4babcc0e4b88,0x112e9ab99ab90b0b,0x93e0b90b0b9115e9,0xeb2b1eb12b0e9eb9,0x1732df0e19191e0b,0xb911910b10b133f,0x11e811882b10b12e,0x1ab2b182b1ab0e19,0xe131313131818ab,0x33180e181812b12b,0x1df2b2b96f14b131,0x19bcfccf1ab77f22,0x10e2b12b2b1ab119,0x10b1e10b1cc4e12b,0x187fdc2b112b1ab1,0xb512df19b4b402df,0x12b2bab1ab2b2b1a,0x12b12b0e12b12b2b,0x10b0b11813131313,0x9eb9eb91ab133131,0xc9cc99c97799cc77,0xb6b9c79c79c4e0bc,0x73a0df1e71e0b3ee,0xb7d6f3a0dfe32df,0x21e95e0b79c79c1e,0xb0b9110e977991e,0x997eb7920b20e0b9,0xe21e0bebeb1eb1eb,0x12e0b71192e238f5,0x1df832dfabfdc10b,0xe7c889b8132df851,0xe89b7c27cab3ab31,0x9bab39b3ab0e7870,0x9ba32df9b126c3ab,0xdf3c3c29b2e29b1,0x9b89b83cdcf59fbd,0x33c3c690df2e3c0e,0x8ef1df3c3c33c33c,0xf3c7870c3c80d3c8,0xbecf4b3c4b4b1f1d,0xb4babe9f4b1ab3c4,0xe823c2032df881a,0xdf82be1f8e1fe1f,0x2df80eab869f88fd,0xf8dcf8802df81152,0xe1f82be1f0d8f02d,0xeabe1f2b1e1f12b,0xd0df88e1f2be1f2b,0x88118ce1df0d811f,0x532df30e1310d80d,0x832df1e4ff2fe9f1,0xc2bd1fd1f2b104f1,0x222df0c79f0ef1f0,0x4becf4b9b502df11,0xe9f1922df012df9b,0xd1f2b712df812df1,0x2b0eabd1f0c2bd1f,0xf12bd1f9b2bd1f4b,0x9bdc110cd1f2b1d1,0xbf1f81180c9b0c4b,0x131114f9b1a32df9,0x9932e21e90eab131,0x7792922e9110e977,0x29b2b7c2b3b113b9,0x97971192e23b5e29,0xdf2b1401013b13b7,0x12b0e10111e490,0x2b1b441b0e10b12b,0xb42643f7f330d5e1,0x1211212b1e511311,0x5513b0e57b8f1df5,0xe14d89fd21df0e51,0x50503311334e12b0,0xb13071032231e5b,0x888c4e1366320023,0x2b93fdc3b03b014b,0x2b72c72b022b93f,0x1fcf12b3b2b992b0,0x2b7760e230e23b2b,0x5baa0061b5ba002b,0xb4b61b440b0bcd0b,0x90df60b6a66860e0,0xdf1ebf6e0df64667,0x4412b11112df4602,0x1330e12b6e0df441,0xb063e3b303044334,0x12bdb11e2b03b603,0xb0b3b0b333b0770,0x5c2002333b153b33,0xa7bbb7b8b2b2b5c,0x7b5c7b6b7b6ba0aa,0xbbb7b7b8b1ea7b5c,0xabb8bbb8b3e6bbb6,0x6b6b7bbb6b0eabba,0xe6b1ea7b5c7b5c7b,0x22df7e02ea6b1ea1,0xbb7b8b775c5c0e9c,0xba7ba7b994b90e7b,0xc5c1e97b99a7baa7,0xdb60601db1100115,0x70e102e1db2626db,0x6001b1b030b13001,0x50e051e014bdb106,0xe073b77973e0550,0xb53b53b599558b95,0xb90b0b00fe955b55,0x1f1e90b30b0b33e0,0xeeb1e91e0b891f89,0x30115e0b1e91e0b3,0xb5b1bc1df131df30,0x101e1c7f106063b3,0x2210e1b1230b1307,0xb115b114b92f1266,0x13b3b5b5b15b0e15,0x8c11aa2e17c18c0e,0xb0b11eb2b1a9e1df,0x33c111b5b11b2e10,0xab14b4b90f30b782,0x810e824b2342df88,0x1902df1811622df1,0x18180e1313113d2b,0xe13311ab2b181181,0xdc1a6f14af4b1330,0xb4b9cf11322dffbf,0x31e13d2b1912df19,0xb11ab18dc110c131,0x31314b9b11eb9b12,0xcfa21df1ab13131,0x7023231e4b1b01b0,0x4262644b0b30b370,0x1b0045b16fa30034,0xaa4a66480e0b4b1b,0x1e41b1b440e0b0e4,0xb250506d1dfb21df,0xb313147010415e22,0x20443b3b3663220,0x7010441202010112,0xb3b066052420b313,0x1011242024045543,0x550b313701012020,0xb161104b0b0f0660,0x52b55a5a50e11e51,0xdc55f55b544155eb,0x23232b2b50501cf,0x60642b0b30b3707,0x1dfc21df1b221b44,0x212df4505041448d,0x70104141232340e1,0x4201020b3131448,0x11e510e51b661b44,0xf5755a5a3b12522e,0x1510b552b13bde1d,0x23111e51b5b51b3b,0xb3534c570505023,0x1e51b22521b54454,0x503b123231e12b1,0x510b35313b4c5705,0x83c8442020883663,0xb30b370702020448,0x32df26624430300,0x34a0df342dfab323,0x21df8446842df4b4,0x1b04642dfad1df7,0xdf3cd22df0e481b,0x848426264b43c4a,0x242df34b4f0d4707,0xdf0b4a0df0b30b3,0x443463742df3644a,0xdc280e04244942df,0xb7823132df5722df,0x624a42df41ab30be,0x844808040e821b80,0x83e484488232df3c,0x42df84b4ad448080,0x4660e480e4989894,0x6261e12b11e510e5,0x13b4c57050503b12,0x53b1510b50b35353,0xb184004188265622,0x111e434311332df2,0x3011111df12b418,0x3cf031df64614430,0x8b413340e10e4040,0x4060062b114118b1,0xdbdb44dbdb64614,0x2b12b71cb1221e10,0xdb1b001b01b11b11,0x5b5b44100105b5b1,0x17112c12214112b1,0xb1b440200212b12b,0x41e12b10e5010551,0x13b558583b153531,0x1df5b544030032b5,0x513b3b5b1dd1df33,0x113131440e12b115,0x11b1b12b112b18cb,0x405513b1b331b31b,0x7b553b1151e10e50,0x4401b001b52b13b5,0x110f4b9fdc1b51b5,0x31311432df2b1155,0xeb12bab1dc118441,0xf1b1b4431b331b11,0x2afb0f0b0f0f7ff7,0x3932c02c013132af,0x4b4b0e14b4b2b2b9,0x1010db4b44dbdb1,0x13134411b12df1db,0x1931312b2c010cb1,0x4b1b10101b01b11b,0x1010db4b44dbdb1,0x13134411b12df1db,0x12b2c12c01010cb1,0x4b1e14b191931313,0xc6f144afdc532df1,0x10e41c5b5bb6ff7f,0xb4412b0b11aa1a3e,0x18011041881b1b13,0x311632df2b188acf,0x2bab180101844131,0x1010300b10b11eb1,0x1b23f4141b1b1443,0x88acf18010108188,0x10185e1732df2b1,0x11eb12b2b12c1801,0x41b1b19b0e10b10b,0x4080e4881b23f41,0x404811410e40e18,0x4194944542df42b8,0xf8832df822df4414,0x5b14b3f2af45f14a,0x313112b11010445b,0xee1df18ca1a1a411,0x103012b0b3132c1,0xf441b03f4141b131,0xdf0d8812bdcf2e0d,0x642df1e40ab2be01,0x40e14004080e4881,0x44fd42b2c484411,0xb4e0dfdb3b0e4004,0xfccf404043b443b3,0xb3b3b845f1df3b00,0x1f443beb2c0e43bc,0x1b001b01b41b1c41,0xba42df4cfdc40040,0x2df2b15b11422df9,0x12bdca1a114411a3,0x1b19b440b10b11eb,0xb115b0e10e5b1b44,0xa1a1a8c113131e12,0x3131312bfe1df18c,0x41b1b13b0e10b10b,0xd5cf621df1b03f41,0x434b41e4b48d0e4d,0xf448b48b0e0df413,0xbb4f4b2f1df40e0d,0x4a20df44b3434344,0x1df44144742df24f,0x1e9f2b1410fc9fe2,0xb44848cb14343441,0x343ab4ab44114b12,0x3b7e1df5e0df0e43,0x4becf4b4b0e49b3b,0xb4beb44cbcb3e44b,0xdf4842df44b4feb4,0x10e5b441b1b44942,0x12b1cb5e12b13b3b,0xb1b11b11b1b0e1eb,0xb3b5b5baa13b1b11,0xb2b73731e2b50503,0xb93932b2b77b77bc,0x8783b3b0e5b3b5b3,0xe7d32df50f75750e,0xdf7a4fadad7e73b0,0xdf7b7f9c79c77e42,0x787cb75b0a0dff42,0xb02df75050700d0d,0x3e73b0e7e32df7c7,0x70beb7eb7c7c7a7a,0xb71b9b9b76c0b70b,0x5b0e75750e8aa1b9,0x9c77152df7a4f7e7,0x5baa7cb1d773b9c7,0x22df52c52c3b3b5b,0x2df1d452dfa50dff,0x77b77b1ecb7cb7f3,0x9ccb9ca4fa50df1d,0xb03b3b0e5b3b5b3b,0x92b077022b2e3b03,0xe22b0e23b113b2b9,0xe53b3b2b2b7722b1,0x3340e2b566565540,0x5b2b47b45547b5b4,0x51b0e56656544544,0xb3b1e4b1b331b31b,0xb51553b3b2e53533,0x15531b331b353555,0xf7b0e51e17c17b15,0xb1b12e5eb2b5ae1d,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 419 = stop_d_7.length := by decide +kernel
def stop_d_8:=[[w85,w19,w0,w1,w3,w2,w5,w4],[w85,w0,w7,w1,w3,w5,w4],[w85,w0,w1,w3,w2,w5,w8,w4],[w80,w65,w0,w1,w3,w2,w5,w4],[w80,w6,w0,w1,w2,w5,w4],[w80,w0,w1,w3,w2,w5,w10,w4],[w64,w0,w1,w11,w3,w2,w5,w4],[w64,w0,w1,w3,w2,w5,w4],[w24,w0,w1,w3,w2,w5,w10,w4],[w24,w0,w1,w3,w2,w5,w4],[w21,w0,w1,w3,w2,w5,w8,w4],[w21,w0,w1,w3,w2,w5,w4],[w134,w0,w1,w3,w2,w5,w10,w4],[w135,w0,w1,w3,w2,w5,w10,w4],[w65,w45,w0,w1,w3,w2,w5,w4],[w65,w0,w7,w1,w3,w5,w4],[w65,w0,w93,w1,w3,w2,w5,w4],[w65,w0,w1,w3,w2,w5,w4,w26],[w19,w6,w0,w1,w2,w5,w4],[w19,w14,w0,w1,w3,w2,w5,w4],[w19,w82,w0,w1,w3,w2,w5,w4],[w19,w0,w7,w3,w5,w4],[w19,w0,w1,w3,w2,w5,w4,w13],[w55,w0,w1,w11,w3,w2,w5,w4],[w55,w0,w1,w3,w2,w5,w4],[w32,w6,w0,w1,w2,w5,w4],[w32,w99,w0,w1,w3,w2,w5,w4],[w32,w33,w0,w1,w3,w2,w5,w4],[w32,w58,w0,w1,w3,w2,w5,w4],[w32,w0,w7,w1,w3,w5,w4],[w32,w0,w1,w11,w3,w2,w5,w4],[w32,w0,w1,w3,w2,w5,w13],[w66,w0,w1,w3,w2,w5,w4],[w67,w0,w1,w3,w2,w5,w4],[w6,w45,w0,w1,w2,w5,w4],[w6,w33,w0,w1,w2,w5,w4],[w6,w14,w0,w1,w2,w5,w4],[w6,w0,w195,w1,w2,w5,w4],[w6,w0,w7,w1,w5,w4],[w6,w0,w93,w1,w2,w5,w4],[w6,w0,w1,w94,w2,w5,w4],[w6,w0,w1,w11,w2,w5,w4],[w6,w0,w1,w53,w2,w5,w4],[w6,w0,w1,w2,w5,w54,w4],[w6,w0,w1,w2,w5,w10,w4],[w6,w0,w1,w2,w5,w8,w4],[w6,w0,w1,w2,w5,w4,w31],[w6,w0,w1,w2,w5,w4,w13],[w6,w0,w1,w2,w5,w4,w26],[w6,w0,w1,w2,w5,w4,w9],[w34,w0,w1,w11,w2,w5,w4],[w34,w0,w1,w2,w5,w4],[w27,w0,w1,w2,w5,w10,w4],[w27,w0,w1,w2,w5,w4],[w41,w0,w1,w2,w5,w4],[w41,w0,w1,w2,w5,w4,w13],[w99,w0,w7,w1,w3,w5,w4],[w99,w0,w1,w3,w2,w5,w4,w9],[w44,w0,w1,w3,w2,w5,w10,w4],[w44,w0,w1,w3,w2,w5,w4],[w45,w0,w7,w1,w3,w5,w4],[w45,w0,w1,w3,w2,w5,w10,w4],[w45,w0,w1,w3,w2,w5,w13],[w50,w0,w1,w3,w2,w5,w4],[w50,w0,w1,w3,w2,w5,w4,w13],[w42,w0,w1,w3,w2,w5,w4],[w42,w0,w1,w3,w2,w5,w4,w9],[w33,w14,w0,w1,w3,w2,w5,w4],[w33,w0,w1,w3,w2,w5,w10,w4],[w33,w0,w1,w3,w2,w5,w4,w13],[w33,w0,w1,w3,w2,w5,w4,w9],[w16,w0,w1,w3,w2,w5,w8,w4],[w16,w0,w1,w3,w2,w5,w4],[w14,w0,w7,w1,w3,w5,w4],[w14,w0,w1,w11,w3,w2,w5,w4],[w14,w0,w1,w3,w2,w5,w10,w4],[w14,w0,w1,w3,w2,w5,w8,w4],[w14,w0,w1,w3,w2,w5,w26],[w14,w0,w1,w3,w2,w5,w9],[w46,w0,w1,w3,w2,w5,w4],[w46,w0,w1,w3,w2,w5,w4,w26],[w23,w0,w1,w3,w2,w5,w4],[w23,w0,w1,w3,w2,w5,w4,w9],[w286,w0,w1,w3,w2,w5],[w58,w0,w1,w3,w2,w5,w4,w9],[w30,w0,w1,w3,w2,w5,w8,w4],[w82,w0,w7,w1,w3,w5,w4],[w82,w0,w1,w3,w2,w5,w8,w4],[w121,w0,w1,w3,w2,w5,w4,w26],[w91,w0,w1,w3,w2,w5,w4,w9],[w0,w109,w1,w3,w2,w5,w4],[w0,w110,w1,w3,w2,w5,w4],[w0,w76,w1,w3,w2,w5,w4],[w0,w122,w1,w3,w2,w5,w4],[w0,w7,w1,w11,w3,w5,w4],[w0,w7,w1,w3,w5,w10,w4],[w0,w7,w1,w3,w5,w8,w4],[w0,w7,w1,w3,w5,w4,w13],[w0,w7,w1,w3,w5,w4,w26],[w0,w7,w1,w3,w5,w4,w9],[w0,w7,w3,w5,w8,w4],[w0,w309,w3,w2,w5,w4],[w0,w92,w1,w3,w2,w5,w10,w4],[w0,w93,w1,w3,w2,w5,w10,w4],[w0,w147,w1,w3,w2,w5,w4,w13],[w0,w52,w1,w3,w2,w5,w4,w9],[w0,w1,w315,w3,w2,w5,w4],[w0,w1,w83,w3,w2,w5,w4],[w0,w1,w148,w3,w2,w5,w4],[w0,w1,w123,w3,w2,w5,w4],[w0,w1,w61,w11,w3,w5,w4],[w0,w1,w150,w11,w3,w2,w5,w4],[w0,w1,w151,w3,w2,w5,w4],[w0,w1,w205,w3,w2,w5,w4],[w0,w1,w11,w3,w2,w5,w10,w4],[w0,w1,w11,w3,w2,w5,w4,w13],[w0,w1,w11,w3,w2,w5,w4,w9],[w0,w1,w3,w28,w5,w8,w4],[w0,w1,w3,w101,w5,w4,w13],[w0,w1,w3,w78,w5,w4,w26],[w0,w1,w3,w2,w5,w128,w4],[w0,w1,w3,w2,w5,w112,w4],[w0,w1,w3,w2,w5,w159,w4],[w0,w1,w3,w2,w5,w84,w4],[w0,w1,w3,w2,w5,w113,w4],[w0,w1,w3,w2,w5,w79,w4],[w0,w1,w3,w2,w5,w59,w4],[w0,w1,w3,w2,w5,w63,w10,w4],[w0,w1,w3,w2,w5,w39,w4],[w0,w1,w3,w2,w5,w10,w103,w4],[w0,w1,w3,w2,w5,w10,w4,w13],[w0,w1,w3,w2,w5,w10,w4,w26],[w0,w1,w3,w2,w5,w10,w4,w60],[w0,w1,w3,w2,w5,w36,w8,w4],[w0,w1,w3,w2,w5,w35,w4],[w0,w1,w3,w2,w5,w8,w4,w13],[w0,w1,w3,w2,w5,w103,w4],[w0,w1,w3,w2,w5,w4,w161],[w0,w1,w3,w2,w5,w4,w162],[w0,w1,w3,w2,w5,w4,w224],[w0,w1,w3,w2,w5,w4,w131],[w0,w1,w3,w2,w5,w4,w225],[w0,w1,w3,w2,w5,w4,w226],[w0,w1,w3,w2,w5,w4,w60],[w0,w1,w3,w2,w5,w4,w133],[w0,w1,w3,w2,w5,w225],[w0,w1,w3,w2,w5,w13,w26],[w0,w1,w3,w2,w5,w13,w9],[w0,w1,w3,w2,w59,w4],[w0,w1,w3,w2,w39,w4],[w0,w1,w3,w2,w10,w8,w4],[w0,w1,w3,w2,w10,w4,w9],[w0,w1,w3,w2,w35,w4],[w0,w1,w3,w2,w8,w4,w9],[w0,w1,w124,w2,w5,w4],[w0,w1,w96,w2,w5,w4],[w0,w1,w350,w2,w5,w4],[w0,w83,w3,w2,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 419) (nx := stop_x_7) (decHints stop_P 12015 [0x43340408af4b4030,0x4ab3fb4bd432236c,0x4b5b21f5b4b03e43,0xb0beb02c2c04400,0x44bdbd1b661b48eb,0x844b4bf0f4b4b4bd,0xf9390e0b4b440d44,0x3929293930e9f70d,0xd99ab0e9782df8e9,0x90b0bee9f70df99c,0xb0e9cc991e0b90b9,0x70df3cebf70df3ce,0xf84b1e90bebeb0bf,0x90b4b80b8f0f4b01,0xb4b4b0b0b990b1e,0x434ab38474322384,0x40401c0e44c2df0e,0xe844eb2df8402022,0x1f3c84844808040,0x4ad808081e484488,0xb80b80bf70df8eb,0x61b66461b1b84484,0x40e046465af3b400,0x42c02b40044d6f3b,0x22f22b35e42b4940,0xb0b3a2bcba332b2,0xb4dbdb1b661b42b3,0x2bdb441442b2b442,0xbbb8b5a1dfcb08b4,0xdbbb8b79fdb08b0c,0x8b96b96b6d8b0ea0,0xb8bee1dfbbfb8b6d,0xb0ea70fbbcbfbbbb,0xb8b6b6b8b8bcbbb8,0x8bacbcba1dcb31fc,0xdb8b6b6b8b8bdbbb,0xb8bacbcba1ddb41f,0xb8bbb8b8bbb6b6bb,0xb6b8babbabbcbaab,0xcbaa8b6b6b8ba6b8,0x400455e2df540acb,0xf0e42b494042c05b,0xdf546461c0e45c2d,0x449b2df2b4656cb2,0xb0e42b4441f801df,0xa42b4144232340e2,0xdf412f2bcba2ba2b,0x442b0b30b32b4180,0x1b66461b1b2b442b,0x7701b25b20020330,0x25b223b113b39930,0x8c0e2555b5b25b0e,0xc0dfdb1e23b227c2,0x2b3f4b2252fcb221,0xb232f2420d0df7c2,0xb3b720df5b773e25,0x602026600e636063,0x60b0e600e64c6063,0x4b0e240e640e630e,0xfcb5b1c0dfdb5b22,0x61e45bdb5b4b5b42,0xe4f4b24b24bf2f2e,0x226242420d0df4b2,0xe61e44bdbcb4b226,0x6790df61e4180df2,0x5b41405501e642e,0x401c445b494045b,0xb445b5b551b5b440,0x4fe80df86f550e45,0x8c45b05f5b5b4b41,0xcb5b5b0c0df5bdb4,0x4be80df447be3f5b,0x45b445b430df5b5b,0x6d3f456650e4a6f4,0x362620e600e61c60,0xe60b0e600e64c606,0x4b0e61b60600e630,0xb5b0c0dfdb5bdb5b,0xe45bdb5b4b5b13fc,0xbdb4bcb4bf3f2e61,0x44be80df4b4b96f4,0x4b1e604f60e4b6f4,0xdf60e4cb444bdbcb,0xdf644b1e41e6b80,0x741e2849b446e6e8,0x433431c4434ab384,0xb4c6f23fdc221b24,0xe224f3c24825f22d,0xc74cb22db843e240,0x76f27c2233f24b47,0x3e20e434f442442b,0xe26600e6082df606,0xb0e600e64c606361,0xe21b0e630e630e60,0xcbcb76fdb4b224b0,0x4bdb430df4bdb15f,0xb1e635f60e455f44,0x76f4b245f4b24b24,0xbcb4b22622624242,0x61e476f2e61e44bd,0x501540f5546e676f,0xf152b59500552c7b,0x10e55b5452558c2d,0xf5153533e12b11e5,0xf57b558b57b3b143,0xb3b1512b35313b85,0x7b50151540e55b55,0x2df152b59500552c,0x11e540e55b5655ac,0x57b55a5a3b11552e,0xb1510b552b13b64f,0x1020d3f4551b1b53,0x1344221010d32df1,0x1310b3a17a3310e2,0x1b1b16332df611b1,0x19911018044013b0,0x4882b14114d7f2b1,0x884140e17d188481,0x1313991d7f9310e9,0xd910e910e9131212,0x90b991f82df90b13,0xe916e9111e9d7f9,0xd7f1ab0e9cc6e9ab,0x9d7f2bd7f2b3dab1,0x2b12b13d13d0e191,0x441ab1ab2e91191,0xb02b07a2df2b3b03,0x32b24a2df22b0e33,0x5b30b0b3a2b93fa3,0x3f3b03b01b661b5b,0xc2b00e45b5b493f9,0x42b992b002b2b2c2,0x2b111c42b172f12b,0x442b2b0d0d14411e,0x10b3a17a3310e213,0x401b1b10e641b413,0x885b2df410202240,0xe40e13b04080e414,0x4d7f42b804048410,0x4474f1e41c449494,0xb0bbbb8bfafbb08b,0xfb0bbbb8bdbfbb08,0x6d8b90c90c6d8b0e,0xcf1dfbba8bacbbbb,0xbbb8b0efbabbbb8b,0xcacfb8b0c0c8b8bb,0xb8b53fbdf6fbdfba,0xcfb8b0c0c8b8bbbb,0xbe6fbda5fbdfbaca,0x8bbb0c0c84fbbbb8,0xfbbbfbbbbbfbfbbb,0xc0c8bfbbb8bbb8b,0xacfb0c8b0c8bfb8b,0x62dfdbfc31b3acfb,0x405501b1bfc3db3f,0xbeb0b0beb02c2c04,0x6c6952df68d1b9b9,0x7f6cfb3223441b1b,0xbab3fbfb6c6c48fb,0xf980df6c6c41143a,0xc63f6c8d4bd46ce6,0x56f6c8d49b9b46c6,0x6c6c4b4b6c56f10f,0x82df6cfc0036c10f,0x405b5b0e0fc36c31,0x8eb0b0beb02c2c04,0xdfb3223441b661b8,0x336c0eab6c3fb6cb,0xc6c1c46c16af16c4,0x5f6c91f6c440ebd6,0xb4b0d0d48846c6cc,0xeb2f0c5e33dde34,0xc5fab3d3dab0c84f,0xcabde363ff0fd5f,0xabb2f0cb2f0cab0c,0x56e2df54b03dab3d,0xbeb02c2c044004b,0xb4b0e641b44beb0b,0xf44b6636643431b1,0xe4bda5feb0df2b2d,0x44b4bd5f4b4b46c0,0x4f42323434b0e44b,0x44fb4fb56f4456f9,0x34344b4b4b5f4b7f,0xf1e41c1e4ab4ab34,0x3210e02203304495,0x3b12231930170421,0x53b3b23b0e23b3b1,0x2e2122c7f25c0e25,0x22f5f5c222c0df5c,0x2f80df90f2288f2b,0x71232f2391df3e21,0x3b3133b0113b13b,0xb0133b102003b231,0x10b3b3103b4c14c3,0x6163b1b10e233b0b,0xc0df5c3b222b1b3b,0xf3b2b3b07f5c3b2,0xf3b1491df13b3b9,0xb22b22b3bbd3bbd4,0x80df2b2f80df06f2,0xb221223b1f80df2f,0xb90f90f2b22b22b3,0xf5c40f3b156f13b2,0xdf1140f3b56f5c56,0xb90f2b90f2b3bf80,0xbfa0ae5f13b140f3,0xabcf89faa0a00ea0,0xabb0ea2cf0ea001e,0xd3eaacaa6b0ea90e,0xc8cfb1e6b8c9d8c9,0xb9d0ea691dfaafba,0xbfb5b6b5b6b5b9d5,0xf6b0ea98faa5bac5,0xeafbacacfb1e6baa,0xbafb6eafb6b6bfb1,0x10e041b11b414001,0x32230011a22df9d,0x12b19b0e13193017,0x2b110b0b11a1dca1,0xb1b164611b4114eb,0xdb9b9d9ddc15b111,0xb81b484331b9b3e1,0x42df25b305503341,0x399305b2c0335b21,0xba2b5b113b3b2b5b,0xb5baa5b5ba8f8c5,0x5b1b661b41142b0b,0x3b3b5b2b5b5b15b1,0x5b3b5b0e3b2e2b8c,0x41b2b1b42b4001b,0x2b2c0322302b9d0e,0x5b11b0f0e2b39930,0x2b0b0b2ba2b9da5b,0x2b1b442b1caf12b4,0xd5b115b1b1b2b646,0xbdb2b9d9d2b2b9d9,0x1282df0b0b14b2e2,0xb0b1eb0b3190b0b,0x9c0b0b1312121313,0xb0e0b3d0b190b0b1,0xe6b2b112b2bebeb2,0xb0bab11ab6baaf1,0xb2beb6b2b3e0b17f,0xb0bebab1eb1ab6b6,0xd0e12b12b0e0beb0,0xb11ab10b10b13d13,0x100bab0b0b13e0ba,0x10e21300157e2df5,0x14221b2241b11b33,0x5b3b0e1319301704,0xe13b3b5b5b15b0e1,0xf8c11aa2e17c18c0,0x110b0b11eb2b1aba,0x11b661b4e5f0e144,0x1b1b00e1b01b5b0e,0x1b0e645e1b42e1b4,0x8f1ea3b9d3b9d41b,0x1ea0e1b1e41e0ba9,0xa4662e41e0b17f0b,0x61e4665e4663e41e,0x434041b41b400e46,0x34044c0e40434242,0x6061b40e6340b0e4,0xf0df5c3b112b1b40,0xf3b2b3bb8f5c3be,0x2b4661e427f443b9,0x1df2b1c8f2b12b1,0xf2b4664495f1e41c,0x66449d1e42b90f90,0x644661e44b0df0e4,0x23404c1f0e40441e,0x434044c0e404341e,0x41e61b40e2340b0e,0xc80df73f2b222b1b,0x90f90f2b73fd8f0e,0x8f46464474f1e42b,0xf2b2eaf2b22b22be,0xb262422422422a0d,0xc80df442b90f90f2,0x6442a0df2e4661e4,0xa5b1dfa0a41e6446,0x78c76b76b2e72ea0,0xbfa01eada1dfaa8c,0xa991ea70faa00eae,0xa0f1df0eac0f6b1e,0xb85b887780eafb0e,0xb0ea19faa5b85b85,0xbb6b76b6b76b3bf6,0xea1e6babb2ea7bb7,0xbb04fe002fbb005,0xf3bfb50e950e951e,0xdf8a5fb3bbb51f1d,0x6e0bb0e0a8bb5df1,0xbb929f2e071f2e09,0x5b3b3b8b83b3b3e9,0x5b3b37f3b5e988b8,0x50a04fe0e70dfa00,0x9aa5bbaa5fd1dfaa,0xbaa52f1dfaa59aa5,0x87f2e090029f5e0f,0x3b1e939f91e0a3e0,0xea49faa3be6f67f,0xea77f0ea91ea1e9,0xe036e0bb0e0bb2e0,0x7fb7b970e979913f,0x7a7bfb7bb7b4f1df,0x79bb9a7bb7bef1df,0x8b5c78b7bb8b9799,0x5cac1df5c5e978b7,0xf9c0fc0f92d2d98c,0xbf9bb9bc1df96dc0,0xf999f91d1df9ec9f,0x997f96dc0f9c0fc0,0x90cf9ec9fc1df9bb,0x6dc0fc0f6d0e939f,0xbc0f6dc0f6dc0fec,0xec84fbba9f0d1dfb,0xc16fec3bfbba7fbb,0xfadd1dfa01eaaafe,0xbbbb8baa0a0a8a2d,0x8c93f8c93f1e6b8b,0x8baa0a1e1dfa02ea,0x3f5b6b5b6b5bbb5b,0xeabb3ea5b93f5b9,0xdf6f1df1ea6b0ea9,0xb6b0eaacfb1eac02,0xbbabb8bbb8b3e6bb,0x2ea6b1ea1e6b2ea,0x12e0900bb00bb7e,0x1df90efe09a2df2e,0x7bb75cbb979979bc,0xc0f93cf97bb7bb5c,0x9f1df7fb5c972e97,0xf1df7a8cfb758f5c,0xb9f5c5e9a7e2f8cf,0xa0dfba2df8e08c5c,0x900bb00bb01fe09,0x3b3b97997997f9be,0x4cf97bb75b3b7bb7,0xf5fb3b952e95c0f9,0x9f5a5bfb507f3b7c,0x5cf3b5e9a542f5bd,0xbfe0a8e0a6e05b3b,0xf9aabba9e1df0ea0,0xa5c53f6cf5c1e999,0xf0ea90ea93eac9fa,0xa1e90e0fb0eabf1d,0xe00ea6e1df0ea91e,0xfb00fb3e095e012,0xfacfb1e9fbf90cfe,0xb6d1dfacfbac802d,0xf82fbb7b9f1df7bb,0xe98c31ffe1df8c1b,0xb902dfacfb0e000f,0xc102df7ba8c8cacf,0xfbfb01fe0a7b03f8,0x7f2e0fb00fb00fe0,0xcfac3b1e9fc1df98,0x7cf5bb1cfac3baca,0x1df5bba1df2bfbb5,0x4e95955e95b41f3f,0xac3bb02dfac3b0e0,0x13f5b202df5a5b5b,0x7bb70c2e7fbfb8a5,0xf707acfb7802dfac,0x1df73e1df7079f1d,0xbb80c887786cf77f,0xcbf08acfb8acfac8,0x7f47f8bf8077cf70,0x1dfbb67f88f1df85,0xbed7ed0c7a9fed0d,0xbfb7fb7bbbbfbbbf,0xb0ced0cfb7bb7bbf,0x7c0fae1df6dbbacf,0xbb0cbb9ed90c6d79,0xbd02dfacfb0ebb0c,0xf8cf7a5f1dfacacf,0x9a2df2e0a715f23,0x908fe0a00a7e095e,0xf7f1df5c1e91d1df,0xfacb402dfcba5cf6,0x1df7bbb8d1dfda1d,0xfa1df0b1dfbb7bff,0xfbe1df99a1e9a1e9,0xacb502dfcba5e9c0,0x102df7bfb5c691df,0xaa08fe0daf5cfb7b,0xcf9a00a3e01dae0,0xa3ba5f8f1df3b1e9,0x1df19facb602dfcb,0xbf5bfbb5d9f5bb9d,0xce1df99a1e9a1e94,0xb9cfcba2e9595c0f,0x5202df5fb3b98fa3,0x2e70ea0e0b8f3bfb,0xba1d7fe1df7bb76b,0xdf707c9fa7402dfc,0x887787e1df707ff1,0xba1d83f1df8bb86b,0x69f0849fa8602dfc,0xbfbbf9bf807d9f70,0x7bb770f6b7a7fbba,0xbb2eabbcbabba7bb,0x6dbba6b6ba6bbb6b,0x96b6d797c0fde1df,0xf7fb1dacbcba970f,0xbbbbcbd8f1dfb78c,0xbac1dfcbb9fcb0ea,0x2dfacfb00f6b6bc,0xb502dfcbaacfbcb9,0x2dfcb0cb6e1dfac,0x5cfdb8e1dfcb0cb1,0xfb00f6b6bdb37fdb,0xcbaacfbdbb02dfac,0xdfcb0db77facb9cf,0x6fe0f59fdb0cb202,0xfacfbe0fa1f6b6b1,0xacbcbaacfbacd02d,0xbbcb8cfcbbbad1df,0xf0c6bacfb6bf7bf,0x6b6de0fa6b6bafbe,0xfbfbafba96b6dcb9,0x2c20055000efb2ea,0x7873b11787974e02,0x505022c0e2002008,0x2cc220e050505050,0xe2412dfbb7e23b3e,0xf0e2090df0e29c91,0x52f0e2512df0e2f5,0x13b9bb95b9113b22,0x24c004c4c0013b,0x902c0206e4c994c,0xf9c2c02c02c02c09,0xb2bb2bb29c92312d,0x9c99c99c99c2bb2b,0x90df612df090df9,0xb7b112b005500baf,0xb5b4e012c3b7b992,0xb00505050507b2c7,0xb5050fbfb5fb500f,0x2df0e1cc91912df2,0x2df5b12df1ac1112,0xb15b712df185f5e1,0x5cc2b9cc11cc3b12,0xb0e092b95b99cc59,0xdf5b1ac3b222df13,0xf5e3f5b022df5d12,0x992e4c004c4c0064,0x2c02c01e4c000e4c,0x2c02c0fb02c09090,0xcfb9c9c99a12df9c,0xff12dfc12dffbaca,0x99c99c99c812df12,0xa4c00acfbacfb99c,0x44c4c44c992e4c00,0xc090902c02c0e06a,0x99522df9ca060402,0x6a4b5f922df49c9c,0x4664a66a49c94a6,0x92c7b2c7b2c00550,0x5055e062c61e47b9,0xe60060050505050,0x44bcc99622df4b6a,0x722df6322df2e61e,0xe6cc61e4422df2e6,0x9c692e6822df6cc2,0x3220e042e64642e6,0xe290e293e202f322,0xdf0e2ab0e2882df0,0x232e21e30b0e2092,0x32322e9110e97799,0x971192e235e232de,0xba112b11fc19b797,0x60f2b110b0b11a1c,0x611b44116c2df114,0x606610101b1b10e,0xdbdb1db11aa2df11,0x32e1dbdb0100edb1,0x31314b7010db1232,0x5505501db1e19b19,0x1fd2b119911012b0,0x5b441311400101c4,0xfc0e182bfc90df55,0x520e1f22df2e17b1,0xc90df180d143f512,0x112b12b712df1711,0x2105f19b1af0e12b,0x24c201e200e21c20,0x2331e20b0b1e200e,0x1b0e260e2320200e,0x77c90df8c22df2e2,0x82b8680df88ba1df,0xdf29b8d22df8fc11,0x78782e21afbe2590,0x2b2b112b78787118,0xaffcccf19b9b2b7c,0x2290e2382df0e211,0xe290e29c3e270f3,0x22e322ab0e2982df,0xfc11883bf776b81e,0x2320e0b132df0b0b,0xb711834e235e2de3,0x55010b10b0b81e0,0xd2b119911012c044,0x121c4117c2df114f,0x2df11252db2df512,0xb5b0e41480e5b13a,0x414123231e1c7f15,0x8812df17a1a1a8c1,0xb5b0e10b3131c7f8,0xe600e1b01b1b661,0xb1bcd0b7e1ba1b1b,0x85a2df2e1b3b2df1,0x5b41e0ba19f1ea1e,0x132df0b1ea0e1b48,0x836634b44b843e0b,0xdfaa661ea4aa41ea,0x232df0b40b0b4322,0x21b20246640b0b66,0xe200e24c201e200e,0x2df0e2331e20b0b1,0xe2320200e240e24b,0x84bf77a3f8432df2,0x29b66841144b87d8,0xe294f6e2a3f3e27d,0x4766841147878262,0x1b046649b669b411,0xb4beb02c2c06601b,0x1b681e4cdeb4b0e0,0xbfa3f55364b60060,0x1e4b7b7b69b0e685,0xd1e62624b81e644,0x4b422df6766a3f68,0x3f64b66532df64b6,0x82df20266466446a,0xe24c201e200e25,0xb0e2331e20b0b1e2,0x2e230e260e230e21,0x6bf77ac0df8632df,0xf41e9f142b8b4f88,0xdf9b6a32df68080d,0x1df3e2ea0df2732,0x78262e2080df6e2a,0x2b41147668411478,0x662b12b146649b66,0xf2b110b0b11a12ba,0x1e641b1b11b0e460,0x417bfac0df2b1361,0x112bdcf668832df6,0x6216644ecf40e12b,0x662b147668410e62,0x5531b30e640e642b,0x1e0521b2663262df,0x53b5950b51e02c05,0x1b1b56a52df651b4,0x503352242df25305,0x3b53b535931e02c0,0x50505029f4e050e0,0x883b3b0e98d1e0,0xe02c051e053b3b99,0x4558c2df15595951,0x51c553532523531c,0x5050e052e0505b54,0x533b3b83b0e92b00,0x2c55e0c22df52323,0xb55b3b5b00935399,0xb51e02c051e0555,0x1b50e651b453b595,0xb1b566326231b31b,0xb005050e052e0501,0x232353883b3b0e94,0x53992c55e0432df5,0x3b550e3b959353,0xfd2dfcb2ba2b2b11,0xb42b0b0b2baa2b2b,0x661b442b19c2df12,0xf2b866366832b31b,0xf6c0df1db12b482d,0xb03b3b5b5b2b2b37,0xb92f042df2b50502,0x232b33b2b2b3b2e2,0xb080f2b632df2b23,0x5b3b93932b2b2c02,0x7883e23b3b0e5b3b,0x83ab83fb8870e2df,0x8449b028433831c4,0xdf182b847f787822,0x50f29b83e2881052,0x83b1e23b0e2b42df,0x2df24d80fad8220e,0x2df24d50f2ad22c4,0x51e225f25b80fd4,0xc4cf42df805081e2,0x50b8350050f84c54,0xb503b3533b05380b,0xf851e281b865681,0x557f50f8bf850f55,0x3b80f53b4d5854d8,0x2df585942df8580f,0x50fa42df4d282884,0xd23b3b50f250f4d2,0xd80d824d25b3b24,0xf3b5b88c83b85c3b,0x3b5b4dad5b3b4d80,0xb5b80f3be42df80f,0xe0beb0b30bcd0b0,0xe0b30b20b20b30b3,0xb2d91e0b892df9c1,0xbab0e0ba82df0e0,0xb98d99b9eb9eb90e,0xf9252df9939f996,0xbeb6b91e0b92e0ba,0xbeb0b0b3eeb6b96,0xdfcf9b8d96b9b90e,0xb352df0b0b9b63f8,0xb6b0b0b6b96b90e0,0x53050e0b452df2e0,0x21b226331b3350e2,0x35931e02c0503352,0x5005052e03b515,0x883b3b0e99b4e05,0xb0b55eb9502c051e,0xf6561b1b553b5450,0x15053b3b99001bf2,0x595951e02c0502b5,0xb51b1c455ac2df15,0x5001c551b51b6561,0x505051e05087f2e0,0xd3bc52df9252df00,0x55e05b852df9b558,0xb00990b550e9002c,0xb1b53b3bd52df5b3,0x83223441bf3f6561,0xb3fb89b71e2df79b,0x9b1bc2df19b43aba,0x21b229b1b9b1b1c4,0x7fdc88872df9b9b2,0x50509b010fc52df6,0xf7c9b4848842df9b,0x1e80e49b40e9bfc,0xbeb7c7c9b0d2c09b,0xc9b0b9b0b9b0beb9,0xbe52df9b10f9b6c7,0x1b86b52df681b9b9,0xe1b30e1b31b0e61b,0xea1e8f72df7e1ba4,0x8852df41e0ba49f1,0x52df0b1ea8066084,0xea0e1b48d841e0b3,0xb0b4aa6a6a4aa41,0x63f0df752df0b0b4,0x8f46b52df640e0b6,0xf1b1b403fe1b0e6e,0x77f1ea3bdb3bdbc4,0x43bd52df3b41e0ba,0xb1ea3b0660db10f,0x2df10f41e0b452df,0xf6652df10f410fe5,0xa732df832df6b52d,0xb4aa6a6aa40ea41e,0x1b0b0b660b0b41e0,0xf805081e2050e20e,0x3af84c54c4c362d,0xf3b45380b50b8350,0x81e60544c1f56b2d,0xf83af53af851e280,0xd5858d85abf3af9b,0x82851e68453b5448,0x4266f8d2062df8d2,0x40d80d82625b28d2,0x48d66f45b668485c,0x78a3e246645b665b,0x430b0b3aa872e2df,0x78220282e61b681e,0x2881e6444b8bbf78,0xf28d8228681e266e,0x22466f266f22162d,0x3db252db350e6264,0x4c54c4ca62df7b05,0x50bdb35009c0df7b,0x41b51b3b053db0b,0x5462dfdb05b1e605,0x59c0df7b042df5db,0xf545db5db559f7b,0xf7b51e65b510f3b1,0xf562dfb1f7b92f92,0xf4b1fc70df00f00,0x65b10f410f862df1,0x5c492f7b92f7b5b6,0x45b667b10f47b92f,0x45b665b4b1f0e10f,0xcbdba2b112b66466,0xb0b2baadbcb3e2df,0xb41b1b5b1b0e42b0,0xb2b2b06db2e61b63,0x1e644b62df45bdbd,0x70df662df3e6db3b,0xcf66762df4962dfc,0xb1f4b4db667b4cbd,0x1e00e640e6400f66,0xfe01e1b1e31e01e3,0xb2b111e35e07e304,0x42b0b0b2ba2bcba2,0xb1b442b1dc2df12b,0x2b02b01b1b2b0e62,0xdb072df2b2b06066,0x4bdb0e2bdbdb2b11,0x2df2bdb02b02b0db,0x2b23231e2bdb2b46,0x93932b2b2c02b0db,0x83e22b4b1e2b4b2b,0xc480e38438ab3877,0x842c2df48880f281,0xcbf787822e62df9b,0xe281772df182b8,0xe2372dfad29b8802,0xfad8020881e2b0f0,0x92922472df211fb0,0x572dfb0f672df2bd,0xb0b30b90b0b2db2,0x30b331e0bca2dfeb,0xb0b20b992df20b0b,0xe0b90e0b90e0b330,0xb1e0b492dfc82df1,0xb90b00fe90e0b3da,0xb3eeb0e9eb995e0,0x1f972df891f1e91e,0x5e0b1e91e0b8c5f9,0xabab838778322344,0xc4811d2df1843388,0x52df880202280801,0xdf88080801e89b81,0x8972df7c88448942,0xc7c8080880e4840e,0x6c0b80b80beb8eb7,0x35f6861b1b89b9b8,0x430b0b3a77a3e21b,0xb682e61e43d2df48,0x9f787822262df281,0x200e281e6444b86,0x1f8020681e260e28,0x422492922a72df21,0xacbcba2b112b6626,0x460f2bdb0e0bdb2b,0xb6db2e60e40e1bdb,0x40edb2b2b10f6db1,0xe6db1e644e72df,0x72df00fb72dfdb06,0x604cb866c72df4d,0x40e6496611f4b42c,0x7b5cc0df7b3e33e6,0x3b5e2df541e3579f,0x300e351e65b5d6f,0x7b4c500cc0df7b33,0x445e3054c4cf02df,0x5b4528f3bcb2df5,0x43e3636ce3056626,0x5b6180df67b47b5c,0x466433663e3180df,0xdbf7b5dc0df7b6e3,0x540f3b40f53b1e35,0xe3521f5b6e2df55b,0x500dc0df7b330300,0x3054c4c012df7b4c,0x5b0540f3b2503b5e,0xb01fe31b565b651b,0xf3b7b56f5c3b5e33,0xf3b7e35b7b8c7b40,0x2df59d0e1b5b3b40,0xfaa5aa5a22df9d7e,0xb50b50b0b5bcfa89,0x425343e1b50e4540,0x54ca0e450044352,0x5446504350b44534,0x1ea1b1b01b00e1b0,0x1b1e41e0b282df0b,0xb1e41e1b1e41ea1e,0xfa5aa51e280e27e1,0x53b0b50b50b0b5eb,0xaa051e2083e1b53b,0xb054ca112dfaa500,0x2df543b350e0b530,0xb01b31b4538f3bdb,0x382df0b2a2a31b01,0x24b23b0b20b0b20b,0xe0b1e1b5ea21b21b,0x9233e2321e35e1b1,0xf9fc119997f7702f,0xe392322329b9682d,0xe232e232e234e2d,0xe2312df9c1e22d9,0xe20b0e206f0e2ab,0x19b7979711922e4f,0x1192bfd9fdfd91fc,0x9fc1df99aa0df92b,0xd82df92eab91ab0e,0x92bfdcc1e9252df9,0x132b3dab1fd1abfd,0xfd2bfd2bfd2b31fd,0xdf3d592df0e12b19,0x13121313d13d1c92,0xccab1cc1912b12b2,0xcc919c12daa0df99,0x9cc9a12df912df9c,0xdab692df1ab991cc,0xf192df10bb82df13,0x2e2321e30b196f86,0xdf1880d1df77ed83,0x2df2e2923dab1592,0xe32329b8e82df8a4,0x230e2321e3ab2329,0x30e233e23322331e,0x89c2e29278118822,0xab792df1ab232787,0xd92245f0e20b213d,0xb9682df9ebcd9cdc,0xdf990cf99780df94,0xe0b990b90b3c9d82,0xd3cebcd9ebcdcc95,0xbebcdeb0bcd3cebc,0x3ebcd4b3cd3ebcd0,0xc9e32dff32dfcd4b,0xb92dfe82df4b94bc,0x292df4b0b3cd5f4b,0xb24b34b132df0b4b,0xc6b0bcc9cc924b34,0xb2d780df99cc0b9c,0xdf622df9ccc999c4,0xb4b392df4b0b522,0x4b192df4bab3c17f,0x2e21e30e9c8f3cab,0xfc1188a7f7770f83,0x52df0b8292df4b0b,0xe3232062df2e2923,0x30e235e2320b232d,0x20b88780b71184e2,0x2ab214b10b9c2e29,0x60f60f2b232eaf2e,0xf0ea1f6b2b112b2b,0xdab1692df1ab6b16,0xdf0b4b392df4b0b3,0x1192df19b72df452,0xb0e0b562df662df9,0xab60f6b2b60f60f2,0x60feb0b3dab160f1,0x3160f132b60f0b2b,0x2df0e12b12b60f2b,0xb3d13d1d92df3d79,0x1ab2131213112b10,0xc196b0b6b6b0bab1,0xab0bab0b9ca1f919,0xf30eab0b0b10b1ab,0xeed0c3d60dfd60d,0x3dc92df3dab0ca9f,0xb42df22372df3dab,0xfcf01fb92df972df,0x3d3ed0c3d60dfed3,0x60df30eab3dab3ed,0xd0c0c3dabd60df3d,0xd0ced0ced220cabe,0xdabd92df3dab0e3e,0xfe0224f2a92df3d3,0xb5e39e09e30e0306,0xf0e505080f3b80f3,0x14d0e1b0f1cfff0d,0xe0141912b02b1055,0x17b1445b2111c410,0x1a2df50e12a2df2e,0xf118b18bb0f11353,0x31312bb12df14f0d,0x4b10a2dfb0f0e12b,0x2e45b40e5b50501,0x995b005b5b2c2c5b,0xc45b15d2df15b42b,0x3533c2df55b35b31,0x33e2b11032df5b5b,0xba5ba8c2b1441232,0xb5b8cc12df5b8ca5,0xb2b2b5b0b30b32b2,0x1b04f65b61b1b1e5,0x1dfcf0df551b01b0,0x2c00e68d0e693f9d,0xb0b4b0bcdeb4b02c,0x61e4bd2df44b4eb0,0xb7b264b1b64b0e06,0xb3e64b1e6441e4b7,0xdf668b68bba0df64,0x636364b722df6ba0,0x6466446a20df64b6,0xf8c0df2b12b112b6,0x72df652df641ad1d,0x2b0e1a66762df66c,0x40e1b1410b12baa1,0xe12b112b2611e60e,0xb4115e6446a2df40,0x42b663148c0df668,0x292219fe00e640e6,0x233225e0265e243e,0x7af0e240e20b0b1e,0x1149e02260e230e2,0x221dfe0466496694,0xf0e23b0e2991e29,0x222f0e24a2df0e24,0x20b0b1e233225e02,0xe21b0e240f0e230e,0x13b2e91199e02260,0xe202142df2e213b,0xba2cf1ea342df20,0xe20e1b41b1b1e41e,0xb2242e20b0b7e2a1,0x2332202a0e202e21,0xe240e230e20b0b1e,0xb1e41ea2260e21b0,0x2df2e27e1b1e41e1,0xea262df200e20224,0xfc1181e0bafd1df1,0x2e21bce2a1e21e1b,0xb1e2332202a0e20,0xe268f0e240e20b,0x10b1e1b5ea0260e2,0x21e32e2325e1b0b1,0x15954cf7502f9323,0x232239e232259595,0xe26d9229e30b236e,0x911df0e2412dfcc1,0x3f0e2eb0e288f0e2,0x3b13b7979711922b,0xb5b25b30300e25b1,0x27c28c0e20202555,0x930770625b0e23b2,0xb5b1ea2df15b3b39,0x2df8c22aa0e240f3,0xf20b0b22ebeb2251,0x25b1e2391df2811d,0x33b3b720df5b770e,0xe3a51e1dfa51ea6e,0xd0df53b54d0df3b3,0xfe3036300e33e1b4,0xca212dfaa500aa04,0x43b330b30b4e3054,0xe1b459af3b3c2df5,0x1b1ea1e321b01b00,0xe01e1b7e30e1ba1b,0xf3e2992df0b2219f,0x25e01e21b2e2711d,0xe240e20b0b1e2332,0x2260e21b0e278f0,0x51e05e1b0b110b9e,0x52e0500001df0050,0x23533e1911e05050,0xfd9502c051e02523,0x91df1551c4559955,0x5b25235325235354,0x9353192c55e0545,0x5051e055b55b3b10,0xe0500500df0df00,0x3b0e9682df1e0505,0x51e025232353883b,0x450b0b55cd9502c0,0x31b66561b1b553b5,0x5e021b266326231b,0xe3b95935353992c5,0xdf12b0e1db001550,0x503b3b5b15cf5c0,0x133e1c7f192f0e15,0x2dfcb11aa1212323,0x10b0b1160f2b1a61,0x661b4411ed2df114,0x2661262da2df111b,0x31314b701040f121,0xed81e213b1e15b19,0x2df181e38ae1df77,0x2e2472df23dab10b,0xe29b8fa2df8c42df,0x881e38e234e23d33,0x7878ed2e20c27811,0xb32321e30b2323e3,0x2eb213dab1b2df1a,0x80df959592233f0e,0x5450b595ce1df957,0x94bcb960b3e69654,0x1e4eb09f4b4bcdeb,0x2df2e636232df2e6,0xcc2e61e4eb9cb953,0x822df6cc2e66d696,0xe60b60b2e6cd61e4,0xf81e20e642e64642,0x1e41e38de1df7770,0xe2a72df2752df2e6,0x1e34e26de2162df2,0xf2e26b21e6861e4,0x21e60b2321e61e37,0xf914fe0326242e24,0x44c2df441991782d,0xfe0466424342431e,0xe4340b434491e404,0x61b441e640e04660,0xed90df8b1e31b41e,0x2df441e38bee1df0,0xe404cb2df401e45c,0x6320e3201fe34660,0x44c40448b1e42e36,0xe6366ce34660e40,0x1b466261b441e64,0x212992882df912fe,0xb22b223122312212,0x130e9119904fe022,0x1fc0e01e90b9310b,0x11bfc11affc6c2df,0x1ea2b222b1b16fc6,0xc2df141e0ba0f1df,0xb2df10fc080df417,0xdf1b1b442dffc01d,0x2df0b2a2a0e1b3b2,0x12240b20b0b20b98,0x21b21b2231223422,0xa00ea0aa40ea41ea,0x30b40b110b41e1ba,0xe21e1b0b0b310b1,0x2e31b61b61b34e1b,0x3b1f1df83b701df8,0xf3b18c2df13b1e3,0x3b880f3b012103b8,0x2303033b01fe33b8,0xb81183b5e33b2303,0xd84c3b014c103b3,0x9c2df13b03fe30d8,0x163b611b3b180f3b,0x2f1df1ea3b112b1b,0xf41ac2df141e0ba,0x1e1b10f3b0164041,0x10b0b1a82df0b1ea,0x213110f41bc2df14,0x40ea41ea1e1b2131,0xb41e1baa00ea0aa,0xb0b310b130b40b11,0xe01b61b61b0be1b0,0xe01e320e32ee315f,0xfb0f0e002fe306f,0xaf1b0fb0fdc2df1b,0xb16f4f611b7b2dfc,0x544505045b40e5b1,0xfc2dfa80dfb82df5,0x5b0a2df12b15bc4f,0x2c08c8c2b5b9b5b,0x2df5b8ca5ba5ba5b,0xb95b4afc4f7b7bd1,0x42b5b0b5b0beb92,0xb15bc4f01c5b405b,0x40e564415b0d2df5,0x16fe01b1b548b2df,0x4f410b0b1c82df0b,0x1c4f46af11d2df1c,0x6fe01e1b2131213,0x130b0b40b10b10b4,0xb0e01e1b0b0b310b,0x510e51b1b61b68e1,0xa2df54e12b180f3e,0x1df583b15125251,0xb05050e12df57551,0x52b2b552b13b2c57,0x491df515195955fd,0xf5b555b55b3553b1,0xdf00565f455bb2d,0xdf5050e05052e0cb,0xdf554b46d2df9d82,0xc55e01552b5b4d22,0x490b559942c55e02,0x2df440095955fd59,0x527f54551c50e48d,0x51b1b51b66561b1b,0x1df001b1b566566,0x52df1e41443f1df3,0xe41232340e150508,0x12df17a1a1a41410,0xb0b313142c04048f,0xdf2e41494944fd42,0x411b661b41c447d2,0xc1f45224225ab2df,0x40e110f3e540e544,0xdf57b4115511551,0x5050022df57b55fb,0x2b2b552b142c57b0,0x7f50e45495955fd5,0x1b0e56658b2df452,0xaf4d2df5f1dfdc54,0x2572df9b81c2df80,0xe2a92df7c2885b2,0x7dc22a7870e87e24,0xeb2ebab3ab37c7c7,0x39b342b2b0b20b22,0xd2df9b126c31c9b4,0xe30e242e262419b9,0xaf41e3a6f1df1ea1,0xf0af472f15d2df10,0x2df013c2df10172d,0x5fe31e1b642df54,0xaa42ea45e323632,0xb05fe31e1baa00ea,0xfdb0df21b61b68e1,0x48505046d2df8f1d,0x92df3ce82df49b0e,0x81e44b443cec0dfb,0x2c02c08424232343,0x922df4744fb480d4,0xeb0bcdfa2dfeb4ad,0x34ec0df0bec0df0b,0xdf444b4ab4ab3434,0x41c44cd2df2e4dd2,0xfb2df1b1b80e641b,0x42426642620c2df4,0x57cf75101df81e24,0x58280f25153b5858,0x23b3e2d01df3e258,0x202027113b78788e,0x13b78784c24c200e,0xb0b20b2e232323b1,0x13b240f25b2b90f5,0xb1b22140f3bed2df,0x914fe02244f61e21,0xdf2e61e41e9f82df,0x4fe020e62636332,0xb2e63632e6961e4,0xe042e61b642e60b6,0xfcbcb501df8b1e30,0xf2e61e41e38bcf1d,0xf52df600e606952d,0x320e62632e636de3,0x2e68b60e4cb441e,0x32e6363e34c600e6,0x1b642e60b632e636,0xf912fe00e640e626,0x622624242992092d,0x404fe02266223622,0x2e60b2e632e6961e,0xdf81e30e042e6464,0xe41e38df1df88601,0x6062606a52df2e61,0x2602e636be3262df,0x2e6861e41e32606,0xe632e61e34c600e6,0xfe00e642e642e632,0x6263632e6367e314,0x2e6361e306fe020e,0xe6460b632e636363,0xf81e20e042e64642,0x5458585d9f75201d,0x4fe2262df21e654,0xe202021e61e47878,0x321e61e44c24c200,0x2421e60b20b2e232,0x52b262f8f242e21c,0x2df7b5fb0df7b51,0xf2e654545db52b52,0x192df2b12b17b610,0xcd2df441b01df2b1,0xb7b20e62632e60e4,0x2e60e4cb442b7bc,0xb1e44c64c600e606,0xb60b2e63632e644,0x401df81e21e642e6,0xf442b890f888cf77,0x2b52df2e60e47d2d,0xdf2c62df200e2020,0x61e4787803fe2d62,0x4c24c200e202021e,0x20b2e232321e61e4,0x8fe02622421e60b,0x93663e39e03668e3,0xf887c0dfa1e84664,0x61e44b0b0b8a602d,0xba88a6600e60661b,0x8fc0df0b0b292df4,0xba0ba61b4e6361e4,0x42c7e670f6a61e46,0x64be6cd6cd4e61e,0xa3bdb3b4b6606606,0xb4ba9cfcb3b3c0df,0x60e48d2df443b0b0,0x4bcba6600e60661b,0xd0df0b0b392df4ba,0x6e60e4dd2df444bd,0x4cb446ba0baa32df,0x4e644b1e42c8e60e,0x60661b4e642e6cd,0x9e0be308fe066066,0xc3fec2dfcc2df5e3,0xb492df0b0afe062f,0x54f2d2dff92df1e0,0x1e0b9e01e1bb22df,0x88bc0df881185e1b,0x80e1c2b8ab88acf,0xf8052df8011772df,0x2b1818c52df86d2d,0xab1c92dfe1f592df,0x2a2df31e1f1d80df,0x2b1c1c1f22df1311,0xc0df882b8ab812b1,0xc18122df0d811edb,0xab12b0d80d82c812,0xfd0b2dffd2babab1,0xbab2bd80dfabfd11,0xc2df310110301ab2,0xdf1b6f14fcd2df1f,0x155fc6f7d2df14d2,0xb5b4c0dffb5b112b,0x5bab5b2b5bb02dfd,0xdf5b48d2df45b0e4,0xb0440e72df0dbd52,0xdf2b12b1fbb62df5,0xdf0e1901dfab1692,0xf411445bccf11ed2,0xbababfbe9f147d2d,0xcb8c1cb14c0dffb2,0x2c4fb5b445b222df,0xbabeb11eb2b2cdb4,0xbabfd44fd2b5b445,0x1b1a6f441b0d2df5,0x1c1c41b104401b01,0xf1e3ac02df1ea1e3,0x42df75fad2df272d,0xe1b1ea06fe31e1b7,0xfb2b112b1e1b5e31,0xab2bfbd02df0ef1f,0x1ed2df1672df2bab,0x2df49be42dfd42df,0x4d72dfe52df9b4dd,0x862df962df4cd2df,0xd1f792df2b12b1fb,0x4d1f1f1fab1d92df,0x446a2df311442b0e,0x1fb2bababfbecf13,0x8fb9b44fbcbdc1cb,0xf1b2dfeb2bf1f844,0xb442bf1fabeb1160,0x2df9babab4ab42ba,0x311b134f441b1b9d,0x301c1c41b134431b,0xc030304c004c0030,0xe300332c02c02c02,0xf0a0df5e35e4c00f,0x2c0a8f0a0dffd2d,0xc00b00b0a00a002c,0xf0b1ea1b01b02c02,0x2df8d0df1e0b892d,0xea1e1b8d0df48f1e,0x35e1b1e0b001b1b5,0xb1e2c1e3a0aa0a1e,0x31e1b1ea04fe31e1,0x92df908fe01e1b5e,0x4e2df23b23b2992e,0x40f3b5e99e02d2f2,0x40f3b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 158 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w85,w0,w1,w3,w2,w5,w4],[w80,w0,w1,w3,w2,w5,w4],[w65,w0,w1,w3,w2,w5,w4],[w19,w0,w1,w3,w2,w5,w4],[w32,w0,w1,w3,w2,w5,w4],[w6,w0,w1,w2,w5,w4],[w99,w0,w1,w3,w2,w5,w4],[w45,w0,w1,w3,w2,w5,w4],[w33,w0,w1,w3,w2,w5,w4],[w14,w0,w1,w3,w2,w5,w4],[w58,w0,w1,w3,w2,w5,w4],[w82,w0,w1,w3,w2,w5,w4],[w0,w7,w1,w3,w5,w4],[w0,w93,w1,w3,w2,w5,w4],[w0,w1,w11,w3,w2,w5,w4],[w0,w1,w3,w2,w5,w10,w4],[w0,w1,w3,w2,w5,w8,w4],[w0,w1,w3,w2,w5,w4,w13],[w0,w1,w3,w2,w5,w4,w26],[w0,w1,w3,w2,w5,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 158) (nx := stop_x_8) (decHints stop_P 1608 [0xb8e030e0fa1df3e0,0x1c0e049f0e030e00,0xe01b06fe0950df00,0xf21f4990b0b01f91,0x90b49e01b661b4f0,0x3061b661b1b661b4,0x64c3060e3033627f,0x7f3360e360e36033,0xfa1e370f361c3367,0xf12f41e3a41f0ef9,0xe36de31b661b431,0x9f61b4af9f41e31b,0x1b33663e3f9f1b6f,0x5cf0b1df4e01b66,0x30e00b8e02bf31e,0xe01b0e0fbf0e01c0,0xc1e903f95e01c02f,0xb3f31fc3ff4f1e1,0x3d8f3031e1c5e99e,0xe300e34c301e300e,0x1b0e3fc1df0e31c7,0x3fbd3f0eb2ffb1e3,0xff0ff3fe3f1e1c1e,0x5e31c8e305f4e313,0xb2ffb0e1cb2f1c1c,0xb01b1e1c7e3b2ffb,0xbf1b31b00e1be8f1,0xe1ba1b01b30e1b4,0xb1b30e1b0b1b31b0,0x14f15fb6f0e1b1c1,0xc41e0ba04f1eaa6f,0xa0e1b25f1b1b41c1,0x1c1c41e0b23f0b1e,0x1e1b4aa41ea1e1b4,0xf01b1c6e1b40b0b4,0x9055f065f020f20,0x85f0c1f0ac043f09,0x54f0909033f075f0,0x34f2dc6f062f0ac0,0xacd3f64fac2d2d99,0xd92d24f41f74f44f,0xfac72fac92d92d92,0x2d0b9e002f2e004,0xc0e087f0e030f31e,0xe01b0e00d1df0e01,0x3293284f306fe033,0x9393939e02323232,0x214f1af53f1af93,0xf1b201b1b2eaf1b,0x1b3201b1b2a1b027,0x30f31b31b22d0b1b,0x31c1b1b29bf1b1b2,0xb0b3a24f1ea3221e,0xdfb3f94f080df30,0x3230e1b63f1b1b08,0x230b20b320bb5f32,0xa3aa31b331b23323,0x30b30b31ba1e1b1e,0x32e002f332e1b31b,0x20f03033fd1df4c3,0xdf0e31c0e3abf8e3,0x30033001b0e31d1,0x30330033f009a0df,0xaf058f080f08af03,0xe380fae30332c307,0xc02c02c02c030301,0xa6f80f68f80f5e32,0xbf1b31b950df1b1b,0x4cfa1b1b0030e1b5,0x1b31b20f01b01b1b,0x1bbbf0e1b30e1b0b,0xa07af007f1e01c0e,0xf5f00b00b00c6f00,0xa01b001b1b0010f0,0x6f10f1e0be5f0b0a,0x1b88f1b1b10f13f0,0xb0a1b0a0a0a0a00e,0xe1b0b1e1b1e0b1b1,0xe032e00e1b391df0,0xd1df59f1e030e038,0xdf0cf1e01c1c1e09,0xe0300baf1b1e06d1,0xf5e39e0be3be03c,0x29f3e0b6fb0f17fb,0xf31e02d0b9e030e0,0x1e0ad1df69f1e030,0x1b02fe01b001c1c,0xafc4f1e0ba8f0b5e,0xb9e01e1bc4fe3fd,0xf3330f30f35e1b1e,0xd2d34f1e2d384ff8,0xffafa8f3d03f09f3,0xf30f32d30f3e5f01,0x30f30f330f30f330,0x330f330f330f30f3,0xf31bf5a1df32d32d,0x5e2db5f30bf33d05,0x1df30323f3d82f3d,0xe3a44f1ea3e3035b,0xe1b0aff4f3bf0af1,0x1e31e1dfa3301e31,0xd1dfbc1df9e320f0,0xfe31b331c1c1e3d,0x1ba1b1b1ea5e31b0,0xe3003001e1b7e30e,0x3090075f0002f02,0x7f08bf040f037f,0x2ff8f302c32c21e,0x23240f302f202f32,0x220f002f0232340f,0xf30028f4cd6f2c4c,0xd0b02f90b230f36b,0xf86f99f21c40f322,0x2fa7f21b7bf1c296,0xc02c030901b2d2f2,0xf939393932c02c02,0x37f015f40f47f40,0x54f008a0df08af,0xbf02e1c001c00909,0x9ffd02c2c0f5f0d,0x2cf1c1cfd360df99,0x99f79f3ba1df0e1c,0x89f3bfa5ff6f3f2f,0x2c1c0909094f12f,0x2c20f8a0df001c1c,0xc038f5af4c2c004c,0xfd9fd1c91c1c2c02,0x9fd9fd0b93fd0b93,0xbf0e1c3cf1c1c0e0,0xf32fe2f16febf1bc,0x4f0eedfb32231be4,0x2cf1c1c3abab3fb6,0xaf0299f20caf0e1c,0x6f21f97fdaf78f9,0x21bfed5a1df32323,0x21c2331c33ed2ed3,0x1c3abab323231c1c,0xed024c20fb1ced1e,0xdf1c3edfbedfb4c,0x230f57f331c1c3a2,0x3ab32ded0bab320b,0xe1cb9f1c1c0e3ab,0x2f42fa9f21bac1df,0xdf058f08bf01b25,0xbf0900b0062f00e7,0x2c02e1b001b0040d,0x50df0b0bfafcd02c,0xcf61b4f3f97f4cd9,0x7f63da1df63f1b61,0xc0900b0c5fd5f36a,0xdf002c1b02c60402,0xf4c2c004c620fe70,0x6cd1b4cd0b495fe6,0xb630f39f3cd1bcd6,0x1b2d950df0b0b360,0x61c425f1b68d1df6,0x2230e035f41c616f,0xb0b3a74f0e70fa3,0x61cf61b4c3f89f43,0xf02a7f20b8f88f1b,0x20bf32323491dfaa,0x2361b332323270f3,0x70f43a0b31b1b21b,0xa1b70f6670f1b4a,0x3430b34c70f024c2,0x20b230f67f331b66,0x1b661b2d70f0b0b3,0x3645f41c2a9f21c4,0x1fa68f53f47f17f3,0xf0b0b60fa72f0ea,0xf61b1c41c3cf1c46,0xc8f391df1b68d1d,0xfa691df98f0616f6,0xb0b82f60faa1fa1,0xc41cb9f1c460fa1f,0x6a9f6319f1b661b1,0x1c46ba0ba6af48f3,0x60a1b661b1c4aa1f,0x1c0b1c44ca1f064c,0xb6360f1b661b460f,0x1c61b1c1b0b0b360,0x1c1c62e1b]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10:=[[w0,w1,w3,w2,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 55 [0xe20fe2f22fb3f42f,0xf2d2d30f20f12f1,0x3f52f1c21f03f1c3,0xf30f1e20f32ff0fc,0x1ff4f1c30f0e2df2,0xfd2f01fd3fe4f1c3,0xf1c20f20f1c1e20,0xd30f1c30f2d1c1e2,0x41f1c13f1c2d30f2]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17050907130136476595
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 19) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127204__k13

theorem PEqualNP.Outside.V_meta_127204__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050907130136476595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050907130136476595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127204__k13.upper, PEqualNP.Outside.V_meta_127204__k13.lower⟩
