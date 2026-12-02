import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127915__k14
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
def Qa : Nat := 17361641481138401520
def Qb : Nat := 12297829382473034410
def Qc : Nat := 18374966859414961920
def Qd : Nat := 14757395258967641292
def Qe : Nat := 18446462603027742720
def Qf : Nat := 18446744069414584320
def Qg : Nat := 18446742978492890880
def Qh : Nat := 18446727516610621680
def Qi : Nat := 71777214277877760
def Qj : Nat := 18085043208171727530
def Qk : Nat := 17361641477096079360
def Ql : Nat := 18442521884633399280
def Qm : Nat := 3689348595698578176
def Qn : Nat := 18446727512315658240
def Qo : Nat := 1085086035472220160
def Qp : Nat := 14757170082422194176
def Qq : Nat := 17216961135462248174
def Qr : Nat := 18374403900601986798
def Qs : Nat := 18442521884617670400
def Qt : Nat := 1085102532188962560
def Qu : Nat := 18229723554386857164
def Qv : Nat := 1085102528146640640
def Qw : Nat := 18446744009285042160
def Qx : Nat := 18446742974197923840
def Qy : Nat := 3689345503322124336
def Qz : Nat := 18446727516610560000
def QA : Nat := 71777149870080240
def QB : Nat := 18432388630850633676
def QC : Nat := 17361640450346250240
def QD : Nat := 18374950366757253360
def QE : Nat := 14771750701823216844
def QF : Nat := 71776119077928960
def QG : Nat := 18229723555195321596
def QH : Nat := 18446744009285041920
def QI : Nat := 18445336677345591210
def QJ : Nat := 264913582878960
def QK : Nat := 1085086039514480640
def QL : Nat := 71777149853368320
def QN : Nat := 18446744004990074880
def QO : Nat := 67555025218437360
def QP : Nat := 281470681743360
def QQ : Nat := 3688504376926679856
def QR : Nat := 18446743708637331370
def QS : Nat := 1085086039514542320
def QT : Nat := 18442240478376099840
def QU : Nat := 1095216660480
def QV : Nat := 18442521880339415040
def QW : Nat := 18446463698244403200
def QX : Nat := 1085102592318504960
def QY : Nat := 18432107379212156928
def QZ : Nat := 14754017507706719424
def Q0 : Nat := 1085103558938791920
def Q1 : Nat := 1030792151280
def Q2 : Nat := 12295014589755599520
def Q3 : Nat := 18374388447309652192
def Q4 : Nat := 12297829726070418170
def Q5 : Nat := 14757451553103989964
def Q6 : Nat := 57421771435671756
def Q7 : Nat := 18442520853841248000
def Q8 : Nat := 17361641541520588800
def Q9 : Nat := 18229710309516177648
def Ja : Nat := 18429010879589711808
def Jb : Nat := 18302908165595786990
def Jc : Nat := 1080880403494997760
def Jd : Nat := 281449206972330
def Je : Nat := 17365863605790044400
def Jf : Nat := 3688729501932519408
def Jg : Nat := 18379188984082333440
def Jh : Nat := 18432387754677305088
def Ji : Nat := 3472328296227680304
def Jj : Nat := 18085043209519168250
def Jk : Nat := 18374686483966525440
def Jl : Nat := 70932776479359228
def Jm : Nat := 18379188984066604800
def Jn : Nat := 4222189075169280
def Jo : Nat := 2459715994191571626
def Jp : Nat := 12288259087233755784
def Jq : Nat := 1084258154755919628
def Jr : Nat := 14699973487531969536
def Js : Nat := 16496969383680
def Jt : Nat := 3689348801857008432
def Ju : Nat := 18226345803934399728
def Jv : Nat := 18445899635894321148
def Jw : Nat := 868082074056920076
def Jx : Nat := 6148914326164296960
def Jy : Nat := 12321755099090823850
def Jz : Nat := 4222124651642880
def JA : Nat := 17361376567555522560
def JB : Nat := 11574438692158220970
def JC : Nat := 14974187289516638208
def JD : Nat := 2459565876494606882
def JE : Nat := 71777149870080000
def JF : Nat := 17578661983533871872
def JG : Nat := 18446738554676554410
def JH : Nat := 14757395465126071548
def JI : Nat := 281406257299440
def JJ : Nat := 3674993371882992384
def JK : Nat := 6147507294877799760
def JL : Nat := 13889313184910721216
def JM : Nat := 17294086455919964160
def JN : Nat := 17365863601746739200
def JO : Nat := 17365863670213570800
def JP : Nat := 1012762419733073422
def JQ : Nat := 66992066674950382
def JR : Nat := 18442505391959961840
def JS : Nat := 1085103623110656000
def JT : Nat := 18374967954631622400
def JU : Nat := 18374967890207113200
def JV : Nat := 16557098926080
def JW : Nat := 3675217672255110912
def JX : Nat := 3689292520605548544
def JY : Nat := 5787213827046133840
def JZ : Nat := 1085087066264371440
def J0 : Nat := 12297917687000640170
def J1 : Nat := 4294963440
def J2 : Nat := 18446463633819894000
def J3 : Nat := 18374686483949813760
def J4 : Nat := 11574427654092267680
def J5 : Nat := 47851476196393130
def J6 : Nat := 9838263505978427528
def J7 : Nat := 1034834473200
def J8 : Nat := 18374402809680293376
def J9 : Nat := 275951648811690
def Ka : Nat := 17361640446303928320
def Kb : Nat := 18446726485818470640
def Kc : Nat := 12320347724207270570
def Kd : Nat := 18446744009268330240
def Ke : Nat := 18446462598732840960
def Kf : Nat := 3472540227093983472
def Kg : Nat := 18229445395933298688
def Kh : Nat := 723401728380766730
def Ki : Nat := 18086450583055280810
def Kj : Nat := 264913582817280
def Kk : Nat := 67555025202708480
def Kl : Nat := 14757395478010973388
def Km : Nat := 17361376567555584240
def Kn : Nat := 17361658038237327600
def Ko : Nat := 12249977906276641280
def Kp : Nat := 16204198715729174752
def Kq : Nat := 17149969068787297792
def Kr : Nat := 4294967280
def Ks : Nat := 17294086455935693040
def Kt : Nat := 18442505391958978800
def Ku : Nat := 18216212550151634124
def Kv : Nat := 1085102575138635690
def Kw : Nat := 217020506437792512
def Kx : Nat := 723401731075648170
def Ky : Nat := 3689348801857008384
def Kz : Nat := 18374967933156786090
def KA : Nat := 1085087130688880640
def KB : Nat := 3674990073351450672
def KC : Nat := 17216323083710540448
def KD : Nat := 70932724939751664
def KE : Nat := 18445618178097414144
def KF : Nat := 18422818335611355050
def KG : Nat := 17721934948970067440
def KH : Nat := 18397485201154441040
def KI : Nat := 1073741824170
def KJ : Nat := 71777192819753130
def KK : Nat := 3675837796816466688
def KL : Nat := 18446650250148948650
def KM : Nat := 18374685375578697454
def KN : Nat := 4223155443794160
def KO : Nat := 1085102532188962800
def KP : Nat := 17365863601763450880
def KQ : Nat := 1085350949055099120
def KR : Nat := 1085086099896729600
def KS : Nat := 18446463633819893760
def KT : Nat := 17361640450346250480
def KU : Nat := 14753792382700879872
def KV : Nat := 18428729679490842624
def KW : Nat := 12249978636421081770
def KX : Nat := 14973571339666640844
def KY : Nat := 14770906264011328764
def KZ : Nat := 18158790778715962368
def K0 : Nat := 17197820544983690922
def K1 : Nat := 12297834881462828970
def K2 : Nat := 1012762423505907438
def K3 : Nat := 17221746278785806062
def K4 : Nat := 17216961204181724926
def K5 : Nat := 18446462667452252160
def K6 : Nat := 13889313391069151472
def K7 : Nat := 17361641545562910960
def K8 : Nat := 18446479155831767040
def K9 : Nat := 18446744009032397040
def Va : Nat := 18446744009284976640
def Vb : Nat := 17361658034195005440
def Vc : Nat := 18378908608601456640
def Vd : Nat := 1084241610541891584
def Ve : Nat := 3602876266761420
def Vf : Nat := 14770681912099602672
def Vg : Nat := 18445899584354713584
def Vh : Nat := 14767528512750406896
def Vi : Nat := 18388477864458649392
def Vj : Nat := 18445883091680293104
def Vk : Nat := 3377751260921868
def Vl : Nat := 57420895262343168
def Vm : Nat := 17577817561837401072
def Vn : Nat := 6872211557990727680
def Vo : Nat := 6144129543616877892
def Vp : Nat := 17216698429492559872
def Vq : Nat := 4919131752989213764
def Vr : Nat := 1148435428713435120
def Vs : Nat := 12587190073825341102
def Vt : Nat := 6124988953138320640
def Vu : Nat := 17216956788955343610
def Vv : Nat := 18446738553244920490
def Vw : Nat := 18446743707205675690
def Vx : Nat := 18014673390252239530
def Vy : Nat := 361695346504847440
def Vz : Nat := 16927600512829418234
def VA : Nat := 17216978796367769326
def VB : Nat := 64424509440
def VC : Nat := 14771750688938314956
def VD : Nat := 18446743038622433280
def VE : Nat := 12321754755493440170
def VF : Nat := 361695346504826880
def VG : Nat := 1085102527893995520
def VH : Nat := 14757398570387426508
def VI : Nat := 18230567979316989132
def VJ : Nat := 71776119061217280
def VK : Nat := 18446727516357980400
def VL : Nat := 18446742978476179200
def VM : Nat := 17072207938550803114
def VN : Nat := 1084258103216312064
def VO : Nat := 17577830755976937456
def VP : Nat := 18388478689092370416
def VQ : Nat := 14758014507352522752
def VR : Nat := 18443084903306428416
def VS : Nat := 3692670220326862848
def VT : Nat := 18378344559136276224
def VU : Nat := 14970193588405718976
def VV : Nat := 14973342864586309632
def VW : Nat := 12295014632705272490
def VX : Nat := 868068828377776128
def VY : Nat := 12286007253059807872
def VZ : Nat := 18226067696211984384
def V0 : Nat := 18413248040372076424
def V1 : Nat := 17940362863843014904
def V2 : Nat := 3526372316402430192
def V3 : Nat := 11719107999768421026
def V4 : Nat := 14766965554206919918
def V5 : Nat := 14902075604643794638
def V6 : Nat := 17506321826814554866
def V7 : Nat := 12658122850304700330
def V8 : Nat := 12320347724212513530
def V9 : Nat := 17365582190942810366
def Ya : Nat := 18378907569219370766
def Yb : Nat := 17348130476094714048
def Yc : Nat := 16539919056810
def Yd : Nat := 66992118214557946
def Ye : Nat := 17216945750889390320
def Yf : Nat := 5498989794560
def Yg : Nat := 1085087070306693360
def Yh : Nat := 17361658016757252010
def Yi : Nat := 18374403539824733866
def Yj : Nat := 12659530568785965050
def Yk : Nat := 1229782865232859392
def Yl : Nat := 18446744050803059370
def Ym : Nat := 17221730825493471456
def Yn : Nat := 18374961361873513130
def Yo : Nat := 17216961187001855738
def Yp : Nat := 18446650593746332330
def Yq : Nat := 18374388443301019648
def Yr : Nat := 12321755120565660330
def Ys : Nat := 18229722472055098368
def Yt : Nat := 18085042134429903360
def Yu : Nat := 18085042864574343850
def Yv : Nat := 18445335603603767040
def Yw : Nat := 18085042865921784490
def Yx : Nat := 18442241509169233920
def Yy : Nat := 18445320141721497760
def Yz : Nat := 18376374234304085760
def YA : Nat := 18379188984082333680
def YB : Nat := 17221741863559424746
def YC : Nat := 4222128945626880
def YD : Nat := 70369817930629290
def YE : Nat := 17221464803809095406
def YF : Nat := 18084767256522915840
def YG : Nat := 17578661986767729648
def YH : Nat := 18442521949042179840
def YI : Nat := 17361640450598895360
def YJ : Nat := 18374966919561216000
def YK : Nat := 18374966923839471360
def YL : Nat := 18374967885928857600
def YM : Nat := 18374967890207112960
def YN : Nat := 18442520853841248240
def YO : Nat := 14757448241684204748
def YP : Nat := 14771737443259171008
def YQ : Nat := 14758239696782675148
def YR : Nat := 4223219867320320
def YS : Nat := 67555089627217920
def YT : Nat := 18442520849547264000
def YU : Nat := 18446463629524992000
def YV : Nat := 18446479160126668800
def YW : Nat := 13792205142556656
def YX : Nat := 12289385004320729740
def YY : Nat := 2459153001288346272
def YZ : Nat := 3691882128187601724
def Y0 : Nat := 14754017559246326988
def Y1 : Nat := 14754004313567183040
def Y2 : Nat := 18428941610357145792
def Y3 : Nat := 14969965164864995328
def Y4 : Nat := 17289225145645247146
def Y5 : Nat := 281251638476748
def Y6 : Nat := 17732923536900096
def Y7 : Nat := 58265320192671744
def Y8 : Nat := 220394906815758336
def Y9 : Nat := 14771525306237779968
def Za : Nat := 17365598692207165440
def Zb : Nat := 1152640029898506240
def Zc : Nat := 2315037856128608938
def Zd : Nat := 4340410370284600380
def Ze : Nat := 6143003626529903936
def Zf : Nat := 8606510212828919664
def Zg : Nat := 12295577548299086498
def Zh : Nat := 12297266423929547432
def Zi : Nat := 14973359357260730112
def Zj : Nat := 18216198479838769152
def Zk : Nat := 18445898553562562304
def Zl : Nat := 18436892453817352192
def Zm : Nat := 2814792717434890
def Zn : Nat := 9570295239278626
def Zo : Nat := 14355223815585792
def Zp : Nat := 217017207094444032
def Zq : Nat := 768438411859724970
def Zr : Nat := 922126094231669964
def Zs : Nat := 2497847057451721386
def Zt : Nat := 9982943851654580874
def Zu : Nat := 11577242446809702570
def Zv : Nat := 12252792698994076170
def Zw : Nat := 12259548201515919906
def Zx : Nat := 13892690936171643084
def Zy : Nat := 14178673876263027908
def Zz : Nat := 14703351238792891404
def ZA : Nat := 17072280789786094828
def ZB : Nat := 17207390840222969548
def ZC : Nat := 17364456273855836410
def ZD : Nat := 17365019232399323388
def ZE : Nat := 18082228416801733360
def ZF : Nat := 18384537154654240546
def ZG : Nat := 6076574518398440532
def ZH : Nat := 18374403900871474942
def ZI : Nat := 3684563667122271010
def ZJ : Nat := 18441958926089912302
def ZK : Nat := 14738254668489084040
def ZL : Nat := 15046755950319947984
def ZM : Nat := 18062524867779689130
def ZN : Nat := 229687085742687024
def ZO : Nat := 12369888076039367594
def ZP : Nat := 1075813776603614958
def ZQ : Nat := 12302333050820930234
def ZR : Nat := 3940709804408846
def ZS : Nat := 13511005043687472
def ZT : Nat := 216176080698999552
def ZU : Nat := 12321473641299487486
def ZV : Nat := 12659248767391674286
def ZW : Nat := 3544386989794013488
def ZX : Nat := 3679497040230888208
def ZY : Nat := 17213020425657839328
def ZZ : Nat := 18301782248761654780
def Z0 : Nat := 18436892299198529500
def Z1 : Nat := 16208139425533583598
def Z2 : Nat := 17153909778591706638
def Z3 : Nat := 15914838024376868060
def Z4 : Nat := 70650193384636330
def Z5 : Nat := 432069588240651520
def Z6 : Nat := 17149969068802895598
def Z7 : Nat := 17361658012720234410
def Z8 : Nat := 1013043894709784078
def Z9 : Nat := 1224996691117150224
def Xa : Nat := 17216961144052182768
def Xb : Nat := 18374403840472444416
def Xc : Nat := 18374403840472444640
def Xd : Nat := 12659530226536021930
def Xe : Nat := 18446737480934730410
def Xf : Nat := 217020506437792560
def Xg : Nat := 361701186312930640
def Xh : Nat := 12297828695278266890
def Xi : Nat := 6124983455585751120
def Xj : Nat := 13527612247705893802
def Xk : Nat := 16496969383920
def Xl : Nat := 4503530908942320
def Xm : Nat := 1152656522557198080
def Xn : Nat := 17221746210066329326
def Xo : Nat := 1080881434287149040
def Xp : Nat := 18229723567271759052
def Xq : Nat := 3689345297163694128
def Xr : Nat := 18429011085748142064
def Xs : Nat := 14757382219446927600
def Xt : Nat := 17298308645010862320
def Xu : Nat := 17361393124654510320
def Xv : Nat := 18374687579183185920
def Xw : Nat := 18446726481523507200
def Xx : Nat := 14757395413586463984
def Xy : Nat := 14758239902941105356
def Xz : Nat := 14770906276893084876
def XA : Nat := 12297829726070418090
def XB : Nat := 12297923184558779050
def XC : Nat := 18446738550381608960
def XD : Nat := 4043305200
def XE : Nat := 1030792151040
def XF : Nat := 264978007388400
def XG : Nat := 280439889592320
def XH : Nat := 280439889657600
def XI : Nat := 281406257233920
def XJ : Nat := 281406257299200
def XK : Nat := 281410551218160
def XL : Nat := 4222124667371520
def XM : Nat := 4222128945561600
def XN : Nat := 67555089642946800
def XO : Nat := 67835465108029680
def XP : Nat := 71776183485726720
def XQ : Nat := 71776183502438400
def XR : Nat := 71777149869097200
def XS : Nat := 72041097068605680
def XT : Nat := 1080880467667845120
def XU : Nat := 1080880467919507200
def XV : Nat := 1085102528145657600
def XW : Nat := 1152641125099438080
def XX : Nat := 17361377598347673600
def XY : Nat := 17365599787422842880
def XZ : Nat := 18374951397532692720
def X0 : Nat := 18374967890222841840
def X1 : Nat := 18379188979787366400
def X2 : Nat := 18442240478376165360
def X3 : Nat := 18442521948806246640
def X4 : Nat := 18442521949057908720
def X5 : Nat := 18446462663157350400
def X6 : Nat := 18446463629540720880
def X7 : Nat := 18446727581035131120
def X8 : Nat := 18446743042917400320
def X9 : Nat := 18446744009284059120
def Ua : Nat := 18229726865806642380
def Ub : Nat := 264917625139440
def Uc : Nat := 1085086035219578880
def Ud : Nat := 1085367505901322240
def Ue : Nat := 17294087486712115440
def Uf : Nat := 18374967950353367040
def Ug : Nat := 18379189044211875840
def Uh : Nat := 18379189048490131200
def Ui : Nat := 723964686924253708
def Uj : Nat := 17285002978043931296
def Uk : Nat := 3678371123143914252
def Ul : Nat := 3679215496534635264
def Um : Nat := 18388462196417949936
def Un : Nat := 14757382013288497344
def Uo : Nat := 18162155284297740288
def Up : Nat := 12298392341016521388
def Uq : Nat := 17288943670668470954
def Ur : Nat := 15983368883345053008
def Us : Nat := 70931694147600384
def Ut : Nat := 868913253308104704
def Uu : Nat := 18375811284345290496
def Uv : Nat := 2450145844981181098
def Uw : Nat := 3732415143318664140
def Ux : Nat := 5497769246392582144
def Uy : Nat := 11529402695874030250
def Uz : Nat := 11719116830221183658
def UA : Nat := 12153151244410071722
def UB : Nat := 12259548785631472298
def UC : Nat := 12288259233262643882
def UD : Nat := 14754016683072998400
def UE : Nat := 14754073788958179312
def UF : Nat := 14770680881307451392
def UG : Nat := 14901848220485156864
def UH : Nat := 15983518966682279376
def UI : Nat := 17207128280282169344
def UJ : Nat := 17364754267276836864
def UK : Nat := 17365019180859715824
def UL : Nat := 18158777584576425984
def UM : Nat := 18215934597048041472
def UN : Nat := 18226291996584102912
def UO : Nat := 18226345855474007292
def UP : Nat := 18378064183671128064
def UQ : Nat := 18429010931129319372
def UR : Nat := 18444773718807347192
def US : Nat := 38281180957114504
def UT : Nat := 57646071807790284
def UU : Nat := 67553994426286080
def UV : Nat := 144680345676153346
def UW : Nat := 578721382704613384
def UX : Nat := 868294004923223244
def UY : Nat := 1080863910820577280
def UZ : Nat := 3038287259199220266
def U0 : Nat := 3746713415867891712
def U1 : Nat := 4539697694678990592
def U2 : Nat := 4557361348983324672
def U3 : Nat := 4957412933946328268
def U4 : Nat := 5497853135693827148
def U5 : Nat := 9847833801217706154
def U6 : Nat := 12153149036796881064
def U7 : Nat := 13889326430589865164
def U8 : Nat := 14699974363705298124
def U9 : Nat := 14719114078010526788
def Ga : Nat := 14771750482783227084
def Gb : Nat := 14974412466062085324
def Gc : Nat := 17578393774649966592
def Gd : Nat := 17578658688232845552
def Ge : Nat := 18229670572478745804
def Gf : Nat := 18377781652132396810
def Gg : Nat := 18378344610675883788
def Gh : Nat := 18389041707765399552
def Gi : Nat := 18389322083230547712
def Gj : Nat := 18420003542893920160
def Gk : Nat := 18432332555757604044
def Gl : Nat := 3617008641903833650
def Gm : Nat := 7378697629483820646
def Gn : Nat := 18441865175543753386
def Go : Nat := 18441677528422547456
def Gp : Nat := 17362204439681888498
def Gq : Nat := 12316969972951591662
def Gr : Nat := 18394107449893519172
def Gs : Nat := 3673304496252531450
def Gt : Nat := 6510615555426900570
def Gu : Nat := 15875430926332779600
def Gv : Nat := 1083695196212432650
def Gw : Nat := 5832250510525092080
def Gx : Nat := 8102099357864587376
def Gy : Nat := 13902824189954408688
def Gz : Nat := 17307597460963651632
def GA : Nat := 17316604797659443280
def GB : Nat := 17339123139398922400
def GC : Nat := 16145088068663042062
def GD : Nat := 287108857178358780
def GE : Nat := 1097769159799607100
def GF : Nat := 12680641192044179450
def GG : Nat := 1151813179974356988
def GH : Nat := 14987082344710328316
def GI : Nat := 61925439783567580
def GJ : Nat := 12250540864820128258
def GK : Nat := 940140767623253260
def GM : Nat := 11574990612635754658
def GN : Nat := 12176793295623334140
def GO : Nat := 12649678472152395660
def GP : Nat := 17221464803810143998
def GQ : Nat := 17289019829028581358
def GR : Nat := 17072843748329581806
def GS : Nat := 17207953798766456526
def GT : Nat := 18370463191067066096
def GU : Nat := 18438018216285503456
def GV : Nat := 11596945995831746800
def GW : Nat := 12610271374108307200
def GX : Nat := 15982393049595305420
def GY : Nat := 18445336677350834170
def GZ : Nat := 10127624197330734220
def G0 : Nat := 12731870419501494448
def G1 : Nat := 17651002172490708212
def G2 : Nat := 13455272147882261178

def c3_T : Nat := 7378697629483820646
def c3_R : List Nat := [0,1]
def c3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem c3_B : baseOK c3_T c3_R c3_E = true := by decide +kernel
def c3_Z : List SliceD := []
theorem c3_Z_ok : ∀ s ∈ c3_Z, SliceProp true c3_R c3_T s := fun _ h => by cases h
def c3_C : List (Nat × List (Nat × Nat × Nat)) := []
def c3_t : Tabs := (c3_C.map (mkCut true c3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem c3_tp : TabsP true c3_R c3_T c3_t := mkTabsP (cutsGood c3_Z_ok (by decide +kernel)) (by decide +kernel)
def c3_PM : List Nat := [2,4]
def c3_QM : List Nat := [1,8]
def c3_C16 := toC16 c3_t.cuts
def c3_K16 := toC16 (c3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3_cfg : DagCfg true c3_R c3_T c3_E c3_t 0 0 3 2 2 4 5 15 c3_PM c3_QM c3_C16 c3_K16 := mkDagCfg c3_B c3_tp (by decide +kernel)
def c3_P : List (List Nat) := [[0]]
def c3_d_2 : List (List Nat) := [[Qb,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c3_l_2 : LevelN true c3_T 2 c3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c3_P 0 []) c3_cfg (LevelN_nil true c3_T 1) rfl rfl (by decide +kernel)
def c3_x_2 := toC16 c3_d_2
set_option maxRecDepth 32768 in
theorem c3_n_2 : 1 = c3_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3_L : LowN true c3_R c3_T 3 := lowSearch c3_B c3_l_2 (by decide +kernel)

def c2_T : Nat := 1591483802437686806
def c2_R : List Nat := [0,1,2]
def c2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem c2_B : baseOK c2_T c2_R c2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c2_s_0 : SliceProp true c2_R c2_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) c2_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c2_s_1 : SliceProp true c2_R c2_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) c2_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c2_s_2 : SliceProp true c2_R c2_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) c2_B c3_B c3_L (by decide +kernel)
def c2_Z : List SliceD := [(6148914691236517205,3,[1,2],false),(3689348814741910323,3,[0,2],false),(1085102592571150095,3,[0,1],false)]
theorem c2_Z_ok : ∀ s ∈ c2_Z, SliceProp true c2_R c2_T s := by
  intro s hs
  unfold c2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c2_s_2
  exact absurd hs (by simp)
def c2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def c2_t : Tabs := (c2_C.map (mkCut true c2_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem c2_tp : TabsP true c2_R c2_T c2_t := mkTabsP (cutsGood c2_Z_ok (by decide +kernel)) (by decide +kernel)
def c2_PM : List Nat := [2,4,16]
def c2_QM : List Nat := [1,8,32,64,128]
def c2_C16 := toC16 c2_t.cuts
def c2_K16 := toC16 (c2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2_cfg : DagCfg true c2_R c2_T c2_E c2_t 3 3 31 3 5 32 1057 32767 c2_PM c2_QM c2_C16 c2_K16 := mkDagCfg c2_B c2_tp (by decide +kernel)
def c2_P : List (List Nat) := [[0,2,1,3,6,9,8,7,4,5]]
def c2_d_2 : List (List Nat) := [[Qq,Jj,QG]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c2_l_2 : LevelN true c2_T 2 c2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c2_P 3 [17]) c2_cfg (LevelN_nil true c2_T 1) rfl rfl (by decide +kernel)
def c2_x_2 := toC16 c2_d_2
set_option maxRecDepth 32768 in
theorem c2_n_2 : 1 = c2_d_2.length := by decide +kernel
def c2_d_3 : List (List Nat) := [[JP,Qb,Qd,Qa],[Gl,Qb,Qd,Qa],[ZG,Qb,Qd,Qa],[Qb,Qd,Qa,ZH],[Qb,Qd,Jj,QG],[Qb,Qq,Qa,QG],[Qd,Qq,Qa,Jj]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c2_l_3 : LevelN true c2_T 3 c2_d_3 := levelStep_fast (nl := 1) (nx := c2_x_2) (decHints c2_P 12 [18842306945539]) c2_cfg c2_l_2 c2_n_2 rfl (by decide +kernel)
def c2_x_3 := toC16 c2_d_3
set_option maxRecDepth 32768 in
theorem c2_n_3 : 7 = c2_d_3.length := by decide +kernel
def c2_d_4 : List (List Nat) := [[Qb,Qd,Qq,Qa],[Qb,Qd,Qa,Jj],[Qb,Qd,Qa,QG]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c2_l_4 : LevelN true c2_T 4 c2_d_4 := levelStep_fast (nl := 7) (nx := c2_x_3) (decHints c2_P 39 [1387432001863033312,6919820553501093381,9536193884848498]) c2_cfg c2_l_3 c2_n_3 rfl (by decide +kernel)
def c2_x_4 := toC16 c2_d_4
set_option maxRecDepth 32768 in
theorem c2_n_4 : 3 = c2_d_4.length := by decide +kernel
def c2_d_5 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c2_l_5 : LevelN true c2_T 5 c2_d_5 := levelStep_fast (nl := 3) (nx := c2_x_4) (decHints c2_P 12 [20414256390192]) c2_cfg c2_l_4 c2_n_4 rfl (by decide +kernel)
def c2_x_5 := toC16 c2_d_5
set_option maxRecDepth 32768 in
theorem c2_n_5 : 1 = c2_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2_L : LowN true c2_R c2_T 6 := lowSearch c2_B c2_l_5 (by decide +kernel)

def c4_T : Nat := 4355047292415261808
def c4_R : List Nat := [0,1,2,3]
def c4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem c4_B : baseOK c4_T c4_R c4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c4_s_0 : SliceProp true c4_R c4_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) c4_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c4_s_1 : SliceProp true c4_R c4_T (12249977906276641280,3,[1,2],false) := mkSlice (w := 9) c4_B c3_B c3_L (by decide +kernel)
def c4_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(12249977906276641280,3,[1,2],false)]
theorem c4_Z_ok : ∀ s ∈ c4_Z, SliceProp true c4_R c4_T s := by
  intro s hs
  unfold c4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c4_s_1
  exact absurd hs (by simp)
def c4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def c4_t : Tabs := (c4_C.map (mkCut true c4_Z),[],[[]],[4,5,6,10,11,12,13],[0,1,2,3,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem c4_tp : TabsP true c4_R c4_T c4_t := mkTabsP (cutsGood c4_Z_ok (by decide +kernel)) (by decide +kernel)
def c4_PM : List Nat := [16,32,64,1024,2048,4096,8192]
def c4_QM : List Nat := [1,2,4,8,128,256,512,16384,32768]
def c4_C16 := toC16 c4_t.cuts
def c4_K16 := toC16 (c4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4_cfg : DagCfg true c4_R c4_T c4_E c4_t 2 2 511 7 9 512 18049651735527937 9223372036854775807 c4_PM c4_QM c4_C16 c4_K16 := mkDagCfg c4_B c4_tp (by decide +kernel)
def c4_P : List (List Nat) := [[0,1]]
def c4_d_5 : List (List Nat) := [[Qb,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c4_l_5 : LevelN true c4_T 5 c4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints c4_P 8 [33087896295648]) c4_cfg (LevelN_nil true c4_T 4) rfl rfl (by decide +kernel)
def c4_x_5 := toC16 c4_d_5
set_option maxRecDepth 32768 in
theorem c4_n_5 : 1 = c4_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4_L : LowN true c4_R c4_T 6 := lowSearch c4_B c4_l_5 (by decide +kernel)

def c5_T : Nat := 4346039955719470160
def c5_R : List Nat := [0,1,2,3]
def c5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem c5_B : baseOK c5_T c5_R c5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c5_s_0 : SliceProp true c5_R c5_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) c5_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c5_s_1 : SliceProp true c5_R c5_T (12249977906276641280,3,[1,2],false) := mkSlice (w := 9) c5_B c3_B c3_L (by decide +kernel)
def c5_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(12249977906276641280,3,[1,2],false)]
theorem c5_Z_ok : ∀ s ∈ c5_Z, SliceProp true c5_R c5_T s := by
  intro s hs
  unfold c5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c5_s_1
  exact absurd hs (by simp)
def c5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def c5_t : Tabs := (c5_C.map (mkCut true c5_Z),[],[[]],[4,6,10,11,12,13],[0,1,2,3,5,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem c5_tp : TabsP true c5_R c5_T c5_t := mkTabsP (cutsGood c5_Z_ok (by decide +kernel)) (by decide +kernel)
def c5_PM : List Nat := [16,64,1024,2048,4096,8192]
def c5_QM : List Nat := [1,2,4,8,32,128,256,512,16384,32768]
def c5_C16 := toC16 c5_t.cuts
def c5_K16 := toC16 (c5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c5_cfg : DagCfg true c5_R c5_T c5_E c5_t 2 2 1023 6 10 1024 1127000493261825 1152921504606846975 c5_PM c5_QM c5_C16 c5_K16 := mkDagCfg c5_B c5_tp (by decide +kernel)
def c5_P : List (List Nat) := [[1,0]]
def c5_d_5 : List (List Nat) := [[Qb,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_l_5 : LevelN true c5_T 5 c5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints c5_P 8 [120958648977121]) c5_cfg (LevelN_nil true c5_T 4) rfl rfl (by decide +kernel)
def c5_x_5 := toC16 c5_d_5
set_option maxRecDepth 32768 in
theorem c5_n_5 : 1 = c5_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c5_L : LowN true c5_R c5_T 6 := lowSearch c5_B c5_l_5 (by decide +kernel)

def c6_T : Nat := 14612714913291487946
def c6_R : List Nat := [0,1,2]
def c6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem c6_B : baseOK c6_T c6_R c6_E = true := by decide +kernel
def c6_Z : List SliceD := []
theorem c6_Z_ok : ∀ s ∈ c6_Z, SliceProp true c6_R c6_T s := fun _ h => by cases h
def c6_C : List (Nat × List (Nat × Nat × Nat)) := []
def c6_t : Tabs := (c6_C.map (mkCut true c6_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem c6_tp : TabsP true c6_R c6_T c6_t := mkTabsP (cutsGood c6_Z_ok (by decide +kernel)) (by decide +kernel)
def c6_PM : List Nat := [2,8,64,128]
def c6_QM : List Nat := [1,4,16,32]
def c6_C16 := toC16 c6_t.cuts
def c6_K16 := toC16 (c6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c6_cfg : DagCfg true c6_R c6_T c6_E c6_t 0 0 15 4 4 16 4369 65535 c6_PM c6_QM c6_C16 c6_K16 := mkDagCfg c6_B c6_tp (by decide +kernel)
def c6_P : List (List Nat) := [[0]]
def c6_d_2 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c6_l_2 : LevelN true c6_T 2 c6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c6_P 0 []) c6_cfg (LevelN_nil true c6_T 1) rfl rfl (by decide +kernel)
def c6_x_2 := toC16 c6_d_2
set_option maxRecDepth 32768 in
theorem c6_n_2 : 1 = c6_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c6_L : LowN true c6_R c6_T 3 := lowSearch c6_B c6_l_2 (by decide +kernel)

def c7_T : Nat := 17053140199307537576
def c7_R : List Nat := [0,1,2,3]
def c7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem c7_B : baseOK c7_T c7_R c7_E = true := by decide +kernel
def c7_Z : List SliceD := []
theorem c7_Z_ok : ∀ s ∈ c7_Z, SliceProp true c7_R c7_T s := fun _ h => by cases h
def c7_C : List (Nat × List (Nat × Nat × Nat)) := []
def c7_t : Tabs := (c7_C.map (mkCut true c7_Z),[],[[]],[3,5,7,10,11,13,14,15],[0,1,2,4,6,8,9,12])
set_option maxHeartbeats 0 in
theorem c7_tp : TabsP true c7_R c7_T c7_t := mkTabsP (cutsGood c7_Z_ok (by decide +kernel)) (by decide +kernel)
def c7_PM : List Nat := [8,32,128,1024,2048,8192,16384,32768]
def c7_QM : List Nat := [1,2,4,16,64,256,512,4096]
def c7_C16 := toC16 c7_t.cuts
def c7_K16 := toC16 (c7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c7_cfg : DagCfg true c7_R c7_T c7_E c7_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c7_PM c7_QM c7_C16 c7_K16 := mkDagCfg c7_B c7_tp (by decide +kernel)
def c7_P : List (List Nat) := [[0]]
def c7_d_3 : List (List Nat) := [[Qb,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c7_l_3 : LevelN true c7_T 3 c7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c7_P 0 []) c7_cfg (LevelN_nil true c7_T 2) rfl rfl (by decide +kernel)
def c7_x_3 := toC16 c7_d_3
set_option maxRecDepth 32768 in
theorem c7_n_3 : 1 = c7_d_3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c7_L : LowN true c7_R c7_T 4 := lowSearch c7_B c7_l_3 (by decide +kernel)

def c8_T : Nat := 6655295901103053916
def c8_R : List Nat := [0,1,2]
def c8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem c8_B : baseOK c8_T c8_R c8_E = true := by decide +kernel
def c8_Z : List SliceD := []
theorem c8_Z_ok : ∀ s ∈ c8_Z, SliceProp true c8_R c8_T s := fun _ h => by cases h
def c8_C : List (Nat × List (Nat × Nat × Nat)) := []
def c8_t : Tabs := (c8_C.map (mkCut true c8_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem c8_tp : TabsP true c8_R c8_T c8_t := mkTabsP (cutsGood c8_Z_ok (by decide +kernel)) (by decide +kernel)
def c8_PM : List Nat := [4,8,16,64]
def c8_QM : List Nat := [1,2,32,128]
def c8_C16 := toC16 c8_t.cuts
def c8_K16 := toC16 (c8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c8_cfg : DagCfg true c8_R c8_T c8_E c8_t 0 0 15 4 4 16 4369 65535 c8_PM c8_QM c8_C16 c8_K16 := mkDagCfg c8_B c8_tp (by decide +kernel)
def c8_P : List (List Nat) := [[0]]
def c8_d_2 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c8_l_2 : LevelN true c8_T 2 c8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c8_P 0 []) c8_cfg (LevelN_nil true c8_T 1) rfl rfl (by decide +kernel)
def c8_x_2 := toC16 c8_d_2
set_option maxRecDepth 32768 in
theorem c8_n_2 : 1 = c8_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c8_L : LowN true c8_R c8_T 3 := lowSearch c8_B c8_l_2 (by decide +kernel)

def c1_T : Nat := 1386076725170689392
def c1_R : List Nat := [0,1,2,3,4]
def c1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem c1_B : baseOK c1_T c1_R c1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c1_s_0 : SliceProp true c1_R c1_T (12297641735351828480,6,[1,2,3],false) := mkSlice (w := 17) c1_B c2_B c2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_1 : SliceProp true c1_R c1_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) c1_B c4_B c4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_2 : SliceProp true c1_R c1_T (289360691352306692,3,[3,4],false) := mkSlice (w := 2) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_3 : SliceProp true c1_R c1_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) c1_B c5_B c5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_4 : SliceProp true c1_R c1_T (19140590478557252,3,[2,4],false) := mkSlice (w := 2) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_5 : SliceProp true c1_R c1_T (2459528347070365696,3,[2,3],false) := mkSlice (w := 17) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_6 : SliceProp true c1_R c1_T (723390690314813440,3,[1,3],false) := mkSlice (w := 17) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_7 : SliceProp true c1_R c1_T (23925373025976320,3,[1,2],false) := mkSlice (w := 16) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_8 : SliceProp true c1_R c1_T (47850746051952640,3,[1,2],false) := mkSlice (w := 17) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_9 : SliceProp true c1_R c1_T (361695345157406720,3,[1,3],false) := mkSlice (w := 16) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_10 : SliceProp true c1_R c1_T (1080880403494997760,3,[0,1,4],true) := mkSlice (w := 8) c1_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_11 : SliceProp true c1_R c1_T (17361641481138401520,4,[0,1,3,4],true) := mkSlice (w := 4) c1_B c7_B c7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_12 : SliceProp true c1_R c1_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) c1_B c8_B c8_L (by decide +kernel)
def c1_Z : List SliceD := [(12297641735351828480,6,[1,2,3],false),(71777214294589695,6,[0,1,2,4],false),(289360691352306692,3,[3,4],false),(1085102592571150095,6,[0,1,3,4],false),(19140590478557252,3,[2,4],false),(2459528347070365696,3,[2,3],false),(723390690314813440,3,[1,3],false),(23925373025976320,3,[1,2],false),(47850746051952640,3,[1,2],false),(361695345157406720,3,[1,3],false),(1080880403494997760,3,[0,1,4],true),(17361641481138401520,4,[0,1,3,4],true),(56294136361779,3,[0,2,3],false)]
theorem c1_Z_ok : ∀ s ∈ c1_Z, SliceProp true c1_R c1_T s := by
  intro s hs
  unfold c1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_12
  exact absurd hs (by simp)
def c1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(2,0,2)]),(5,[]),(0,[(2,1,2)]),(6,[]),(7,[]),(0,[(2,0,1)]),(0,[(3,1,2)]),(8,[]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(1,0,1),(3,2,3)]),(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,0,1),(1,1,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,0,1),(1,2,3)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,1,2),(2,0,3)]),(0,[(1,0,2),(2,1,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(1,0,1),(1,0,2)]),(0,[(1,0,1),(1,0,2),(1,1,2)])]
def c1_t : Tabs := (c1_C.map (mkCut true c1_Z),[],[[]],[4,5,6,8,10,12,14,18,19,20,21,24,25,28],[0,1,2,3,7,9,11,13,15,16,17,22,23,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem c1_tp : TabsP true c1_R c1_T c1_t := mkTabsP (cutsGood c1_Z_ok (by decide +kernel)) (by decide +kernel)
def c1_PM : List Nat := [16,32,64,256,1024,4096,16384,262144,524288,1048576,2097152,16777216,33554432,268435456]
def c1_QM : List Nat := [1,2,4,8,128,512,2048,8192,32768,65536,131072,4194304,8388608,67108864,134217728,536870912,1073741824,2147483648]
def c1_C16 := toC16 c1_t.cuts
def c1_K16 := toC16 (c1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1_cfg : DagCfg true c1_R c1_T c1_E c1_t 37 37 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) c1_PM c1_QM c1_C16 c1_K16 := mkDagCfg c1_B c1_tp (by decide +kernel)
def c1_P : List (List Nat) := [[2,4,6,9,8,21,0,22,20,19,1,3,24,12,18,23],[5,27,7,30,11,29,14,13,28,10,25,26,41,46,17,45],[48,42,47,54,38,44,43,39,49,51,50,64,52,59,71,79],[82,88,106,37,32,53,60,61,56,69,55,58,70,80,83,91],[95,112,181,110,103,73,63,62,68,67,74,75,78,132,85,100],[34,104,109,111,113,125,129,130,192,40,92,31,72,57,81,101],[121,84,93,94,99,102,105,107,124,122,115,120,128,137,127,276],[217,15,224,238,97,138,90,108,126,133,77,98,145,135,114,89],[116,119,123,142,131,136,191,205,164,240,237,134,66,65,76,87],[86,118,139,144,140,117,96,141,146,178,175,177,180,182,199,200],[212,211,231,229,230,143,194,149,222,170,169,168,150,232,165,166],[167,163,235,242,147,154,158,157,155,156,159,151,160,288,162,176],[179,184,185,186,188,189,190,187,236,239,210,203,204,208,209,233],[234,220,221,228,293,227,226,16,35,33,195,196,193,213,183,171],[215,216,252,251,223,218,241,214,298,294,161,269,304,255,300,207],[206,148,219,267,225,302,296,265,301,268,172,173,152,278,277,279],[282,303,297,284,201,202,197,198,174,153,36]]
def c1_d_4 : List (List Nat) := [[YW,Vd,Qb,Qd,Qc],[Q6,Qo,Jf,Qb,Qc],[Ui,YX,Qd,Ql,Qe],[Qo,YY,Jf,Qd,Qc],[Qo,Jo,Jf,Qd,Qc],[Qo,Jf,JB,Qd,Qc],[Qo,Jf,Q2,Qd,Qc],[Qo,Jf,Qb,Qc,QB],[Qo,Jf,Qb,QB,Ql],[Qo,Qb,KU,QB,Ql],[Qo,Qd,VM,Qc,Ql],[Qo,Qd,KC,Qc,Ql],[QZ,KC,Qa,Qc,Qe],[Qd,JC,Uj,Qc,Ql],[Qd,KC,Qa,Qc,QT]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_4 : LevelN true c1_T 4 c1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints c1_P 4 [4356]) c1_cfg (LevelN_nil true c1_T 3) rfl rfl (by decide +kernel)
def c1_x_4 := toC16 c1_d_4
set_option maxRecDepth 32768 in
theorem c1_n_4 : 15 = c1_d_4.length := by decide +kernel
def c1_d_5_0 : List (List Nat) := [[Ve,Qo,Qb,Qd,Qc,Ql],[Ve,QQ,Qb,Qa,Qc,Qe],[Ve,Q2,Qd,Qa,Qc,Qe],[YW,Qb,Qd,Qa,Qc,QY],[Q6,QO,Qo,Qb,Qp,Qc],[Q6,Qo,Qb,Qp,Qc,Ql],[Q6,Jf,Qb,Qa,Qc,Qe],[Q6,Qb,Vf,Qa,Qc,Qe],[KD,Qo,Qb,Qp,Qd,Qc],[KD,Jo,Qd,Qa,Qc,Qe],[KD,JW,Qb,Qd,Qa,Qe],[Vd,Qb,Qd,Qc,QY,Ql],[VN,Jo,Qd,Qa,Qc,Qe],[Qo,Jo,Qp,Qd,Qc,Ql],[Qo,Kf,JW,Qb,Qd,Qc],[Qo,JJ,Qb,Qd,QT,Ql],[Qo,JW,Qb,Qp,Qd,Ql],[Qo,QQ,Qb,Qp,Qc,Ql],[Qo,Jf,Qb,Qp,Qd,Qc],[Qo,Jf,Qb,Qd,Qa,Qc],[Qo,Jf,Qb,Qd,Qc],[Qo,Jf,Qb,Qd,Qc,Ql],[Qo,JB,Qp,Qd,Qc,Ql],[Qo,Q2,Qp,Qd,Qc,Ql],[Qo,Qb,KU,Qd,Qc,Ql],[Qo,Qb,QZ,Qp,Qc,Ql],[Qo,Qb,QZ,QB,Ql,Qe],[Qo,Qb,Qp,Qd,Vf,Qc],[Qo,Qb,Qp,Qd,VO,Qc],[Qo,Qb,Qp,Qd,Qc,VP],[Qo,Qb,Qp,Qd,Qc,Vg],[Qo,Qb,Qp,Qd,Jh,Ql],[Qo,Qb,Qp,Q9,Qc,QB],[Qo,Qb,Qp,Qc,QB,Ql],[Qo,Qb,Qp,QB,Ql],[Qo,Qb,Qd,VQ,Qc,Ql],[Qo,Qb,Qd,Vh,Ql,Qe],[Qo,Qb,Qd,Qc,QY,Ql],[Qo,Qb,Qd,QB,QT,Ql],[Qo,Qd,VM,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_5_0 : LevelN true c1_T 5 c1_d_5_0 := levelStep_fast (nl := 15) (nx := c1_x_4) (decHints c1_P 134 [18130537784099608785,2480077961627750625,2047848107091886305,14611575083222377067,7817191518321231545,14318825629879963872,12876039011475656210,12340169436600232774,12946779383415829675,6128847898559139338,4747150576175000320,4963444805887473328,20197693059701534]) c1_cfg c1_l_4 c1_n_4 rfl (by decide +kernel)
def c1_d_5_1 : List (List Nat) := [[YY,Jf,Qd,Qa,Qc,Qe],[Jo,Jf,Qd,Qa,Qc,Qe],[Jo,Qd,Qa,Qc,Vg,Qe],[Jo,Qd,Qa,Jh,Ql,Qe],[Jo,Qd,Q9,Qc,Ql,Qe],[Ji,Qb,Qp,Qc,QT,Ql],[Ji,Qb,Qp,Jh,Ql,Qe],[Kf,JW,Qb,Qd,Ql,Qe],[Kf,Qb,Qp,Qd,Qc,Kt],[Kf,Qb,Qd,VO,Qc,Qe],[JW,Qb,Qd,Qa,VP,Qe],[JW,Qb,Qd,Q9,Ql,Qe],[Uk,Qb,QZ,Qa,Ql,Qe],[Ul,Qb,Qd,Qa,Ql,Qe],[QQ,Qb,Qp,Qa,Qc,QT],[QQ,Qb,Qa,Qc,VR,Qe],[Jf,Q2,Qd,Qa,Qc,Qe],[Jf,Qb,Qa,Qc,QB,Qe],[Jf,Qb,Qa,QB,Ql,Qe],[YZ,Qb,QZ,Qa,Qc,Qe],[YZ,Qb,Qa,Qc,Qe],[VS,Q2,Qd,Qa,Qc,Qe],[VS,Qb,Qa,QB,Ql,Qe],[JK,Qd,Vh,Qa,Ql,Qe],[JK,Qd,JC,Qc,Ql],[JK,Qd,Qa,Qc,KE],[JB,Qd,Qa,Qc,VT,Qe],[Jp,Qp,Qa,Qc,QY],[YX,Qd,Qa,Ql,Qe],[Q2,KU,Qd,Qa,Qc,Qe],[Q2,QZ,Qp,Qa,Qc,Qe],[Q2,Y0,Qd,Qa,Qc,Qe],[Q2,Qp,Qd,Qa,Qc,QT],[Q2,Qd,Qa,Qc,VR,Qe],[Qb,KU,Qa,QB,Ql,Qe],[Qb,Y1,Qp,Qa,Qc,Kt],[Qb,QZ,Qa,Qc,QY],[Qb,QZ,Qa,Qc,KE],[Qb,QZ,Ju,QB,Ql,Qe],[Qb,QZ,Kg,Qc,Ql,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_5_1 : LevelN true c1_T 5 c1_d_5_1 := levelStep_fast (nl := 15) (nx := c1_x_4) (decHints c1_P 82 [2309901428693131764,63632318574762766,4693313850975176206,10397437747571777582,8133532541767255265,13840031881056926391,4810538519958434893,138074501345]) c1_cfg c1_l_4 c1_n_4 rfl (by decide +kernel)
def c1_d_5_2 : List (List Nat) := [[Qb,QZ,QG,Ja,Ql,Qe],[Qb,Qp,Qd,Qa,Qc,Um],[Qb,Qp,Qd,Qa,Jh,Kt],[Qb,Qp,Qd,Q9,Qc,Kt],[Qb,Qp,VU,Qc,Ql,Qe],[Qb,Qp,Qa,J3,Ja],[Qb,Qp,Qa,Qc,KV,Ja],[Qb,Qp,Qa,Qc,Y2],[Qb,Qp,Qa,Qc,QB,QT],[Qb,Qp,Qa,Vi,Jh,Qe],[Qb,Qp,Qa,KV,Ja],[Qb,Qp,Qa,QB,QT,Ql],[Qb,Qp,Q9,QB,Ql,Qe],[Qb,Un,Qa,Qc,QY,Vj],[Qb,Qd,Y3,JC,Qc,Ql],[Qb,Qd,Y3,Qc,Ql,Qe],[Qb,Qd,JC,Qc,QT,Ql],[Qb,Qd,Uo,Q9,Qc,Qe],[Qb,Qd,Ju,Ja,Ql,Qe],[Qb,Qd,Kg,Qc,QT,Ql],[Qb,Qd,Q9,Jh,Ql,Qe],[Up,Qd,Qa,Qc,Qe],[Qp,Qd,VM,Qa,Qc],[Qp,Qd,KC,Qa,Qc,Qe],[Qd,VV,Uq,Qa,Qc],[Qd,JC,Y4,Qc,Ql],[Qd,Ur,Qa,Qc,Ql,Qe],[Qd,KC,Qa,Qc,Ql,Qe],[Qd,KC,Qa,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_5_2 : LevelN true c1_T 5 c1_d_5_2 := levelStep_fast (nl := 15) (nx := c1_x_4) (decHints c1_P 72 [2730674653217272032,1923852114634613662,16285084783103835380,12876601803605609987,18167030378329611778,2179396716386320612,70368]) c1_cfg c1_l_4 c1_n_4 rfl (by decide +kernel)
def c1_d_5 : List (List Nat) := ((c1_d_5_0 ++ c1_d_5_1) ++ c1_d_5_2)
theorem c1_l_5 : LevelN true c1_T 5 c1_d_5 := (LevelN_append (LevelN_append c1_l_5_0 c1_l_5_1) c1_l_5_2)
def c1_x_5 := toC16 c1_d_5
set_option maxRecDepth 32768 in
theorem c1_n_5 : 109 = c1_d_5.length := by decide +kernel
def c1_d_6_0 : List (List Nat) := [[Y5,Jp,Qd,Qa,Qc],[Vk,QQ,Qb,Qa,Qc,Qe],[Vk,Q2,Qd,Qa,Qc,Qe],[Ve,Qb,Qd,Qa,Qc,Ql,Qe],[Jz,JJ,Qb,Qd,Qa,Ql,Qe],[Jz,QQ,Qb,Qd,Qa,Qc,Qe],[Jz,JB,Qd,Qa,Qc,Qe],[Jz,KW,Qd,Qa,Qc,Qe],[Jz,Q2,Qd,Qa,Qc,Qe],[Jz,VW,Qd,Qa,Qc,Qe],[Jz,Qb,Qd,Qa,Qc,QT],[Y6,Qb,Qd,Qa,Qc,Qe],[Y6,Qb,Qd,Qa,Ja,Qe],[Vl,KW,Qd,Qa,Qc,Qe],[Vl,Qb,Qd,Qa,Qc,QY],[Q6,QO,Qo,Qb,Qd,Qc,Qe],[Q6,QO,Qb,Qp,Qa,Qc,Qe],[Q6,Qo,Qb,Qp,Qa,Qc],[Q6,Qo,Qb,Qd,Qc,Ql,Qe],[Q6,Qb,Qp,Qa,Qc,Ql,Qe],[Y7,Qb,Qd,JC,Qa,Qc],[Y7,Qb,Qd,Qa,Qc,Qe],[QO,Qo,Qb,Qp,Qd,Qc],[QO,JB,Qd,Qc,Qe],[QO,Qb,Qp,Qd,Q9,Qc,Qe],[QO,Qb,Qd,Kg,Qc,Qe],[QO,Qb,Qd,Q9,Qc,Qe],[Us,Qb,Qd,Qa,Qc,Qe],[KD,Qb,Qp,Qd,Qa,Qc,Qe],[KD,Qb,Qd,Qa,Q9,Qc,Qe],[KD,Qb,Qd,Qa,Qc,Qe],[Jl,Qo,Qb,Qd,Qa,Qc,Qe],[Jl,Qb,Qd,Qa,Ql,Qe],[QF,Qb,Qd,JC,Qa,Qc],[QF,Qb,Qd,Qa,Qc,Vc],[QF,Qb,Qd,Qa,Qc,QY],[QF,Qb,Qd,Qa,Qc,QT],[QF,Qb,Qd,Qa,Ja,Qe],[Y8,Qb,Qd,Qa,Qc,Qe],[Y8,Qb,Qd,Ju,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6_0 : LevelN true c1_T 6 c1_d_6_0 := levelStep_fast (nl := 109) (nx := c1_x_5) (decHints c1_P 375 [5654620108551688165,4676722232745033503,11316986143492374772,3149134178618821789,11172950217683839795,12988858173613808539,2194064118340530609,2198574396841868843,16437703103138442779,16527687158314241620,1041143319623819696,10529945062067050786,16216929331923062297,12811081925739299266,1274995746195915185,1157737830435382046,7835174908128750606,16264156790732905243,1014690138542190192,13001331255208578372,9079749697747792098,5621651338024751075,5404424066643885569,5653390955436185060,14352122158696628705,2232393759799248071,1040595069879648347,8277698645857682171,135405358208376910,8133982396053906507,16696220673962310430,7968529163904691858,1032136160189034011,2585549357447392795,2427917263687443278,12818157275402087198,578666098467249]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_d_6_1 : List (List Nat) := [[VX,JB,Qd,Qa,Qc,Qe],[Ut,Qb,Qd,Qa,Qc,Qe],[Jc,Qo,Qb,Qp,Qd,Qa,Qc],[Jc,Jp,Qd,Qa,Qe],[Jc,Qb,Qp,Qd,Qa,Jh,Qe],[Jc,Qb,Qp,Qa,QB,Qe],[Jc,Qb,Qd,Qa,Jh,Qe],[Vd,Qb,Qd,Qa,Qc,QY],[Vd,Qb,Qd,Qa,Qc,Qe],[VN,Qb,Qp,Qd,Qa,Qc,Qe],[VN,Qb,Qd,Qa,Qc,Qe],[Jq,Qb,Qd,Qc,Ql,Qe],[Qo,Jo,Qp,Qd,Qa,Qc],[Qo,Kf,Qb,Qp,Qd,Qc],[Qo,JJ,Qb,Qd,Ql,Qe],[Qo,JW,Qb,Qp,Qd,Qa,Qc],[Qo,QQ,Qb,Qd,Qc,Ql,Qe],[Qo,JB,Qp,Qd,Qa,Qc],[Qo,JB,Qd,Qc,Ql,Qe],[Qo,Q2,Qd,Qc,Ql,Qe],[Qo,Qb,QZ,Qd,Qc,Ql,Qe],[Qo,Qb,Qp,Qd,Qa,Q9,Qc],[Qo,Qb,Qp,Qd,Qa,Qc,Jh],[Qo,Qb,Qp,Qd,Qa,Qc,Ql],[Qo,Qb,Qp,Qd,Q9,Qc],[Qo,Qb,Qp,Qd,Qc,Ql],[Qo,Qb,Qp,Qa,Qc,QB],[Qo,Qb,Qd,Y9,Qa,Qc],[Qo,Qb,Qd,Qa,Za,Qc],[Qo,Qb,Qd,Qa,Kg,Qc],[Qo,Qb,Qd,Qa,Qc,Uu,Qe],[Qo,Qb,Qd,Qa,Qc,VT,Qe],[Qo,Qb,Qd,Qa,Qc,QY],[Qo,Qb,Qd,Qa,Qc,QT],[Qo,Qb,Qd,Vm,Qc,Qe],[Qo,Qb,Qd,Ju,Qc,Qe],[Qo,Qb,Qd,Qc,QB,Ql,Qe],[Qo,Qb,Qd,Qc,QT,Ql],[Qo,Qb,Qd,QB,Ql,Qe],[Zb,Qb,Qp,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6_1 : LevelN true c1_T 6 c1_d_6_1 := levelStep_fast (nl := 109) (nx := c1_x_5) (decHints c1_P 584 [13334959807399179186,16149392721725218836,16249558609130372660,2169343031449093184,3111480132125188395,16662809440249307182,8142988475672670641,868633633651679255,12961537989731999774,868098630954851844,14188496213535837148,16162122631822668256,2801254717340452721,18168048723142512910,5630695808753084389,12262740908575432940,14988228809199776992,17017698226562735665,13865196716975594194,1963901803041793720,1954070626446547780,21126303402024987,4806155051771147444,1361510177874038788,15906519529940254,5425501923068405181,16195220303156087569,15058227993457548865,15934932028941536783,16289022177611620420,3280956857571426820,1459518141257288472,17359332771377768462,3386988248995573200,633898169281875714,666603121701423374,4400280938023507214,16169017148824465888,2182924420554809778,2162260114451575012,5408325478520239076,5425614295787446192,5425614279413403424,16147499110528837888,16442108976843256056,1046040325103149488,12732767129252662859,16397079453674562736,16361097007088934913,17361674716572763313,140936164556032811,5623512357931961629,1056938903124747268,13455264588560535296,7926868242271830192,1216159221484269796,14]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_d_6_2 : List (List Nat) := [[Zc,Qd,JC,Qa,Qc],[Zc,Qd,Qa,Qc,Qe],[Uv,Qd,Qa,Qc,Qe],[Jo,Qp,Qd,Qa,Qc,Ql,Qe],[Jo,Qp,Qa,Qc,QB,Qe],[Jo,Qd,Qa,Q9,Qc,Qe],[Jo,Qd,Qa,Qc,Jh,Qe],[Jo,Qd,Qa,Qc,Ql,Qe],[Ji,JK,Qd,Qc,Ql,Qe],[Ji,Qb,Qp,Qa,Qc,Jh,Qe],[Ji,Qb,Qp,Qc,Ql,Qe],[Ji,Qb,Qd,Qc,QT,Ql,Qe],[Kf,JW,Qb,Qd,Qa,Qc,Qe],[Kf,Qb,Qp,Qd,Qa,J3,Qc],[Kf,Qb,Qp,Qd,Qc,Ql,Qe],[JJ,JK,Qd,Qa,Ql,Qe],[JJ,Qb,Qd,Qa,QT,Ql,Qe],[JW,Qb,Qp,Qd,Qa,Ql,Qe],[JW,Qb,Qd,Qa,Q9,Qc,Qe],[QQ,JK,Qd,Qa,Qc,Ql,Qe],[QQ,JK,Qd,Qa,Qc,Qe],[QQ,Qb,Qp,Qa,Qc,Ql,Qe],[QQ,Qb,Qp,Qa,Qc,Qe],[QQ,Qb,Qd,Qa,Qc,QT,Qe],[Jf,Qb,Qp,Qd,Qa,Qc,Qe],[Jf,Qb,Qd,Qa,Qc,Ql,Qe],[Jf,Qb,Qd,Qa,Qc,Qe],[JX,Jp,Qa,Qc,Qe],[JX,Qb,QZ,Qa,Qc,Ql,Qe],[JX,Qb,Qa,Qc,Ja,Qe],[JX,Qb,Qa,Ja,Qe],[VS,Qb,Qd,Qa,Qc,Ql,Qe],[Uw,Qb,Qd,Qa,Qe],[Zd,Qb,Qd,Qc,Qe],[Ux,Vn,Qb,Qd,Qa,Qc],[Ze,Qd,Qa,Qc,Ja,Qe],[Ze,Qd,Qa,Ja,Qe],[Vo,Qd,Qa,Qc,QY],[JK,QZ,Qd,Qa,Qc,Ql,Qe],[JK,Qd,Qa,Qc,Jv,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6_2 : LevelN true c1_T 6 c1_d_6_2 := levelStep_fast (nl := 109) (nx := c1_x_5) (decHints c1_P 381 [16509912692555662305,17308162400823980207,18159077824102474016,6774314206682669595,1032220583704536289,14993063487462360273,3057924432600423428,8349970864598300896,17574222295990465566,16226735444717439955,4747147041464786355,17601704585801699086,5042350104523980577,17379045917777588762,8088769165288022373,16144889109587043887,15412078649707020787,1307784887309875889,2327036097099578066,1040632780401977042,16171981088877452907,16666532503491603216,2182187595436456128,1013311982809507504,10017148633896576287,4904368452106125326,17298133714318860458,3072053096947411955,7763223828854018050,11521824138292092267,18322584463365694640,7723690833371324933,1648910731510607886,5900927248560556798,16149363877149533038,18322862227807407632,1368542211674611724,10020074520280478433,10019968979451506734,48806447]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_d_6_3 : List (List Nat) := [[JK,Qd,Qa,QB,Ql,Qe],[JK,Qd,QG,Qc,Ql,Qe],[Vn,JB,Qd,Qa,Qc],[Vn,Qb,Qd,Qc,Ql],[Zf,Qb,Qd,Qa,Qc,Ql,Qe],[Zf,Qb,Qd,Qa,Qc,Qe],[Uy,Qd,Qa,Qc,Qe],[J4,Ko,Qd,Ql,Qe],[JB,Qp,Qd,Qa,Qc],[JB,Qd,Qa,Qc,Ql,Qe],[JB,Qd,Qc,Ql,Qe],[Uz,Qd,Qa,Qc,Qe],[UA,Qd,Qa,Qc,Qe],[KW,Qd,Qa,Qc,Ql,Qe],[UB,Qd,Qa,Qc,Qe],[VY,Qd,Qa,Qc,Ja,Qe],[VY,Qd,Qa,Qc,Qe],[VY,Qd,Qa,Ja,Qe],[Jp,Qp,Qd,Qa,Qc,Qe],[Jp,Qp,Qa,Qc,QB,Qe],[Jp,Qp,Qa,Qc,Qe],[Jp,Qd,Qa,Qc,QY],[Jp,Qd,Qa,Qc,QY,Qe],[Jp,Qd,Qa,Qc,Ql,Qe],[Jp,Qd,Qa,Qc,Qe],[Jp,Qd,Qa,Ql,Qe],[UC,Qd,Qa,Qc,Qe],[Q2,QZ,Qd,Qa,Qc,Ql,Qe],[Q2,QZ,Qd,Qa,Qc,Qe],[Q2,Qp,Qd,Qa,Qc,Ql,Qe],[Q2,Qp,Qd,Qa,Qc,Qe],[Q2,Qd,JA,Qc,Ql,Qe],[Q2,Qd,Qa,Qc,QT,Ql,Qe],[Q2,Qd,Qa,Qc,QT,Qe],[Q2,Qd,Qa,Qc,Ql,Qe],[Q2,Qd,Qa,Qc,Qe],[VW,Qd,Qa,Qc,Ql,Qe],[VW,Qd,Qa,Qc,Qe],[Zg,Qd,Qa,Qc,Ql,Qe],[Zg,Qd,Qa,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6_3 : LevelN true c1_T 6 c1_d_6_3 := levelStep_fast (nl := 109) (nx := c1_x_5) (decHints c1_P 347 [12691835208307060395,12745224842829003450,16221485637812730554,13668439977440228017,18438597783853211213,482413656094138752,5621308966621309710,12686608277317902307,8498295673480060418,16153867467922350048,3467736714108403222,31491300403700830,3562313233240977379,11521683635698925822,16536657230561476144,6692384573799412111,3593940800768639998,9080159417115402318,287765618648625889,10367636235560551139,4484707122862449136,4634170679081967408,3512778358429941252,5858722283482244510,1215990729330068734,15267288571292025063,17420751376287593543,8284221781104615813,6849472692732309249,1009898260558714105,2194062554954596835,15268173831923598053,16149479340163255303,16359323807700091969,575990039155327183,18326241507796897763,3138311]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_d_6_4 : List (List Nat) := [[Zh,Qd,Qa,Qc,Ql,Qe],[Zh,Qd,Qa,Qc,Qe],[Qb,JL,Qp,Qa,J3,Qc],[Qb,KU,Qd,Qa,Qc,Ql,Qe],[Qb,Y1,Qd,Qa,Qc,Kt,Qe],[Qb,UD,Qd,Qa,Qc,Q7,Qe],[Qb,QZ,Qp,Qa,Qc,Ql,Qe],[Qb,QZ,Qd,JA,Qc,Ql,Qe],[Qb,QZ,Qd,Qa,Qc,Ql,Qe],[Qb,QZ,Qd,Qa,Ja,Ql,Qe],[Qb,QZ,Qd,Ju,Qc,Ql,Qe],[Qb,QZ,Qa,QG,Qc,Qe],[Qb,QZ,Qa,Qc,QB,Qe],[Qb,QZ,Qa,Qc,Jv,Qe],[Qb,QZ,Qa,QB,Ql,Qe],[Qb,QZ,QG,Qc,Ql,Qe],[Qb,Y0,Qd,Qa,Qc,Ql,Qe],[Qb,UE,Qd,Qa,Qc,Ql,Qe],[Qb,Qp,Qd,Vf,Qa,Qc,Qe],[Qb,Qp,Qd,Zi,Qa,Qc,Qe],[Qb,Qp,Qd,JC,Qa,Qc],[Qb,Qp,Qd,Qa,VO,Qc,Qe],[Qb,Qp,Qd,Qa,Zj,Qc,Qe],[Qb,Qp,Qd,Qa,Q9,J3,Qc],[Qb,Qp,Qd,Qa,J3,Jh],[Qb,Qp,Qd,Qa,Qc,Vc],[Qb,Qp,Qd,Qa,Qc,VP,Qe],[Qb,Qp,Qd,Qa,Qc,QY],[Qb,Qp,Qd,Qa,Qc,QY,Jh],[Qb,Qp,Qd,Qa,Qc,QT],[Qb,Qp,Qd,Qa,Qc,QT,Ql],[Qb,Qp,Qd,Qa,Qc,Kt],[Qb,Qp,Qd,Qa,Qc,Vg,Qe],[Qb,Qp,Qd,Qa,Jh,Ql,Qe],[Qb,Qp,Qd,Q9,Qc,Ql,Qe],[Qb,Qp,KX,Qa,Qc,Qe],[Qb,Qp,Qa,Ku,Qc,Qe],[Qb,Qp,Qa,Q9,Qc,QB,Qe],[Qb,Qp,Qa,Qc,Vi,Qe],[Qb,Qp,Qa,Qc,Ja,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6_4 : LevelN true c1_T 6 c1_d_6_4 := levelStep_fast (nl := 109) (nx := c1_x_5) (decHints c1_P 467 [575990039155328995,1284354119424823267,9008013160189144850,1446162913436500130,4810673700143690270,1234474545729286158,65039274166190336,2386919205879566112,16653785799371793648,3319682963562634752,10516487108483358944,41641485782868258,17506185406875545825,1011391826459903216,8595979785018740599,2644933586256271967,8408474147960859711,208643386918443790,7949104160109177613,16216938757717418416,6193775572395365984,16376216752106156151,4476578300493314818,8872397270023217633,6775507316981032206,11844315288485375515,16158512036460915575,16262744811610574372,1954159894618607618,8192527885332046606,1991140851694231991,6709928830363099438,4921898051174510911,3320278921096851519,17430813254883350031,3058576507816030432,3448379820023492850,156252774895599363,135703992924842779,2168453732055048974,11461117768361717984,16232099326004502365,1014686633979663348,3396134454105625060,129508519470]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_d_6_5 : List (List Nat) := [[Qb,Qp,Qa,Qc,QY,QB],[Qb,Qp,Qa,Qc,QB,Ql,Qe],[Qb,Qp,Qa,Ja,Qe],[Qb,Qp,Qa,QB,Ql,Qe],[Qb,Qd,VQ,Qa,Qc,Ql,Qe],[Qb,Qd,VQ,Qa,Qc,Qe],[Qb,Qd,Vh,Qa,Ql,Qe],[Qb,Qd,UF,Qa,Qc,Qe],[Qb,Qd,Vf,Qa,Qc,Qe],[Qb,Qd,UG,Qa,Qc],[Qb,Qd,VU,Qc,Ql,Qe],[Qb,Qd,VV,Qa,Qc],[Qb,Qd,VV,Qa,Qc,Qe],[Qb,Qd,Zi,Qa,Qc,Qe],[Qb,Qd,JC,Qc,Ql],[Qb,Qd,JC,Qc,Ql,Qe],[Qb,Qd,UH,Qa,Qc,Ql,Qe],[Qb,Qd,UI,Qa,Qc],[Qb,Qd,JA,Ju,Qc,Qe],[Qb,Qd,Qa,UJ,Qc,Qe],[Qb,Qd,Qa,UK,Qc,Qe],[Qb,Qd,Qa,UL,Q9,Qc,Qe],[Qb,Qd,Qa,UM,Qc,Qe],[Qb,Qd,Qa,Zj,Qc,Qe],[Qb,Qd,Qa,VZ,Ju,Qc,Qe],[Qb,Qd,Qa,VZ,Qc,Qe],[Qb,Qd,Qa,UN,Qc,Qe],[Qb,Qd,Qa,UO,Qc,Qe],[Qb,Qd,Qa,Kg,Qc,Ql,Qe],[Qb,Qd,Qa,Kg,Qc,Zk,Qe],[Qb,Qd,Qa,Q9,Qc,Jh,Qe],[Qb,Qd,Qa,QG,Qc,QT,Qe],[Qb,Qd,Qa,J3,Ja,Qe],[Qb,Qd,Qa,Qc,UP,Qe],[Qb,Qd,Qa,Qc,VT,Qe],[Qb,Qd,Qa,Qc,KV,Ja,Qe],[Qb,Qd,Qa,Qc,KV,Qe],[Qb,Qd,Qa,Qc,Y2,Qe],[Qb,Qd,Qa,Qc,UQ,Qe],[Qb,Qd,Qa,Qc,QY]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6_5 : LevelN true c1_T 6 c1_d_6_5 := levelStep_fast (nl := 109) (nx := c1_x_5) (decHints c1_P 373 [1432230649671921161,4690550837979833118,16545708393877278991,12818427583473581601,801375386303016458,12745209899122171699,12370002731073799130,7714193347059936000,1288220893925978415,16883436584314142782,16265277881033821956,712710102978727425,81034081988632748,12760156993964794206,891499424841331424,143553211903576574,8494191841944405473,16231812953013477662,2167889997899817293,1361250310174938084,10232479651587833630,2177739382185779353,2168174868282166091,157874676067891426,12746032461389281099,5404599073083625905,1953205698126617378,2310315677038260451,5405638976529359710,17446401461374891890,2315143189781327907,4768801205527059227,2370914507698346814,3325713871211456382,16266408590794928679,16287266206307552801,2166495168233438791]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_d_6_6 : List (List Nat) := [[Qb,Qd,Qa,Qc,QY,Jh],[Qb,Qd,Qa,Qc,QY,Ql],[Qb,Qd,Qa,Qc,QY,Ql,Qe],[Qb,Qd,Qa,Qc,QY,Vj],[Qb,Qd,Qa,Qc,QY,Vj,Qe],[Qb,Qd,Qa,Qc,QB,QT,Qe],[Qb,Qd,Qa,Qc,Zl],[Qb,Qd,Qa,Qc,QT,Jv,Qe],[Qb,Qd,Qa,Qc,Ql,VR,Qe],[Qb,Qd,Qa,Qc,Ql,KE],[Qb,Qd,Qa,Qc,Ql,KE,Qe],[Qb,Qd,Qa,Qc,UR,Qe],[Qb,Qd,Qa,Qc,KE],[Qb,Qd,Qa,Qc,KE,Qe],[Qb,Qd,Qa,Qc,Vj,Qe],[Qb,Qd,Qa,Qc,Zk,Qe],[Qb,Qd,Qa,Qc,Vg,Qe],[Qb,Qd,Qa,V0,Ql,Qe],[Qb,Qd,Qa,KV,Ja,Qe],[Qb,Qd,Qa,Jh,Ql,Qe],[Qb,Qd,Qa,QB,QT,Ql,Qe],[Qb,Qd,V1,Qc,Ql,Qe],[Qb,Qd,VZ,Ju,Qc,Qe],[Qb,Qd,Ju,QB,Qe],[Qb,Qd,Kg,Qc,Ql,Qe],[Qb,Qd,Q9,Qc,Ql,Qe],[Qb,Qd,QG,Qc,QT,Ql,Qe],[Qb,Qd,QG,Ja,Qe],[Qd,JC,Y4,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6_6 : LevelN true c1_T 6 c1_d_6_6 := levelStep_fast (nl := 109) (nx := c1_x_5) (decHints c1_P 325 [10916165716768880609,6662862375535735520,2453933443378122983,5148366079007935232,13105646574452023835,1016406282218180833,1954598118169522912,11357238225564329243,5425446802495173659,16186772062573366941,338305700628483954,5404349836785578416,10055160396047905968,424761214232879223,13322032527634928382,522007762321672168,8494086363676991838,4068957108037808,16518648309005426315,4765722573002862130,16246487238617130846,16655005949877167905,89799449681914545,16383537668612751866,16378267063055158870,9084571960968589746,230494285884038875,4748116641258082590,16481568572385730564,16365759211080913441,3327843801004811504,16466550226057829092,0]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_d_6 : List (List Nat) := ((((((c1_d_6_0 ++ c1_d_6_1) ++ c1_d_6_2) ++ c1_d_6_3) ++ c1_d_6_4) ++ c1_d_6_5) ++ c1_d_6_6)
theorem c1_l_6 : LevelN true c1_T 6 c1_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append c1_l_6_0 c1_l_6_1) c1_l_6_2) c1_l_6_3) c1_l_6_4) c1_l_6_5) c1_l_6_6)
def c1_x_6 := toC16 c1_d_6
set_option maxRecDepth 32768 in
theorem c1_n_6 : 269 = c1_d_6.length := by decide +kernel
def c1_d_7_0 : List (List Nat) := [[Y5,Qb,Qd,Qa,Qc,QB],[Zm,Qb,Qd,Qa,Qc,Ql,Qe],[Zm,Qb,Qd,Qa,Qc,Qe],[Vk,Qb,Qd,Qa,Qc,Ql,Qe],[Vk,Qb,Qd,Qa,Qc,Qe],[Jz,QF,Qb,Qd,Qa,Qc,Qe],[Jz,Qo,Qb,Qd,Qa,Qc,Qe],[Jz,Qb,Qd,Qa,Qc,Ql,Qe],[Jz,Qb,Qd,Qa,Qc,Qe],[Zn,Qb,Qd,Qa,Qc,Qe],[Zo,QF,Qb,Qd,Qa,Qc,Qe],[Zo,Qb,Qd,Qa,Qc,Qe],[US,Qb,Qd,Qa,Qc,Qe],[J5,Jc,Qb,Qd,Qa,Qe],[J5,Qb,Qd,Qa,Qc,Ql,Qe],[J5,Qb,Qd,Qa,Ql,Qe],[Vl,QF,Qb,Qd,Qa,Qc,Qe],[Vl,Qb,Qd,Qa,Qc,Qe],[Q6,QO,Qb,Qd,Qa,Qc,Qe],[Q6,QF,Qb,Qd,Qa,Qc,Qe],[Q6,Qo,Qb,Qd,Qa,Qc,Qe],[Q6,JJ,Qb,Qd,Qa,Qe],[Q6,JX,Qb,Qa,Qc,Qe],[Q6,Qb,Qp,Qa,Qc,Qe],[Q6,Qb,Qd,JA,Qa,Qc,Qe],[Q6,Qb,Qd,Qa,Qc,Ql,Qe],[Q6,Qb,Qd,Qa,Qc,Qe],[Q6,Qb,Qd,Qa,QB,Qe],[UT,Qb,Qd,Qa,Qc,Qe],[UU,QF,Qb,Qd,Qa,Qc,Qe],[QO,QF,Qb,Qd,Qa,Qc,Qe],[QO,Kh,Qb,Qd,Qc,Qe],[QO,Qo,Qb,Qd,Qc,Qe],[QO,Qb,Qp,Qd,Qa,Qc,Qe],[QO,Qb,Qd,QG,Qc,Qe],[Jl,Qb,Qd,Qa,Qc,Qe],[QF,Jw,Qb,Qd,Qa,Qc,Qe],[QF,Ji,Qb,Qd,Qa,Qc,Qe],[QF,KW,Qd,Qa,Qc,Qe],[QF,Qb,JL,Qd,Qa,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_7_0 : LevelN true c1_T 7 c1_d_7_0 := levelStep_fast (nl := 269) (nx := c1_x_6) (decHints c1_P 937 [16180815553844228073,16263890105931784548,10234582861806219954,4026233859990246371,1046856085444495358,8349699531822046983,8991170579013951300,11272512555959002919,2172830834242139367,16288958199874137638,2173864595057176943,1953290165382394083,1994024872416754191,3666406069758780222,16724991881795187779,7944601199624045632,1941176681688996635,4505638400617541639,1953567502621963463,16752406445766962295,1947527229947740874,5426530222464044594,5657338200171426891,3596474200026575072,2298364190776172019,6574818826065219104,16217059500575628059,17295204991113825844,1002407129029206074,2350847454840161022,18327970421043880894,16437623029123768334,16153052102801796738,1074110701760761404,12817665149368461374,16551258130918289893,16235038922432824113,2158317457958888880,16649242850076189200,2314304863083816370,1709036060543973089,16220658930084348030,5646237524787534549,2187375101951768289,2585961278351484385,13021281001146565662,11809019982432112132,15143567203386788471,16268965711243751903,2729671898372804136,18328276209386185102,16219149085666763267,2403668956857163218,6560867650558365886,16216929057125885726,8596809705306787443,5626605130322742802,9210678235742003495,2454934756395430327,16658352200530928353,2364355782371237410,2873615496839421998,16551267590380523262,8278092079867594613,16262750241304102926,9761244002169799474,4414669356972184292,16442896432992506596,16167407122049482291,7929444755486899769,18323532808833580616,713735705403917059,4765336579595415326,4913000041251135502,6561565273024777583,779195166099995166,783957418103932848,16267270002040504606,1013542880031121535,18157107293019242006,1946031887266749711,5417297089046388763,12065446738321794123,3994940406077539554,5653391089859563383,4904688553785456097,16428061532935884353,503904808428692224,5972338247133633301,16658295458500933438,16330307270882057764,1357327938]) c1_cfg c1_l_6 c1_n_6 rfl (by decide +kernel)
def c1_d_7_1 : List (List Nat) := [[QF,Qb,Qd,Qa,QG,Qc,Qe],[QF,Qb,Qd,Qa,Qc,QB,Qe],[QF,Qb,Qd,Qa,Qc,Ql,Qe],[UV,Qb,Qd,Qa,Qc,Qe],[Zp,Qo,Qb,Qd,Qa,Qc,Qe],[Zp,Qb,Qd,Qa,Qc,Qe],[UW,Qb,Qd,Qa,Qc,Qe],[Kh,Qb,Qd,Qa,Qc,Ql,Qe],[Kh,Qb,Qd,Qc,Ql,Qe],[Zq,Qb,Qd,Qa,Qc,Qe],[VX,Qo,Qb,Qd,Qa,Qc,Qe],[VX,Qb,Qd,Qa,Qc,Qe],[Jw,Jc,Qb,Qd,Qa,Qc,Qe],[Jw,Qo,Qb,Qd,Qa,Qc,Qe],[Jw,Ji,Qb,Qd,Qc,Qe],[Jw,Qb,Qd,Qa,J3,Qc,Qe],[Jw,Qb,Qd,Qa,Qc,Ql,Qe],[Jw,Qb,Qd,Qa,Qc,Qe],[Jw,Qb,Qd,QG,Qc,Qe],[UX,Qb,Qd,Qa,Qc,Qe],[Zr,Qb,Qd,Qa,Qc,Qe],[UY,Qo,Qb,Qd,Qa,Qc,Qe],[Jc,Qo,Qb,Qd,Qa,Qc,Qe],[Jc,Qb,Qp,Qd,Qa,Qc,Qe],[Jc,Qb,Qd,Qa,QB,Qe],[Jq,Qb,Qd,Qa,Qc,Qe],[Qo,JJ,Qb,Qd,Qa,Qc,Qe],[Qo,JB,Qd,Qa,Qc,Qe],[Qo,Qb,Jr,Qd,Qa,Qc,Qe],[Qo,Qb,Qp,Qd,Qa,Qc],[Qo,Qb,Qd,Qa,QG,Qc,Qe],[Qo,Qb,Qd,Qa,Qc,QB,Qe],[Qo,Qb,Qd,Qa,Qc,Ql,Qe],[Qo,Qb,Qd,Qc,Ql,Qe],[Zb,Qb,Qd,Qa,Qc,Qe],[JD,J6,Qd,Qa,Qc,Qe],[JD,Qb,Qd,Qa,Qc,Ql,Qe],[Jo,Qp,Qd,Qa,Qc,Qe],[Jo,Qd,Qa,Qc,Qe],[Zs,Qb,Qd,Qa,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_7_1 : LevelN true c1_T 7 c1_d_7_1 := levelStep_fast (nl := 269) (nx := c1_x_6) (decHints c1_P 1095 [1658649232096224181,16232346493920731405,10440383104576000545,16797905334444613934,10264602818651061811,16641707195755590417,16437629459464925191,3058246180793433730,1096523048658301303,1144208966765542970,1018628452558986800,1953292418769011440,16450313730880704059,7998478954834210820,71511015239544335,54011988394881505,4675092715256480510,16460095756355953332,9250359817219067392,16360980611204186622,14846365418509295115,5425481105352297187,4908397890688512571,16450317603283291967,9160971364563464740,16352603167407156768,12703253643230438048,5444291275344473636,1260449638798917707,5435283664853329074,4620738161812373579,4696733105902444590,1009620278030099531,16291488084892975487,2585380784329924112,1233460598276481422,1216054685119616224,16160123886452296494,1014963739299947704,13692267444275512496,17149918358412591138,2404887283211746018,2306441152731021566,18313852898500414206,6778146010340515840,16514216610611725026,11185585906348384688,4747671704781775646,13180261378144541470,5209339994843612340,12746065022450348878,4747713522351095812,17645470924332138558,17370632381696892778,4028948023263420711,3526656032609972366,1014468895116116961,17154216346380456752,1296476909696061967,436289645815401994,507794141790146814,3106922025666741262,16177484978491547678,2176961775498309808,5673131677731315760,13899256219960669172,7507324772981276235,4481893886017356830,1953157000975358747,1102095621300303074,2369742102604752054,7507287695042917170,16144089582478144383,1974281158451638705,2298600474147035969,2356491068243243008,17303971079397517615,3245458441720349328,3324752042339315789,5430790176286785083,3334867149061632740,17315117295647720169,353904069318008881,3427785333758569987,16821499870742924815,1026825888316272258,3328411136663243595,50864176242775016,16479766433334250272,16465428841402249393,12773534002427408003,9359511661859517460,4028669947332463422,13348459237231229215,16190977922024273076,4930944881205915264,792133136870950527,3739269950237192672,3463235171016369758,63364859638702542,16370005061633471201,4481896771108769284,16348893685762384613,16293479066683630080,17740491620553042,3666033869067333217,949980134257057870,3098756027082890849,129120592110]) c1_cfg c1_l_6 c1_n_6 rfl (by decide +kernel)
def c1_d_7_2 : List (List Nat) := [[UZ,Qb,Qd,Qa,Qc,Qe],[Ji,JX,Qb,Qa,Qc,Qe],[Ji,Qb,Qp,Qd,Qa,Qc,Qe],[Ji,Qb,Qp,Qa,Qc,Qe],[Ji,Qb,Qd,Qc,Ql,Qe],[Kf,Qb,Qp,Qd,Qa,Qc,Qe],[V2,Qb,Qd,Qc,Qe],[JJ,Qb,Qp,Qd,Qa,Qc,Qe],[JJ,Qb,Qd,Qa,Ql,Qe],[JW,Qb,Qp,Qd,Qa,Qc,Qe],[QQ,Qb,Qd,Qa,Qc,Ql,Qe],[QQ,Qb,Qd,Qa,Qc,Qe],[JX,Qb,JL,Qa,Qc,Qe],[JX,Qb,Qp,Qd,Qa,Qc],[JX,Qb,Qd,Qa,Qc,Ql,Qe],[JX,Qb,Qa,Qc,QB,Qe],[U0,Qb,Qd,Qa,Qc,Qe],[U1,Qb,Qd,Qa,Qe],[U2,Qb,Qd,Qa,Qc,Qe],[U3,Qb,Qd,Qa,Qc,Qe],[U4,Qb,Qd,Qa,Qc,Qe],[Vo,Qd,Qa,Qc,QB,Qe],[JK,Qd,Qa,Qc,Ql,Qe],[Vn,Qb,Qd,Qa,Qc],[J6,Ko,Qd,Qa,Qc,Qe],[J6,Qb,Qd,Qa,Qc,Ql,Qe],[U5,Qb,Qd,Qa,Qc,Qe],[Zt,Qb,Qd,Qa,Qc,Qe],[J4,Ko,Qd,Qa,Qc,Qe],[J4,Qb,Qd,Qc,Ql,Qe],[JB,Qd,Qa,Qc,Qe],[Zu,Qb,Qd,Qa,Qc,Qe],[V3,Qb,Qd,Qa,Qc,Qe],[U6,Qb,Qd,Qa,Qc,Qe],[Ko,Qb,Qd,Qa,Ql,Qe],[KW,Qd,Qa,Qc,Qe],[Zv,Qb,Qd,Qa,Qc,Qe],[Zw,Qb,Qd,Qa,Qc,Qe],[Jp,Qb,Qd,Qa,Qc,Qe],[Jp,Qd,Qa,Qc,QB,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_7_2 : LevelN true c1_T 7 c1_d_7_2 := levelStep_fast (nl := 269) (nx := c1_x_6) (decHints c1_P 775 [287737863181568993,4963439600513077219,4300447132269797518,6049531556825063483,1216550538352415460,5638754123820098094,4750370600326980667,4819182825143002414,17298292282536903487,14850812713883500301,2166299673163078175,2171777026173976895,2171034753021517515,8583345103626911556,16471056789681351455,16252940467419722738,690989311388687910,496379726069424272,16221406078292975902,143556571190853120,17586325690473382431,2959162454197416931,4029510971078406174,16289769106098680430,4548410249310252563,1288206378939396371,841966434026328078,16225907607577710462,3386954438919822452,5755719532401782791,10367435807310700048,6778445608892960272,16471912746728705248,16218586134612959311,16151964419231711279,16179232264230718193,5035061006822280721,18307669049218043908,10367433610437368070,139860142007623184,16298021147440460002,135791923339329074,3052954437292253710,1144158745897622542,12961691782766288400,16230410175312167653,2873699017357852197,16820407911010787502,6816901267680525826,12978966343447482344,14409033507383523316,2875538661877871287,12989142470450477647,17502851278244315874,10260012688885190647,63245622709195232,575928467846532894,796589229864931301,10336289601381658849,16153989895720738306,6044726071235464725,16504846143012593806,4314956472755552271,7941218807037494782,15344271925875442150,10330750377761059297,16002952617262009905,17866032807925542448,9151849045820314080,359731506103474164,16357353242335903387,2297572483016154635,4386732802205351472,16162258727021306190,16550130902301201658,2189278412926246408,16358479047804643056,16213237976993251343,16388036162286911503,1000887634054331943,14843899442067334110,2224846473940565526,39742818011680606]) c1_cfg c1_l_6 c1_n_6 rfl (by decide +kernel)
def c1_d_7_3 : List (List Nat) := [[Jp,Qd,Qa,Qc,Qe],[Q2,Qb,Qd,Qa,Qc,Ql,Qe],[Q2,Qb,Qd,Qa,Qc,Qe],[Q2,Qd,Qa,Qc,Ql,Qe],[Q2,Qd,Qa,Qc,Qe],[Qb,JL,Qp,Qa,Qc,Qe],[Qb,JL,Qd,Qa,J3,Qc,Qe],[Qb,JL,Qd,QG,Qc,Qe],[Qb,U7,Qd,Qa,Qc,Qe],[Qb,Zx,Qd,Qa,Qc,Qe],[Qb,Zy,Qd,Qa,Qc,Qe],[Qb,Jr,Qd,JA,Qa,Qc,Qe],[Qb,Jr,Qd,Qa,QB,Qe],[Qb,U8,Qd,Qa,Qc,Qe],[Qb,Zz,Qd,Qa,Qc,Qe],[Qb,U9,Qd,Qa,Qc,Qe],[Qb,QZ,Qd,Qa,Qc,Ql,Qe],[Qb,QZ,Qd,Qa,Qc,Qe],[Qb,Qp,Qd,JM,Qa,Qc,Qe],[Qb,Qp,Qd,Qa,Q9,Qc,Qe],[Qb,Qp,Qd,Qa,QG,Qc,Qe],[Qb,Qp,Qd,Qa,J3,Qc],[Qb,Qp,Qd,Qa,Qc,Jh,Qe],[Qb,Qp,Qd,Qa,Qc,QB,Qe],[Qb,Qp,Qd,Qa,Qc,Ql,Qe],[Qb,Qp,Qa,Qc,QB,Qe],[Qb,Qd,V4,Qa,Qc,Qe],[Qb,Qd,KY,Qa,Qc,Qe],[Qb,Qd,Y9,Qa,Qc,Qe],[Qb,Qd,Ga,Qa,Qc,Qe],[Qb,Qd,V5,Qa,Qc,Qe],[Qb,Qd,KX,Qa,Qc,Qe],[Qb,Qd,JC,Qa,Qc],[Qb,Qd,JC,Qa,Qc,Qe],[Qb,Qd,Gb,Qa,Qc,Qe],[Qb,Qd,ZA,Qa,Qc,Qe],[Qb,Qd,ZB,Qa,Qc,Qe],[Qb,Qd,JA,Qc,Ql,Qe],[Qb,Qd,Qa,ZC,Qc,Qe],[Qb,Qd,Qa,ZD,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_7_3 : LevelN true c1_T 7 c1_d_7_3 := levelStep_fast (nl := 269) (nx := c1_x_6) (decHints c1_P 1020 [18401459664585635552,175384132785811718,1009898467421921521,4472887305185012523,16153989711342342368,15999289731638640256,16213800931213315555,3337985365110689799,10333773300821458961,1009660151747866631,13110230960302854145,8206606332281630949,10312699851807580236,2175771954914525980,15633652431943946210,10251567340118232719,2157701082630734703,860505193771113249,2553327824730464737,575899871197216322,18303157870734999935,4832889471056732677,14979709342171679246,16289940048413073680,16435321841019396374,13702734571788058133,13763578812454411760,16364703831161978370,3315703769761119746,18313852708888276753,16347556534760365836,63790640450174515,16158390861709705760,14856071196629663269,16145756784301182945,16658110372792723696,16192058171134200816,17631992712996535808,10335769283627404118,16213241572491274031,12804333730520832496,12732279648169033249,4176211424376401408,3667159492619864034,16149947854209138654,2175766527681195540,16376582775192302048,1072669191053185281,16304123724327285278,2507791361656878147,2388588333353607247,2945422581201690670,1454105094340534286,1360683091505570334,2782985290105579086,17573401925287750687,9939497021942784377,10086341832379111649,16326344636548506226,7999289688506642066,8787105791047196424,16184070258589024034,2166477978226193910,63663930363216099,17503290697873285486,16773930106791735043,13352974622093963014,11556091231162310832,2821961981133877034,17586908433423334495,716650539173277747,1154118279967474178,1155788498885152272,3395312697334082033,11459665467926351509,9507626777377312805,16789489796858842703,11479445175779102961,16207939791708217678,1576345729734999573,16257438362404708190,3367547063414025143,3539563435225134048,4242687709440574718,4706226477739663422,14640717438980121022,4472373361284210958,17356712529143665279,16167384321958546937,16475843174748941841,12817576609544347154,13307867811175207392,143629613198520544,4779429840566628043,4615923855381291038,4688016596479225678,12733613272589142014,648020810113576512,5637202806634846944,17151694808522404833,1648368676295803369,16392546195971373422,16190722541408476802,2197879874860286000,9286563928025017867,18307325873446969470,17789582612556227103,4266527883293]) c1_cfg c1_l_6 c1_n_6 rfl (by decide +kernel)
def c1_d_7_4 : List (List Nat) := [[Qb,Qd,Qa,Za,Qc,Qe],[Qb,Qd,Qa,Je,Qc,Qe],[Qb,Qd,Qa,V6,Qc,Qe],[Qb,Qd,Qa,Vm,Qc,Qe],[Qb,Qd,Qa,Gc,Qc,Qe],[Qb,Qd,Qa,Gd,Qc,Qe],[Qb,Qd,Qa,V1,Qc,Qe],[Qb,Qd,Qa,ZE,Qc,Qe],[Qb,Qd,Qa,Ku,Qc,Qe],[Qb,Qd,Qa,Ju,Qc,Qe],[Qb,Qd,Qa,Kg,QG,Qc,Qe],[Qb,Qd,Qa,Kg,Qc,Qe],[Qb,Qd,Qa,Ge,Qc,Qe],[Qb,Qd,Qa,Q9,Qc,Qe],[Qb,Qd,Qa,QG,Qc,Ql,Qe],[Qb,Qd,Qa,QG,Qc,Qe],[Qb,Qd,Qa,Qc,Gf,Qe],[Qb,Qd,Qa,Qc,Gg,Qe],[Qb,Qd,Qa,Qc,Vc,Qe],[Qb,Qd,Qa,Qc,Jm,Qe],[Qb,Qd,Qa,Qc,ZF,Qe],[Qb,Qd,Qa,Qc,Vi,Qe],[Qb,Qd,Qa,Qc,Gh,Qe],[Qb,Qd,Qa,Qc,Gi,Qe],[Qb,Qd,Qa,Qc,V0,Qe],[Qb,Qd,Qa,Qc,Gj,Qe],[Qb,Qd,Qa,Qc,Ja,Qe],[Qb,Qd,Qa,Qc,QY],[Qb,Qd,Qa,Qc,QY,QB],[Qb,Qd,Qa,Qc,QY,QB,Qe],[Qb,Qd,Qa,Qc,QY,Qe],[Qb,Qd,Qa,Qc,Gk,Qe],[Qb,Qd,Qa,Qc,Jh,Qe],[Qb,Qd,Qa,Qc,QB,Ql,Qe],[Qb,Qd,Qa,Qc,QB,Qe],[Qb,Qd,Qa,Qc,QT,Ql,Qe],[Qb,Qd,Qa,Qc,QT,Qe],[Qb,Qd,Qa,Qc,Kt,Qe],[Qb,Qd,Qa,Qc,Q7,Qe],[Qb,Qd,Qa,Qc,Ql,Jv,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_7_4 : LevelN true c1_T 7 c1_d_7_4 := levelStep_fast (nl := 269) (nx := c1_x_6) (decHints c1_P 965 [3636404996871697121,3426738179270697262,16368179690165763643,3169972355468813058,3317506948057923618,63910225392830495,2306444716417130783,153210212581381630,15776672311188390432,18327977381288891872,16762591193679601417,17573347003778539175,16225909713622196553,1308824972938976757,1308263462352192033,11537679224053764641,12817855800829862414,134914603454456052,3449790987634417190,3089766349972824128,12974312250497284065,16406859931677758435,12808502167870571041,2440845573517464291,16143995344929214900,16225908573845644219,12988944559313511349,5405693951003739619,2158319011812543167,5467635340534921760,1360152284499665850,16252933279364107070,15051498670020877056,14695492042722287902,16131976478600519744,16252993380456341009,2464029806760444399,16168169915439673889,3333297158966476360,12691113094531184560,18322811327392269031,6909650907176596236,2172108447824078208,6780027522232889315,16213223702121278987,16320508374923747903,5625807450978259423,16360730921333037794,10368134241562389236,17152813493202964977,13763037845218265571,16312547070250716415,2306441152680734994,6849462176017686530,17806705981655081149,1019802660902133744,1288188449654703559,17298375578186366750,2216119499087708445,11392558180880810494,425975122175598415,137691922366858639,16320516049641732414,16141462476324158976,16800466341666037265,17947371181414608897,16789897831992275485,3399814275809243634,12546712171234451857,1301858192366060537,13544419620105916705,6877130356688097143,4392391796053830004,2162131745714553849,4176840185722912264,12685131485124026487,11666453851655708160,16151911576904379307,2724405645478415601,16226070199151681650,4898049493089398428,17503443338063152617,17313805366105030508,12247925233544179937,9563537720970789704,16649323422623368015,13781137904066039424,1955040643360440766,9520200179473129904,4505868119628310580,720162286189340740,5409150597525188884,11423074921733914898,504457996693046250,801218531676040432,65292840357856254,574480729566481359,9138339430213543774,17374315035332497191,105352401375]) c1_cfg c1_l_6 c1_n_6 rfl (by decide +kernel)
def c1_d_7_5 : List (List Nat) := [[Qb,Qd,Qa,Qc,Ql,Qe],[Qb,Qd,Qa,Qc,Jv,Qe],[Qb,Qd,Qa,Ja,Qe],[Qb,Qd,Qa,QB,Ql,Qe],[Qb,Qd,Ju,Qc,Qe],[Qb,Qd,QG,Qc,Ql,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_7_5 : LevelN true c1_T 7 c1_d_7_5 := levelStep_fast (nl := 269) (nx := c1_x_6) (decHints c1_P 158 [714051418241008609,3192786744039574288,2207855297047832320,923182990577501160,2458391318565357134,15922723211764113887,12682628044770046466,13366417812191453216,18077690944766735840,16169889554478129190,68383991134217459,1705645437129591563,13766960981285212718,3108010540520349971,1981306750823446002,17573514146510893006,15842375900323897819,75]) c1_cfg c1_l_6 c1_n_6 rfl (by decide +kernel)
def c1_d_7 : List (List Nat) := (((((c1_d_7_0 ++ c1_d_7_1) ++ c1_d_7_2) ++ c1_d_7_3) ++ c1_d_7_4) ++ c1_d_7_5)
theorem c1_l_7 : LevelN true c1_T 7 c1_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append c1_l_7_0 c1_l_7_1) c1_l_7_2) c1_l_7_3) c1_l_7_4) c1_l_7_5)
def c1_x_7 := toC16 c1_d_7
set_option maxRecDepth 32768 in
theorem c1_n_7 : 206 = c1_d_7.length := by decide +kernel
def c1_d_8 : List (List Nat) := [[J5,Qb,Qd,Qa,Qc,Qe],[Q6,Qb,Qd,Qa,Qc,Qe],[QO,Qb,Qd,Qa,Qc,Qe],[QF,Qb,Qd,Qa,Qc,Qe],[Kh,Qb,Qd,Qa,Qc,Qe],[Jw,Qb,Qd,Qa,Qc,Qe],[Jc,Qb,Qd,Qa,Qc,Qe],[Qo,Qb,Qd,Qa,Qc,Qe],[JD,Qb,Qd,Qa,Qc,Qe],[Ji,Qb,Qd,Qa,Qc,Qe],[JJ,Qb,Qd,Qa,Qc,Qe],[JX,Qb,Qd,Qa,Qc,Qe],[J6,Qb,Qd,Qa,Qc,Qe],[J4,Qb,Qd,Qa,Qc,Qe],[Ko,Qb,Qd,Qa,Qc,Qe],[Qb,JL,Qd,Qa,Qc,Qe],[Qb,Jr,Qd,Qa,Qc,Qe],[Qb,Qp,Qd,Qa,Qc,Qe],[Qb,Qd,JM,Qa,Qc,Qe],[Qb,Qd,JA,Qa,Qc,Qe],[Qb,Qd,Qa,QG,Qc,Qe],[Qb,Qd,Qa,J3,Qc,Qe],[Qb,Qd,Qa,Qc,QB,Qe],[Qb,Qd,Qa,Qc,Ql,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_8 : LevelN true c1_T 8 c1_d_8 := levelStep_fast (nl := 206) (nx := c1_x_7) (decHints c1_P 1167 [13763774770579243242,16576356876433754895,2189278412959817775,2144098731828567754,17369023261680143963,14012652071234421258,1563559943092460328,944085905824735579,1126692529050878193,6602892073107304412,17073162109040975195,13019640489919426736,796709484351517408,11582430369658308015,15033209086587846779,13415672436674858767,7957314614640693984,14451832173009788959,14768159792168908231,18295497583687322732,15068955359865421621,11738260859537974957,904945413095732198,3094430779019559439,2164795508750163137,1081742845294830049,17298021617146127901,11697806526926336198,17199929954066942704,50632520895155968,2170770345224504591,2284435656416457456,13808293403577872943,18060700106613526182,3322477440138472180,2178330509576417691,18019257186425041163,3678210206674793281,10950047257048529199,17608286173036729439,14683616367533777975,3389804237073463876,17451382564677465084,9292930488717530768,1116436069771898123,148341088014311014,7956192313249734667,16581710531828540943,14631644739356139267,4470762646849056782,821377017334250159,16437600844112432926,7273842311630545073,13055665966762168383,1061458282214069472,11848705256930846458,544831014131337998,18014665596821889902,3675195277339276242,12461472301782546703,1567650631794755024,16190986026727776106,2261138043770594800,6987024830804536940,12695911275030053350,18007258126748686848,16221409396556883552,6969010432026623585,802750006638349835,6969011052042088254,16579146668438350175,6848579883466038791,1941309181162479805,12748030217745133802,6800803973111455328,11666045565350600938,436298713882298618,17344455089997613663,2165080204967283586,17343615323496711674,2314888557112527652,7491140649485214607,1920028393380994850,2209877266822533678,16894392749111571903,17370967483083573747,2452194509956770550,8011680492847803183,7867664617478162430,10099444592322592303,500901380193955135,15143056256664560882,1150102490715443963,16570569517158043895,767124480960889318,12291443531949925166,16190445399341703648,11581712302717279905,794602080770591534,9168778767428198158,13222302472705461504,13182230405229289696,17789251928763805195,16407424195449872407,2164829607876710144,1117719556186894817,12947870715045375749,11606604738667332339,4257537851008873663,2240117532678635323,7199608712292114719,11581668282991537759,2168167269474362942,6929920646091111807,1943015296044984895,17336931058932687117,12700988838509998113,17983052463951331072,11462216928029897155,11011557773256137723,6848718426870864902,17041778942525452173,10353521553986549789,801225624957798856,18037744127139378799,17352265987633598358,3742999400075333596,11578958393212203327,2272267156918504203,2879164149249310967,329305195679]) c1_cfg c1_l_7 c1_n_7 rfl (by decide +kernel)
def c1_x_8 := toC16 c1_d_8
set_option maxRecDepth 32768 in
theorem c1_n_8 : 24 = c1_d_8.length := by decide +kernel
def c1_d_9 : List (List Nat) := [[Qb,Qd,Qa,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_9 : LevelN true c1_T 9 c1_d_9 := levelStep_fast (nl := 24) (nx := c1_x_8) (decHints c1_P 37 [15486860725886174940,15767883782693924456,14690695557644011970,2262496939871165388,14]) c1_cfg c1_l_8 c1_n_8 rfl (by decide +kernel)
def c1_x_9 := toC16 c1_d_9
set_option maxRecDepth 32768 in
theorem c1_n_9 : 1 = c1_d_9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1_L : LowN true c1_R c1_T 10 := lowSearch c1_B c1_l_9 (by decide +kernel)

def c11_T : Nat := 16348879061405328098
def c11_R : List Nat := [0,1,2]
def c11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem c11_B : baseOK c11_T c11_R c11_E = true := by decide +kernel
def c11_Z : List SliceD := []
theorem c11_Z_ok : ∀ s ∈ c11_Z, SliceProp true c11_R c11_T s := fun _ h => by cases h
def c11_C : List (Nat × List (Nat × Nat × Nat)) := []
def c11_t : Tabs := (c11_C.map (mkCut true c11_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem c11_tp : TabsP true c11_R c11_T c11_t := mkTabsP (cutsGood c11_Z_ok (by decide +kernel)) (by decide +kernel)
def c11_PM : List Nat := [2,32,64,128]
def c11_QM : List Nat := [1,4,8,16]
def c11_C16 := toC16 c11_t.cuts
def c11_K16 := toC16 (c11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c11_cfg : DagCfg true c11_R c11_T c11_E c11_t 0 0 15 4 4 16 4369 65535 c11_PM c11_QM c11_C16 c11_K16 := mkDagCfg c11_B c11_tp (by decide +kernel)
def c11_P : List (List Nat) := [[0]]
def c11_d_2 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c11_l_2 : LevelN true c11_T 2 c11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c11_P 0 []) c11_cfg (LevelN_nil true c11_T 1) rfl rfl (by decide +kernel)
def c11_x_2 := toC16 c11_d_2
set_option maxRecDepth 32768 in
theorem c11_n_2 : 1 = c11_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c11_L : LowN true c11_R c11_T 3 := lowSearch c11_B c11_l_2 (by decide +kernel)

def c12_T : Nat := 10272304543006887566
def c12_R : List Nat := [0,1,2]
def c12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem c12_B : baseOK c12_T c12_R c12_E = true := by decide +kernel
def c12_Z : List SliceD := []
theorem c12_Z_ok : ∀ s ∈ c12_Z, SliceProp true c12_R c12_T s := fun _ h => by cases h
def c12_C : List (Nat × List (Nat × Nat × Nat)) := []
def c12_t : Tabs := (c12_C.map (mkCut true c12_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem c12_tp : TabsP true c12_R c12_T c12_t := mkTabsP (cutsGood c12_Z_ok (by decide +kernel)) (by decide +kernel)
def c12_PM : List Nat := [2,4,8,128]
def c12_QM : List Nat := [1,16,32,64]
def c12_C16 := toC16 c12_t.cuts
def c12_K16 := toC16 (c12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c12_cfg : DagCfg true c12_R c12_T c12_E c12_t 0 0 15 4 4 16 4369 65535 c12_PM c12_QM c12_C16 c12_K16 := mkDagCfg c12_B c12_tp (by decide +kernel)
def c12_P : List (List Nat) := [[0]]
def c12_d_3 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c12_l_3 : LevelN true c12_T 3 c12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c12_P 0 []) c12_cfg (LevelN_nil true c12_T 2) rfl rfl (by decide +kernel)
def c12_x_3 := toC16 c12_d_3
set_option maxRecDepth 32768 in
theorem c12_n_3 : 1 = c12_d_3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c12_L : LowN true c12_R c12_T 4 := lowSearch c12_B c12_l_3 (by decide +kernel)

def c10_T : Nat := 4490720301395623506
def c10_R : List Nat := [0,1,2,3]
def c10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem c10_B : baseOK c10_T c10_R c10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c10_s_0 : SliceProp true c10_R c10_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) c10_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c10_s_1 : SliceProp true c10_R c10_T (6124988953138320640,3,[1,2],false) := mkSlice (w := 8) c10_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c10_s_2 : SliceProp true c10_R c10_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) c10_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c10_s_3 : SliceProp true c10_R c10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) c10_B c11_B c11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c10_s_4 : SliceProp true c10_R c10_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) c10_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c10_s_5 : SliceProp true c10_R c10_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) c10_B c6_B c6_L (by decide +kernel)
def c10_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(6124988953138320640,3,[1,2],false),(14355442858917939,3,[0,2],false),(1085102592571150095,3,[0,1,3],false),(12297829382473034410,4,[1,2,3],true),(17361641481138401520,3,[0,1,3],true)]
theorem c10_Z_ok : ∀ s ∈ c10_Z, SliceProp true c10_R c10_T s := by
  intro s hs
  unfold c10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_5
  exact absurd hs (by simp)
def c10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def c10_t : Tabs := (c10_C.map (mkCut true c10_Z),[],[[]],[1,4,6,9,10,11,12,13],[0,2,3,5,7,8,14,15])
set_option maxHeartbeats 0 in
theorem c10_tp : TabsP true c10_R c10_T c10_t := mkTabsP (cutsGood c10_Z_ok (by decide +kernel)) (by decide +kernel)
def c10_PM : List Nat := [2,16,64,512,1024,2048,4096,8192]
def c10_QM : List Nat := [1,4,8,32,128,256,16384,32768]
def c10_C16 := toC16 c10_t.cuts
def c10_K16 := toC16 (c10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c10_cfg : DagCfg true c10_R c10_T c10_E c10_t 6 6 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c10_PM c10_QM c10_C16 c10_K16 := mkDagCfg c10_B c10_tp (by decide +kernel)
def c10_P : List (List Nat) := [[2,0,1,4,3,5,6,10,9,7,8,11,12,15,14,17],[19,21,24,27,29,28,26,25,30,20,32,22,33,16,13,39],[40,23,18,44,42,45,41,52,34,53,46,36,47,31,48,49],[54,51,37,38,55,50,35,43]]
def c10_d_4 : List (List Nat) := [[QO,Qb,Jr,Qa,QG],[Vr,Qb,Qd,Qa],[Gs,Qb,Qd,Qa,Qc],[Zd,Qb,Qa,Qc],[Gt,Qd,Qa,Qc],[Qb,Qd,Gu,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c10_l_4 : LevelN true c10_T 4 c10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints c10_P 2 [224]) c10_cfg (LevelN_nil true c10_T 3) rfl rfl (by decide +kernel)
def c10_x_4 := toC16 c10_d_4
set_option maxRecDepth 32768 in
theorem c10_n_4 : 6 = c10_d_4.length := by decide +kernel
def c10_d_5_0 : List (List Nat) := [[J5,Qd,Qa,Jj,Qc],[JQ,Qb,Qd,Qa],[QO,Jc,Qb,Qd,Qa],[QO,Qb,Jr,Qd,Qa],[QO,Qb,Qd,Qa,QG,Qc],[Jl,Qb,Qd,Qa],[Kh,JY,Qd,Qa,Qc],[Zq,Qd,Qa,Qc],[Jw,Ji,Qb,Qa,Qc],[Jw,JY,Qb,Qd,Qa,Qc],[JP,Qb,Qd,Qa,Qc],[Jc,JY,Qb,Qd,Qa,Qc],[Gv,Qb,Qd,Qa,Qc],[JD,JY,Qd,Qa,Qc],[Zs,Qd,Qa,Qc],[Ji,Qb,Qd,Qa,Qc,Ql],[V2,Qb,Qd,Qa,Qc],[ZI,Qb,Qa,Qc],[JY,Qb,Jr,Qd,Qa,Qc],[Gw,Qb,Qd,Qa,Qc],[Gx,Qb,Qd,Qa,Qc],[J4,Qd,Qa,Jj,Qc],[V3,Qd,Qa,Qc],[Qb,JL,Qd,Qa,Jj,Qc],[Qb,JL,Qa,QG,Qc],[Qb,Gy,Qd,Qa,Qc],[Qb,Jr,Qd,Qa,Jj,Qc],[Qb,Jr,Qa,QG,Qc],[Qb,Zz,Qa,Qc],[Qb,ZK,Qa,Qc],[Qb,Qd,ZL,Qa,Qc],[Qb,Qd,Kp,Qa,Qc],[Qb,Qd,Kq,Qa],[Qb,Qd,JM,Qa,Jj,Qc],[Qb,Qd,JM,Qa,Ql],[Qb,Qd,Gz,Qa,Qc],[Qb,Qd,GA,Qa,Qc],[Qb,Qd,GB,Qa,Qc],[Qb,Qd,Qa,ZC,Qc],[Qb,Qd,Qa,ZD,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c10_l_5_0 : LevelN true c10_T 5 c10_d_5_0 := levelStep_fast (nl := 6) (nx := c10_x_4) (decHints c10_P 268 [16214363984199823684,2306091559002869793,7300583751898177550,3319258349645651984,9353428740648001908,6778448577147306469,351859196475540000,16293483939032342545,16161695312458657293,73195596659490321,279854399117730562,16222655543874019742,1504344133503688799,3675239927938211998,1013384812066636042,6782948933803991264,16334022450010394592,13696540678507507220,2308416153650868704,12543701526073040958,2179990770224870370,16185415761498596353,129400573481]) c10_cfg c10_l_4 c10_n_4 rfl (by decide +kernel)
def c10_d_5_1 : List (List Nat) := [[Qb,Qd,Qa,V6,Qc],[Qb,Qd,Qa,Vm,Qc],[Qb,Qd,Qa,V1,Qc],[Qb,Qd,Qa,ZE,Qc],[Qb,Qd,Qa,KZ],[Qb,Qd,Qa,Ju,Qc],[Qb,KY,Qa,Qc],[Vs,Qd,Qa,Qc],[Qd,K0,Qa,Qc],[Qd,Qa,ZM,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c10_l_5_1 : LevelN true c10_T 5 c10_d_5_1 := levelStep_fast (nl := 6) (nx := c10_x_4) (decHints c10_P 58 [9089356010516206050,16141180520321911777,9080194860513628175,16286421497236291813,16176426148536819249,98573885]) c10_cfg c10_l_4 c10_n_4 rfl (by decide +kernel)
def c10_d_5 : List (List Nat) := (c10_d_5_0 ++ c10_d_5_1)
theorem c10_l_5 : LevelN true c10_T 5 c10_d_5 := (LevelN_append c10_l_5_0 c10_l_5_1)
def c10_x_5 := toC16 c10_d_5
set_option maxRecDepth 32768 in
theorem c10_n_5 : 50 = c10_d_5.length := by decide +kernel
def c10_d_6 : List (List Nat) := [[J5,Qb,Qd,Qa,Qc],[Q6,Qb,Qd,Qa,Qc],[QO,Qb,Qd,Qa,Qc],[Kh,Qb,Qd,Qa,Qc],[Jw,Qb,Qd,Qa,Qc],[Jc,Qb,Qd,Qa,Qc],[JD,Qb,Qd,Qa,Qc],[Ji,Qb,Qd,Qa,Qc],[JJ,Qb,Qd,Qa,Qc],[Vq,Qb,Qd,Qa,Qc],[JY,Qb,Qd,Qa,Qc],[Vt,Qb,Qd,Qa,Qc],[J6,Qb,Qd,Qa,Qc],[J4,Qb,Qd,Qa,Qc],[Ko,Qb,Qd,Qa,Qc],[Qb,JL,Qd,Qa,Qc],[Qb,Jr,Qd,Qa,Qc],[Qb,Qd,Qq,Qa,Qc],[Qb,Qd,JM,Qa,Qc],[Qb,Qd,Qa,Jj,Qc],[Qb,Qd,Qa,QG,Qc],[Qb,Qd,Qa,Qc,KF],[Qb,Qd,Qa,Qc,QB],[Qb,Qd,Qa,Qc,Ql]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c10_l_6 : LevelN true c10_T 6 c10_d_6 := levelStep_fast (nl := 50) (nx := c10_x_5) (decHints c10_P 469 [1216554211292531681,16194424057887594046,16176407459207711425,1012676727060676140,5632435402662415586,16230447147154289889,12326880960143433253,13249637748230329056,5621193827906989571,14114595739447637330,12961797474414824991,784028906223968533,16229827434661355790,1013829852517919489,3322777732057665837,71523094233092352,16361032298407014880,1967569125341597216,2468290883254043107,2297398908055315019,16265609957517409792,3810553396832849440,16248474952326322146,17153615121773106389,103024349870424339,16933822465822481278,1306351420103009248,126910081899353312,9060700269671614654,10528880260975608033,13839734292697194720,16150031272726241283,7940154778886997441,2283657270574553910,3683416957816413714,207478248386351073,802170341812434190,74839578005156321,16315452032243875329,18302734311984344274,6124930549518819587,279887424428171371,3616]) c10_cfg c10_l_5 c10_n_5 rfl (by decide +kernel)
def c10_x_6 := toC16 c10_d_6
set_option maxRecDepth 32768 in
theorem c10_n_6 : 24 = c10_d_6.length := by decide +kernel
def c10_d_7 : List (List Nat) := [[Qb,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c10_l_7 : LevelN true c10_T 7 c10_d_7 := levelStep_fast (nl := 24) (nx := c10_x_6) (decHints c10_P 24 [12882770326518983804,12737243778906810558,801472461722]) c10_cfg c10_l_6 c10_n_6 rfl (by decide +kernel)
def c10_x_7 := toC16 c10_d_7
set_option maxRecDepth 32768 in
theorem c10_n_7 : 1 = c10_d_7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c10_L : LowN true c10_R c10_T 8 := lowSearch c10_B c10_l_7 (by decide +kernel)

def c14_T : Nat := 8246779703540740722
def c14_R : List Nat := [0,1,2]
def c14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem c14_B : baseOK c14_T c14_R c14_E = true := by decide +kernel
def c14_Z : List SliceD := []
theorem c14_Z_ok : ∀ s ∈ c14_Z, SliceProp true c14_R c14_T s := fun _ h => by cases h
def c14_C : List (Nat × List (Nat × Nat × Nat)) := []
def c14_t : Tabs := (c14_C.map (mkCut true c14_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem c14_tp : TabsP true c14_R c14_T c14_t := mkTabsP (cutsGood c14_Z_ok (by decide +kernel)) (by decide +kernel)
def c14_PM : List Nat := [2,16,32,64]
def c14_QM : List Nat := [1,4,8,128]
def c14_C16 := toC16 c14_t.cuts
def c14_K16 := toC16 (c14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c14_cfg : DagCfg true c14_R c14_T c14_E c14_t 0 0 15 4 4 16 4369 65535 c14_PM c14_QM c14_C16 c14_K16 := mkDagCfg c14_B c14_tp (by decide +kernel)
def c14_P : List (List Nat) := [[0]]
def c14_d_2 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c14_l_2 : LevelN true c14_T 2 c14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c14_P 0 []) c14_cfg (LevelN_nil true c14_T 1) rfl rfl (by decide +kernel)
def c14_x_2 := toC16 c14_d_2
set_option maxRecDepth 32768 in
theorem c14_n_2 : 1 = c14_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c14_L : LowN true c14_R c14_T 3 := lowSearch c14_B c14_l_2 (by decide +kernel)

def c13_T : Nat := 4499727638091415154
def c13_R : List Nat := [0,1,2,3]
def c13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem c13_B : baseOK c13_T c13_R c13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c13_s_0 : SliceProp true c13_R c13_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) c13_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c13_s_1 : SliceProp true c13_R c13_T (6124988953138320640,3,[1,2],false) := mkSlice (w := 8) c13_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c13_s_2 : SliceProp true c13_R c13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) c13_B c11_B c11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c13_s_3 : SliceProp true c13_R c13_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) c13_B c14_B c14_L (by decide +kernel)
def c13_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(6124988953138320640,3,[1,2],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
theorem c13_Z_ok : ∀ s ∈ c13_Z, SliceProp true c13_R c13_T s := by
  intro s hs
  unfold c13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_3
  exact absurd hs (by simp)
def c13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def c13_t : Tabs := (c13_C.map (mkCut true c13_Z),[],[[]],[1,4,5,6,9,10,11,12,13],[0,2,3,7,8,14,15])
set_option maxHeartbeats 0 in
theorem c13_tp : TabsP true c13_R c13_T c13_t := mkTabsP (cutsGood c13_Z_ok (by decide +kernel)) (by decide +kernel)
def c13_PM : List Nat := [2,16,32,64,512,1024,2048,4096,8192]
def c13_QM : List Nat := [1,4,8,128,256,16384,32768]
def c13_C16 := toC16 c13_t.cuts
def c13_K16 := toC16 (c13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c13_cfg : DagCfg true c13_R c13_T c13_E c13_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 c13_PM c13_QM c13_C16 c13_K16 := mkDagCfg c13_B c13_tp (by decide +kernel)
def c13_P : List (List Nat) := [[0,1,3,2,5,4,10,7,11,8,6,12,9,13]]
def c13_d_3 : List (List Nat) := [[Jr,ZK,K0,Qa],[Qd,K0,Qa,Ju]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c13_l_3 : LevelN true c13_T 3 c13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c13_P 1 [0]) c13_cfg (LevelN_nil true c13_T 2) rfl rfl (by decide +kernel)
def c13_x_3 := toC16 c13_d_3
set_option maxRecDepth 32768 in
theorem c13_n_3 : 2 = c13_d_3.length := by decide +kernel
def c13_d_4 : List (List Nat) := [[Jw,Vs,Qd,Qa,Qc],[Zr,Qb,Qd,Qa,Qc],[V2,Qb,Jr,Qd,Qa],[Qb,Zx,Qd,Qa,Qc],[Qb,Jr,Qd,Qa,Ju],[Qb,Qd,Qa,Ju,Qc],[Vs,Qd,Qa,Qc],[Jr,Qd,K0,Qa],[Qd,K0,Qa,Qc],[Qd,Qa,ZM,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c13_l_4 : LevelN true c13_T 4 c13_d_4 := levelStep_fast (nl := 2) (nx := c13_x_3) (decHints c13_P 25 [5927265975318618624,53953934786785]) c13_cfg c13_l_3 c13_n_3 rfl (by decide +kernel)
def c13_x_4 := toC16 c13_d_4
set_option maxRecDepth 32768 in
theorem c13_n_4 : 10 = c13_d_4.length := by decide +kernel
def c13_d_5 : List (List Nat) := [[Q6,Qb,Qd,Qa],[Jw,Qb,Qd,Qa,Qc],[Jc,Qb,Qd,Qa,Qc],[JY,Qb,Qd,Qa,Qc],[Qb,JL,Qd,Qa,Qc],[Qb,Jr,Qd,Qa],[Qb,Jr,Qd,Qa,Qc],[Qb,Qd,JM,Qa,Qc],[Qb,Qd,Qa,Jj,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c13_l_5 : LevelN true c13_T 5 c13_d_5 := levelStep_fast (nl := 10) (nx := c13_x_4) (decHints c13_P 126 [2163422366290478049,16230413406179557427,2455057814647144480,4468430656519406353,9309625135268065,732152818038857779,3315530806009573950,3738316655719162385,3315509221698641984,4267016524003]) c13_cfg c13_l_4 c13_n_4 rfl (by decide +kernel)
def c13_x_5 := toC16 c13_d_5
set_option maxRecDepth 32768 in
theorem c13_n_5 : 9 = c13_d_5.length := by decide +kernel
def c13_d_6 : List (List Nat) := [[Qb,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c13_l_6 : LevelN true c13_T 6 c13_d_6 := levelStep_fast (nl := 9) (nx := c13_x_5) (decHints c13_P 22 [6935702722310091488,691892719643]) c13_cfg c13_l_5 c13_n_5 rfl (by decide +kernel)
def c13_x_6 := toC16 c13_d_6
set_option maxRecDepth 32768 in
theorem c13_n_6 : 1 = c13_d_6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c13_L : LowN true c13_R c13_T 7 := lowSearch c13_B c13_l_6 (by decide +kernel)

def c16_T : Nat := 9114861777597660798
def c16_R : List Nat := [0,1,2]
def c16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem c16_B : baseOK c16_T c16_R c16_E = true := by decide +kernel
def c16_Z : List SliceD := []
theorem c16_Z_ok : ∀ s ∈ c16_Z, SliceProp true c16_R c16_T s := fun _ h => by cases h
def c16_C : List (Nat × List (Nat × Nat × Nat)) := []
def c16_t : Tabs := (c16_C.map (mkCut true c16_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem c16_tp : TabsP true c16_R c16_T c16_t := mkTabsP (cutsGood c16_Z_ok (by decide +kernel)) (by decide +kernel)
def c16_PM : List Nat := [2,4,8,16,32,64]
def c16_QM : List Nat := [1,128]
def c16_C16 := toC16 c16_t.cuts
def c16_K16 := toC16 (c16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c16_cfg : DagCfg true c16_R c16_T c16_E c16_t 0 0 3 6 2 4 1365 4095 c16_PM c16_QM c16_C16 c16_K16 := mkDagCfg c16_B c16_tp (by decide +kernel)
def c16_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def c16_d_2 : List (List Nat) := [[J6,Qq,Qa],[Zt,Qd,Qa],[GZ,Qb,Qa],[J4,Qd,Jj],[V3,Qd,Qa],[Qb,G0,Qd],[Qb,JL,QG],[Qb,Zy,Qa],[Qb,Qd,ZL],[Qb,Qd,V6],[Qb,Qd,G1],[Qb,V5,Qa],[Qb,Z3,Qa],[Vs,Qd,Qa],[G2,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c16_l_2 : LevelN true c16_T 2 c16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c16_P 0 []) c16_cfg (LevelN_nil true c16_T 1) rfl rfl (by decide +kernel)
def c16_x_2 := toC16 c16_d_2
set_option maxRecDepth 32768 in
theorem c16_n_2 : 15 = c16_d_2.length := by decide +kernel
def c16_d_3 : List (List Nat) := [[Kh,Qb,Qd,Qa],[Jw,Qb,Qd,Qa],[JD,Qb,Qd,Qa],[Ji,Qb,Qd,Qa],[Vq,Qb,Qd,Qa],[JY,Qb,Qd,Qa],[J6,Qb,Qd,Qa],[J4,Qb,Qd,Qa],[Qb,JL,Qd,Qa],[Qb,Qd,Qq,Qa],[Qb,Qd,Qa,Jj],[Qb,Qd,Qa,QG]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c16_l_3 : LevelN true c16_T 3 c16_d_3 := levelStep_fast (nl := 15) (nx := c16_x_2) (decHints c16_P 18 [809426936930835267,2163216]) c16_cfg c16_l_2 c16_n_2 rfl (by decide +kernel)
def c16_x_3 := toC16 c16_d_3
set_option maxRecDepth 32768 in
theorem c16_n_3 : 12 = c16_d_3.length := by decide +kernel
def c16_d_4 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c16_l_4 : LevelN true c16_T 4 c16_d_4 := levelStep_fast (nl := 12) (nx := c16_x_3) (decHints c16_P 12 [426035141479266]) c16_cfg c16_l_3 c16_n_3 rfl (by decide +kernel)
def c16_x_4 := toC16 c16_d_4
set_option maxRecDepth 32768 in
theorem c16_n_4 : 1 = c16_d_4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c16_L : LowN true c16_R c16_T 5 := lowSearch c16_B c16_l_4 (by decide +kernel)

def c17_T : Nat := 16782920098433788136
def c17_R : List Nat := [0,1,2]
def c17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem c17_B : baseOK c17_T c17_R c17_E = true := by decide +kernel
def c17_Z : List SliceD := []
theorem c17_Z_ok : ∀ s ∈ c17_Z, SliceProp true c17_R c17_T s := fun _ h => by cases h
def c17_C : List (Nat × List (Nat × Nat × Nat)) := []
def c17_t : Tabs := (c17_C.map (mkCut true c17_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem c17_tp : TabsP true c17_R c17_T c17_t := mkTabsP (cutsGood c17_Z_ok (by decide +kernel)) (by decide +kernel)
def c17_PM : List Nat := [8,32,64,128]
def c17_QM : List Nat := [1,2,4,16]
def c17_C16 := toC16 c17_t.cuts
def c17_K16 := toC16 (c17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c17_cfg : DagCfg true c17_R c17_T c17_E c17_t 0 0 15 4 4 16 4369 65535 c17_PM c17_QM c17_C16 c17_K16 := mkDagCfg c17_B c17_tp (by decide +kernel)
def c17_P : List (List Nat) := [[0]]
def c17_d_3 : List (List Nat) := [[Qb,Qd,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c17_l_3 : LevelN true c17_T 3 c17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c17_P 0 []) c17_cfg (LevelN_nil true c17_T 2) rfl rfl (by decide +kernel)
def c17_x_3 := toC16 c17_d_3
set_option maxRecDepth 32768 in
theorem c17_n_3 : 1 = c17_d_3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c17_L : LowN true c17_R c17_T 4 := lowSearch c17_B c17_l_3 (by decide +kernel)

def c15_T : Nat := 1386566892608426814
def c15_R : List Nat := [0,1,2,3]
def c15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem c15_B : baseOK c15_T c15_R c15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c15_s_0 : SliceProp true c15_R c15_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) c15_B c16_B c16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c15_s_1 : SliceProp true c15_R c15_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) c15_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c15_s_2 : SliceProp true c15_R c15_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) c15_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c15_s_3 : SliceProp true c15_R c15_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) c15_B c17_B c17_L (by decide +kernel)
def c15_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false),(361700864190383365,3,[1,3],false),(23925738098196565,3,[1,2],false),(12297829382473034410,4,[1,2,3],true)]
theorem c15_Z_ok : ∀ s ∈ c15_Z, SliceProp true c15_R c15_T s := by
  intro s hs
  unfold c15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_3
  exact absurd hs (by simp)
def c15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(2,1,2)]),(0,[(3,1,2)]),(3,[]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,1),(1,2,3)]),(0,[(2,1,2),(1,0,3)]),(0,[(3,1,2),(1,0,3)]),(0,[(3,1,2),(2,0,3)]),(0,[(2,1,2),(2,0,3)])]
def c15_t : Tabs := (c15_C.map (mkCut true c15_Z),[],[[]],[1,2,3,4,5,8,9,12],[0,6,7,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem c15_tp : TabsP true c15_R c15_T c15_t := mkTabsP (cutsGood c15_Z_ok (by decide +kernel)) (by decide +kernel)
def c15_PM : List Nat := [2,4,8,16,32,256,512,4096]
def c15_QM : List Nat := [1,64,128,1024,2048,8192,16384,32768]
def c15_C16 := toC16 c15_t.cuts
def c15_K16 := toC16 (c15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c15_cfg : DagCfg true c15_R c15_T c15_E c15_t 23 23 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c15_PM c15_QM c15_C16 c15_K16 := mkDagCfg c15_B c15_tp (by decide +kernel)
def c15_P : List (List Nat) := [[1,2,5,0,10,4,3,13,11,12,16,14,15,24,23,25],[38,33,29,42,26,37,27,28,35,39,49,36,47,30,31,32],[34,40,45,43,44,21,41,17,88,51,63,86,48,18,22,87],[90,50,52,66,61,62,67,81,80,83,78,75,19,20,46,76],[93,71,60,65,64,59,95,96,106,73,74,55,85,77,89,91],[92,79,53,94,70,69,68,72,54,111,57,82,58,84,56,97],[101,107,102,103,109,98,99,100,104,110,108,105,6,7,8,9]]
def c15_d_2 : List (List Nat) := [[JQ,QQ,Kp],[ZN,Qq,Ql],[JP,QQ,Kq],[Qd,GC,Ql]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_2 : LevelN true c15_T 2 c15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c15_P 2 [0]) c15_cfg (LevelN_nil true c15_T 1) rfl rfl (by decide +kernel)
def c15_x_2 := toC16 c15_d_2
set_option maxRecDepth 32768 in
theorem c15_n_2 : 4 = c15_d_2.length := by decide +kernel
def c15_d_3 : List (List Nat) := [[JQ,QQ,Qb,Qa],[JQ,QQ,Qq,Qa],[JQ,Qd,Kp,Ql],[Jl,Qb,Qd,KG],[Jl,ZO,Qd,Qa],[Jl,V7,Qd,Qa],[ZN,Qb,Qd,Ql],[GD,Qb,Qd,Qa],[JP,QQ,Qb,Qc],[JP,QQ,Qq,Qc],[JP,Qd,Kq,Ql],[ZP,Qd,Qq,Ql],[Jq,Qb,Qd,KH],[Jq,ZQ,Qd,Qc],[Jq,V8,Qd,Qc],[GE,Qb,Qd,Qc],[Vr,GF,Qd,Ql],[Vr,Qd,Qq,Ql],[GG,Qb,Qd,Ql],[QQ,Qb,Ku,Ql],[QQ,Kp,Qq,Qc],[QQ,Kq,Qq,Qa],[QQ,Qq,JM,Ql],[Qb,Qd,GH,Ql],[Qd,Kp,V9,Qc],[Qd,Kq,Qa,Ya],[Qq,Ku,Ql]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_3 : LevelN true c15_T 3 c15_d_3 := levelStep_fast (nl := 4) (nx := c15_x_2) (decHints c15_P 19 [2163052400609344315,13406656115860609835,2]) c15_cfg c15_l_2 c15_n_2 rfl (by decide +kernel)
def c15_x_3 := toC16 c15_d_3
set_option maxRecDepth 32768 in
theorem c15_n_3 : 27 = c15_d_3.length := by decide +kernel
def c15_d_4_0 : List (List Nat) := [[ZR,Qb,Qd,Qa,Qc],[ZR,Qd,Qq,Qa,Qc],[ZS,Jq,Qb,Qd,Qc],[GI,Qb,Qd,Qa,Qc],[JQ,Jc,Qd,Qq,Qa],[JQ,Qb,Qd,Qa,Ql],[JQ,Qd,Kp,Qa,Qc],[JQ,Qd,Qq,Qa,Ql],[QO,JP,Qd,Qq,Qc],[QO,Jq,Qb,Qd,Qc],[Jl,ZT,Qb,Qd,Qa],[Jl,Jc,Qb,Qd,Qa],[Jl,Vt,Qb,Qd,Qa],[Jl,GJ,Qd,Qa,Qc],[Jl,Qb,Qd,Qa,KF],[Jl,Qb,Qd,Qa,Ql],[Jl,Qb,Qd,Qa,Jv],[Jl,Qb,Qd,QG,Ql],[Jl,ZU,Qd,Qa,Qc],[GK,Qb,Qd,Qa,Qc],[JP,Qb,Qd,Qc,Ql],[JP,Qd,Kq,Qa,Qc],[JP,Qd,Qq,Qc,Ql],[ZP,Qd,Qq,Qa,Qc],[Jq,JY,Qb,Qd,Qc],[Jq,GM,Qd,Qa,Qc],[Jq,Qb,Qd,Jj,Qc],[Jq,Qb,Qd,Qc,Ql],[Jq,Qb,Qd,Qc,Jv],[Jq,Qb,Qd,QB,Ql],[Jq,ZV,Qd,Qa,Qc],[Vr,Qb,Qd,Ql],[ZW,Qb,Qd,Qa,Qc],[ZW,Qb,Qd,KG,Qc],[ZX,Qb,Qd,Qa,Qc],[ZX,Qb,Qd,Qa,KH],[QQ,Qb,Qd,JM,Ql],[QQ,Qb,Qq,Qa,Qc],[QQ,Qb,Qa,QG,Qc],[QQ,Qb,Qa,Qc,QB]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_4_0 : LevelN true c15_T 4 c15_d_4_0 := levelStep_fast (nl := 27) (nx := c15_x_3) (decHints c15_P 78 [148883834637332483,2644369465428491024,16152635924662108331,15004869235566506259,15786736372083136177,12902546913699577362,628190232340512775,242624]) c15_cfg c15_l_3 c15_n_3 rfl (by decide +kernel)
def c15_d_4_1 : List (List Nat) := [[QQ,Qb,Qa,Qc,Jv],[QQ,Qb,Qa,QB,Ql],[QQ,Qb,QG,Qc,Ql],[QQ,Qq,Qa,Qc],[QQ,Qq,Qa,Qc,Ql],[GN,Qb,Qd,Qa,Qc],[Qb,GO,Qd,Qa,Qc],[Qb,Qd,Vh,Qa,Ql],[Qb,Qd,VU,Qc,Ql],[Qb,Qd,ZY,Qa,Qc],[Qb,Qd,JM,Ql,Jv],[Qb,Qd,Yb,Qc,Jv],[Qb,Qd,Yb,QB,Ql],[Qb,Qd,Qa,V9,Qc],[Qb,Qd,Qa,KZ,Jv],[Qb,Qd,Qa,ZZ,Qc],[Qb,Qd,Qa,Qc,Ya],[Qb,Qd,Qa,Qc,Z0],[Qb,Qd,Qa,KH,QB],[Qb,Qd,Qa,KH,Z0],[Qb,Qd,KG,QG,Qc],[Qb,Qd,KG,ZZ,Qc],[Qb,Qd,KZ,QG,Ql],[Qb,Qd,Ku,Ql],[Qb,KY,Qa,Qc,QB],[Qb,KX,Qa,QG,Qc],[ZQ,Qd,Qa,Qc,QB],[V8,Qd,Qa,Qc,QB],[ZU,Qd,Qa,QG,Qc],[ZO,Qd,Qa,QG,Qc],[V7,Qd,Qa,QG,Qc],[ZV,Qd,Qa,Qc,QB],[Qd,KY,GP,Qa,Qc],[Qd,KX,GQ,Qa,Qc],[Qd,Kp,Qq,Qc,Ql],[Qd,Z1,Qq,Qa,Qc],[Qd,Z1,Qa,Qc],[Qd,GR,Qa,Qc],[Qd,Kq,Qq,Qa,Ql],[Qd,Z2,Qq,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_4_1 : LevelN true c15_T 4 c15_d_4_1 := levelStep_fast (nl := 27) (nx := c15_x_3) (decHints c15_P 82 [8949419664371352368,198259249470374370,12768790173665919758,11664511032597613769,12322143253907880587,5411287226962217905,1856011912074095298,619]) c15_cfg c15_l_3 c15_n_3 rfl (by decide +kernel)
def c15_d_4_2 : List (List Nat) := [[Qd,Z2,Qa,Qc],[Qd,GS,Qa,Qc],[Qd,ZY,Qq,Qa,Qc],[Qd,Qq,JM,Ql],[Qd,Qq,Qa,V9,Qc],[Qd,Qq,Qa,GT,Qc],[Qd,Qq,Qa,Qc,Ya],[Qd,Qq,Qa,Qc,GU],[Qq,Qa,Ku,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_4_2 : LevelN true c15_T 4 c15_d_4_2 := levelStep_fast (nl := 27) (nx := c15_x_3) (decHints c15_P 36 [11592318222038212157,2048018254829457328,18090975177944902828,17]) c15_cfg c15_l_3 c15_n_3 rfl (by decide +kernel)
def c15_d_4 : List (List Nat) := ((c15_d_4_0 ++ c15_d_4_1) ++ c15_d_4_2)
theorem c15_l_4 : LevelN true c15_T 4 c15_d_4 := (LevelN_append (LevelN_append c15_l_4_0 c15_l_4_1) c15_l_4_2)
def c15_x_4 := toC16 c15_d_4
set_option maxRecDepth 32768 in
theorem c15_n_4 : 89 = c15_d_4.length := by decide +kernel
def c15_d_5_0 : List (List Nat) := [[ZS,Qb,Qd,Qa,Qc,QB],[J5,Qd,Qq,Qa,Qc],[JQ,Qb,Qd,Qa,Qc],[JQ,Qd,Qq,Qa,Qc],[QO,Qb,Qd,Qa,Qc,QB],[QO,Qb,Qd,QG,Qc],[QO,Qd,Qq,Qa,Qc],[Jl,Qb,Qd,Qa,QG,Qc],[Jl,Qb,Qd,Qa,Qc],[ZT,Qb,Qd,Qa,QG,Qc],[Kh,Qd,Qq,Qa,Qc],[JP,Qb,Qd,Qa,Qc],[JP,Qd,Qq,Qa,Qc],[Jc,Qb,Qd,Qa,QG,Qc],[Jc,Qb,Qd,Qa,QB],[Jc,Qd,Qq,Qa,Qc],[Jq,Qb,Qd,Qa,Qc],[Jq,Qb,Qd,Qa,Qc,QB],[JD,Qd,Qa,Qc,Ql],[JD,Qq,Qa,Qc],[Ji,Qb,Qd,Qc,Ql],[JJ,Qb,Qd,Qa,Ql],[QQ,Qb,Qd,Qa,Qc],[QQ,Qb,Qd,Qa,Qc,Ql],[JY,Qb,Qd,Qa,Qc,QB],[ZG,Qb,Qd,Qa,QG,Qc],[Vt,Qb,Qd,Qa,QG,Qc],[Vo,Qb,Qd,Qa,Qc,QB],[JK,Qb,Qd,Qa,Qc,Ql],[J4,Qd,Qq,Qa,Qc],[Zu,Qd,Qa,Qc],[GV,Qb,Qd,Qc],[Ko,Qd,Qq,Qa,Qc],[Zv,Qd,Qa,Qc],[Qb,GW,Qd,Qa],[Qb,Qd,V4,Qa,Qc],[Qb,Qd,KY,Qa,Qc],[Qb,Qd,V5,Qa,Qc],[Qb,Qd,KX,Qa,Qc],[Qb,Qd,Z3,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_5_0 : LevelN true c15_T 5 c15_d_5_0 := levelStep_fast (nl := 89) (nx := c15_x_4) (decHints c15_P 519 [65307349703529247,16288958070491524610,1228955187183369745,17298641186521095698,2389080991837727586,16581766544036146190,16169682500159818752,17811456021938200849,1009862285784572034,13865434729446130161,5670100516672900651,369115242105121638,1216535841861616860,1307134736906387518,10121597035004278303,84322582391692912,1097888927943100272,1014929558289570821,1289436997518693395,2162883612455800353,1019817998516203861,5768641545537380381,1261558505460060085,6793082179714579865,9086540223719805408,16429206623782821952,4940995256578547201,1031254092188607505,11332337898708009189,1117169591262661332,2237673412209102793,2292629972362985514,1009053852056496927,16216934552894833153,1288185745130786819,2309814093330768030,15200176580972122848,16150539468791487712,4469966530945244693,6918058021600887009,1289803409455640582,4469667463480501825,1536819416846565601,6071228177094721777,3315249521891533102,110558801410]) c15_cfg c15_l_4 c15_n_4 rfl (by decide +kernel)
def c15_d_5_1 : List (List Nat) := [[Qb,Qd,GX,Qa,Qc],[Qb,Qd,ZA,Qa,Qc],[Qb,Qd,ZB,Qa,Qc],[Qb,Qd,Qq,Qa,Qc,Ql],[Qb,Qd,JM,Ql],[Qb,Qd,Yb,Qa,Qc,QB],[Qb,Qd,Qa,Vm,Qc],[Qb,Qd,Qa,KG,Qc],[Qb,Qd,Qa,Jj,Qc,QB],[Qb,Qd,Qa,KZ,QG,Qc],[Qb,Qd,Qa,Ku,Qc],[Qb,Qd,Qa,QG,ZH,Qc],[Qb,Qd,Qa,QG,Qc,KF],[Qb,Qd,Qa,QG,Qc,Ql],[Qb,Qd,Qa,QG,Qc,Jv],[Qb,Qd,Qa,Qc,Vi],[Qb,Qd,Qa,Qc,KH],[Qb,Qd,Qa,Qc,QB,ZJ],[Qb,Qd,Qa,Qc,QB,Ql],[Qb,Qd,Qa,Qc,QB,Jv],[Qb,Qd,Qa,Qc,Ql],[Qb,Qd,Qa,Qc,Ql,GY],[Qb,Qd,Qa,Qc,Ql,Jv],[Qb,Qd,Qa,Qc,Jv],[Qb,Qd,Qa,KH],[Qb,Qd,Qa,QB,Ql],[Qb,Qd,KG,Qc],[Qb,Qd,QG,Qc,Ql],[V8,Qd,Qa,Qc],[V7,Qd,Qa,Qc],[Qd,Kp,Qq,Qa,Qc],[Qd,Kq,Qq,Qa,Qc],[Qd,Qq,JM,Qa,Qc],[Qd,Qq,Qa,Qc,Ql]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_5_1 : LevelN true c15_T 5 c15_d_5_1 := levelStep_fast (nl := 89) (nx := c15_x_4) (decHints c15_P 404 [351598397223735841,805582147330018301,1288048185630187531,16225908370184346446,1228921814701379585,14634658580488265952,14847540099351784479,17296654559130738701,16232115514064823761,922914530388950595,2376496037547163603,2274619212781544992,16216638586804373918,81657091302294019,17698324381569124819,6774509219506154273,17434521785772908050,14992955062740981728,4928887361947845638,4536661754922464,5023446594616295698,3366137667562512398,85336408631140382,1089379689360868382,8515819831037705,3674024906579644642,9292021411206193612,2440970669366776095,2368912168538201602,6777953676083978526,3386955412374826507,12700986243015385358,140438563381252833,2167690545947328738,16150769319307779849,15841381032286687248,12827363092400456440,966586732578]) c15_cfg c15_l_4 c15_n_4 rfl (by decide +kernel)
def c15_d_5 : List (List Nat) := (c15_d_5_0 ++ c15_d_5_1)
theorem c15_l_5 : LevelN true c15_T 5 c15_d_5 := (LevelN_append c15_l_5_0 c15_l_5_1)
def c15_x_5 := toC16 c15_d_5
set_option maxRecDepth 32768 in
theorem c15_n_5 : 74 = c15_d_5.length := by decide +kernel
def c15_d_6 : List (List Nat) := [[J5,Qb,Qd,Qa,Qc],[QO,Qb,Qd,Qa,Qc],[Kh,Qb,Qd,Qa,Qc],[Jc,Qb,Qd,Qa,Qc],[JD,Qb,Qd,Qa,Qc],[JD,Qd,Qa,Qc],[Ji,Qb,Qd,Qa,Qc],[JJ,Qb,Qd,Qa,Qc],[JY,Qb,Qd,Qa,Qc],[Vt,Qb,Qd,Qa,Qc],[J4,Qb,Qd,Qa,Qc],[Ko,Qb,Qd,Qa,Qc],[Qb,Qd,Qq,Qa,Qc],[Qb,Qd,JM,Qa,Qc],[Qb,Qd,Qa,Jj,Qc],[Qb,Qd,Qa,QG,Qc],[Qb,Qd,Qa,Qc,KF],[Qb,Qd,Qa,Qc,QB],[Qb,Qd,Qa,Qc,Ql],[Qd,Qq,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_6 : LevelN true c15_T 6 c15_d_6 := levelStep_fast (nl := 74) (nx := c15_x_5) (decHints c15_P 520 [1015526741517726688,279537642826490155,1084808061413236590,16175523505310469642,2161975673786076348,5626086860061209825,18221878558002176363,1016072857646719313,867753659954286867,16155503703685271813,3321651076871187992,1014119400239662563,16149406749290137059,4484142936716349392,2237747497019673600,1246993389160762906,16189664408972824883,2238817112740388912,2023207096635417119,1017747412179030335,2234314494901689875,495714946515082765,3522255795066650619,16234916874210382816,16154659807509421569,3320243838745775639,4085612808295551456,139860538208800814,22008787051393250,2471084355676913890,17316307242334619856,76807750891352544,5621316972473883601,16153870076354822626,3390997230848573987,3328436102297165056,14749391313129320928,5493314080400851440,17320299781071970529,2729495992906039040,1279410358128402718,3321373006064966974,211864872768232653,1120585205707455245,76807553007533068,4679291415042388193,5314614577358177373,1155106299777454580,16396255003643281597,17481610492944470261,24557391792]) c15_cfg c15_l_5 c15_n_5 rfl (by decide +kernel)
def c15_x_6 := toC16 c15_d_6
set_option maxRecDepth 32768 in
theorem c15_n_6 : 20 = c15_d_6.length := by decide +kernel
def c15_d_7 : List (List Nat) := [[Qb,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_7 : LevelN true c15_T 7 c15_d_7 := levelStep_fast (nl := 20) (nx := c15_x_6) (decHints c15_P 26 [5452569682453773747,8878199380434967612,43676708048221891]) c15_cfg c15_l_6 c15_n_6 rfl (by decide +kernel)
def c15_x_7 := toC16 c15_d_7
set_option maxRecDepth 32768 in
theorem c15_n_7 : 1 = c15_d_7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c15_L : LowN true c15_R c15_T 8 := lowSearch c15_B c15_l_7 (by decide +kernel)

def c9_T : Nat := 1386639683714176370
def c9_R : List Nat := [0,1,2,3,4]
def c9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem c9_B : baseOK c9_T c9_R c9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c9_s_0 : SliceProp true c9_R c9_T (1085102592571150095,8,[0,1,3,4],false) := mkSlice (w := 0) c9_B c10_B c10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_1 : SliceProp true c9_R c9_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) c9_B c13_B c13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_2 : SliceProp true c9_R c9_T (18446462603027742720,8,[0,1,2,3],false) := mkSlice (w := 16) c9_B c15_B c15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_3 : SliceProp true c9_R c9_T (289360691352306692,3,[3,4],false) := mkSlice (w := 2) c9_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_4 : SliceProp true c9_R c9_T (3689292520605548544,5,[0,2,3],false) := mkSlice (w := 16) c9_B c16_B c16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_5 : SliceProp true c9_R c9_T (361695345157406720,3,[1,3],false) := mkSlice (w := 16) c9_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_6 : SliceProp true c9_R c9_T (19140590478557252,3,[2,4],false) := mkSlice (w := 2) c9_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_7 : SliceProp true c9_R c9_T (23925373025976320,3,[1,2],false) := mkSlice (w := 16) c9_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_8 : SliceProp true c9_R c9_T (723401728380766730,4,[1,3,4],true) := mkSlice (w := 1) c9_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_9 : SliceProp true c9_R c9_T (12297641735351828480,4,[1,2,3],true) := mkSlice (w := 17) c9_B c17_B c17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c9_s_10 : SliceProp true c9_R c9_T (3311419785987,3,[0,3],false) := mkSlice (w := 0) c9_B c3_B c3_L (by decide +kernel)
def c9_Z : List SliceD := [(1085102592571150095,8,[0,1,3,4],false),(71777214294589695,7,[0,1,2,4],false),(18446462603027742720,8,[0,1,2,3],false),(289360691352306692,3,[3,4],false),(3689292520605548544,5,[0,2,3],false),(361695345157406720,3,[1,3],false),(19140590478557252,3,[2,4],false),(23925373025976320,3,[1,2],false),(723401728380766730,4,[1,3,4],true),(12297641735351828480,4,[1,2,3],true),(3311419785987,3,[0,3],false)]
theorem c9_Z_ok : ∀ s ∈ c9_Z, SliceProp true c9_R c9_T s := by
  intro s hs
  unfold c9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_10
  exact absurd hs (by simp)
def c9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(2,0,2)]),(2,[(2,0,3)]),(5,[]),(0,[(2,1,2)]),(6,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(2,[(2,0,1)]),(7,[]),(0,[(3,0,1)]),(0,[(0,0,1)]),(2,[(1,0,1)]),(1,[(1,0,1)]),(8,[]),(0,[(1,0,2)]),(2,[(1,0,3)]),(2,[(1,1,3)]),(0,[(1,1,2)]),(2,[(2,0,1),(3,3,4)]),(2,[(1,0,3),(2,0,3)]),(0,[(1,0,1),(3,2,4)]),(2,[(1,0,1),(3,3,4)]),(0,[(1,0,1),(2,0,1)]),(9,[]),(2,[(2,0,3),(1,1,4)]),(10,[]),(0,[(1,0,1),(0,3,4)]),(0,[(2,0,1),(1,2,4)]),(0,[(0,0,1),(1,2,4)]),(1,[(0,1,3)]),(0,[(1,1,2),(0,3,4)]),(2,[(1,0,1),(1,3,4)])]
def c9_t : Tabs := (c9_C.map (mkCut true c9_Z),[],[[]],[1,4,5,6,8,10,12,14,17,18,19,20,21,24,25,28],[0,2,3,7,9,11,13,15,16,22,23,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem c9_tp : TabsP true c9_R c9_T c9_t := mkTabsP (cutsGood c9_Z_ok (by decide +kernel)) (by decide +kernel)
def c9_PM : List Nat := [2,16,32,64,256,1024,4096,16384,131072,262144,524288,1048576,2097152,16777216,33554432,268435456]
def c9_QM : List Nat := [1,4,8,128,512,2048,8192,32768,65536,4194304,8388608,67108864,134217728,536870912,1073741824,2147483648]
def c9_C16 := toC16 c9_t.cuts
def c9_K16 := toC16 (c9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c9_cfg : DagCfg true c9_R c9_T c9_E c9_t 38 38 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) c9_PM c9_QM c9_C16 c9_K16 := mkDagCfg c9_B c9_tp (by decide +kernel)
def c9_P : List (List Nat) := [[9,3,4,7,14,29,31,1,19,22,17,13,20,5,10,11],[23,0,8,34,26,15,16,6,21,2,33,35,27,39,38,30],[36,42,25,28,24,40,41,44,32,43,37,45,57,12,18,49],[48,46,52,53,54,50,51,47,56,55]]
def c9_d_6 : List (List Nat) := [[JD,Qb,Vp,Qa,Qc],[Gm,Qb,Qa,Qc,Qe],[J6,Qb,Vp,Qa,Qc],[Qb,Qd,Qa,Qc,QY,Gn],[Qb,Qd,Qa,Qc,Zl],[Qb,Qd,Qa,Qc,Go],[Qb,Qd,Gp,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c9_l_6 : LevelN true c9_T 6 c9_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints c9_P 26 [18316544171701067489,16167384890177349137,1368532092175933775,1507]) c9_cfg (LevelN_nil true c9_T 5) rfl rfl (by decide +kernel)
def c9_x_6 := toC16 c9_d_6
set_option maxRecDepth 32768 in
theorem c9_n_6 : 7 = c9_d_6.length := by decide +kernel
def c9_d_7 : List (List Nat) := [[Zn,Qb,Qd,Qa,Qc,Qe],[J5,Qb,Qd,Qa,KF,Qe],[JQ,Qb,Qd,Qa,Qc,Qe],[JD,Vq,Qb,Qa,Qc,Qe],[JD,Qb,Qq,Qa,Qc,Qe],[ZI,Qb,Qd,Qa,Qc,Qe],[Vo,Qb,Qd,Qa,Qc,Qe],[J6,Qb,Qq,Qa,Qc,Qe],[Zw,Qb,Qd,Qa,Qc,Qe],[Jp,Qb,Qd,Qa,Qc,Qe],[Qb,Gq,Qd,Qa,Qc,Qe],[Qb,Qd,V4,Qa,Qc,Qe],[Qb,Qd,Vp,Qq,Qa,Qc],[Qb,Qd,Vp,Qa,Qc],[Qb,Qd,Qa,Qc,ZF,Qe],[Qb,Qd,Qa,Qc,Gr,Qe],[Qb,Qd,Qa,Qc,V0,Qe],[Qb,Qd,Qa,Qc,QY],[Qb,Qd,Qa,Qc,QY,QB],[Qb,Qd,Qa,Qc,ZJ,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c9_l_7 : LevelN true c9_T 7 c9_d_7 := levelStep_fast (nl := 7) (nx := c9_x_6) (decHints c9_P 231 [16845121130235480289,18318923660812272433,16185427711475219463,1144000188021795262,3503765516009728433,14866452606599565566,18323423970495489340,6773466486977126413,16244009347409909989,16370068708585771714,16460111348536053775,2082033088319438375,3354020646672588958,2297502143677866464,14258499851386904192,1225821714865067236,16167384885347410236,209451055279246025,13836838053173716510,5111508491462115565,9214365929109971422,6777934906263293505,1036637996231410144,1049672827777338972,2449413811761864673,263620360164832]) c9_cfg c9_l_6 c9_n_6 rfl (by decide +kernel)
def c9_x_7 := toC16 c9_d_7
set_option maxRecDepth 32768 in
theorem c9_n_7 : 20 = c9_d_7.length := by decide +kernel
def c9_d_8 : List (List Nat) := [[J5,Qb,Qd,Qa,Qc,Qe],[Q6,Qb,Qd,Qa,Qc,Qe],[JD,Qb,Qd,Qa,Qc,Qe],[Vq,Qb,Qd,Qa,Qc,Qe],[J6,Qb,Qd,Qa,Qc,Qe],[Qb,Qd,Qq,Qa,Qc,Qe],[Qb,Qd,Qa,Qc,KF,Qe],[Qb,Qd,Qa,Qc,QB,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c9_l_8 : LevelN true c9_T 8 c9_d_8 := levelStep_fast (nl := 20) (nx := c9_x_7) (decHints c9_P 264 [16335140519368855783,3204150700342193269,2218900711573172455,15051695219905363499,8907600140747619878,6808103601846804510,3255361782871233762,13916789201748887504,1288226186523229206,16192099496500518942,15051644217642431009,16153869515009494568,4477901714345414177,7937328441024720571,13528290893111681549,1288617462116573790,2168136535896088622,15077274602434339296,13108498206922157057,13972152324208895459,157065105868336754,9070726759166517277,2163664468517483207,1218519193960435917,18328311909178271518,6818126429877756416]) c9_cfg c9_l_7 c9_n_7 rfl (by decide +kernel)
def c9_x_8 := toC16 c9_d_8
set_option maxRecDepth 32768 in
theorem c9_n_8 : 8 = c9_d_8.length := by decide +kernel
def c9_d_9 : List (List Nat) := [[Qb,Qd,Qa,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c9_l_9 : LevelN true c9_T 9 c9_d_9 := levelStep_fast (nl := 8) (nx := c9_x_8) (decHints c9_P 24 [14755796152178502764,8268845441498409843,33996250226411]) c9_cfg c9_l_8 c9_n_8 rfl (by decide +kernel)
def c9_x_9 := toC16 c9_d_9
set_option maxRecDepth 32768 in
theorem c9_n_9 : 1 = c9_d_9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c9_L : LowN true c9_R c9_T 10 := lowSearch c9_B c9_l_9 (by decide +kernel)

def c18_T : Nat := 4468201959656144386
def c18_R : List Nat := [0,1,2,3]
def c18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem c18_B : baseOK c18_T c18_R c18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c18_s_0 : SliceProp true c18_R c18_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) c18_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c18_s_1 : SliceProp true c18_R c18_T (6124988953138320640,3,[1,2],false) := mkSlice (w := 8) c18_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c18_s_2 : SliceProp true c18_R c18_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) c18_B c11_B c11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c18_s_3 : SliceProp true c18_R c18_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) c18_B c11_B c11_L (by decide +kernel)
def c18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(6124988953138320640,3,[1,2],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem c18_Z_ok : ∀ s ∈ c18_Z, SliceProp true c18_R c18_T s := by
  intro s hs
  unfold c18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c18_s_3
  exact absurd hs (by simp)
def c18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def c18_t : Tabs := (c18_C.map (mkCut true c18_Z),[],[[]],[1,9,10,11,12,13],[0,2,3,4,5,6,7,8,14,15])
set_option maxHeartbeats 0 in
theorem c18_tp : TabsP true c18_R c18_T c18_t := mkTabsP (cutsGood c18_Z_ok (by decide +kernel)) (by decide +kernel)
def c18_PM : List Nat := [2,512,1024,2048,4096,8192]
def c18_QM : List Nat := [1,4,8,16,32,64,128,256,16384,32768]
def c18_C16 := toC16 c18_t.cuts
def c18_K16 := toC16 (c18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c18_cfg : DagCfg true c18_R c18_T c18_E c18_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 c18_PM c18_QM c18_C16 c18_K16 := mkDagCfg c18_B c18_tp (by decide +kernel)
def c18_P : List (List Nat) := [[1,0,2,4,3]]
def c18_d_3 : List (List Nat) := [[Qb,Qd,Qa,KZ]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c18_l_3 : LevelN true c18_T 3 c18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c18_P 0 []) c18_cfg (LevelN_nil true c18_T 2) rfl rfl (by decide +kernel)
def c18_x_3 := toC16 c18_d_3
set_option maxRecDepth 32768 in
theorem c18_n_3 : 1 = c18_d_3.length := by decide +kernel
def c18_d_4 : List (List Nat) := [[Qb,Qd,Qa,QG,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c18_l_4 : LevelN true c18_T 4 c18_d_4 := levelStep_fast (nl := 1) (nx := c18_x_3) (decHints c18_P 5 [12801]) c18_cfg c18_l_3 c18_n_3 rfl (by decide +kernel)
def c18_x_4 := toC16 c18_d_4
set_option maxRecDepth 32768 in
theorem c18_n_4 : 1 = c18_d_4.length := by decide +kernel
def c18_d_5 : List (List Nat) := [[Qb,Qd,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c18_l_5 : LevelN true c18_T 5 c18_d_5 := levelStep_fast (nl := 1) (nx := c18_x_4) (decHints c18_P 14 [298121445603410401,94]) c18_cfg c18_l_4 c18_n_4 rfl (by decide +kernel)
def c18_x_5 := toC16 c18_d_5
set_option maxRecDepth 32768 in
theorem c18_n_5 : 1 = c18_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c18_L : LowN true c18_R c18_T 6 := lowSearch c18_B c18_l_5 (by decide +kernel)

def c0_T : Nat := 76297285391163146
def c0_R : List Nat := [0,1,2,3,4,5]
def c0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8),(4,0,16),(5,4,36)]
set_option maxHeartbeats 0 in
theorem c0_B : baseOK c0_T c0_R c0_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c0_s_0 : SliceProp true c0_R c0_T (6148914691236517205,10,[1,2,3,4,5],false) := mkSlice (w := 0) c0_B c1_B c1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_1 : SliceProp true c0_R c0_T (3689348814741910323,10,[0,2,3,4,5],false) := mkSlice (w := 0) c0_B c9_B c9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_2 : SliceProp true c0_R c0_T (14355442858917939,8,[0,2,4,5],false) := mkSlice (w := 0) c0_B c10_B c10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_3 : SliceProp true c0_R c0_T (3689348813882916864,8,[0,2,3,4],false) := mkSlice (w := 32) c0_B c15_B c15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_4 : SliceProp true c0_R c0_T (56294136361779,7,[0,2,3,5],false) := mkSlice (w := 0) c0_B c13_B c13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_5 : SliceProp true c0_R c0_T (217020518463700992,5,[0,3,4],false) := mkSlice (w := 32) c0_B c16_B c16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_6 : SliceProp true c0_R c0_T (4919131751843889152,6,[2,3,4],false) := mkSlice (w := 34) c0_B c2_B c2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_7 : SliceProp true c0_R c0_T (4503668347895824,3,[4,5],false) := mkSlice (w := 4) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_8 : SliceProp true c0_R c0_T (196611,3,[0,4],false) := mkSlice (w := 0) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_9 : SliceProp true c0_R c0_T (23925373025976320,3,[1,2,5],true) := mkSlice (w := 16) c0_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_10 : SliceProp true c0_R c0_T (4785147618525184,3,[2,4],false) := mkSlice (w := 32) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_11 : SliceProp true c0_R c0_T (17660905525264,3,[3,5],false) := mkSlice (w := 4) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_12 : SliceProp true c0_R c0_T (18764712116224,3,[2,3],false) := mkSlice (w := 32) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_13 : SliceProp true c0_R c0_T (13107,3,[0,2,3],false) := mkSlice (w := 0) c0_B c14_B c14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_14 : SliceProp true c0_R c0_T (219043332147,3,[0,2,5],false) := mkSlice (w := 0) c0_B c11_B c11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_15 : SliceProp true c0_R c0_T (289360691284934656,3,[3,4],false) := mkSlice (w := 34) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_16 : SliceProp true c0_R c0_T (6124988953138320640,4,[1,2,4,5],true) := mkSlice (w := 8) c0_B c7_B c7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_17 : SliceProp true c0_R c0_T (876173328588,3,[0,2,5],false) := mkSlice (w := 2) c0_B c11_B c11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_18 : SliceProp true c0_R c0_T (14355223815585792,3,[0,2,5],true) := mkSlice (w := 16) c0_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_19 : SliceProp true c0_R c0_T (75058848464896,3,[2,3],false) := mkSlice (w := 34) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_20 : SliceProp true c0_R c0_T (19140590474100736,3,[2,4],false) := mkSlice (w := 34) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_21 : SliceProp true c0_R c0_T (3674993371882992384,4,[0,2,4,5],true) := mkSlice (w := 8) c0_B c7_B c7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_22 : SliceProp true c0_R c0_T (9570295239278626,4,[2,4,5],true) := mkSlice (w := 1) c0_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_23 : SliceProp true c0_R c0_T (2459565875921944576,4,[2,3,4],true) := mkSlice (w := 33) c0_B c17_B c17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_24 : SliceProp true c0_R c0_T (57421771435671756,6,[0,2,4,5],false) := mkSlice (w := 2) c0_B c18_B c18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_25 : SliceProp true c0_R c0_T (9838263503687778304,4,[2,3,4],true) := mkSlice (w := 35) c0_B c17_B c17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_26 : SliceProp true c0_R c0_T (38281180957114504,4,[2,4,5],true) := mkSlice (w := 3) c0_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_27 : SliceProp true c0_R c0_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) c0_B c8_B c8_L (by decide +kernel)
def c0_Z : List SliceD := [(6148914691236517205,10,[1,2,3,4,5],false),(3689348814741910323,10,[0,2,3,4,5],false),(14355442858917939,8,[0,2,4,5],false),(3689348813882916864,8,[0,2,3,4],false),(56294136361779,7,[0,2,3,5],false),(217020518463700992,5,[0,3,4],false),(4919131751843889152,6,[2,3,4],false),(4503668347895824,3,[4,5],false),(196611,3,[0,4],false),(23925373025976320,3,[1,2,5],true),(4785147618525184,3,[2,4],false),(17660905525264,3,[3,5],false),(18764712116224,3,[2,3],false),(13107,3,[0,2,3],false),(219043332147,3,[0,2,5],false),(289360691284934656,3,[3,4],false),(6124988953138320640,4,[1,2,4,5],true),(876173328588,3,[0,2,5],false),(14355223815585792,3,[0,2,5],true),(75058848464896,3,[2,3],false),(19140590474100736,3,[2,4],false),(3674993371882992384,4,[0,2,4,5],true),(9570295239278626,4,[2,4,5],true),(2459565875921944576,4,[2,3,4],true),(57421771435671756,6,[0,2,4,5],false),(9838263503687778304,4,[2,3,4],true),(38281180957114504,4,[2,4,5],true),(84215045,3,[1,3,4],false)]
theorem c0_Z_ok : ∀ s ∈ c0_Z, SliceProp true c0_R c0_T s := by
  intro s hs
  unfold c0_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_27
  exact absurd hs (by simp)
def c0_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,1,3)]),(1,[(2,1,3)]),(4,[]),(2,[(2,1,2)]),(5,[]),(0,[(1,1,3)]),(3,[(2,1,3)]),(0,[(3,3,4)]),(2,[(3,2,3)]),(0,[(2,1,2)]),(3,[(2,1,2)]),(0,[(3,2,3)]),(3,[(3,2,3)]),(0,[(3,2,4)]),(0,[(3,1,3)]),(3,[(3,1,3)]),(2,[(3,1,2)]),(0,[(3,1,4)]),(2,[(3,1,3)]),(0,[(0,1,3)]),(3,[(0,1,3)]),(2,[(0,1,2)]),(0,[(0,1,4)]),(2,[(0,1,3)]),(0,[(1,1,2)]),(3,[(1,1,2)]),(0,[(0,3,4)]),(2,[(0,2,3)]),(1,[(1,1,3)]),(2,[(1,1,2)]),(3,[(1,1,3)]),(0,[(1,2,3)]),(3,[(1,2,3)]),(0,[(1,1,3),(0,4,5)]),(0,[(1,1,3),(3,4,5)]),(6,[]),(7,[]),(4,[(2,1,3)]),(2,[(1,1,2),(3,3,4)]),(0,[(1,2,3),(2,1,5)]),(8,[]),(9,[]),(3,[(1,2,3),(2,1,4)]),(4,[(2,1,2)]),(0,[(3,3,4),(3,2,5)]),(3,[(2,2,3)]),(4,[(3,2,3)]),(0,[(3,2,4),(3,3,5)]),(10,[]),(0,[(1,2,3),(2,4,5)]),(2,[(1,2,3)]),(0,[(3,3,4),(3,1,5)]),(4,[(3,1,3)]),(11,[]),(2,[(1,1,2),(2,3,4)]),(0,[(3,3,4),(0,1,5)]),(4,[(0,1,3)]),(0,[(2,1,3),(3,3,4)]),(0,[(2,1,3),(3,2,4)]),(0,[(2,1,3),(3,1,3)]),(0,[(2,1,3),(3,1,4)]),(0,[(2,1,3),(0,1,4)]),(0,[(2,1,3),(1,2,3)]),(3,[(2,1,3),(1,2,3)]),(0,[(1,1,3),(2,1,3)]),(0,[(0,3,4),(2,1,5)]),(4,[(1,1,2)]),(0,[(1,1,2),(3,3,5)]),(3,[(1,1,2),(3,3,4)]),(0,[(2,1,2),(3,3,4)]),(12,[]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,3),(3,3,4)]),(2,[(1,1,2),(3,2,3)]),(0,[(1,2,3),(3,3,4)]),(3,[(1,1,2),(2,3,4)]),(0,[(3,2,4),(3,1,5)]),(3,[(3,1,2)]),(2,[(1,1,3)]),(0,[(3,2,4),(0,1,5)]),(0,[(2,1,2),(0,3,4)]),(0,[(1,1,2),(2,1,2)]),(0,[(3,2,4),(0,3,5)]),(0,[(0,1,4),(3,2,3)]),(0,[(1,1,3),(3,2,3)]),(3,[(1,1,3),(3,2,3)]),(3,[(1,1,3),(3,2,4)]),(0,[(1,1,3),(3,2,5)]),(0,[(3,1,3),(3,2,4)]),(2,[(2,1,3)]),(3,[(0,1,2)]),(0,[(0,1,3),(3,2,4)]),(0,[(0,1,4),(3,2,4)]),(3,[(0,2,3)]),(2,[(2,2,3)]),(13,[]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,3),(3,2,4)]),(0,[(3,1,3),(0,1,4)]),(0,[(3,1,3),(1,2,3)]),(3,[(3,1,3),(1,2,3)]),(0,[(0,1,4),(2,3,5)]),(2,[(0,1,3),(2,2,4)]),(0,[(1,2,3),(3,1,5)]),(4,[(3,1,2)]),(14,[]),(3,[(1,2,3),(3,1,4)]),(0,[(0,1,4),(3,1,4)]),(0,[(3,1,4),(1,2,3)]),(5,[(1,1,2)]),(0,[(1,1,3),(3,1,4)]),(0,[(0,1,3),(2,4,5)]),(0,[(1,1,3),(3,0,5)]),(6,[(1,0,2)]),(0,[(1,2,3),(3,0,5)]),(6,[(1,1,2)]),(0,[(3,2,4),(2,1,5)]),(0,[(3,2,3),(2,1,5)]),(0,[(0,1,3),(1,1,3)]),(0,[(3,3,4),(2,1,5)]),(0,[(1,2,3),(0,1,5)]),(3,[(1,2,3),(0,1,4)]),(4,[(0,1,2)]),(0,[(0,1,4),(1,2,5)]),(0,[(1,1,2),(0,1,4)]),(0,[(0,1,4),(0,3,4)]),(0,[(0,1,4),(1,3,5)]),(2,[(0,1,3),(1,2,4)]),(0,[(1,1,3),(0,1,4)]),(2,[(1,1,2),(0,1,3)]),(0,[(0,1,4),(1,2,3)]),(0,[(3,1,3),(2,4,5)]),(2,[(3,1,2),(2,3,4)]),(0,[(3,3,4),(1,1,5)]),(2,[(3,2,3),(1,1,4)]),(0,[(3,2,3),(1,1,5)]),(3,[(3,2,3),(1,1,4)]),(0,[(3,2,4),(1,1,5)]),(0,[(2,1,3),(1,2,5)]),(0,[(3,2,3),(2,4,5)]),(0,[(3,3,4),(1,2,5)]),(0,[(3,1,3),(1,2,5)]),(3,[(3,1,3),(1,2,4)]),(0,[(2,1,2),(2,4,5)]),(0,[(3,1,4),(1,2,5)]),(0,[(0,1,3),(1,2,5)]),(0,[(1,1,2),(0,4,5)]),(3,[(1,1,2),(1,3,4)]),(0,[(2,1,2),(1,3,5)]),(0,[(3,2,4),(1,3,5)]),(0,[(2,1,3),(2,4,5)]),(0,[(3,1,4),(1,3,5)]),(2,[(3,1,3),(1,2,4)]),(1,[(1,1,3),(0,4,5)]),(2,[(1,1,2),(0,3,4)]),(0,[(0,3,4),(1,1,5)]),(2,[(0,2,3),(1,1,4)]),(0,[(1,1,3),(1,2,3)]),(3,[(1,1,3),(1,2,3)]),(0,[(1,2,3),(0,4,5)]),(4,[(0,2,3)]),(0,[(0,3,4),(1,2,5)]),(0,[(1,2,3),(1,1,5)]),(3,[(1,2,3),(1,1,4)]),(0,[(1,1,2),(1,2,3)]),(3,[(1,1,2),(1,2,3)]),(3,[(1,0,1)]),(2,[(0,1,3),(1,0,4)]),(15,[]),(5,[(3,1,2)]),(2,[(0,1,2),(1,1,2)]),(16,[]),(2,[(2,1,2),(3,1,2)]),(17,[]),(0,[(1,2,3),(2,1,5),(3,1,5)]),(18,[]),(2,[(1,1,2),(2,1,2)]),(2,[(2,1,2),(1,0,4)]),(0,[(1,2,3),(0,4,5),(2,1,6)]),(4,[(0,2,3),(2,1,4)]),(0,[(3,1,3),(1,2,3),(2,4,6)]),(2,[(3,1,2),(1,2,3)]),(0,[(1,2,3),(3,1,5),(2,4,5)]),(19,[]),(20,[]),(2,[(0,2,3),(1,2,3)]),(0,[(1,2,3),(0,4,5),(2,4,5)]),(2,[(1,2,3),(3,2,3)]),(3,[(1,2,3),(2,2,3)]),(2,[(2,1,3),(1,2,4)]),(3,[(1,2,3),(3,2,3)]),(21,[]),(0,[(1,1,3),(0,4,5),(3,3,6)]),(2,[(2,1,2),(0,3,4)]),(6,[(2,0,2)]),(4,[(0,1,3),(3,2,3)]),(0,[(2,1,3),(0,1,4),(3,2,4)]),(0,[(2,1,3),(1,2,3),(3,2,4)]),(2,[(0,1,2),(2,1,2)]),(0,[(2,1,3),(0,1,4),(1,2,3)]),(0,[(1,1,3),(2,1,3),(0,4,5)]),(3,[(1,0,1),(3,3,4)]),(22,[]),(4,[(0,1,3),(1,0,4)]),(0,[(1,1,2),(3,3,4),(0,5,6)]),(0,[(0,1,4),(1,2,5),(3,3,6)]),(0,[(1,2,3),(1,1,5),(3,3,6)]),(2,[(3,1,2),(3,2,3)]),(0,[(1,1,3),(3,3,4),(0,4,5)]),(0,[(1,2,3),(3,3,4),(0,4,5)]),(4,[(0,1,3),(1,2,4)]),(3,[(1,1,2),(2,2,3)]),(6,[(1,0,1)]),(0,[(0,1,3),(3,2,4),(3,5,6)]),(0,[(0,1,3),(1,2,5),(2,4,6)]),(0,[(1,2,3),(3,2,4),(3,1,6)]),(5,[(0,1,2)]),(6,[(2,0,1)]),(0,[(3,1,3),(3,2,4),(3,5,6)]),(6,[(3,1,2)]),(0,[(0,1,4),(3,2,3),(1,3,5)]),(0,[(1,1,3),(0,1,4),(3,2,3)]),(23,[]),(3,[(1,0,1),(3,2,3)]),(6,[(1,0,2),(3,1,3)]),(0,[(1,1,3),(0,4,5),(3,2,6)]),(0,[(0,1,4),(1,3,5),(3,2,6)]),(4,[(0,1,3),(3,2,4)]),(3,[(1,1,3),(1,2,3),(3,2,4)]),(3,[(1,1,2),(1,3,4),(3,2,5)]),(0,[(1,1,3),(1,2,3),(3,2,5)]),(0,[(3,1,3),(1,2,3),(3,2,4)]),(0,[(0,1,4),(3,2,4),(2,3,5)]),(0,[(1,2,3),(3,1,5),(3,2,4)]),(24,[]),(3,[(0,1,2),(1,2,3)]),(3,[(3,1,2),(1,2,3)]),(0,[(1,2,3),(0,1,5),(3,2,4)]),(2,[(0,1,3),(2,2,3)]),(0,[(0,1,4),(3,2,4),(1,3,5)]),(0,[(0,1,4),(3,2,4),(1,2,5)]),(0,[(0,1,4),(1,2,3),(3,2,4)]),(0,[(1,1,3),(0,1,4),(3,2,4)]),(0,[(3,1,3),(3,2,4),(2,4,5)]),(3,[(0,2,3),(1,2,3)]),(0,[(3,2,4),(3,1,5),(1,3,6)]),(5,[(2,1,2)]),(0,[(3,2,4),(0,1,5),(1,3,6)]),(3,[(1,1,3),(2,2,3)]),(0,[(1,1,3),(3,2,4),(0,4,5)]),(0,[(3,1,3),(3,2,4),(1,2,5)]),(0,[(0,1,3),(3,2,4),(1,2,5)]),(0,[(1,1,3),(1,2,3),(3,2,4)]),(0,[(1,2,3),(3,2,4),(0,4,5)]),(3,[(3,2,3),(1,0,4)]),(25,[]),(3,[(1,0,1),(2,3,4)]),(0,[(3,1,3),(1,2,3),(3,0,6)]),(2,[(0,1,2),(3,1,2)]),(2,[(3,1,2),(0,1,3)]),(0,[(3,1,3),(1,2,3),(0,4,6)]),(2,[(3,1,2),(0,2,3)]),(0,[(0,1,4),(1,2,3),(2,3,5)]),(0,[(0,1,4),(1,2,5),(2,3,5)]),(3,[(1,1,3),(3,1,3)]),(3,[(2,2,3),(1,1,4)]),(0,[(1,2,3),(3,0,5),(3,1,5)]),(6,[(1,1,2),(3,0,3)]),(0,[(1,2,3),(3,1,5),(0,4,5)]),(3,[(1,1,3),(1,2,3),(3,1,5)]),(0,[(1,2,3),(1,1,5),(3,1,5)]),(3,[(1,1,2),(1,3,4),(3,1,5)]),(3,[(1,1,2),(1,2,3),(3,1,5)]),(0,[(0,1,4),(1,2,3),(3,5,6)]),(4,[(0,1,3),(2,2,4)]),(0,[(1,2,3),(0,1,5),(2,4,6)]),(2,[(0,1,2),(2,3,4)]),(0,[(0,1,3),(1,1,3),(3,5,6)]),(0,[(1,1,3),(3,0,5),(0,4,5)]),(0,[(1,2,3),(3,0,5),(0,1,5)]),(0,[(1,2,3),(3,0,5),(1,1,5)]),(6,[(1,0,1),(1,2,3)]),(0,[(1,1,3),(1,2,3),(3,0,6)]),(6,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(1,2,3),(3,0,6)]),(6,[(1,0,1),(1,1,2)]),(3,[(0,1,3),(1,2,3)]),(0,[(0,1,4),(1,2,3),(0,5,6)]),(2,[(0,1,2),(0,3,4)]),(0,[(1,2,3),(0,1,5),(1,2,6)]),(0,[(1,1,3),(1,2,3),(0,1,6)]),(0,[(1,2,3),(0,1,5),(1,1,5)]),(0,[(1,1,2),(1,2,3),(0,1,6)]),(0,[(1,2,3),(2,4,5),(2,1,6)]),(4,[(3,2,3),(2,1,4)]),(0,[(3,1,4),(1,2,3),(3,5,6)]),(2,[(3,1,3),(2,2,4)]),(0,[(0,1,4),(3,2,3),(1,5,6)]),(0,[(0,1,4),(2,3,5),(1,2,6)]),(0,[(0,1,4),(0,3,4),(1,3,5)]),(0,[(1,1,3),(0,1,4),(0,4,5)]),(0,[(0,1,4),(1,3,5),(0,4,6)]),(3,[(1,1,3),(1,2,4)]),(0,[(0,1,4),(1,2,3),(0,4,6)]),(4,[(0,1,3),(0,2,3)]),(0,[(0,1,4),(0,3,4),(1,2,6)]),(0,[(0,1,4),(1,2,3),(1,5,6)]),(0,[(0,1,4),(1,2,3),(1,3,5)]),(0,[(0,1,4),(1,2,3),(1,2,5)]),(0,[(0,1,4),(3,2,3),(1,1,6)]),(0,[(1,1,3),(0,1,4),(1,2,6)]),(0,[(1,1,3),(0,1,4),(1,2,3)]),(0,[(1,2,3),(3,1,5),(2,4,6)]),(0,[(3,2,3),(1,1,5),(0,4,6)]),(3,[(1,1,3),(0,2,4)]),(0,[(2,1,3),(1,2,5),(0,4,6)]),(0,[(2,1,3),(0,4,5),(1,2,6)]),(0,[(0,1,3),(1,2,5),(0,4,6)]),(0,[(3,3,4),(2,1,5),(1,2,6)]),(0,[(1,1,2),(0,4,5),(1,3,6)]),(0,[(0,1,4),(1,2,5),(1,3,5)]),(0,[(2,1,2),(1,3,5),(0,4,6)]),(0,[(3,2,4),(2,1,5),(1,3,6)]),(2,[(1,1,2),(2,2,3)]),(0,[(1,1,3),(1,2,3),(0,4,5)]),(0,[(1,1,3),(0,4,5),(1,2,6)]),(2,[(1,1,2),(0,2,3)]),(0,[(1,1,3),(1,2,3),(0,4,6)]),(2,[(1,1,2),(1,3,4)]),(3,[(3,1,2),(3,3,4)]),(0,[(1,2,3),(1,1,5),(0,4,5)]),(0,[(1,2,3),(2,1,5),(2,4,6)]),(2,[(2,1,2),(2,3,4)]),(0,[(1,2,3),(1,1,5),(0,4,6)]),(0,[(0,1,3),(1,1,3),(1,2,5)]),(0,[(1,1,2),(1,2,3),(0,4,5)]),(0,[(1,1,2),(1,2,3),(0,4,6)]),(6,[(3,0,2)]),(4,[(2,1,2),(1,0,4)]),(0,[(0,1,4),(2,2,5)]),(0,[(3,1,2),(0,1,4)]),(3,[(1,0,1),(0,3,4)]),(3,[(1,0,1),(1,2,4)]),(3,[(1,0,1),(1,3,4)]),(3,[(1,0,1),(1,2,3)]),(0,[(0,1,4),(2,0,5)]),(26,[]),(3,[(1,1,2),(1,2,3),(3,3,4)]),(2,[(0,1,2),(1,1,2),(3,4,5)]),(4,[(0,1,3),(0,2,4)]),(2,[(1,1,2),(0,1,3),(2,2,3)]),(27,[]),(0,[(0,1,4),(2,2,3),(1,5,6)]),(0,[(3,3,4),(2,0,5),(0,1,5)]),(3,[(1,2,3),(1,1,4),(3,2,5)]),(2,[(0,1,3),(1,0,4),(1,2,5)]),(4,[(3,1,2),(3,2,3)]),(2,[(3,1,2),(2,2,3)]),(4,[(0,2,3),(3,2,3)]),(24,[(1,1,2)]),(0,[(3,2,4),(2,0,5),(0,1,5)]),(0,[(0,1,4),(3,2,4),(2,2,5)]),(3,[(1,0,1),(2,2,3)]),(0,[(0,1,4),(2,0,5),(3,2,4)]),(2,[(0,1,3),(1,0,4),(2,2,5)]),(5,[(3,0,2)]),(6,[(1,0,1),(1,0,2)]),(2,[(1,1,2),(0,1,3),(2,2,5)]),(2,[(1,1,2),(3,1,2)]),(2,[(2,1,2),(3,1,2),(1,4,5)]),(6,[(1,1,2),(1,0,3)]),(2,[(1,1,2),(0,1,3),(2,4,5)]),(3,[(1,1,3),(1,2,3),(0,2,4)]),(3,[(1,2,3),(2,2,3),(3,2,3)]),(3,[(1,1,3),(1,2,3),(3,2,3)]),(6,[(1,0,2),(1,1,3)]),(6,[(1,0,1),(3,2,3)]),(0,[(1,2,3),(2,1,5),(1,0,6)]),(0,[(1,2,3),(0,0,5),(2,1,5)]),(0,[(3,2,4),(0,1,5),(2,3,5)]),(3,[(1,1,3),(3,2,4),(1,0,5)]),(3,[(3,2,3),(1,1,4),(1,0,5)]),(0,[(3,1,2),(0,1,4),(1,3,6)]),(3,[(1,0,1),(1,2,3),(1,3,4)]),(0,[(1,1,2),(0,1,4),(1,3,5)]),(0,[(0,1,4),(2,0,5),(1,2,3)]),(0,[(0,1,4),(2,0,5),(1,2,5)]),(0,[(0,1,4),(2,0,5),(1,3,5)]),(0,[(1,1,3),(0,1,4),(2,0,6)]),(4,[(0,1,3),(1,0,4),(1,2,4)]),(6,[(1,0,1),(1,0,2),(1,1,2)]),(2,[(1,1,2),(0,1,3),(3,3,4)]),(5,[(0,1,2),(1,1,2)]),(5,[(0,0,2)]),(4,[(0,1,3),(1,0,4),(0,1,5)])]
def c0_t : Tabs := (c0_C.map (mkCut true c0_Z),[],[[]],[1,3,8,9,10,11,12,16,20,24,28,33,35,36,37,38,39,40,41,42,43,48,49,50,51,56],[0,2,4,5,6,7,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31,32,34,44,45,46,47,52,53,54,55,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem c0_tp : TabsP true c0_R c0_T c0_t := mkTabsP (cutsGood c0_Z_ok (by decide +kernel)) (by decide +kernel)
def c0_PM : List Nat := [2,8,256,512,1024,2048,4096,65536,1048576,16777216,268435456,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936]
def c0_QM : List Nat := [1,4,16,32,64,128,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648,4294967296,17179869184,17592186044416,35184372088832,70368744177664,140737488355328,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def c0_C16 := toC16 c0_t.cuts
def c0_K16 := toC16 (c0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0_cfg : DagCfg true c0_R c0_T c0_E c0_t 399 399 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) c0_PM c0_QM c0_C16 c0_K16 := mkDagCfg c0_B c0_tp (by decide +kernel)
def c0_P : List (List Nat) := [[44,40,57,8,52,172,45,74,99,6,206,187,117,119,34,33],[60,109,113,39,175,188,36,50,2,27,20,7,177,131,3,162],[12,25,216,158,226,110,207,31,133,179,106,19,22,151,29,171],[140,167,285,42,350,174,37,287,271,90,47,46,16,337,170,259],[132,169,43,238,130,59,306,181,355,127,83,80,56,229,124,49],[107,150,161,163,166,164,55,228,180,48,173,304,321,329,214,89],[70,317,149,348,176,277,294,54,157,104,81,10,352,310,105,82],[86,230,41,305,328,251,102,195,315,192,256,301,128,51,100,134],[197,92,58,316,323,76,289,66,87,95,26,227,61,75,78,112],[125,270,341,53,156,62,220,246,311,73,84,232,268,35,253,255],[312,17,67,313,326,4,9,101,118,322,325,96,115,120,135,137],[139,141,142,144,145,147,153,154,23,28,217,218,91,116,143,11],[13,30,209,224,245,284,319,320,71,121,123,148,152,155,159,165],[15,18,21,363,0,196,240,32,199,93,190,208,212,222,146,38],[122,129,168,288,295,296,69,273,204,247,254,257,286,339,5,409],[370,225,318,231,194,234,235,282,338,421,126,193,307,376,213,331],[68,85,88,103,114,244,1,72,261,178,263]]
def c0_d_3 : List (List Nat) := [[Jd,QK,Qa,Jb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_3 : LevelN true c0_T 3 c0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c0_P 0 []) c0_cfg (LevelN_nil true c0_T 2) rfl rfl (by decide +kernel)
def c0_x_3 := toC16 c0_d_3
set_option maxRecDepth 32768 in
theorem c0_n_3 : 1 = c0_d_3.length := by decide +kernel
def c0_d_4 : List (List Nat) := [[Yc,QL,Qq,Qa,Qe],[QJ,Qi,Kv,Qq,Qe],[Jd,Qi,QK,Qa,Qr],[Jd,Qi,Qa,Jb,Qe],[Jd,Qi,Qa,Qr,Qz],[Jd,Qk,Qa,Jb,Qe],[Yd,Ye,Qa,Qg,Qf],[QL,K1,Qq,Qa,Qe],[Qi,Kv,Qq,Qe,Qh],[Qi,Kv,Qq,Qh,Qg],[Qi,Qk,Qj,Q3,Qg],[Qi,Qk,Q3,QI,Qe],[Qi,Qa,Qj,Q3,Qg],[Qi,Qa,Q3,QI,Qe],[Qi,Qj,Q3,Qs,Qe],[QK,Qa,Qj,Jb,Qg],[QK,Qa,Jb,QI,Qe],[Qt,Qd,Qj,QD,Qg],[Qt,Qa,Qj,Jb,Qe],[Qa,Qj,Jb,Jg,Qe],[Qa,Qj,Jb,Qe,QH],[Qa,Qj,Jb,Qz,Qg],[Qj,Q3,Qs,Qg,Qf],[Qj,Q3,Ql,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_4 : LevelN true c0_T 4 c0_d_4 := levelStep_fast (nl := 1) (nx := c0_x_3) (decHints c0_P 8 [4908395286535045599,1016287]) c0_cfg c0_l_3 c0_n_3 rfl (by decide +kernel)
def c0_x_4 := toC16 c0_d_4
set_option maxRecDepth 32768 in
theorem c0_n_4 : 24 = c0_d_4.length := by decide +kernel
def c0_d_5_0 : List (List Nat) := [[J7,Qi,Qq,Qa,Qe,QR],[KI,Qi,Qa,Qr,Qe,Qg],[KI,Qa,J8,Qc,Qe,Qf],[Yf,QL,Qb,Qd,Qa,Qe],[Js,QL,Qy,Qb,Qa,Qe],[Js,QL,Qm,Qb,Qa,Qe],[Js,QL,Qb,Qq,Qa,Qe],[Yc,QL,Qb,Qd,Qa,Qe],[QJ,Qi,Kv,Qb,Qd,Qe],[QJ,Qi,Qq,Qk,Qe,QR],[J9,Qi,Qa,Qr,Qe,Qg],[J9,Qa,J8,Qc,Qe,Qf],[Jd,Qi,QK,Qd,Qa,Qj],[Jd,Qi,Qd,Qa,Qj,Qz],[Jd,Qi,Qk,Qa,Qr,Qe],[Jd,Qi,Qa,Qr,Qe],[Jd,K2,Qa,Qc,Qe,Qf],[Jd,QK,Qa,Qr,Qc,Qf],[Jd,Qa,Qr,Qc,Qz,Qf],[Yd,Vu,Qa,Qh,Qg,Qf],[Z4,Qi,Qd,Qa,Qj,Qe],[QF,Qk,Qj,Q3,Qc,Qf],[QF,Qa,Qj,Q3,Qc,Qf],[QL,Qt,Qb,Qd,Qh,Qg],[QL,Qm,Qb,Qk,Qh,Qg],[QL,Jx,Qd,Qa,Qe,Vv],[QL,Qb,K1,Qd,Qa,Qe],[QL,Qq,Qa,Qe,Qn,QR],[QL,Qq,Qa,Qe,Vv,Qg],[JE,Qa,Qr,QI,Qe,Qf],[QA,Qa,Qr,QI,Qe,Qf],[KJ,K2,Qa,Qc,Qe,Qf],[KJ,Qa,Qr,Qs,Qe,Qf],[Qi,Kw,Qt,Qa,Qj,Qe],[Qi,Z5,Qd,Qa,Qj,Qe],[Qi,Kx,Qt,Qd,Qh,Qg],[Qi,K2,Qt,Qb,Qa,Qe],[Qi,K2,Qa,Qj,Qe,Qg],[Qi,Qo,Qm,Qa,Qj,Qg],[Qi,Qo,Qa,Qj,Qr,Qg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_5_0 : LevelN true c0_T 5 c0_d_5_0 := levelStep_fast (nl := 24) (nx := c0_x_4) (decHints c0_P 36 [2161589142702387434,16075913307148640009,10511200448415445905,16873050403772112371,6421556451538968048,3423262548527393707,1172023726322]) c0_cfg c0_l_4 c0_n_4 rfl (by decide +kernel)
def c0_d_5_1 : List (List Nat) := [[Qi,Qo,Qa,Qr,QI,Qe],[Qi,QK,Qm,Qa,Qj,Qg],[Qi,QK,Qq,Qa,Qj,Qg],[Qi,QK,Qa,Qj,Qr,Qg],[Qi,QK,Qa,Qr,QI,Qe],[Qi,QS,Qd,Qj,Qh,Qg],[Qi,Yg,Qb,Qd,Qh,Qg],[Qi,Qv,Qm,Qa,Qj,Qe],[Qi,Qt,Qm,Qa,Qj,Qe],[Qi,Qt,Qb,Z6,Qa,Qe],[Qi,Qt,Qb,Qa,JF,Qe],[Qi,Qt,Qd,Qj,Qh,Qg],[Qi,Qt,Qq,Qa,Qj,Qe],[Qi,Qt,Qq,Qa,Jj,Qe],[Qi,Qt,Qa,Qj,Qr,Qe],[Qi,Kv,Qb,Qd,Qe,Qh],[Qi,Kv,Qb,Qd,Qh,Qg],[Qi,KK,Qa,Qj,Jg,Qe],[Qi,Qy,Qk,Qj,Qh,Qg],[Qi,Qy,Qj,Qs,Qe,Qh],[Qi,Qm,Qb,Q8,Qh,Qg],[Qi,Qm,Qk,Qj,Qh,Qg],[Qi,Qm,Qa,Qj,Qe,QH],[Qi,Qm,Qa,Qj,Qe,Qw],[Qi,Qm,Qa,Qj,Qz,Qg],[Qi,Qm,Qa,Qj,Qh,Qg],[Qi,Ky,Qa,Qj,Qe,QH],[Qi,Qb,Qd,Ka,Qh,QR],[Qi,Qb,Qk,JF,Qh,Qg],[Qi,Qd,Qa,Z7,Qj,Qe],[Qi,Qd,Qa,Yh,Qj,Qe],[Qi,Qd,Qj,JR,QI,Qe],[Qi,Qd,Qj,JR,Qg],[Qi,Qq,QC,Qh,QR,Qf],[Qi,Qq,Qk,Qj,Qh,Qg],[Qi,Qq,Qk,QI,Qe,Qh],[Qi,Qq,Qk,Qe,Qh,QR],[Qi,Qq,Qk,KL,Qh,Qg],[Qi,Qq,Qk,Qh,Qg,QR],[Qi,Qq,Qa,Q8,Qe,QR]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_5_1 : LevelN true c0_T 5 c0_d_5_1 := levelStep_fast (nl := 24) (nx := c0_x_4) (decHints c0_P 47 [11311104918323931834,17339385925383203740,13299656885888752157,12323007555578217194,16081863067286811105,10511150928625932177,703160]) c0_cfg c0_l_4 c0_n_4 rfl (by decide +kernel)
def c0_d_5_2 : List (List Nat) := [[Qi,Qq,Qa,Qj,Jg,Qe],[Qi,Qq,Qa,Qj,Qe,QH],[Qi,Qq,Qa,Qj,Qz,Qg],[Qi,Qq,Qa,Qe,Qn,QR],[Qi,Qq,Qa,Qh,Qx,QR],[Qi,Qq,Qa,Qh,Qg,Vw],[Qi,Qq,Qj,Qs,Qe,Qh],[Qi,Qk,Qj,Q3,Qc,Qe],[Qi,Qk,Qj,Qr,Qh,Qg],[Qi,Qk,Qr,QI,Qe,Qh],[Qi,Qa,JF,Qj,Qe,Qg],[Qi,Qa,Qj,Jb,Qe,Qg],[Qi,Qa,Qj,Q3,Qc,Qe],[Qi,Qa,Qj,J8,Qe,Qg],[Qi,Qa,Qj,Qr,Jm,Qe],[Qi,Qa,Qj,Qr,Jg,Qe],[Qi,Qa,Qj,Qr,Qe,QH],[Qi,Qa,Qj,Qr,Qz,Qg],[Qi,Qa,Qj,Qr,Qh,Qg],[Qi,Qa,Jb,QI,Qe],[Qi,Qa,Yi,Qe,Qg],[Qi,Qa,Qr,Kz,Qe],[Qi,Qa,Qr,Qs,Qe,JG],[Qi,Qa,Qr,QI,Qe,Qz],[Qi,Qa,Qr,QI,Qe,Qh],[Qi,Qj,Qr,Qs,Qe,Qh],[Z8,JN,Ki,KM,Qc,Qe],[QK,Qa,Qj,Jb,Qc,Qe],[QK,Qa,Qj,J8,Qc,Qf],[QS,Qb,Qd,Qk,QD,Qg],[QS,Qb,Qd,QD,Qs,Qe],[QS,Qd,Qj,QD,Qc,Qe],[KA,Qq,Qa,Qc,QR,Qf],[Qt,Qb,Qd,Qk,QD,Qg],[Qt,Qb,Qd,Qa,QD,Qe],[Qt,Qb,Qd,Qa,QD,Qg],[Qt,Qb,Qd,QD,Qe,Qh],[Qt,Qb,Qd,QD,Qh,Qg],[Q0,Yj,Qq,Qc,Qe,Qf],[JS,Qq,Qc,Qh,QR,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_5_2 : LevelN true c0_T 5 c0_d_5_2 := levelStep_fast (nl := 24) (nx := c0_x_4) (decHints c0_P 81 [18271630484263986210,12775570485056350493,10961191404288155130,13339095374784209124,18030757018416839184,1361698000760556061,6819540727970270784,12689517700817267983,15644936321553210874,17950768852962425009,12802355754881850869,62999109114]) c0_cfg c0_l_4 c0_n_4 rfl (by decide +kernel)
def c0_d_5_3 : List (List Nat) := [[Z9,Jy,Qa,Qc,Qe,Qn],[Yk,Qa,Qc,Qe,QN,Yl],[KB,Qb,Qk,QD,Qh,Qg],[KB,Qb,Qa,QD,Qn,Qg],[Qy,Qj,Qs,Qh,Qg,Qf],[Qm,Qb,Qk,QD,Qh,Qg],[Qm,Qb,Qa,QD,Qn,Qg],[Qm,Qj,Qs,Qh,Qg,Qf],[Qm,Qj,Ql,Qh,Qg,Qf],[Qb,Qd,Ka,QD,Qh,Qg],[Qb,Qd,Qk,QD,Qg,QH],[Qb,QE,Qk,QD,Qh,Qg],[Qb,QE,Qk,JR,Qg],[Qb,Qk,Qu,QD,Qh,Qg],[Qb,Qu,QD,Qs,Qe,Qh],[K1,Qq,Qa,Qc,Qe,Qn],[Jy,Ym,Qa,Qc,Qe,Qn],[Jy,Ym,Qa,Qc,Qe,Qf],[Qd,Qk,Qj,QD,QI,Qe],[Qd,Qk,Qj,QD,Qh,Qg],[Qd,Qk,Qj,QD,Qg],[Qd,Qa,Qj,QD,QI,Qe],[Qd,Qa,Qj,QD,Qe,Qg],[Qd,Qa,Qj,QD,Qg],[Qd,Qa,Qj,Yn,Qs,Qe],[Qd,Qj,QD,Qs,Qe],[Qd,Qj,QD,Qs,Qe,Qh],[Ye,Vu,Qa,Qc,Qg,Qf],[Qq,Qk,Qc,KL,Qh,Qx],[Qq,Qk,Qc,Qh,Qx,QR],[Qq,Qa,QV,Qe,Qx,QR],[Qq,Qj,Qs,Qh,Qg,Qf],[Xa,Yo,Qa,Qc,Qe,Qf],[K3,Qa,Qc,Qe,Yp,Qn],[Qk,Qa,Qj,Jb,Qe,Qg],[Qk,Qa,Jb,Qc,Qe,JG],[Qk,Qa,Jb,QI,Qe],[Qk,Qj,Yq,Q3,Qc,Qe],[Qk,Qj,Q3,Qc,Qe,Qn],[Qk,Qj,Q3,Qc,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_5_3 : LevelN true c0_T 5 c0_d_5_3 := levelStep_fast (nl := 24) (nx := c0_x_4) (decHints c0_P 81 [64177029364581440,2160233220002685230,12324868598209909097,11664056957654446564,12755015144433191600,16074549462817250890,2158246629501432993,17950767701708882202,1482211613516536848,79686641]) c0_cfg c0_l_4 c0_n_4 rfl (by decide +kernel)
def c0_d_5_4 : List (List Nat) := [[Qk,Q3,Qc,QI,Qe,Qf],[Qa,Qj,Jb,Qc,Qe,Qz],[Qa,Qj,Jb,Qs,Qe],[Qa,Qj,Jb,Qe,Qg],[Qa,Qj,Yq,Q3,Qc,Qe],[Qa,Qj,Q3,Qc,Qe,Qn],[Qa,Qj,Q3,Qc,Qg,Qf],[Qa,Qj,J8,Qc,Qz,Qf],[Qa,Qj,J8,Qs,Qe,Qf],[Qa,Qj,Xb,Qc,Qe,Qf],[Qa,Qj,Xc,Qc,Qe,Qf],[Qa,Q3,Qc,QI,Qe,Qf],[Qa,Qr,Kz,Qe,Qg,Qf],[Qj,Q3,Qc,Qs,Qe,Qf],[Qj,Q3,Qc,Ql,Qe,Qf],[Qj,Qr,Qs,Qh,Qg,Qf],[Qj,Qr,Ql,Qh,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_5_4 : LevelN true c0_T 5 c0_d_5_4 := levelStep_fast (nl := 24) (nx := c0_x_4) (decHints c0_P 26 [1414657267394580959,1918832758033016094,16073832083405004606,11664280282764106897,28485610486]) c0_cfg c0_l_4 c0_n_4 rfl (by decide +kernel)
def c0_d_5 : List (List Nat) := ((((c0_d_5_0 ++ c0_d_5_1) ++ c0_d_5_2) ++ c0_d_5_3) ++ c0_d_5_4)
theorem c0_l_5 : LevelN true c0_T 5 c0_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append c0_l_5_0 c0_l_5_1) c0_l_5_2) c0_l_5_3) c0_l_5_4)
def c0_x_5 := toC16 c0_d_5
set_option maxRecDepth 32768 in
theorem c0_n_5 : 177 = c0_d_5.length := by decide +kernel
def c0_d_6_0 : List (List Nat) := [[Kr,Q0,Qb,Qd,Qc,Qe],[J7,Qi,Qm,Qb,Qa,Qe,Qg],[J7,Qi,Jx,Qb,Qd,Qa,Qe],[J7,Qi,Qb,Qd,Qa,Qe,QR],[J7,Qi,Qb,Qq,Qa,Qe,Qg],[KI,Qi,Qd,Qa,Qj,Qe,Qg],[KI,Qa,Qr,Qc,Qe,Qg,Qf],[Yf,Qb,Qd,Qa,Qc,Qe,Qn],[Js,QL,Qb,Qd,Qa,Qe],[Js,QL,Qb,Qd,Qa,Qe,Qh],[Js,QL,Qb,Qd,Qa,Qe,Qg],[Js,QL,Qb,Qd,Qa,Qh,Qg],[Js,QA,Qb,Qd,Qa,Qe,Qn],[Js,Qy,Qb,Qa,Qc,Qe,Qn],[Js,Qm,Qb,Qa,Qc,Qe,Qn],[Js,Qb,Qq,Qa,Qc,Qe,Qn],[QJ,Qi,Qv,Qm,Qb,Qe,Qf],[QJ,Qi,Qt,Qb,Qd,Qe],[QJ,Qi,Qm,Qb,Qk,Qe,Qg],[QJ,Qi,Jx,Qb,Qd,Qk,Qe],[QJ,Qi,Qb,Qd,Qk,Qe,QR],[QJ,Qi,Qb,Qq,Qk,Qe,Qg],[J9,Qi,Qd,Qa,Qj,Qe,Qg],[J9,Qi,Qa,Qr,Qc,Qe],[J9,Qa,Qr,Qc,Qe,Qg,Qf],[Jd,Qi,Qd,Qk,Qa,Qj,Qe],[Jd,Qi,Qd,Qa,Qj,Qe],[Jd,QK,Qd,Qa,Qj,Qc,Qf],[Jd,Qd,Qa,Qj,Qc,Qz,Qf],[Jd,Qk,Qa,Qr,Qc,Qe,Qf],[Jd,Qa,Qr,Qc,Qe,Qf],[KN,JZ,Qb,Qd,QC,Qg,Qf],[KN,Q0,Qb,Qd,QC,Qe,Qf],[KN,Qb,Qd,QC,Qh,Qg,Qf],[QF,Qy,Qk,Qj,Qc,Qh,Qf],[QF,Qk,Qj,Qr,Qc,Qh,Qf],[QF,Qa,Qj,Qr,Qc,Qz,Qf],[QF,Qa,Qj,Qr,Qc,Qh,Qf],[QL,Qy,Qb,Qa,Qe,Qn,Qg],[QL,Qy,Qb,Qa,Qe,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_0 : LevelN true c0_T 6 c0_d_6_0 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 132 [17878722039292541713,12336167559571237419,2158078670795251194,16152474496540829225,17309899560484150769,17454014760369539357,6421554889039497501,3941262927031180928,16072820924209467871,16547561000446052497,3340843260308479906,12186171779934299327,16115021948733311994,17603323958845635985,16927093636823920192,11664230202913463793,18415745605399289329,12382961569776998941,16230947897020967595,16078673058409083152,140177]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_1 : List (List Nat) := [[QL,Qm,Qb,Qa,Qe,Qn,Qg],[QL,Qm,Qb,Qa,Qn,Qh,Qg],[QL,Qm,Qb,Qa,Qh,Qg,Qf],[QL,Jx,Qb,Qd,Qa,Qe,Qn],[QL,Qb,Qd,Qk,Qh,Qg],[QL,Qb,Qd,Qa,Qe,Qn,QR],[QL,Qb,Qd,Qa,Qe,Vv,Qg],[QL,Qb,Qq,Qa,Qe,Qn,Qg],[JE,Qd,Qa,Qj,QI,Qe,Qf],[JE,Qa,Qj,Qr,Qc,Qe,Qf],[QA,QS,Qb,Qd,Qk,Qg,Qf],[QA,JZ,Qb,Qd,QC,Qg,Qf],[QA,Qt,Qb,Qd,Qa,Qe,Qf],[QA,Qt,Qb,Qd,Qe,Qh,Qf],[QA,Qt,Qb,Qd,Qh,Qg,Qf],[QA,Q0,Qb,Qd,QC,Qe,Qf],[QA,JS,Qb,Qd,Qh,Qg,Qf],[QA,Qm,Qb,Qk,Qh,Qg,Qf],[QA,Qb,Qd,Ka,Qh,Qg,Qf],[QA,Qb,Qd,Qk,Qh,Qx,Qg],[QA,Qb,Qk,Qu,Qh,Qg,Qf],[QA,Qb,Qa,Qu,Qe,Qg,Qf],[QA,Qb,Qu,Qs,Qe,Qh,Qf],[QA,Qd,Qk,Qj,Qh,Qg,Qf],[QA,Qd,Qa,Qj,QI,Qe,Qf],[QA,Qd,Qa,Qj,Qe,Qg,Qf],[QA,Qd,Qj,Qs,Qe,Qh,Qf],[QA,Qa,Qj,Qr,Qc,Qe,Qf],[KJ,Qd,Qa,Qj,Qs,Qe,Qf],[KJ,Qk,Qa,Qr,Qc,Qe,Qf],[Qi,Kw,Qt,Qb,Qk,Qa,Qe],[Qi,Kw,Qt,Qb,Qa,Qe],[Qi,Kx,Qt,Qd,Qa,Qe],[Qi,Kx,Qt,Qd,Qa,Qe,Qg],[Qi,Kx,Qd,Qk,Qh,Qg],[Qi,Qo,Qm,Qb,Qk,Qa,Qg],[Qi,Qo,Qb,Qd,Qa,Qx,QR],[Qi,Qo,Qb,Qd,Qa,Qg,Vw],[Qi,Qo,Qb,Qa,Qu,Qg],[Qi,Qo,Qd,Qa,Qj,QI,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_1 : LevelN true c0_T 6 c0_d_6_1 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 144 [11664270455708180258,2157947560476408023,77162416826540170,11664042692205023534,11664157137392754470,16072822130047852027,17304397533058825121,11664271345210608157,17372273418984493084,18234801310513789469,76808381878362064,12736076250441457139,13970077678907825648,6155149505036416977,15123138587905678592,2161112281606062573,17064154459184357419,1237115441282620944,9349971669146094668,15122989377318346798,8068597]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_2 : List (List Nat) := [[Qi,Qo,Qd,Qa,Qj,Qg],[Qi,Qo,Qa,Qj,Qr,Qc,Qe],[Qi,QK,Qm,Qb,Qk,Qa,Qg],[Qi,QK,Qb,Qd,Qa,Qj,Qg],[Qi,QK,Qb,Qq,Qk,Qa,Qg],[Qi,QK,Qb,Qa,Qu,Qg],[Qi,QK,Qd,Qa,Qj,QI,Qe],[Qi,QK,Qd,Qa,Qj,Qg],[Qi,QK,Qa,Qj,Qr,Qc,Qe],[Qi,QS,Qb,Qd,Qk,Qh,Qg],[Qi,QS,Qb,Qd,Qs,Qe,Qh],[Qi,QS,Qb,Qd,Qh,Qg],[Qi,QS,Qd,Qj,Qc,Qe,Qh],[Qi,JZ,Qb,Qd,Qh,Qg,Qf],[Qi,Qv,Qm,Qb,Qk,Qa,Qe],[Qi,Qv,Qm,Qb,Qa,Q8,Qe],[Qi,Qv,Qm,Qb,Qe,Qh,Qf],[Qi,Qv,Qm,Qb,Qh,Qg,Qf],[Qi,Qv,Qb,QE,Qh,Qg,Qf],[Qi,Qv,Qd,Qa,Qj,Qe,Qg],[Qi,Qt,Qm,Qb,Qk,Qa,Qe],[Qi,Qt,Qm,Qb,Qa,Qe],[Qi,Qt,Qb,Yr,Qd,Qa,Qe],[Qi,Qt,Qb,Xd,Qd,Qa,Qe],[Qi,Qt,Qb,Qd,Qk,Qh,Qg],[Qi,Qt,Qb,Qd,Qa,Qj,Qe],[Qi,Qt,Qb,Qd,Qa,Jj,Qe],[Qi,Qt,Qb,Qd,Qa,Qe,KL],[Qi,Qt,Qb,Qd,Qa,Qe,Qh],[Qi,Qt,Qb,Qd,Qa,Qe,QR],[Qi,Qt,Qb,Qd,Qa,Qe,QH],[Qi,Qt,Qb,Qd,Qa,Qe,Qw],[Qi,Qt,Qb,Qd,Qa,QW,Qg],[Qi,Qt,Qb,Qd,Qa,Qz,Qg],[Qi,Qt,Qb,Qd,Qa,Qh,Qg],[Qi,Qt,Qb,Qd,Qe,Qh],[Qi,Qt,Qb,Qd,Qh,Qg],[Qi,Qt,Qb,QE,Qa,Qe],[Qi,Qt,Qb,Qq,Qk,Qa,Qe],[Qi,Qt,Qb,Qq,Qa,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_2 : LevelN true c0_T 6 c0_d_6_2 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 233 [2157231582531683560,2157468441700839771,2161672579917668219,17375462454383992715,795780349180025629,2158580879752719211,2158033799417552827,12731427625572958379,17706779280561533361,14775450417607322397,2157425916139844063,17502973942450995167,17344172519868806941,17777625538192469789,485194551291341597,18429224314213621518,2223967516229499677,1127789631264942955,6998019952621650372,17492508499513630571,16072960503350831901,2063987695450588097,17586277001567677936,13835551173391686720,15544097949873866714,16198828972815333052,9808308387473993345,16098712763370576924,483781473199371266,11736413736337611790,15258722873859170762,13969915575487299037,13969884629726831040,31575508]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_3 : List (List Nat) := [[Qi,Qt,Qb,Qa,Qu,Qe],[Qi,Qt,Qd,Qa,Qj,Qe],[Qi,Qt,Qd,Qa,Qj,Qe,Qg],[Qi,KK,Qb,Qk,Qa,Jg,Qe],[Qi,Qy,Qb,QC,Qh,Qg,Qf],[Qi,Qy,Qb,Qk,Qs,Qe,Qh],[Qi,Qy,Qb,Qk,Qe,Qh,Qg],[Qi,Qy,Qb,Qk,Qh,Qg],[Qi,Qy,Qb,Qa,Qe,Qn,Qg],[Qi,Qy,Qb,Qa,Qh,Qx,Qg],[Qi,Qy,Qk,Qj,Qc,Qe,Qh],[Qi,Qm,Qb,QC,Qh,Qg,Qf],[Qi,Qm,Qb,Qk,Qa,Qe,QH],[Qi,Qm,Qb,Qk,Qa,Qe,Qw],[Qi,Qm,Qb,Qk,Qa,Qz,Qg],[Qi,Qm,Qb,Qk,Qa,Qh,Qg],[Qi,Qm,Qb,Qk,Qe,Qh,Qg],[Qi,Qm,Qb,Qk,Qh,Qg],[Qi,Qm,Qb,Qa,Q8,Qe,Qg],[Qi,Qm,Qb,Qa,Qe,Qn,Qg],[Qi,Qm,Qb,Qa,Qn,Qh,Qg],[Qi,Qm,Qb,Qa,Qh,Qx,Qg],[Qi,Qm,Qk,Qa,Qj,Qe,Qg],[Qi,Qm,Qa,Qj,Qe,Qg],[Qi,Ky,Qb,Qk,Qa,Qe,QH],[Qi,Jx,Qb,Qd,QC,Qh,Qf],[Qi,Jx,Qb,Qd,Qk,Qe,Qh],[Qi,Jx,Qb,Qd,Qk,Qh,Qg],[Qi,Jx,Qb,Qd,Qa,Q8,Qe],[Qi,Jx,Qb,Qd,Qa,Qe,Qn],[Qi,Jx,Qb,Qd,Qa,Qh,Qx],[Qi,Qb,Yr,Qd,Qk,Qh,Qg],[Qi,Qb,Qd,Ka,Qa,Qe,QR],[Qi,Qb,Qd,Ka,Qh,Qg],[Qi,Qb,Qd,QC,Qh,QR,Qf],[Qi,Qb,Qd,Qk,Qj,Qh,Qg],[Qi,Qb,Qd,Qk,QD,Qh,Qg],[Qi,Qb,Qd,Qk,JR,Qg],[Qi,Qb,Qd,Qk,QI,Qe,Qh],[Qi,Qb,Qd,Qk,Qe,Qh,QR]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_3 : LevelN true c0_T 6 c0_d_6_3 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 230 [16104453223788167648,3107067860650729649,13988956560301093088,13811163593083461119,2076471941625814517,14829524619189398302,2020721063060508380,13970072708754121244,16104165742867127802,12460367219392171457,12326860137808321206,7722178784007413709,16088118037904641100,2160844731666054146,14829260593425141053,2791037558655224587,15471758894229020482,13969932527234436036,18094897886965472767,11667340298857267679,13969984753279033118,2159431842936856062,2169834606606162973,4680382526161972042,5311938289590237,13972051508423688640,2158099556701434337,14774570809394585485,923485318578827725,11389861512456658603,17297795791170531556,1056989229736819997,15122863991869959019,7085563]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_4 : List (List Nat) := [[Qi,Qb,Qd,Qk,KL,Qh,Qg],[Qi,Qb,Qd,Qk,Kb,Qg],[Qi,Qb,Qd,Qk,Qh,Qg,QR],[Qi,Qb,Qd,Qk,Qh,Qg,QH],[Qi,Qb,Qd,Qa,Q8,Qe,QR],[Qi,Qb,Qd,Qa,Qj,Jg,Qe],[Qi,Qb,Qd,Qa,Qj,Qe,QH],[Qi,Qb,Qd,Qa,Qj,Qz,Qg],[Qi,Qb,Qd,Qa,Qe,Qn,QR],[Qi,Qb,Qd,Qa,Qh,Qx,QR],[Qi,Qb,Qd,Qa,Qh,Qg,Vw],[Qi,Qb,Qd,Q8,Qh,Qg],[Qi,Qb,Qd,Qj,Qs,Qe,Qh],[Qi,Qb,QE,Qk,Qh,Qg],[Qi,Qb,Qq,QC,Qh,Qg,Qf],[Qi,Qb,Qq,Qk,Qa,Jg,Qe],[Qi,Qb,Qq,Qk,Qa,Qe,QH],[Qi,Qb,Qq,Qk,Qa,Qz,Qg],[Qi,Qb,Qq,Qk,Qs,Qe,Qh],[Qi,Qb,Qq,Qk,Qe,Qh,Qg],[Qi,Qb,Qq,Qk,Qh,Qg],[Qi,Qb,Qq,Qa,Q8,Qe,Qg],[Qi,Qb,Qq,Qa,Qe,Qn,Qg],[Qi,Qb,Qq,Qa,Qh,Qx,Qg],[Qi,Qb,Qk,Qa,JF,Qe,Qg],[Qi,Qb,Qk,Qu,Qh,Qg],[Qi,Qb,Qa,Ys,Qe,Qg],[Qi,Qb,Qa,Qu,Jm,Qe],[Qi,Qb,Qa,Qu,Jg,Qe],[Qi,Qb,Qa,Qu,Qe,Qh,Qg],[Qi,Qb,Qa,Qu,Qe,Qg,QH],[Qi,Qb,Qa,Qu,Qe,Qg,Qw],[Qi,Qb,Qa,Qu,Qe,QH],[Qi,Qb,Qa,Qu,Qz,Qg],[Qi,Qb,Qa,Qu,Qh,Qg],[Qi,Qb,Qu,Qs,Qe,Qh],[Qi,Qd,Qk,Qj,QI,Qe,Qh],[Qi,Qd,Qk,Qj,Qh,Qg],[Qi,Qd,Qa,Vx,Qj,Qe,Qg],[Qi,Qd,Qa,Vx,QI,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_4 : LevelN true c0_T 6 c0_d_6_4 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 330 [306772601660890944,770116544255550478,14780200308382490795,3310435730345611743,14626758159486136593,2160254541071569375,11533188619918024957,18220667020204488666,3251022657470344733,16145723607862877684,17612288491677151504,2390836221656129053,814039732488948996,2434426354873932811,17564533094240870158,2158388589251792413,15122909556487605534,17423615463990254586,1463138663679704349,2157472286438920740,8632575044731326941,13919479786186611740,16275802543202373167,3401047582653160948,2157718864247266803,6583043576764489789,126594130461445376,2157271698294755533,135601532827271231,17276899645807528718,14341133918841601,2159038273978956925,9008017101887941735,7929941750579758816,11457458588326091441,6627808894287479016,16109707864683001279,1359982831276660961,17849937828844043019,17300504034431179805,12876988892295777053,16447414184873686967,28624963522]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_5 : List (List Nat) := [[Qi,Qd,Qa,Yt,Qj,Qe,Qg],[Qi,Qd,Qa,Yu,Qe,Qg],[Qi,Qd,Qa,Qj,Jk,QI,Qe],[Qi,Qd,Qa,Qj,Jk,Qg],[Qi,Qd,Qa,Qj,Qc,Qe,Xe],[Qi,Qd,Qa,Qj,Kz,Qe],[Qi,Qd,Qa,Qj,Jm,Qe],[Qi,Qd,Qa,Qj,Jg,Qe],[Qi,Qd,Qa,Qj,Qs,Qe,JG],[Qi,Qd,Qa,Qj,Yv,Qe],[Qi,Qd,Qa,Qj,QI,Qe,QW],[Qi,Qd,Qa,Qj,QI,Qe,Qz],[Qi,Qd,Qa,Qj,QI,Qe,Qh],[Qi,Qd,Qa,Qj,Qe,Qh,Qg],[Qi,Qd,Qa,Qj,Qe,Qg,QH],[Qi,Qd,Qa,Qj,Qe,Qg,Qw],[Qi,Qd,Qa,Qj,Qe,QH],[Qi,Qd,Qa,Qj,QW,Qg],[Qi,Qd,Qa,Qj,Qz,Qg],[Qi,Qd,Qa,Qj,Qh,Qg],[Qi,Qd,Qj,Qc,JR,Qe],[Qi,Qd,Qj,Qs,Qe,Qh],[Qi,QE,Qa,Qj,Qe,Qg],[Qi,Qk,Qa,Qj,Qr,Qe,Qg],[Qi,Qk,Qa,Qr,Qc,Qe,JG],[Qi,Qk,Qa,Qr,QI,Qe],[Qi,Qk,Qj,Qr,Qc,Qe,Qh],[Qi,Qa,Qj,Qu,Qe,Qg],[Qi,Qa,Qj,Jb,Qc,Qe],[Qi,Qa,Qj,Qr,Qc,Qe,Qz],[Qi,Qa,Qj,Qr,Qc,Qe,Qh],[Qi,Qa,Qj,Qr,Qs,Qe],[Qi,Qa,Qj,Qr,Qe,Qg],[Qi,Qa,Qr,QI,Qe],[Kw,Qt,Qa,Qj,Qc,Qe,Qf],[Xf,KO,Qb,Qc,Qe,Qh,Qf],[Vy,Qd,Qa,Qj,Qc,Qe,Qn],[Xg,Q0,Qb,Qd,Qc,Qe,Qf],[Kx,Qt,Qd,Qc,Qe,Qh,Qf],[Kx,Qt,Qd,Qc,Qh,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_5 : LevelN true c0_T 6 c0_d_6_5 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 336 [16861594715498261035,11664135487055641265,4731876567953976835,15697213213433647583,2185637660690665721,2209157308698845354,9854402654751290336,15416349226416742056,17297951236587319529,1359807453182521117,15072968120689696252,685074462767874736,2159388071951080944,18311064011890457580,9821799527468727163,13296843452747656107,13817570853187952119,17428896670386356455,72304987675237905,16072813499873551406,16090947854109054673,17908829858355343650,11529972241522011165,2157993655391149870,16275915723425046347,16116632514450955775,7929080525654719010,16071863497745640949,16072955694174635761,17414044896517163233,16099838672674721565,17359635068584069089,16865488298415189712,16275957311479946737,1970027827104505626,12686919554852577051,17923167490238520826,4490426238214610717,2157240147758346719,2157983644711253343,16335095374528064430,13767124393800965617,16275743661145132708,11741411094925676204,17428659986443710510,12579081106733784839,12817105664732765690,2]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_6 : List (List Nat) := [[Qo,Qm,Qb,Qa,QV,Qg,Qf],[Qo,Qm,Qb,Qa,Qs,Qg,Qf],[Qo,Qm,Q4,Qa,Qc,Qg,Qf],[Qo,Qm,Vz,Qa,Qc,Qg,Qf],[Qo,Qm,Qa,Qj,Qc,Qg,Qf],[Qo,Qb,Qa,JF,Qc,Qg,Qf],[Qo,Q4,K4,Qa,Qc,Qg,Qf],[Qo,Qa,Qj,Qr,Qc,Qg,Qf],[Qo,Qa,Qr,Qc,QI,Qe,Qf],[QK,Qm,Qb,Qa,Qs,Qg,Qf],[QK,Qm,Qa,Qj,Qc,Qg,Qf],[QK,Qb,Qq,Qa,Qs,Qg,Qf],[QK,Qb,Qa,JF,Qc,Qg,Qf],[QK,Qa,Qj,Qr,Qc,Qg,Qf],[QK,Qa,Qr,Qc,QI,Qe,Qf],[QS,Qb,Qd,Qk,QD,Qc,Qe],[QS,Qb,Qd,Qc,Qn,Qg],[QS,Qb,Qd,Qc,Qh,Qx,Qg],[QS,Qb,Qd,Qs,Qh,Qg,Qf],[QS,Qd,Qj,Qc,Qe,Qn],[QS,Qd,Qj,Qc,Qe,Qn,Qh],[QS,Qd,Qj,Qc,Qh,Qg,Qf],[JZ,Qm,Qb,Qa,Qc,Qg,Qf],[JZ,Qm,Qb,Qc,Qh,Qf],[JZ,Qb,Qd,QC,Qc,QR,Qf],[Yg,Qb,Qd,Qc,Qh,Qg,Qf],[KA,Qm,Qb,Qa,Qc,Qg,Qf],[KA,Jx,Qb,Qd,Qa,Qc,Qf],[KA,Qb,Qd,Qa,Qc,QR,Qf],[KA,Qb,Qq,Qa,Qc,Qg,Qf],[Qv,Q0,Q4,Qd,Qc,Qe,Qf],[Qv,Qm,Q4,Qa,Qc,Qe,Qf],[Qv,Qm,Vz,Qa,Qc,Qe,Qf],[Qv,Qm,Qa,Qj,Qc,Qe,Qf],[Qv,Qb,Qa,JF,Qc,Qe,Qf],[Qv,Q4,K4,Qa,Qc,Qe,Qf],[Qv,Qa,Qj,Qr,Qc,Qe,Qf],[Qt,Qm,Qa,Qj,Qc,Qe,Qf],[Qt,Qb,Qd,Qc,Qn,Qh,Qg],[Qt,Qb,Qd,Qs,Qh,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_6 : LevelN true c0_T 6 c0_d_6_6 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 80 [13432863234912361977,5807826155326873082,16117157845836493279,2160244240819289009,16653451465932534255,757131450899136691,17811932102066376193,16225996558714325789,2157327240047739328,12588087693557227519,7646548881763788758,688607]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_7 : List (List Nat) := [[Qt,Qb,Qd,Ql,Qh,Qg,Qf],[Qt,Qb,Qa,JF,Qc,Qe,Qf],[Qt,Qd,Qj,Qc,Qe,Qh,Qf],[Qt,Qd,Qj,Qc,Qh,Qg,Qf],[Qt,Qa,Qj,Qr,Qc,Qe,Qf],[KO,Qb,Qu,Qc,Qe,Qh,Qf],[KO,Qd,Qj,Qc,Qe,Qh,Qf],[Q0,Qm,Qb,Qa,Qc,Qe,Qf],[Q0,Qm,Qb,Qc,Qe,Qf],[Q0,Jt,Qb,Qc,Qe,Qf],[Q0,Xh,Qd,Qc,Qe,Qf],[Q0,Qb,Yj,Qd,Qc,Qe,Qf],[Q0,Qb,Qd,Yw,Qc,Qe,Qf],[Q0,Qb,Qd,Qc,Qe,QN],[Q0,Qb,Qd,Q7,Qe,Qf],[Q0,Qb,JH,Qc,Qe,Qf],[Q0,Qb,Qq,Qc,Qe,Qf],[Q0,Q4,Qd,Qc,Qe,Qf],[JS,Qy,Qb,Qc,Qh,Qg,Qf],[JS,Qm,Qb,Qc,Qh,Qg,Qf],[JS,Jx,Qb,Qd,Qc,Qh,Qf],[JS,Qb,Qd,Qc,Qh,QR,Qf],[JS,Qb,Qq,Qc,Qh,Qg,Qf],[Yk,Qb,Qa,Qc,Qe,QN],[KB,Qb,Qk,QD,Qc,Qe,Qh],[KB,Qb,Qa,QD,Qc,Qe,Qn],[KB,Qb,Qa,QD,Qh,Qg,Qf],[KK,Qb,Qa,Jg,QV,Qe,Qf],[KK,Qa,Qj,Qc,Jg,Qe,Qf],[Qy,Qb,Qk,Qc,Qe,Qh,Qx],[Qy,Qb,Qk,Qc,Qh,Qx,Qg],[Qy,Qb,Qk,Qs,Qh,Qg,Qf],[Qy,J0,Qa,Qc,Qe,Qn],[Qy,Jy,Qa,Qc,Qe,Qn],[Qy,Qk,Qj,Qc,Qe,Qn,Qh],[Qy,Qk,Qj,Qc,Qh,Qg,Qf],[Qy,Qa,Qj,Qc,Qe,Qn],[Qy,Qj,Qc,Qs,Qe,Qh,Qf],[Qm,Qb,QC,Qc,Qn,Qh],[Qm,Qb,QC,Ql,Qh,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_7 : LevelN true c0_T 6 c0_d_6_7 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 89 [2862068478148851871,13970037503647990239,1013808007262136245,2061412023122651568,17358398446586521134,9031230378192756781,16070673255213687102,206895115334322434,2321818772582706681,16075074060026544607,13970078280484697858,1928068063269295449,3843219486]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_8 : List (List Nat) := [[Qm,Qb,Qk,Qc,Qe,Qh,Qx],[Qm,Qb,Qk,Qc,Qn,Qh,Qg],[Qm,Qb,Qk,Qc,Qh,Qx],[Qm,Qb,Qk,Qc,Qh,Qx,Qg],[Qm,Qb,Qk,Qs,Qh,Qg,Qf],[Qm,Qb,Qk,Ql,Qh,Qg,Qf],[Qm,Qb,Qa,QD,Qh,Qg,Qf],[Qm,Qb,Qa,Qc,Qe,QN,Yl],[Qm,Qb,Qa,QV,Qe,Qx,Qg],[Qm,Qb,Qa,QV,Qh,Qg,Qf],[Qm,Qb,Qa,Qs,Qz,Qg,Qf],[Qm,Qb,Qa,Qs,Qh,Qg,Qf],[Qm,Qb,Qa,Ql,Qz,Qg,Qf],[Qm,Qb,Q8,Qc,Qe,Qh,Qf],[Qm,Qb,Q8,Qc,Qh,Qg,Qf],[Qm,Qk,Qj,Qc,Qh,Qg,Qf],[Qm,Qa,Qj,Qc,Qe,QH,Qf],[Qm,Qa,Qj,Qc,Qe,Qw,Qf],[Qm,Qa,Qj,Qc,Qz,Qg,Qf],[Qm,Qa,Qj,Qc,Qh,Qg,Qf],[Qm,Qa,Qj,Qs,Qe,Qg,Qf],[Qm,Qa,Qj,Ql,Qe,Qg,Qf],[Ky,Qb,Qa,Qc,Qe,QN],[Ky,Qa,Qj,Qc,Qe,QH,Qf],[Xi,Jy,Qd,Qa,Qc,Qe,Qn],[Jx,Qb,Qd,Qk,Qc,Qh,Qx],[Jx,Qb,Qd,Qa,QV,Qe,Qx],[Qb,K1,Qd,Qa,Qc,Qe,Qn],[Qb,Xj,Qa,Qc,Qe,QN],[Qb,Qd,Ka,Qc,Qh,QR,Qf],[Qb,Qd,QC,QD,Qh,Qg,Qf],[Qb,Qd,QC,Q7,Qh,QR,Qf],[Qb,Qd,Qk,Qa,QD,Qe,Qg],[Qb,Qd,Qk,Qa,QD,Qg],[Qb,Qd,Qk,QD,Qs,Qe],[Qb,Qd,Qk,QD,Qs,Qe,Qh],[Qb,Qd,Qk,QD,Qe,Qh,Qg],[Qb,Qd,Qk,QD,Qe,Qg],[Qb,Qd,Qk,QD,Qh,Qg],[Qb,Qd,Qk,QD,Qg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_8 : LevelN true c0_T 6 c0_d_6_8 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 201 [926844846238337877,18050954143041850222,1081672644053491757,15925537248832949505,847203799767461368,2157238248320926431,13970037464624988380,16069074226417688335,2158180861099314690,7002530996027326493,2157718760551195103,3310458107679924013,9230269285638319057,16911263858519182872,206886174276152899,16429149101792235522,6792249229665558272,18066279162957717384,4899969368616918813,5109522198606557416,1359856302009815342,1288820117721706772,2085693369780924843,16078413895314707167,16090869852547185537,16914082776514186002,206885288444748816,7744]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_9 : List (List Nat) := [[Qb,Qd,Qk,Qc,KL,Qh,Qx],[Qb,Qd,Qk,Qc,Qh,Qx,QR],[Qb,Qd,Qa,QD,Qe,Qn,Qg],[Qb,Qd,Qa,QD,Qe,Qx,Qg],[Qb,Qd,Qa,QD,Qn,Qg],[Qb,Qd,Qa,QD,Qh,Qx,Qg],[Qb,Qd,Qa,QD,Qx,Qg],[Qb,Qd,Qa,Yx,Qg,Qf],[Qb,Qd,Qa,QV,Qe,Qx,QR],[Qb,Qd,Yw,Q7,Qh,Qg,Qf],[Qb,Qd,Qj,Qs,Qh,Qg,Qf],[Qb,QE,Qk,Qa,Jk,Qg],[Qb,QE,Qk,QD,Qc,Qe,Qh],[Qb,QE,Qk,Qc,JR,Qe],[Qb,QE,Qa,QD,Qh,Qg,Qf],[Qb,QE,Qa,JR,Qg,Qf],[Qb,Qq,Qk,Qc,Qe,Qh,Qx],[Qb,Qq,Qk,Qc,Qh,Qx,Qg],[Qb,Qq,Qk,Qs,Qh,Qg,Qf],[Qb,Qq,Qa,QV,Qe,Qx,Qg],[Qb,Qq,Qa,Qs,Qz,Qg,Qf],[Qb,Qk,JF,Qc,Qh,Qg,Qf],[Qb,Qk,Qu,QD,Qc,Qe,Qh],[Qb,Qa,JN,KM,Qc,Qe],[Qb,Qa,JF,Qc,Qe,Qx],[Qb,Qu,Qs,Qe,Qh,Qg,Qf],[Qb,Qu,Qs,Qh,Qg,Qf],[Qb,Qu,Ql,Qh,Qg,Qf],[J0,VA,Qa,Qc,Qe,Qn],[Kc,Qd,Qa,Jk,Qg,Qf],[Jy,Qd,Qa,Qc,Qe,Yp,Qn],[Jy,K3,Qa,Qc,Qe,Qn],[Jy,K3,Qa,Qc,Qe,Qn,Qh],[Jy,K3,Qa,Qc,Qe,Qh,Qf],[Qd,Qk,Qa,Qj,Yn,Qc,Qe],[Qd,Qk,Qj,QD,Qc,Qe],[Qd,Qk,Qj,QD,Qc,Qe,Qh],[Qd,Qk,Qj,Qc,Yy,Qe,Qf],[Qd,Qa,Yh,Qj,Qc,Qe,Qf],[Qd,Qa,Qj,QD,Qc,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_9 : LevelN true c0_T 6 c0_d_6_9 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 222 [1045060797672399583,206899612762451476,16144859310161071645,9358386572253901888,3362885179502464588,17388892688691970784,4818927090133918253,4014398007992334,17878801101690580468,4621025239332565293,16068874377559216462,16083535342148125458,9358306500185768994,4403941956391924042,16159247492705234416,3670688929537974453,16071801017823261487,5621020901582506625,9939463132254433403,7125308141880742174,9380421742794309662,17370644413632345056,16072997386781159725,17601210015262308370,1361401067043352877,3312412919678836225,18064193953061142673,12367216624738964013,16107245334447644587,16225903289980296210,17]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_10 : List (List Nat) := [[Qd,Qa,Qj,Qc,Yy,Qe,Qf],[Qd,Qa,Qj,Kz,Qe,Qg,Qf],[Qd,Qa,Qj,Yz,Qs,Qe,Qf],[Qd,Qj,Qc,YA,Qe,Qh,Qf],[Qd,Qj,Qs,Qe,Qh,Qg,Qf],[Qd,Qj,Qs,Qh,Qg,Qf],[Qd,Qj,Ql,Qh,Qg,Qf],[Vu,Qa,Qc,Qh,Qg,Qf],[Yo,Qa,Qc,Qe,Qw,Qf],[YB,Qa,Qc,Qe,Qh,Qf],[YB,Qa,Qc,Qe,Qf],[Qk,Qa,Qj,Jb,Qc,Qe],[Qk,Qa,Qj,J8,Qc,Qe,Qf],[Qk,Je,Qj,Qr,Qc,Qe,Qf],[Qk,Qj,Q3,Qc,Qe,Qh,Qf],[Qk,Qj,Q3,Qc,Qe,Qf],[Qk,Qj,Qr,Qc,Qe,Qn,Qh],[Qk,Qj,Qr,Qc,Qh,Qg,Qf],[Qk,Qr,Qc,QI,Qe,Qh,Qf],[Qa,JN,Je,Ki,KM,Qc,Qe],[Qa,JN,Ki,KM,Qc,Qe],[Qa,KP,Qj,Qr,Qc,Qe,Qf],[Qa,Je,Qj,Qr,Qc,Qe,Qf],[Qa,Je,Ki,KM,Qc,Qe,Qf],[Qa,JF,Qj,Qc,Qe,Qg,Qf],[Qa,Qj,Jb,Qc,Qe],[Qa,Qj,Q3,Qc,Qe,Qh,Qf],[Qa,Qj,Q3,Qc,Qe,Qf],[Qa,Qj,J8,Qc,Qe,Qg,Qf],[Qa,Qj,J8,Qc,Qe,Qf],[Qa,Qj,Qr,Qc,Jm,Qe,Qf],[Qa,Qj,Qr,Qc,Jg,Qe,Qf],[Qa,Qj,Qr,Qc,Qe,Qn],[Qa,Qj,Qr,Qc,Qe,Qn,Qz],[Qa,Qj,Qr,Qc,Qe,Qn,Qh],[Qa,Qj,Qr,Qc,Qe,QH,Qf],[Qa,Qj,Qr,Qc,Qe,Qw,Qf],[Qa,Qj,Qr,Qc,Qz,Qg,Qf],[Qa,Qj,Qr,Qc,Qh,Qg,Qf],[Qa,Qj,Qr,Qs,Qe,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_10 : LevelN true c0_T 6 c0_d_6_10 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 279 [2204544938047385075,3310339437464793823,8865253268834250976,17306754027223986911,2157526450012422881,16145651358759051050,17369856992358702690,16696216207179739693,1990031281035010481,1217385862754462270,16069140343745871934,6129696007998341170,16094214559831830001,3665675228474448162,798191694380195751,4675225845656918798,1069637859633475060,6639114342735425012,7934767817176261343,3310341336611062239,18312445201663200210,12361851008817528349,716599019187145643,15059209422397899233,16275727625616404497,16086325614844568841,4840791126234239538,16264562944769277467,3687873167712509747,12385426048275394037,11725911207957831162,12290850180723498766,2159671025155831054,63526396345181678,15110056355389381456,1144441510493550551,3665742117658091281,3665916000413359606,3311802887526358517,1395]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_11 : List (List Nat) := [[Qa,Qj,Qr,Ql,Qe,Qg,Qf],[Qa,Yi,Qc,Qe,Qg,Qf],[Qa,Qr,Qc,Kz,Qe,Qf],[Qa,Qr,Qc,Qs,Qe,JG,Qf],[Qa,Qr,Qc,QI,Qe,Qz,Qf],[Qa,Qr,Qc,QI,Qe,Qh,Qf],[Qj,Qr,Qc,Qs,Qe,Qh,Qf],[Qj,Qr,Qc,Ql,Qe,Qh,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_11 : LevelN true c0_T 6 c0_d_6_11 := levelStep_fast (nl := 177) (nx := c0_x_5) (decHints c0_P 49 [4497827908053578463,3665857889156668912,11664228816694615723,11664042318953913855,16069302662045048316,17428888905242556978,16370017515987075351,1095183757506834911]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6 : List (List Nat) := (((((((((((c0_d_6_0 ++ c0_d_6_1) ++ c0_d_6_2) ++ c0_d_6_3) ++ c0_d_6_4) ++ c0_d_6_5) ++ c0_d_6_6) ++ c0_d_6_7) ++ c0_d_6_8) ++ c0_d_6_9) ++ c0_d_6_10) ++ c0_d_6_11)
theorem c0_l_6 : LevelN true c0_T 6 c0_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append c0_l_6_0 c0_l_6_1) c0_l_6_2) c0_l_6_3) c0_l_6_4) c0_l_6_5) c0_l_6_6) c0_l_6_7) c0_l_6_8) c0_l_6_9) c0_l_6_10) c0_l_6_11)
def c0_x_6 := toC16 c0_d_6
set_option maxRecDepth 32768 in
theorem c0_n_6 : 448 = c0_d_6.length := by decide +kernel
def c0_d_7_0 : List (List Nat) := [[J1,QA,Qb,Qd,Qa,Qe,Qg],[J1,Qm,Qb,Qa,Qc,Qh,Qg],[J1,Qb,Qd,QC,Qc,Qh,Qg],[Kr,JI,Qb,Qd,Qa,Qc,Qg],[Kr,QA,Qb,Qd,Qa,Qe,Qg],[Kr,Qm,Qb,Qa,Qc,Qe,Qw],[Kr,Qb,Qd,QC,Qc,Qe,Qw],[VB,Qm,Qb,Qa,Qc,Qe,Qf],[Q1,Qo,Qm,Qb,Qa,Qc,Qg,Qf],[Q1,Qv,Q0,Qb,Qd,Qc,Qe,Qf],[Q1,Qv,Qm,Qb,Qa,Qc,Qe,Qf],[Q1,Qv,Qm,Qb,Qc,Qe,Qf],[Q1,Qv,Qb,JH,Qc,Qe,Qf],[Q1,Qv,Q4,Qd,Qc,Qe,Qf],[Q1,Q0,Qb,Qd,Qc,Qe,Qf],[J7,Qi,Qb,Qd,Qa,Qe,Qg],[J7,Qv,Qb,Qd,Qc,Qe,Qf],[J7,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[KI,Qd,Qa,Qj,Qc,Qe,Qg,Qf],[QU,Qo,Qm,Qb,Qa,Qc,Qg,Qf],[QU,Qo,Qm,Qb,Qa,Qc,Qf],[QU,Qv,Qm,Qb,Qa,Qc,Qe,Qf],[QU,Qm,Qb,Qa,Qc,Qe,Qx],[QU,Qm,Qb,Qa,Qc,Qh,Qf],[QU,Qm,Qb,Qa,Ql,Qe,Qf],[Js,Qb,Qd,Qa,Qc,Qe,Qn],[Js,Qb,Qd,Qa,Qc,Qe,Qn,Qh],[Js,Qb,Qd,Qa,Qc,Qe,Qn,Qg],[Js,Qb,Qd,Qa,Qc,Qn,Qh,Qg],[Xk,Qb,Qd,Qa,Qc,Qe,Qn],[Kj,Qy,Qb,Qa,Qc,Qe,Qn],[QJ,Qi,Qv,Qb,Qd,Qe,Qg,Qf],[QJ,Qi,Qm,Qb,Qa,Qe,Qg,Qf],[QJ,Qi,Qb,Qd,Qk,Qe,Qg],[QJ,Qv,Qm,Qb,Qc,Qe,Qf],[QJ,Qt,Qb,Qd,Qc,Qe,Qf],[QJ,QX,Qm,Qb,Qc,Qe,Qg,Qf],[QJ,Qm,Qb,Qk,Qc,Qe,Qg,Qf],[J9,Qi,Qd,Qa,Qj,Qc,Qe],[J9,Qd,Qa,Qj,Qc,Qe,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_0 : LevelN true c0_T 7 c0_d_7_0 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 462 [16604363969376149615,17065935473117062676,16613089692066668049,6227936436654118226,17244809701076569723,16581701571233017345,5649177291449566961,9046759745068602977,6782428073464396558,2228175672993451643,10583196944692571667,16099079087032819477,17431795821373562258,11736217240318634285,17035760531906367007,7544338449670661726,10028942841979732062,7723093257343594726,13503495938329800928,16086307781906177467,17300892371187073937,4497704074759637277,17358795686292619712,193815172742843904,11914933749455791071,7740411884351033823,795842038228040880,13478970885238651648,17014037445964640992,1009340680589694238,1009058305549929990,13627340215596792501,17789426787285656287,16797853093984100637,4468469571470095584,617520232134382047,16144866032074068447,14177628927817227760,5373321031754649092,6783230292232364288,1038012503878736725,2381896100972912817,10440665715644161794,15874627531286584825,11664075056130418908,3034849600474216180,2159109746951319776,17358562150379028490,16148786653188651293,2238841754294558194,17676657253424303553,5831529156768902864,3373464310556523102,16050693717834461413,16072960042594142681,1013517232033]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_1 : List (List Nat) := [[J9,Qa,Qr,Qc,Qe,Qf],[JI,QA,Qb,Qd,Qa,Qg,Qf],[JI,Qm,Qb,Qa,Qc,Qw,Qf],[JI,Qm,Qb,Qa,Ql,Qg,Qf],[JI,Jt,Qb,Qa,Qc,Qg,Qf],[Jd,Qd,Qk,Qa,Qj,Qc,Qe,Qf],[Jd,Qd,Qa,Qj,Qc,Qe,Qf],[QP,Qv,Qm,Qb,Qa,Qc,Qe,Qf],[QP,Qy,Qb,Qa,Qc,Qe,Qn],[QP,Qm,Qb,Qa,Qc,Qe,Qx],[QP,Qm,Qb,Qa,Ql,Qe,Qg,Qf],[QP,J0,VA,Qa,Qc,Qe,Qf],[YC,Qb,Qd,Qa,QV,Qe,Qg,Qf],[YC,Qb,Qd,Qa,Ql,Qe,Qg,Qf],[Jn,Qm,Qb,Qa,Qe,Qg,Qf],[Jn,Qb,Qd,Qa,QW,Qg,Qf],[Jn,Qb,QE,Qa,Qe,Qg,Qf],[KN,KQ,Qb,Qd,Qa,Qc,Qf],[KN,Qb,Qd,Qa,Q7,Qh,Qf],[Xl,Qb,Qd,Qa,Qc,Qf],[Kk,Qb,Qd,Qa,Jk,Qg,Qf],[YD,Qa,Qr,Qc,Qe,Qf],[QF,Qy,Qb,Qk,Qc,Qh,Qf],[QF,Qb,Qk,Qu,Qc,Qh,Qf],[QF,Qb,Qa,Qu,Qc,Qz,Qf],[QF,Qb,Qa,Qu,Qc,Qh,Qf],[QF,Qd,Qk,Qj,Qc,Qh,Qf],[QF,Qd,Qa,Qj,Qc,Qz,Qf],[QF,Qd,Qa,Qj,Qc,Qh,Qf],[QF,Qk,Qa,Qj,Qr,Qc,Qe,Qf],[QF,Qa,Qj,Qu,Qc,Qe,Qf],[QF,Qa,Qj,Qr,Qc,Qe,Qf],[QL,Qy,Qb,Qa,Qc,Qe,Qn],[QL,Qy,Qb,Qa,Qc,Qe,Qf],[QL,Qb,Qd,Qk,Qc,Qe,Qh],[QL,Qb,Qd,Qa,Qe,Qn,Qh,Qg],[QL,Qb,Qd,Qa,Qe,Qn,Qg],[QL,Qb,Qd,Qa,Qe,Qh,Qg,Qf],[QL,Qb,Qd,Qa,Qe,Qg,QN],[QL,Qb,Qd,Qa,Qe,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_1 : LevelN true c0_T 7 c0_d_7_1 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 495 [18325625057851603173,17502408341448493842,7268966830933633565,12817541412429095486,10232716791460528361,5052458247931167201,7827783523066135345,12151239191362773471,16086466918047879966,11664213284011756961,12411091488935476665,819130543566145964,5621314464205104654,16174429988481687083,7927850329646521938,16752005094746099211,17478727137117740544,17234699896207056564,4557081980497563291,220283919627321836,16306984367622842800,207132648533786719,4749805450432476222,16437746728211286062,5974744348397464243,5629818278740038910,12961656643411374311,3314843599599698149,12893558343230754311,16158391959340920325,16739335419745919152,16107171474886368768,17230541307177435569,593100729114199376,1154242976084648558,18383497973933536959,4333552666735271921,1008754501256810396,12876318048958411517,2214766098985586176,12820152796393108192,17717355430912505168,16489051194745637661,10100994525350604305,12817136866378515937,17302480058852442389,11392192867714797120,8933038157756543455,1009103189233964991,16077851669284386833,17325216216443267570,16078464206443153693,18208580018347380401,17933469084714838813,65902386338717515,16315978976994963935,17861380142251698608,17359527212367177245,13177636529786218013,9]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_2 : List (List Nat) := [[QL,Qb,Qd,Qa,Qn,Qh,Qg],[QL,Qb,Qd,Qa,Qh,Qg,Qf],[JE,Qb,Qd,Qa,Qc,Qe,Qn],[JE,Qb,Qd,Qa,Qs,Qe,Qf],[JE,Qb,Qd,Qa,Qe,Qg,Qf],[JE,Qb,Qd,Qa,Qe,QH,Qf],[JE,Qb,Qd,Qa,Qz,Qg,Qf],[JE,Qb,Qa,Qu,Qc,Qe,Qf],[JE,Qd,Qa,Qj,Qc,Qe,Qf],[QA,QS,Qb,Qd,Qk,Qc,Qe,Qf],[QA,Qv,Qb,Qd,Qe,Qg,Qf],[QA,Qy,Qb,Qa,Qe,Qg,Qf],[QA,Qm,Qb,Qa,Qe,Qg,Qf],[QA,Qm,Qb,Qa,Qe,Qw,Qf],[QA,Qm,Qb,Qa,Qh,Qg,Qf],[QA,Jt,Qb,Qa,Qe,Qg,Qf],[QA,Qb,Qd,QC,Qa,Qe,Qg,Qf],[QA,Qb,Qd,QC,Qe,Qg,Qf],[QA,Qb,Qd,QC,Qe,Qw,Qf],[QA,Qb,Qd,QC,Qh,Qg,Qf],[QA,Qb,Qd,Qk,Qa,Qe,Qg,Qf],[QA,Qb,Qd,Qk,Qs,Qe,Qh,Qf],[QA,Qb,Qd,Qk,Qe,Qh,Qg,Qf],[QA,Qb,Qd,Qk,Qh,Qg,Qf],[QA,Qb,Qd,Qa,Qs,Qe,Qf],[QA,Qb,Qd,Qa,Qe,Qn,Qg],[QA,Qb,Qd,Qa,Qe,Qn,Qg,Qf],[QA,Qb,Qd,Qa,Qe,Qn,Kd],[QA,Qb,Qd,Qa,Qe,Qx,Qg,Qf],[QA,Qb,Qd,Qa,Qe,Qx,Qw,Qf],[QA,Qb,Qd,Qa,Qe,Qg,QN],[QA,Qb,Qd,Qa,Qe,Qg,QN,Qf],[QA,Qb,Qd,Qa,Qe,Kd,Qf],[QA,Qb,Qd,Qa,Qh,Qx,Qg,Qf],[QA,Qb,JH,Qa,Qc,Qe,Qf],[QA,Qb,Q5,Qa,Qc,Qe,Qf],[QA,Qb,VC,Qa,Qc,Qe,Qf],[QA,Qb,Qk,Qu,Qc,Qe,Qh,Qf],[QA,Qb,Qa,Qu,Qc,Qe,Qf],[QA,Q4,Qd,Qa,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_2 : LevelN true c0_T 7 c0_d_7_2 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 422 [16099825697863702240,1157672198499997873,15483561464945897583,2168960268738599128,7998725040950411536,4495120461694246496,5664136361905697512,3344068847203641446,9432241870933483744,7928690506335202920,7994435658666339359,873118783848848040,9803782788894027784,1279549999610265719,7718595699097855566,10511795284611478241,6984732168779877134,13898561290720339478,1851506243033506030,16839774950697952878,1613380680986911921,1794239610169123374,16579652242025388862,16095407679539453426,8943579046094136001,2157520118719869670,4851173999600076,2202013773063115231,15884484997780987901,13969917673423700254,17924853312318988062,1567780006911876125,13866491022296337857,2370601214444177389,2477285877213554882,500021802191413094,2163946010893884918,9118678877985440230,16600795312950744294,4469789020402872321,12402334601667862630,1251650999741710817,26671901096936422,4473728362122846054,15861100644179574939,1019467382096904671,2072182569264346336,3358381330775579406,230]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_3 : List (List Nat) := [[QA,Jy,Qd,Qa,Qc,Qe,Qf],[QA,Qd,Qk,Qj,Qc,Qe,Qh,Qf],[QA,Qd,Qa,Qj,Qc,Qe,Qf],[KJ,Qd,Qk,Qa,Qj,Qc,Qe,Qf],[Qi,Qo,Qm,Qb,Qa,Qg,Qf],[Qi,Qo,Qb,Qd,Qk,Qa,Qg],[Qi,Qo,Qb,Qd,Qa,Qx,Qg],[Qi,Qo,Qb,QE,Qa,Qg,Qf],[Qi,Qo,Qb,Qa,Qu,Qc,Qe],[Qi,Qo,Qd,Qa,Qj,Qc,Qe],[Qi,QK,Qb,Qd,Qk,Qa,Qg],[Qi,QK,Qb,Qa,Qu,Qc,Qe],[Qi,QK,Qd,Qa,Qj,Qc,Qe],[Qi,QS,Qb,Qd,Qk,Qc,Qe,Qh],[Qi,QS,Qb,Qd,Qc,Qe,Qh],[Qi,KR,Qb,Qd,Qa,Qg,Qf],[Qi,Qv,Qm,Qb,Qa,Qe,Qg,Qf],[Qi,Qv,Qm,Qb,Qa,Qe,Qf],[Qi,Qv,Qb,Qd,Qk,Qa,Qe,Qg],[Qi,Qv,Qb,Qd,Qa,Q8,Qe,Qg],[Qi,Qv,Qb,Qd,Qa,Jk,Qg,Qf],[Qi,Qv,Qb,Qd,Qa,QW,Qg,Qf],[Qi,Qv,Qb,Qd,Qe,Qh,Qg,Qf],[Qi,Qv,Qb,Qd,Qh,Qg,Qf],[Qi,Qv,Qb,QE,Qa,Qe,Qg,Qf],[Qi,Qt,Qb,Qd,Qk,Qa,Qe],[Qi,Qt,Qb,Qd,Qk,Qa,Qe,Qg],[Qi,Qt,Qb,Qd,Qa,Qe],[Qi,Qt,Qb,Qd,Qa,Qe,Qg],[Qi,Xm,Qb,Qd,Qa,Qe,Qg,Qf],[Qi,Qy,Qb,Qk,Qc,Qe,Qh],[Qi,Qy,Qb,Qa,Qc,Qe,Qn],[Qi,Qy,Qb,Qa,Qe,Qh,Qg,Qf],[Qi,Qy,Qb,Qa,Qh,Qg,Qf],[Qi,Qm,Qb,QC,Qa,Qe,Qg,Qf],[Qi,Qm,Qb,Qk,Qa,Qe,Qg],[Qi,Qm,Qb,Qa,Qe,Qh,Qg,Qf],[Qi,Qm,Qb,Qa,Qe,Qx,Qg],[Qi,Qm,Qb,Qa,Qe,Qw,Qf],[Qi,Qm,Qb,Qa,Qh,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_3 : LevelN true c0_T 7 c0_d_7_3 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 771 [12767312821786586779,2157736453015105545,6773661961284427756,17361129367172935455,2157471667963690013,4680382406079930230,4943330739888135674,12747070283836174233,17429141332918535356,16145941687155010845,5498008928430079505,1139937375569370129,779649461966200606,2157274919420324622,1043496371121680589,14631663085843952104,2026057898993430752,4818638417599717404,17357370909744226762,12253762285479976221,1009054622246035851,2220801493085250015,2458404914314993537,994671603316552672,16069654768370442014,16072789488289318625,16192375921591583201,16270171604822818307,16275871477965458944,4543554658104282756,10151359636183445727,567980485646671624,16104965751229592448,1045643258372196065,17345456394209451803,8133698350000217629,12546456120416330030,208306896935715047,12817878820512812560,12750217834697310143,17433358062613608121,16919387980483006272,18438263947974811121,7867276030063409437,2080133002086702865,17158135967047098849,9664153474648422065,1171364841372376860,9664144536991031104,17428664939934775342,76562160543272465,4472340371369243359,2160250884896538140,15122816835979881503,22568510724972021,16072740151998607839,16915527909318199249,2158932725082050177,2159760653104704353,3311256095371828365,9159742058212162560,428368645350471600,1139340354208596189,12014037130447743006,16073284199802404061,3314582147000094449,9285752957638212704,16070233015017206239,5190994437667159025,12424142740495778244,3322546203449338382,13900006056574020459,12755002625564783087,1076887038939114998,1953078678206565995,1016320014210173713,3310393190018915099,3313808057895530944,16162885859922678240,16145950219440301668,16073008057228851600,2169839107129081090,16234152011876708779,14844672839573843443,5476709135316989124,7740296857568136107,12331118269815722719,12746799631366300331,3164656335139501282,16086343165153186527,17515307551957054738,7002522315303632669,17411443380305990367,16996054977868705053,14631081434171546091,16090037043186360799,12820540779540494866,10511238165852713442,13023200563782138288,18090567309632530388,13900835268230045595,15194939100784300260,1009066714840275637,2157807923869982413,5512737948196593423,3311494907949734732,19649]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_4 : List (List Nat) := [[Qi,Qb,Qd,Ks,Qk,Qe,Qg],[Qi,Qb,Qd,Ka,Qa,Qe,Qg],[Qi,Qb,Qd,QC,Qe,Qh,Qg,Qf],[Qi,Qb,Qd,QC,Qh,Qg,Qf],[Qi,Qb,Qd,Qk,Qa,Jk,Qg],[Qi,Qb,Qd,Qk,Qa,Jm,Qe],[Qi,Qb,Qd,Qk,Qa,Jg,Qe],[Qi,Qb,Qd,Qk,Qa,Qe,Qh,Qg],[Qi,Qb,Qd,Qk,Qa,Qe,Qg,QH],[Qi,Qb,Qd,Qk,Qa,Qe,Qg,Qw],[Qi,Qb,Qd,Qk,Qa,Qe,QH],[Qi,Qb,Qd,Qk,Qa,QW,Qg],[Qi,Qb,Qd,Qk,Qa,Qz,Qg],[Qi,Qb,Qd,Qk,Qa,Qh,Qg],[Qi,Qb,Qd,Qk,JO,Qe,Qg],[Qi,Qb,Qd,Qk,QD,Qc,Qe,Qh],[Qi,Qb,Qd,Qk,Qc,JR,Qe],[Qi,Qb,Qd,Qk,Qc,Qe,Kb],[Qi,Qb,Qd,Qk,Qs,Qe,Qh],[Qi,Qb,Qd,Qk,Qe,Qh,Qg],[Qi,Qb,Qd,Qk,Qh,Qg],[Qi,Qb,Qd,Qa,Q8,Qe,Qg],[Qi,Qb,Qd,Qa,Jk,Qx,Qg],[Qi,Qb,Qd,Qa,QD,Qh,Qg,Qf],[Qi,Qb,Qd,Qa,JR,Qg,Qf],[Qi,Qb,Qd,Qa,Qe,Kb,Qg,Qf],[Qi,Qb,Qd,Qa,Qe,Qn,Qh,Qg],[Qi,Qb,Qd,Qa,Qe,Qn,Qg],[Qi,Qb,Qd,Qa,Qe,Qh,Qx,Qg],[Qi,Qb,Qd,Qa,Qe,Qg,VD],[Qi,Qb,Qd,Qa,Qe,Qg,QN],[Qi,Qb,Qd,Qa,K5,Qg,Qf],[Qi,Qb,Qd,Qa,KS,Qg,Qf],[Qi,Qb,Qd,Qa,QW,Qh,Qg,Qf],[Qi,Qb,Qd,Qa,QW,Qx,Qg],[Qi,Qb,Qd,Qa,Kb,Qg,Qf],[Qi,Qb,Qd,Qa,Qn,Qh,Qg],[Qi,Qb,Qd,Qa,Qh,Qx,Qg],[Qi,Qb,QE,Qk,Qa,Qe,Qg],[Qi,Qb,QE,Qk,Qc,Qe,Qh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_4 : LevelN true c0_T 7 c0_d_7_4 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 842 [16911018679775545056,16718256785140133888,16071660161027747332,3102535331445999698,3312414910916341355,16081800673400776834,3665667843746041314,34623818612006669,16072786400206586591,12745330079270243553,4756891158737039367,8134747785614384910,11902433334432618999,12745203073296282080,16225907489972810774,15361197847250869763,1246945429153702144,16370006175103722720,11241236655383981552,206899549411672220,17302304102964538890,13565650520105025069,3672140189655855806,16093100864843805487,2157271513711971650,13475018584163876063,12975679647524479711,8898551755988398779,8886497031820074875,17296577703511024351,17357138143502988333,5621668816308985629,16178669220698058143,17428649214665951921,16106807598229021711,3310150321559679728,373220291036180579,3312539226853994720,1360102570288106496,17297783151499612640,1526139860671309357,3391457227397207264,11385382436792885006,4963154806096724036,1949513362553380356,279028201255991984,1027121845365697204,12322048888902914536,13992112369711636782,12336237072713909992,229112170136331054,2246718914073329896,7124425448641086175,2679062201744879628,11393527480404799712,4552564076213448936,9386309910759011039,16132507358892056350,1359960655965094178,144923788927512199,14064161167255985966,1995621304771730432,3311820141853073172,4818638626105433967,4984915390247265475,1239298236420529649,17131838315353481951,17875595263354088948,3310337169959128605,3312381991071178626,2463049145416211504,3313148235796651692,16072787075121995571,14188770043861272850,16840061137747578831,94643711664842423,1275132199365824993,279520345749151296,12546110158006391070,3318065366656102059,13513098229933011969,16071305960663083199,17645231012163653378,11552909462119386763,16072788667956145658,13884366686172088850,69771565935423969,2162263080938897423,16306979786400489115,16145012611017715985,281950634055207922,4611941840705911662,5035213136715048990,772618084946141214,4818855097152835243,1309407156690240512,63347589794422638,16090806498137454513,7218691725864074482,2512871350428970480,870002929259699973,8864967394828611592,17901246594014490848,7124416308177281085,16145047383022153741,10102382656071004610,1964418119288348686,12745216632509104155,999706982400]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_5 : List (List Nat) := [[Qi,Qb,QE,Qa,Jm,Qe,Qf],[Qi,Qb,QE,Qa,Qe,Qh,Qg,Qf],[Qi,Qb,QE,Qa,Qe,Qx,Qg],[Qi,Qb,QE,Qa,Qh,Qg,Qf],[Qi,Qb,Qk,Qa,Qu,Qe,Qg],[Qi,Qb,Qk,Qu,Qc,Qe,Qh],[Qi,Qb,Qa,Qu,Qc,Qe,Qz],[Qi,Qb,Qa,Qu,Qc,Qe,Qh],[Qi,Qb,Qa,Qu,Qs,Qe],[Qi,Qb,Qa,Qu,Qe,Qg],[Qi,Q4,Qd,Qa,Qe,Qg,Qf],[Qi,Kc,Qd,Qa,Qe,Qg,Qf],[Qi,Kc,YE,Qa,Qc,Qe,Qf],[Qi,VE,Xn,Qa,Qc,Qe,Qf],[Qi,Qd,Qk,Qa,Qj,Qc,Qe,JG],[Qi,Qd,Qk,Qa,Qj,QI,Qe],[Qi,Qd,Qk,Qa,Qj,Qe,Qg],[Qi,Qd,Qk,Qj,Qc,Qe,Qh],[Qi,Qd,Qa,Vx,Qj,Qc,Qe],[Qi,Qd,Qa,YF,Qj,Qc,Qe],[Qi,Qd,Qa,Qj,Jk,Qc,Qe],[Qi,Qd,Qa,Qj,Qc,Qe,QW],[Qi,Qd,Qa,Qj,Qc,Qe,Qz],[Qi,Qd,Qa,Qj,Qc,Qe,Qh],[Qi,Qd,Qa,Qj,Qs,Qe],[Qi,Qd,Qa,Qj,QI,Qe],[Qi,Qd,Qa,Qj,Qe,Qg],[Qi,QE,Qa,Qj,Qc,Qe],[Qi,Qk,Qa,Qj,Qr,Qc,Qe],[Qi,Qa,Qj,Qu,Qc,Qe],[Qi,Qa,Qj,Qr,Qc,Qe],[Kw,Qt,Qb,Qk,Qa,Qc,Qe,Qf],[Kw,Qt,Qb,Qa,Qc,Qe,Qf],[VF,Qd,Qa,Qj,Qc,Qs,Qe,Qf],[Vy,Qd,Qk,Qj,Qc,Qe,Qh,Qf],[Vy,Qd,Qa,Qj,Qc,Qe,Qh,Qf],[Xo,Qb,Qd,QC,Qe,Qg,Qf],[Qo,Qm,Qb,K6,Qa,Qc,Qg,Qf],[Qo,Qm,Qb,Qk,Qa,Qc,Qg,Qf],[Qo,Qm,Qb,Qa,Qc,Qx,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_5 : LevelN true c0_T 7 c0_d_7_5 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 796 [423549195017565408,9802941122490534718,14186371934485941947,13024486005287026916,12748794224098202804,14064161102491487420,13393739287741383392,16335245100594671845,16275743522649222791,14451843258360133764,1047160441063615985,4232543481623011371,1009460384719036851,16754567056928738827,423822278953303552,3312398522450311342,16176397333084233972,4818586111957999234,1224420446327614972,16367538933372026492,63808924464050184,12360317781597367102,14136218731095461387,3310388846901940959,1016850540964987108,12746965814847072271,8897879237033198055,8897721449232434400,7951025667517094656,12730354586781461419,5643268153475485930,13033433221054062747,12683797975495737580,4681795136296717500,16203862754781965818,14127582006624534780,13899549480433087209,2157266200266415609,17996630629981732958,1061862171335494173,15336929033092812411,13624197345861578228,16072935177873949154,9755605304069359329,3312406334364724728,16077438218040805445,9327763556151458579,892520867669552632,14968733615228942,17357205020294327800,3362458092305403600,1968881250685827045,5971598190752692904,5974656700740393429,22104487379204702,820463569054926308,3683462165517672734,13033450901054915552,9531870135496606186,17177255707278499712,5129028358392811012,17358282962443842536,7124554439693647629,71502765322407561,16361038079410126321,1014120007059082001,3310604138161857247,17370348845126573894,16196683619771639597,6868798122723618034,1027087760909791368,5971507723841260877,5971493155076517542,5758563704931757577,1012977721969663744,15433256113589319146,6137837440335695104,17916777238026706824,16113460516074000002,5056962024324660754,3310424031274623711,16118030845471486054,18304293860273727314,17864042356018158851,13249623420030539309,10069130174422728184,8277350099359585582,2158146909121613318,136540849917977470,3311823778161390303,3310268776149147878,17503441081051553063,65504727530157869,8277385260224393387,3310403140702035717,3312655267421088391,12717472852731816567,996933651958017528,14332348244251962832,16099557205768319210,16078958982330268209,16075350346030772337,13195013883186753905,4495683193968390624,14784755617653287787,17955585988745506291,16099040655183233170,15122806144648549250,173756671617802]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_6 : List (List Nat) := [[Qo,Qm,Qb,Qa,Ql,Qg,Qf],[Qo,Qb,Qd,QC,Ql,Qg,Qf],[Qo,Qb,Qd,Qa,Qc,Qg,QH,Qf],[Qo,Qb,Qd,Qa,QV,Qg,Qf],[Qo,Qb,Qd,Qa,Qs,Qg,Qf],[Qo,Qb,JH,Qa,Qc,Qg,Qf],[Qo,Qb,Kl,Qa,Qc,Qg,Qf],[Qo,Qb,Qa,Qu,Qc,Qg,Qf],[Qo,Q4,Qd,Qa,Qc,Qg,Qf],[Qo,Qd,Qa,Qj,Qc,QI,Qe,Qf],[Qo,Qd,Qa,Qj,Qc,Qg,Qf],[Qo,Qa,Qj,Qr,Qc,Qe,Qf],[QK,Qm,Qb,Qk,Qa,Qc,Qg,Qf],[QK,Qb,Qd,Qa,Qc,Qg,QH,Qf],[QK,Qb,Qd,Qa,Qs,Qg,Qf],[QK,Qb,Qa,Qu,Qc,Qg,Qf],[QK,Qd,Qa,Qj,Qc,QI,Qe,Qf],[QK,Qd,Qa,Qj,Qc,Qg,Qf],[QK,Qa,Qj,Qr,Qc,Qe,Qf],[QS,Qb,Qd,Qk,Qc,Qe,Qn],[QS,Qb,Qd,Qk,Qc,Qe,Qn,Qh],[QS,Qb,Qd,Qk,Qc,Qe,Qw,Qf],[QS,Qb,Qd,Qk,Qc,Qh,Qg,Qf],[QS,Qb,Qd,Qa,Qc,Qe,Qn],[QS,Qb,Qd,Qc,Qs,Qe,Qh,Qf],[QS,Qb,Qd,Qc,Qe,Qn],[QS,Qb,Qd,Qc,Qe,Qn,Qh],[QS,Qb,Qd,Qc,Qh,Qg,Qf],[QS,Qd,Qj,Qc,Qe,Qh,Qf],[KR,Qb,QE,Qa,Qc,Qe,Qf],[JZ,Qb,Qd,QC,Qc,Qh,Qg,Qf],[JZ,Qb,Qd,QC,Qc,Qg,Qf],[JZ,Qb,Qd,Qa,Qc,Qg,Qf],[JZ,Qb,Qd,Qc,Qh,Qg,Qf],[KA,Qb,Qd,Qa,Qc,Qg,Qf],[VG,Qm,Qb,Qa,Qc,Qe,Qf],[Qv,Q0,Qb,Qd,Qc,Qe,Qf],[Qv,Qm,Qb,K6,Qa,Qc,Qe,Qf],[Qv,Qm,Qb,K6,Qc,Qe,Qf],[Qv,Qm,Qb,Qk,Qa,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_6 : LevelN true c0_T 7 c0_d_7_6 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 549 [1842220098582398177,4494625344778087921,2168817003806503137,16077305328613573344,3321317728326655858,16293478656147067104,828118905412221697,12889460475586207806,16268092690329899488,6353998867588046595,2162341423836237328,17381505184659536545,17295655313334201629,15122821503451674669,352704229157220543,16388048317537137631,7506922101316005361,3311487958726413067,9812763842665512120,9350000721353796459,17298273129645404168,16311484258562648109,3322581227184566272,1010180564396918496,17455251626223598241,2513216030905622045,685355287765184736,495922685225227550,352704229194140430,16388048317537203167,3311523462871789041,3666132277417151432,8566042835138242398,3581262067123019790,795860648477666803,1692464743916576379,3310347420755897841,640037933917671705,7932793563873863438,353305942537672928,2157251906624025390,17883216120350052510,13395691249901371623,17502974084212723888,1204397355279791901,63523313482262286,12819224957256958687,3687897453822098929,16082355044898246155,3311053020546153441,2161975615180518185,81017634786685407,17357224236611191263,7744271543528843805,1009622915426944302,3314052424025374945,18239035200021337433,16212991712868422624,7845797553677459302,16077511049521029942,13444053824087833746,5650626104153157116,1613100170019219425,1717526256174621342,17072053732666584561,17372314777898740587,16275745870059346477,13]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_7 : List (List Nat) := [[Qv,Qm,Qb,Qa,Q8,Qc,Qe,Qf],[Qv,Qm,Qb,YG,Qc,Qe,Qf],[Qv,Qm,Qb,Qc,Qe,Qh,Qf],[Qv,Qm,Qb,Qc,Qe,Qw,Qf],[Qv,Qm,Qb,Qc,Qh,Qg,Qf],[Qv,Qm,Qb,Ql,Qe,Qg,Qf],[Qv,Qb,Qd,Qa,Qc,Qe,QH,Qf],[Qv,Qb,Qd,Qa,Qc,Qz,Qg,Qf],[Qv,Qb,Qd,Qa,JT,Qe,Qg,Qf],[Qv,Qb,Qd,Qa,Qs,Qe,Qg,Qf],[Qv,Qb,Qd,Qa,YH,Qe,Qg,Qf],[Qv,Qb,JH,Qa,Qc,Qe,Qf],[Qv,Qb,Kl,Qa,Qc,Qe,Qf],[Qv,Qb,Q5,Qa,Qc,Qe,Qf],[Qv,Qb,Qa,Qu,Qc,Qe,Qf],[Qv,Qb,Qa,Xp,Qc,Qe,Qf],[Qv,Q4,Qd,Qa,Qc,Qe,Qg,Qf],[Qv,Q4,Qd,Qa,Qc,Qe,Qf],[Qv,Qd,Qa,Qj,Qc,Qe,Qg,Qf],[Qv,Qd,Qa,Qj,Qc,Qe,Qf],[Qt,Qm,Qb,Qk,Qa,Qc,Qe,Qf],[Qt,Qm,Qb,Qa,Qc,Qe,Qf],[Qt,Qb,Qd,Qk,Qc,Qe,Qh,Qf],[Qt,Qb,Qd,Qk,Qc,Qh,Qg,Qf],[Qt,Qb,Qd,Qa,Qc,Qe,Qz,Qf],[Qt,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[Qt,Qb,Qd,Qa,Qc,Qe,QH,Qf],[Qt,Qb,Qd,Qa,Qc,Qe,Qw,Qf],[Qt,Qb,Qd,Qa,Qc,Qz,Qg,Qf],[Qt,Qb,Qd,Qa,Qc,Qh,Qg,Qf],[Qt,Qb,Qd,Qa,Qs,Qe,Qg,Qf],[Qt,Qb,Qd,Qa,Ql,Qe,Qg,Qf],[Qt,Qb,Qd,Qc,Qe,Qh,Qf],[Qt,Qb,Qd,Qc,Qh,Qg,Qf],[Qt,Qb,Qa,Qu,Qc,Qe,Qf],[Qt,Qd,Qa,Qj,Qc,Qe,Qg,Qf],[Qt,Qd,Qa,Qj,Qc,Qe,Qf],[KO,Qb,Qd,Qk,Qc,Qe,Qh,Qf],[KO,Qb,Qd,Qc,Qe,Qh,Qf],[QX,Qm,Qb,Qk,Qa,Qc,Qe,Qg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_7 : LevelN true c0_T 7 c0_d_7_7 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 435 [16626975225089364411,14119882963923693012,17023075333519029730,1022283989640622060,17072039040475066598,12469926282220411183,2159026191635181997,1052468088201668111,2432436421709444322,6981653503785706286,14114877239960089313,15937707050204529121,3322774568732517998,16267250953590558429,16221433892213636625,17749212926434201091,2189568752379520285,3039354568838680490,17357080480566075648,2162556711189219885,262017529409085665,9956891090506227216,15942494181946220540,16622787405435494430,5700988418322001365,15505323570031038899,2078331721751423772,2082683907179772706,17428656464765050731,7740416153817821191,4471141816245215368,13771431249564408860,2159506811539404720,2021607287517405407,8897706515800244703,3313716711982768333,8411791490381045760,3310263835472821687,17849931291572502544,64941619215559213,13898194671541825008,2039037656004212401,6998015340918470670,12809046711457217711,3322631908774495926,6498114180525980847,10303195822003645615,206887276727096032,3310392827340233991,17429089085076725578,2590202202638292781,17346227466009770543,1535868407803583021,12615086329921416689,2585521566240459516,1629858487102]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_8 : List (List Nat) := [[QX,Qm,Qb,Qc,Qe,Qh,Qg,Qf],[QX,Qm,Qb,Qc,Qh,Qg,Qf],[Q0,Qb,Qd,QC,Qc,Qe,Qw,Qf],[Q0,Qb,Qd,QC,Qc,Qe,Qf],[Q0,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[Q0,Qb,Qd,Qa,Qc,Qe,Qf],[Q0,Qb,Qd,Qc,Qe,Qg,Qf],[Q0,Qb,Qd,Qc,Qe,Qw,Qf],[Q0,Qb,Qd,Qc,Qe,Qf],[JS,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[JS,Qb,Qd,Qc,Qe,Qh,Qg,Qf],[JS,Qb,Qd,Qc,Qh,Qg,Qf],[KQ,Qy,Qb,Qa,Qc,Qf],[KQ,Qb,Qd,Qa,Qc,Qn],[KB,Qb,Qa,QD,Qc,Qe,Qh,Qf],[KK,Qb,Qk,Qa,Qc,Jg,Qe,Qf],[Xq,Qb,Qa,Qc,Qe,Kb,Qf],[Qy,Qb,QC,Qc,Qe,Qh,Qf],[Qy,Qb,QC,Qc,Qh,Qg,Qf],[Qy,Qb,Qk,Qa,Qc,Qe,Qn],[Qy,Qb,Qk,Qc,Qs,Qe,Qh,Qf],[Qy,Qb,Qk,Qc,Qe,Qn,Qh],[Qy,Qb,Qk,Qc,Qe,Qh,Qg,Qf],[Qy,Qb,Qk,Qc,Qh,Qg,Qf],[Qy,Qb,Qa,Qc,Qe,Qn,Qz],[Qy,Qb,Qa,Qc,Qe,Qn,Qg],[Qy,Qb,Qa,Qc,Qe,Qn,Qg,Qf],[Qy,Qb,Qa,Qc,Qe,Qn,Kd],[Qy,Qb,Qa,Qc,Qe,Qh,Qx,Qf],[Qy,Qb,Qa,Qc,Qe,QN],[Qy,Qb,Qa,Qc,Qe,QN,Qf],[Qy,Qb,Qa,Qc,Qe,Kd,Qf],[Qy,Qb,Qa,Qc,Qh,Qx,Qg,Qf],[Qy,Qb,Qa,Q7,Qh,Qf],[Qy,Qk,Qj,Qc,Qe,Qh,Qf],[Qy,Qa,Qj,Qc,Qe,Qh,Qf],[Qm,Qb,QC,Qa,Qc,Qe,Qw,Qf],[Qm,Qb,QC,Qa,Qc,Qh,Qg,Qf],[Qm,Qb,QC,Qa,Ql,Qe,Qg,Qf],[Qm,Qb,QC,Qc,Qe,Qh,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_8 : LevelN true c0_T 7 c0_d_7_8 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 528 [15084440682135348913,2167573654403944940,2157525632651763936,16211302733397557356,16095303471954133442,64933726117561778,2515873867331665182,2158756799320243985,7935877670153097815,6918177756192576736,7044129411652771739,5651915137710374702,1009411493389721755,1228125837003584993,2159389248805863654,1281043139416494584,556106620529373663,16586216403857760016,8866709428125546418,16103600195552110203,1043443703913822898,13669233141029406640,17295999270872886775,1010401905217674029,34636819191022047,16285858558201958011,3310444462018003343,18229660865110662940,13384645082879345375,16515612774503415753,2169677465854143163,12514709589583618865,12889051505295999457,16514254543691604425,16265808743099379987,6626412631150439939,18159322303232262879,14041996802411016539,16365555346397933097,2508555510417048097,14829527757368778539,1640118520347823836,13898428275276647179,5502323361639837172,3319965718863048162,6565674724488187532,10144672579638665446,5543981687801765646,431800425533301580,14041973070252696032,7430358856152391156,2801253253863432462,16176223141830320494,5430265767062941200,1360974385028083193,12915412094747338030,3580889109334536416,16545149649048113887,6779013850422382132,17632223917502312674,17634261584180603437,7740296253444938029,12712514055490814147,7401306332179879606,438595610197]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_9 : List (List Nat) := [[Qm,Qb,QC,Qc,Qe,Qw,Qf],[Qm,Qb,QC,Qc,Qh,Qg,Qf],[Qm,Qb,QC,Qc,Qh,Qf],[Qm,Qb,QC,Ql,Qe,Qg,Qf],[Qm,Qb,KT,Qa,Qc,Qe,Qg,Qf],[Qm,Qb,Qk,Qa,Qc,Qe,Qx],[Qm,Qb,Qk,Qa,Qc,Qe,Qx,Qg],[Qm,Qb,Qk,Qa,Qc,Qe,QH,Qf],[Qm,Qb,Qk,Qa,Qc,Qe,Qw,Qf],[Qm,Qb,Qk,Qa,Qc,Qz,Qg,Qf],[Qm,Qb,Qk,Qa,Qc,Qh,Qg,Qf],[Qm,Qb,Qk,Qa,Qs,Qe,Qg,Qf],[Qm,Qb,Qk,Qa,Ql,Qe,Qg,Qf],[Qm,Qb,Qk,Qc,Qe,Qh,Qg,Qf],[Qm,Qb,Qk,Qc,Qh,Qg,Qf],[Qm,Qb,Qa,Q8,Qc,Qe,Qg,Qf],[Qm,Qb,Qa,Q8,Qc,Qe,Qf],[Qm,Qb,Qa,K7,Qc,Qe,Qg,Qf],[Qm,Qb,Qa,K7,Qc,Qe,Qf],[Qm,Qb,Qa,JO,Qe,Qg,Qf],[Qm,Qb,Qa,Qc,Qe,K8,Qg,Qf],[Qm,Qb,Qa,Qc,Qe,Qn],[Qm,Qb,Qa,Qc,Qe,Qn,Qh],[Qm,Qb,Qa,Qc,Qe,Qn,Qg],[Qm,Qb,Qa,Qc,Qe,Qn,Qg,Qf],[Qm,Qb,Qa,Qc,Qe,Qh,Qx,Qf],[Qm,Qb,Qa,Qc,Qe,Qx,Qw,Qf],[Qm,Qb,Qa,Qc,Qe,Qg,VD,Qf],[Qm,Qb,Qa,Qc,Qe,Qg,QN],[Qm,Qb,Qa,Qc,Qe,Qg,QN,Qf],[Qm,Qb,Qa,Qc,Qe,Qg,K9,Qf],[Qm,Qb,Qa,Qc,Qe,QN],[Qm,Qb,Qa,Qc,Qe,QN,Qw],[Qm,Qb,Qa,Qc,Qe,QN,Qw,Qf],[Qm,Qb,Qa,Qc,Qe,QN,Qf],[Qm,Qb,Qa,Qc,Qe,K9,Qf],[Qm,Qb,Qa,Qc,Qe,QH,Qf],[Qm,Qb,Qa,Qc,Qn,Qh,Qg],[Qm,Qb,Qa,Qc,Qn,Qh,Qg,Qf],[Qm,Qb,Qa,Qc,Qz,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_9 : LevelN true c0_T 7 c0_d_7_9 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 558 [8044237500307267686,16624490927450284446,2390832949154754032,4474352971744230,12483510405924781648,13382923368507764830,1043478328661557478,16616891383812941467,16208523160145591040,18171447117746144872,11221823186272375519,9019596296346792422,15001822410326224371,16117275733045794518,15123896570975290386,1360047507574173180,18217872893527461317,5561365058586127661,18176247038473208028,15195105238003670964,145191468234452473,18347423963761671231,9092058950319405,13093955192122707563,278957979782216629,18221232997842869468,13066824930352184621,15878527405581517078,949684855067593742,5484590450471001932,7739011354332015630,15471757060580748395,15194886679466525165,6981157769338838540,2084551886103454222,12352848074117603374,12748212526512202254,16262750481189825213,16771651502030586159,6583738428178949556,16241684615788749086,2189055495738887777,7349975038510477791,1359921854852993503,16148530594585533290,21476744216241840,13019923019429056331,1124663016406647033,1612827091771744480,7881546305269470816,14988233382634969856,1039765726791861974,12889158914326577382,7920713467149408222,16169843367849877760,16583948075586817571,16631794427641269760,9011956677030398720,15478879439154054142,10096552359271140870,16643983146660822412,16221523358247708368,7909129507096571381,21475929158180622,1212276483155889804,13898303260950470129,10838988783432290308,14043928071421976800,228]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_10 : List (List Nat) := [[Qm,Qb,Qa,Qc,Qh,Qx,Qg,Qf],[Qm,Qb,Qa,Qc,Qh,Qx,Qf],[Qm,Qb,Qa,JU,Qe,Qg,Qf],[Qm,Qb,Qa,Xr,Qe,Qg,Qf],[Qm,Qb,Qa,QT,Ql,Qg,Qf],[Qm,Qb,Qa,Q7,Ql,Qe,Qf],[Qm,Qb,Qa,QV,Ql,Qe,Qg,Qf],[Qm,Qb,Qa,QV,Qe,Qg,Qf],[Qm,Qb,Qa,Qs,Qe,Qg,Qf],[Qm,Qb,Qa,Ql,Qe,Qx,Qg,Qf],[Qm,Qb,Qa,Ql,Qe,Qx,Qf],[Qm,Qb,Qa,Ql,Qh,Qg,Qf],[Qm,Q4,Qa,Qc,Qe,Qg,Qf],[Qm,Q4,Qa,Qc,Qe,Qf],[Qm,Vz,Qa,Qc,Qe,Qg,Qf],[Qm,Qk,Qa,Qj,Qc,Qe,Qg,Qf],[Qm,Qa,Qj,Qc,Qe,Qg,Qf],[Ky,Qb,Qk,Qa,Qc,Qe,QH,Qf],[Ky,Qb,Qa,Qc,Qe,QH,Qf],[Jt,Qb,QC,Qc,Qe,Qw,Qf],[Jt,Qb,Qa,Qc,Qe,Qn],[Jt,Qb,Qa,Qc,Qe,Qx,Qw,Qf],[Jt,Qb,Qa,Qc,Qe,Qg,QN],[Jt,Qb,Qa,Qc,Qe,Qg,QN,Qf],[Jt,Qb,Qa,Qc,Qe,QN],[Jt,Qb,Qa,Qc,Qe,QN,Qf],[Qb,Xs,Qa,Qc,Qh,Qg,Qf],[Qb,Qd,Xt,Qc,Qe,Qf],[Qb,Qd,Km,Qc,Qe,Qn],[Qb,Qd,Km,Qc,Qe,Qn,Qh],[Qb,Qd,Xu,Qc,Qe,Qf],[Qb,Qd,Ka,Qc,Qh,Qg,Qf],[Qb,Qd,QC,Qc,Qe,Qn,Qh],[Qb,Qd,QC,Qc,Qe,QN,Qw],[Qb,Qd,QC,Qc,Qn,Qh,Qg],[Qb,Qd,QC,JU,Qe,Qg,Qf],[Qb,Qd,QC,Q7,Qe,Qw,Qf],[Qb,Qd,QC,Q7,Qh,Qg,Qf],[Qb,Qd,QC,Ql,Qh,Qg,Qf],[Qb,Qd,KT,Qc,Qe,Qw,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_10 : LevelN true c0_T 7 c0_d_7_10 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 485 [1359969108252106347,12745220944435138572,5621005665389858822,895764298228613243,14334613338166797838,13106070899532296416,16198973002078881462,170574806785047988,16108581954994105167,16999719063194054514,1074986698658733858,11209705798260937439,13744623289949050142,563758225112850681,436809425173605199,3312645508628943118,1268113029239607788,8476949858538207,6924334963326825194,8867035388911889910,16527859828109174395,2205952389419027105,14897951745355205695,12745234563441700350,16347894210646372578,16071520640043971795,16135603568666152914,5570440310444199186,1021736814562697951,5552387822864444912,1020925194138495758,16076837894399753516,2039705120710397714,3269100888574316774,1203269314061525534,8897721031753006625,6926502204514636464,13020153008231586590,7362590444085943065,7937277739694981089,7931380796976520961,16696216139681763552,2521576329738452545,6800690721794717152,17356903780242780135,1010264389718887981,13969885030483792607,12745330079272168201,3739691937526849767,1246140235243708974,1360329177432985824,11177379810708422686,2368961732098812718,17301737033008788191,2026175553080393789,16072785090745074990,1218137801659973809,3314896776238129006,4494661015757193233,26112]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_11 : List (List Nat) := [[Qb,Qd,KT,Qc,Qh,Qg,Qf],[Qb,Qd,KT,Ql,Qe,Qg,Qf],[Qb,Qd,YI,Qc,Qh,Qg,Qf],[Qb,Qd,Qk,Qa,QD,Qc,Qe],[Qb,Qd,Qk,QD,Qc,Qe],[Qb,Qd,Qk,QD,Qc,Qe,Qh],[Qb,Qd,Qk,Qc,YA,Qe,Qh,Qf],[Qb,Qd,Qk,Qc,Qe,Qh,Qx],[Qb,Qd,Qk,Qc,Qe,Qh,Qx,Qg],[Qb,Qd,Qk,Qc,Qe,Qh,QN],[Qb,Qd,Qk,Qc,Qe,Qh,Kd],[Qb,Qd,Qk,Qc,Qn,Qh,Qg],[Qb,Qd,Qk,Qc,Qh,Qx,Qg],[Qb,Qd,Qk,Qc,Qh,Qg,QH,Qf],[Qb,Qd,Qk,Qs,Qe,Qh,Qg,Qf],[Qb,Qd,Qk,Qs,Qh,Qg,Qf],[Qb,Qd,Qk,Ql,Qh,Qg,Qf],[Qb,Qd,Qa,Xv,Qc,Qf],[Qb,Qd,Qa,QD,Qc,Qe,Qn],[Qb,Qd,Qa,QD,Qe,Qh,Qg,Qf],[Qb,Qd,Qa,QD,Qe,Qg,Qf],[Qb,Qd,Qa,QD,Qh,Qg,Qf],[Qb,Qd,Qa,QD,Qg,Qf],[Qb,Qd,Qa,Qc,Yx,Qe,Qf],[Qb,Qd,Qa,Qc,Qe,KS,Qn],[Qb,Qd,Qa,Qc,Qe,QW,Qn],[Qb,Qd,Qa,Qc,Qe,Xw,Kb],[Qb,Qd,Qa,Qc,Qe,Qn,QH],[Qb,Qd,Qa,Qc,Qe,Qz,Qx],[Qb,Qd,Qa,Qc,Qe,Qz,QN],[Qb,Qd,Qa,Qc,Qe,Qx,QH],[Qb,Qd,Qa,Qc,Qe,QN,Va],[Qb,Qd,Qa,Qc,Qe,QN,QH],[Qb,Qd,Qa,Qc,Qn,Qz,Qg],[Qb,Qd,Qa,Qc,Qz,Qx,Qg],[Qb,Qd,Qa,YJ,Qe,Qg,Qf],[Qb,Qd,Qa,YK,Qe,Qg,Qf],[Qb,Qd,Qa,YL,Qe,Qg,Qf],[Qb,Qd,Qa,YM,Qe,Qg,Qf],[Qb,Qd,Qa,JU,J2,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_11 : LevelN true c0_T 7 c0_d_7_11 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 579 [12745293462238053862,3683489160445822646,11190888463371026075,13072751323189076014,16696733539331080422,1431864173406129681,16153876282544426510,17356888426041721106,17646244637182000685,18323663299522371901,16721374977855471872,16460425693132459585,15005418783646806289,12762774669563715345,16278311367032566042,1581571881607175808,16076496836493246526,8087892160212236145,5489311700726182112,17297898589835522792,8897738762414521389,13034066102427246609,2163382591204431799,59355009988497635,16166284325378978094,17328579373182950897,16072792932854474269,6642229872690067698,1009319647485227232,2164755735198601951,13236326123742441951,8863122747013401815,3351574230074598367,17334423068817421103,4463595280812478525,4408443957683478545,16170787921265029344,554189121549720432,16077293371382620539,1010164071943504403,9799851678552481537,94545334148924129,16148514280539490046,16081819769492992278,10164062378596891122,16069099378554302891,2440685650676959730,17500794512808612074,5400624636518096452,12762793498641299169,2153529029583626010,202429943108283633,13775930786771948064,4675527851900068559,1157440812786324478,568701696114372080,6847439894204071488,7631612549294588651,6931004910057021502,16158461617570245678,1035843736419638115,2443341395943918048,2371058230957827630,17743623869312524478,16608003352611020333,64754646948154881,8871637065310266894,11172869813679941243,2189558996429824334,17789304710391292898,16590703479054421588,11783]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_12 : List (List Nat) := [[Qb,Qd,Qa,JT,Qe,Qx,Qg],[Qb,Qd,Qa,JT,QW,Qg,Qf],[Qb,Qd,Qa,JT,Qh,Qg,Qf],[Qb,Qd,Qa,Jm,QV,Qe,Qf],[Qb,Qd,Qa,Jm,Qs,Qe,Qf],[Qb,Qd,Qa,Jg,QV,Qe,Qf],[Qb,Qd,Qa,Jg,Qs,Qe,Qf],[Qb,Qd,Qa,Q7,Qn,Qh],[Qb,Qd,Qa,YN,Qe,Qg,Qf],[Qb,Qd,Qa,QV,Qe,Qx,Qg],[Qb,Qd,Qa,QV,Qe,Qg,QH,Qf],[Qb,Qd,Qa,QV,Qh,Qg,Qf],[Qb,Qd,Qa,Qs,Qe,Qz,Qg,Qf],[Qb,Qd,Qa,Qs,Qe,Qh,Qg,Qf],[Qb,Qd,Qa,Qs,Qe,Qx,Qg],[Qb,Qd,Qa,Qs,Qz,Qg,Qf],[Qb,Qd,Qa,Qs,Qh,Qg,Qf],[Qb,Qd,Qa,Ql,Qz,Qg,Qf],[Qb,Qd,Q8,Qc,Qe,Qh,Qg,Qf],[Qb,Qd,Q8,Qc,Qe,Qh,Qf],[Qb,Qd,Q8,Qc,Qh,Qg,Qf],[Qb,Xx,Qa,Qc,Qe,Qw,Qf],[Qb,JH,Qa,Qc,Qe,Qw,Qf],[Qb,JH,Qa,Qc,J2,Qg,Qf],[Qb,JH,Qa,Qc,Qh,Qg,Qf],[Qb,JH,Qa,JU,Qe,Qg,Qf],[Qb,JH,Qa,Ql,Qe,Qg,Qf],[Qb,Kl,Qa,Qc,Qe,Qw,Qf],[Qb,Kl,Qa,Qc,Qh,Qg,Qf],[Qb,Kl,Qa,Ql,Qe,Qg,Qf],[Qb,VH,Qa,Qc,Qe,Qn],[Qb,YO,Qa,Qc,Qe,Qn],[Qb,YO,Qa,Qc,Qe,Qn,Qh],[Qb,Q5,Qa,Qc,Qe,J2,Qf],[Qb,Q5,Qa,Qc,Qe,Qn],[Qb,Q5,Qa,Qc,Qe,Qn,Qh],[Qb,Q5,Qa,Qc,Qe,Qw,Qf],[Qb,Q5,Qa,Qc,Qh,Qg,Qf],[Qb,Q5,Qa,Ql,Qe,Qg,Qf],[Qb,Xy,Qa,Q7,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_12 : LevelN true c0_T 7 c0_d_7_12 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 440 [2158315205939823334,64754663139872407,423688434510585646,8897756100179140878,139543290619753698,2232745285391737467,9079977999558679296,11200020027947044467,18443048658143228702,614425227428929069,1707111033450510256,2162010593342709614,16370438415512436961,1009341779151891971,12699578897660812155,1009905526753950587,8863219504195837442,77371178023838075,8863433719450624016,153125560190365922,8863662413674578464,16623041373260295665,1216620632222859537,12758149993723923969,11758319049280197094,514499979640508640,16254319060133551632,17086461810556227072,16180890198058479124,16145651702419185248,16613252254960459362,2443687554667569350,16162993818186080286,15051080952069936850,16168169368943747558,13033450974371389026,16144982455578790329,85535080619376145,2572596501496399614,16141743663530007326,12713626645267431001,16551258849587102945,3255547188932996609,16581740416226173485,136847442221534723,279836712534943310,16191021087075657742,9]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_13 : List (List Nat) := [[Qb,Xz,Qa,Qc,Jm,Qe,Qf],[Qb,YP,Qa,Qc,Qe,Qh,Qf],[Qb,YP,Qa,Qc,Qe,Qf],[Qb,VC,Qa,Qc,Qe,Qn],[Qb,VC,Qa,Qc,Qe,Qn,Qh],[Qb,QE,Qk,Qa,Jk,Qc,Qe],[Qb,QE,Qa,JO,Qe,Qg,Qf],[Qb,QE,Qa,Jk,Qg,Qf],[Qb,QE,Qa,QD,Qc,Qe,Qh,Qf],[Qb,QE,Qa,Qc,JR,Qe,Qf],[Qb,QE,Qa,Qc,Qe,K5,Qf],[Qb,QE,Qa,Qc,Qe,KS,Qf],[Qb,QE,Qa,Qc,Qe,QW,Qh,Qf],[Qb,QE,Qa,Qc,Qe,Kb,Qf],[Qb,QE,Qa,Qc,Qe,Qn],[Qb,QE,Qa,Qc,Qe,Qn,Qh],[Qb,QE,Qa,Q7,Qe,Qf],[Qb,Qk,Qa,JF,Qc,Qe,Qg,Qf],[Qb,Qk,Je,Qu,Qc,Qe,Qf],[Qb,Qk,Qu,Qc,Qe,Qn,Qh],[Qb,Qk,Qu,Qc,Qe,Qh,Qg,Qf],[Qb,Qk,Qu,Qc,Qe,Qh,Qw,Qf],[Qb,Qk,Qu,Qc,Qh,Qg,Qf],[Qb,Qa,JN,Je,VI,Qc,Qe],[Qb,Qa,JN,VI,Qc,Qe],[Qb,Qa,KP,Qu,Qc,Qe,Qf],[Qb,Qa,Je,Qu,Qc,Qe,Qf],[Qb,Qa,Je,VI,Qc,Qe,Qf],[Qb,Qa,JF,Qc,Qe,Qg,Qf],[Qb,Qa,Ys,Qc,Qe,Qg,Qf],[Qb,Qa,Qu,Qc,Jm,Qe,Qf],[Qb,Qa,Qu,Qc,Jg,Qe,Qf],[Qb,Qa,Qu,Qc,Qe,Qn],[Qb,Qa,Qu,Qc,Qe,Qn,Qz],[Qb,Qa,Qu,Qc,Qe,Qn,Qh],[Qb,Qa,Qu,Qc,Qe,Qz,Qg,Qf],[Qb,Qa,Qu,Qc,Qe,Qz,QH,Qf],[Qb,Qa,Qu,Qc,Qe,Qh,Qg,Qf],[Qb,Qa,Qu,Qc,Qe,Qg,QH,Qf],[Qb,Qa,Qu,Qc,Qe,Qg,Qw,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_13 : LevelN true c0_T 7 c0_d_7_13 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 455 [4463094584144133643,16153990614295969922,1990038135014482361,18302963007001452670,1009283173333211910,16089919038379918056,9358495676780266499,13321685348661724127,2297977394847403196,12686154182796658545,2179744435296913849,15205242563634455552,4819025600347766494,5621622491191167806,16433076405522390987,18325199526090448369,4746809953132273664,1963106407818649758,3316023373558977278,18327082223966100251,4551779622349037604,18360824628113490636,3314296090519374381,16730311730265632884,12889331937092821172,1431931594756273120,13093573862106456512,12716759844513510155,77650938753241319,14775414138458606350,4818585555992059376,6574710131219172872,352087820534341694,16158452903852629838,859634340024660287,5623603986699446334,16191250373751650784,14119878508419980804,16135531069081382124,17018543077596250530,3166098639293262654,16149392595015823422,10677454442442162422,11830376358048830432,16149376366475785696,13538018589269156017,16158382290026639329,16551538275328602223,9286616923024449975,1045313623915453198,18315891315734720736,16126297345433318370,18193833838362147906,1155086309122767100,4818794555443431376,27680247310]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_14 : List (List Nat) := [[Qb,Qa,Qu,Qc,Qe,QH,Qf],[Qb,Qa,Qu,Qc,Qe,Qw,Qf],[Qb,Qa,Qu,Qc,Qz,Qg,Qf],[Qb,Qa,Qu,Qc,Qh,Qg,Qf],[Qb,Qa,Qu,Qs,Qe,Qg,Qf],[Qb,Qa,Qu,Ql,Qe,Qg,Qf],[Qb,Qu,Qc,Qs,Qe,Qh,Qf],[Qb,Qu,Qc,Ql,Qe,Qh,Qf],[XA,Qd,Qa,Qc,Qe,Qg,Qf],[Q4,Qd,Qa,Qc,Qe,Qw,Qf],[Q4,Qd,Qa,Qc,J2,Qg,Qf],[Q4,Qd,Qa,Qc,Qh,Qg,Qf],[Q4,Qd,Qa,JU,Qe,Qg,Qf],[Q4,Qd,Qa,Ql,Qe,Qg,Qf],[Q4,JH,Qa,Qc,Qe,Qg,Qf],[Q4,K4,Qa,Qc,Qe,Qg,Qf],[Q4,K4,Qa,Qc,Qe,Qf],[J0,Qd,Qa,Qc,Qe,Qn],[J0,Qd,Qa,Qc,Qe,Qn,Qh],[J0,Qd,Qa,Qc,Qe,Qg,Qf],[J0,Q5,Qa,Qc,Qe,Qf],[J0,VA,Qa,Qc,Qe,Qf],[XB,Qd,Qa,Qc,Qe,Qf],[Kc,Qd,Qa,Jk,Qc,Qe,Qf],[Kc,Qd,Qa,Qc,Qe,QW,Qf],[Kc,QE,Qa,Qc,Qe,Qf],[Kc,YE,Qa,Qc,Qe,Qf],[VE,QE,Qa,Qc,Qe,Qf],[Jy,Qd,Qa,Qc,Qe,Qn],[Jy,Qd,Qa,Qc,Qe,Qn,Qh],[Jy,Qd,Qa,Qc,Qe,Qh,Qf],[Jy,Qd,Qa,Qc,Qe,Qf],[Qd,Qk,Qa,Qj,Qc,Yz,Qe,Qf],[Qd,Qk,Je,Qj,Qc,Qe,Qf],[Qd,Qk,Qj,Qc,QI,Qe,Qh,Qf],[Qd,Qk,Qj,Qc,Qe,Qn,Qh],[Qd,Qk,Qj,Qc,Qe,Qh,JG,Qf],[Qd,Qk,Qj,Qc,Qe,Qh,Qg,Qf],[Qd,Qk,Qj,Qc,Qe,Qh,Qw,Qf],[Qd,Qk,Qj,Qc,Qh,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_14 : LevelN true c0_T 7 c0_d_7_14 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 519 [16752684100403753439,16175537945340481024,1218398787858786257,11388720351806742542,373219189516722381,4463370613524116448,9939462932134027553,4467943423562879262,4463089079223760113,9358516175156797457,2171275219912310280,2886528085428147167,16555210150030401582,4463089079458053939,3310674437093777425,16554954388794290213,2657442781293850130,15702396177476217646,280980208969714137,11177506900166136126,16239529320675336270,8885041202974494210,17009900508473629454,16158393058593553920,18162786420846223392,7111947835270553792,16081968261064796750,17755919727854485105,13035152548366080045,6190846755629895177,1431931607841706238,3739705119405919795,16149488123543156286,3353176890136240950,16883535270232610272,112565551952363093,16138400750436550398,1432011506625937265,18303728691612163716,6819828477423772929,1800948325844848613,16107370775546204128,4463524492417758483,4469790602831196273,17789269655430114801,16105221845633927197,1086177481135878273,16177457206238121476,13565106166053666467,17455857676036770748,2584800655962998557,17230577014764632204,3310448357868963968,17455375140993097525,17431197756164333363,12962254741091334445,2584814617020318289,13550919661427346371,12743548611714907068,17849929384938339079,6683737366178861,16070130857075287007,16179197887162223266,34629878393679344]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_15 : List (List Nat) := [[Qd,Qa,JN,Je,Ki,Qc,Qe],[Qd,Qa,JN,Ki,Qc,Qe],[Qd,Qa,KP,Qj,Qc,Qe,Qf],[Qd,Qa,Je,Qj,Qc,Qe,Qf],[Qd,Qa,Je,Ki,Qc,Qe,Qf],[Qd,Qa,Yt,Qj,Qc,Qe,Qg,Qf],[Qd,Qa,Yu,Qc,Qe,Qg,Qf],[Qd,Qa,Qj,Qc,Kz,Qe,Qf],[Qd,Qa,Qj,Qc,Jm,Qe,Qf],[Qd,Qa,Qj,Qc,Jg,Qe,Qf],[Qd,Qa,Qj,Qc,Qs,Qe,JG,Qf],[Qd,Qa,Qj,Qc,Yv,Qe,Qf],[Qd,Qa,Qj,Qc,QI,Qe,Qz,Qf],[Qd,Qa,Qj,Qc,QI,Qe,Qh,Qf],[Qd,Qa,Qj,Qc,Qe,Qn],[Qd,Qa,Qj,Qc,Qe,Qn,Qz],[Qd,Qa,Qj,Qc,Qe,Qn,Qh],[Qd,Qa,Qj,Qc,Qe,Qz,Qg,Qf],[Qd,Qa,Qj,Qc,Qe,Qz,QH,Qf],[Qd,Qa,Qj,Qc,Qe,Qh,JG,Qf],[Qd,Qa,Qj,Qc,Qe,Qh,Qg,Qf],[Qd,Qa,Qj,Qc,Qe,XC],[Qd,Qa,Qj,Qc,Qe,Qg,QH,Qf],[Qd,Qa,Qj,Qc,Qe,Qg,Qw,Qf],[Qd,Qa,Qj,Qc,Qe,QH,Qf],[Qd,Qa,Qj,Qc,Qe,Qw,Qf],[Qd,Qa,Qj,Qc,Qz,Qg,Qf],[Qd,Qa,Qj,Qc,Qh,Qg,Qf],[Qd,Qa,Qj,Qs,Qe,Qg,Qf],[Qd,Qa,Qj,Ql,Qe,Qg,Qf],[Qd,Qa,Ki,Qc,Qe,Qf],[Qd,Qj,Qc,Qs,Qe,Qh,Qf],[Qd,Qj,Qc,Ql,Qe,Qh,Qf],[Qk,Qa,Qj,Qr,Qc,Ke,Qe],[Qk,Qa,Qj,Qr,Qc,Qe,Qg,Qf],[Qk,Qa,Qr,Qc,QI,Qe,Qf],[Qk,Qa,Qr,Qc,Qe,JG,Qf],[Qk,Qj,Qr,Qc,Qe,Qh,Qf],[Qa,Qj,Qu,Qc,Qe,Qg,Qf],[Qa,Qj,Qr,Qc,Qs,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_15 : LevelN true c0_T 7 c0_d_7_15 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 679 [1013329570519970784,17739430515087367970,16185581016864382818,12538321253862424051,2161987049054256828,2368944569406525116,9725645501850967854,16174544988297658592,7151139931599860217,16249514252633702625,16293487018831261200,5971580596242264337,7732299994377313959,4464566829379874878,5902532726668387732,15221588281946559199,17357022626679163361,17645353195295266093,6493007329930984493,17717412919553044106,1104190312247501885,12253872648035087018,4463600556812152312,16139526606914713012,16069435607429907042,13970072452224846915,5796606695286648319,16987876725762547534,17358471654931422723,4890696130052505475,211721667757559345,13199470928547709664,849987256831588576,12716773369867612990,13970648845955473841,13599782028156477883,316060171299196451,13828927307085111086,15194914245573254656,554189414909618959,945176490663620080,12845356281800057567,17501141582926968039,8515727315534745123,4890643642295234784,16465686979084085171,4890661235017769376,6151489510585120692,16183172823577952480,8886796098856814515,2107636190774497659,1360104692022132209,16074438499355451425,4463313788387460675,2368987128842673970,8897706018122269152,8885089656810980319,4476579001648672994,16905951081619423456,3310160311274569775,2584839952737915084,7124446128688270852,16446568609746453004,1307490708061311283,4490618855370187342,1061739070610152962,10020153058063532773,4890724605996740832,16085875864494798038,11241897245825512003,3337420408951553525,4463255982424097247,12330381756416782516,8277335526255878059,9358249475222403520,16191878110155890519,5556872165067529809,14540939870465089436,3734678128537050713,5887633244628913675,2009236541198503451,16076490702413094686,16425258942638272882,9433302755337657857,5644945641834602526,3349603145035367391,16169116701380853232,3508343958166515186,5300270]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_16 : List (List Nat) := [[Qa,Qj,Qr,Qc,Ql,Qe,Qf],[Qa,Qj,Qr,Qc,Qe,Qz,Qf],[Qa,Qj,Qr,Qc,Qe,Qh,Qf],[Qa,Qj,Qr,Qc,Qe,Qg,Qf],[Qa,Qr,Qc,QI,Qe,Qf],[Qa,Qr,Qc,Qe,JG,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_16 : LevelN true c0_T 7 c0_d_7_16 := levelStep_fast (nl := 448) (nx := c0_x_6) (decHints c0_P 157 [8952608793926960357,17429058367407893054,4890628812623066173,17790676597273113947,163219218477564989,4306343336671756767,5638282292171628302,1011935794050305563,1949585529821327843,16547137596415759662,4890632882350210548,17525039827938041603,16335369432282108989,3311627727357099505,16877853076101133160,11914587218338520562,13252619524466007870,16174447107097546976,4463255985387004592,1296652827701932228,12511526562580062076,11580192055493565486,14222061997626428206,2025]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7 : List (List Nat) := ((((((((((((((((c0_d_7_0 ++ c0_d_7_1) ++ c0_d_7_2) ++ c0_d_7_3) ++ c0_d_7_4) ++ c0_d_7_5) ++ c0_d_7_6) ++ c0_d_7_7) ++ c0_d_7_8) ++ c0_d_7_9) ++ c0_d_7_10) ++ c0_d_7_11) ++ c0_d_7_12) ++ c0_d_7_13) ++ c0_d_7_14) ++ c0_d_7_15) ++ c0_d_7_16)
theorem c0_l_7 : LevelN true c0_T 7 c0_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append c0_l_7_0 c0_l_7_1) c0_l_7_2) c0_l_7_3) c0_l_7_4) c0_l_7_5) c0_l_7_6) c0_l_7_7) c0_l_7_8) c0_l_7_9) c0_l_7_10) c0_l_7_11) c0_l_7_12) c0_l_7_13) c0_l_7_14) c0_l_7_15) c0_l_7_16)
def c0_x_7 := toC16 c0_d_7
set_option maxRecDepth 32768 in
theorem c0_n_7 : 646 = c0_d_7.length := by decide +kernel
def c0_d_8_0 : List (List Nat) := [[XD,Qb,Qd,Qa,Je,Qc,Qe],[J1,QF,Qb,Qd,Qa,Qc,Qh],[J1,QA,Qb,Qd,Qa,Qc,Qe],[J1,Qy,Qb,Qa,Qc,Qe,Qh],[J1,Qb,Qd,Qa,Qc,Qe,Qh,Qg],[J1,Qb,Qd,Qa,Qc,Qe,Qw],[J1,Qb,Qd,Qa,Qc,Qh,Qg],[Kr,Qb,Qd,Qa,Qc,Qe,Qg,Qw],[Kr,Qb,Qd,Qa,Qc,Qe,Qw],[VB,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[VB,Qb,Qd,Qa,Qc,Qe,Qf],[XE,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[Q1,QA,Qb,Qd,Qa,Qc,Qe,Qf],[Q1,Qi,Qb,Qd,Qa,Qe,Qg,Qf],[Q1,Qo,Qb,Qd,Qa,Qc,Qg,Qf],[Q1,Qv,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[Q1,Qv,Qb,Qd,Qa,Qc,Qe,Qf],[Q1,Qv,Qb,Qd,Qc,Qe,Qg,Qf],[Q1,Qv,Qb,Qd,Qc,Qe,Qf],[Q1,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[Q1,Qm,Qb,Qa,Qc,Qe,Qf],[Q1,Qb,Qd,QC,Qc,Qe,Qg,Qf],[Q1,Qb,Qd,Qa,Qc,Qe,Qw,Qf],[Q1,Qb,Qd,Qa,Qc,J2,Qg,Qf],[Q1,Qb,Qd,Qa,Qc,Qh,Qg,Qf],[Q1,Qb,Qd,Qa,JU,Qe,Qg,Qf],[Q1,Qb,Qd,Qa,Ql,Qe,Qg,Qf],[Q1,Qb,JH,Qa,Qc,Qe,Qg,Qf],[Q1,Q4,Qd,Qa,Qc,Qe,Qg,Qf],[J7,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[QU,Qo,Qb,Qd,Qa,Qc,Qg,Qf],[QU,Qv,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[QU,Qv,Qb,Qd,Qa,Qc,Qe,Qf],[QU,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[QU,Qm,Qb,Qa,Qc,Qe,Qf],[QU,Qb,Qd,Qa,Jk,Qc,Qf],[QU,Qb,Qd,Qa,Qc,Qe,QW,Qf],[QU,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QU,Qb,Qd,Qa,Qc,Qe,Qx],[QU,Qb,Qd,Qa,Qc,Qe,Qx,Qg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_0 : LevelN true c0_T 8 c0_d_8_0 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 1092 [5756020738186010205,4823530996316847650,10271893804858401358,17359354217512894189,2270341002786971633,4603192279015767006,5480364942714348336,17307299413254429534,5629981386907655795,10192762233739764193,2201501975535546686,1785898128963079803,143579387928582142,16230493739764990178,1809876270677094751,16777948266471413217,7917764154133126674,7125023449987453407,10511171070414131679,15544093173362925155,10166874066212896738,12877728682698387790,17417176717974205682,11392066367553888149,1648368629049794038,13898774839596911486,14114109571613989064,1093014673737846375,3182933759240306912,16165176098957569126,7053232955856006792,3310146898213481974,16577234351317639184,1037764695636905472,7124429194943193103,14029470268669356465,13483385082077905120,1080105300207271950,5622156655199379471,2275126025475317915,9430256342700056336,16221403879001624068,3395174779022074116,4408447757909569033,16150490051901895391,16073349406834969585,12975005454308562,16146214982953120479,16152970807442779681,17777396737469456658,3739874320129088813,16620848843236504550,9880317570656897460,563758344347423199,2157240505455943158,63369884401074361,14916057734568403230,14391164661193178862,1038963579965190382,7355009269943942511,2395347360466822731,10511232405661944934,16620848843461121543,17072021318499436980,12890923079741819733,14037690675249294936,4463082296934553056,16158469982200188964,7927714762910512483,6358502144081673713,16202612712872915168,7579344958102986257,1856572747991539790,21126044398321710,138801310183915693,460740924552110366,4463070399004799406,15127840381004210296,2162538533763538990,7270980097600053265,9502313885045867487,12682774125686296072,16288957893950961261,16169644518447908201,9502313937094565670,3321686664033275401,351964691253043680,1039702453280374046,6955877733529160747,1010592189541417951,16097800260432036838,508749484248689553,2165122073893265166,16097725708017320927,388400551401908419,16095307507531904622,17306771459259033264,1102057013838286545,2158315205129271264,3319031839162500362,1049865508111233247,2200868174371474254,8349833002371379424,1004549071050244110,11664087867996511883,8867274236774329859,16112487483448490780,11664057007781300656,16072919821419702708,1009847412543580848,12744906136435876091,12745061604993663466,16625916448340643322,821554186171727346,6655209928995323563,16097556812343422619,17004379323098883233,10393727743008923323,1056953979305008624,14249758531208003515,11664147174710189557,5646438625951337318,16178405392108236299,521855623449537205,575897870614072816,1228920764898587366,230211419595760384,3350924599744294496,12744909859970141152,4463577266831423997,16986927845010698486,13321907140608867939,767718]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_1 : List (List Nat) := [[QU,Qb,Qd,Qa,Qc,Qe,Qw,Qf],[QU,Qb,Qd,Qa,Qc,QW,Qg,Qf],[QU,Qb,Qd,Qa,Qc,QW,Qf],[QU,Qb,Qd,Qa,Qc,Qh,Qg,Qf],[QU,Qb,Qd,Qa,JT,Qe,Qg,Qf],[QU,Qb,Qd,Qa,JT,Qe,Qf],[QU,Qb,Qd,Qa,Ql,Qe,Qg,Qf],[QU,Qb,Kl,Qa,Qc,Qe,Qg,Qf],[QU,Qb,Kl,Qa,Qc,Qe,Qf],[QU,Qb,Q5,Qa,Qc,Qe,Qf],[QU,Qb,QE,Qa,Qc,Qe,Qf],[JV,Qy,Qb,Qa,Qc,Qe,Qf],[JV,Qb,Qd,Km,Qc,Qe,Qf],[JV,Qb,Qd,Qa,Qc,Qe,Qn],[JV,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[JV,Qb,Qd,Kn,Qc,Qe,Qf],[JV,Qb,VH,Qa,Qc,Qe,Qf],[JV,Qb,Q5,Qa,Qc,Qe,Qf],[Kj,Qb,Qd,Qa,Qc,Qe,Qn],[Kj,Qb,Qd,Qa,Qc,Qe,Qn,Qh],[Kj,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[Kj,Qb,Qd,Kn,Qc,Qe,Qf],[Kj,Qb,Q5,Qa,Qc,Qe,Qf],[QJ,QA,Qb,Qd,Qa,Qc,Qe,Qf],[QJ,Qi,Qb,Qd,Qk,Qc,Qe],[QJ,Qi,Qb,Qd,Qa,Qe,Qg,Qf],[QJ,Qv,Qb,Qd,Qc,Qe,Qg,Qf],[QJ,Qv,Qb,Qd,Qc,Qe,Qf],[QJ,QX,Qb,Qd,Qc,Qe,Qg,Qf],[QJ,Qy,Qb,Qa,Qc,Qe,Qf],[QJ,Qy,Qb,Qa,Qc,Qh,Qf],[QJ,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[QJ,Qm,Qb,Qa,Qc,Qe,Qf],[QJ,Qb,Qd,QC,Qc,Qe,Qg,Qf],[QJ,Qb,Qd,Qk,Qc,Qe,Qg,Qf],[QJ,Qb,Qd,Qa,Qc,Qe,QW,Qf],[QJ,Qb,Qd,Qa,Qc,Qe,Qn],[QJ,Qb,Qd,Qa,Qc,Qn,Qh],[QJ,Qb,Qd,Qa,Qc,Qh,Qg,Qf],[QJ,Qb,Qd,Kn,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_1 : LevelN true c0_T 8 c0_d_8_1 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 882 [16162027126074049510,1036074635435704592,4468668144003391099,12330412736749372086,16068970873113076846,13395072044614414256,11433353042075716282,3097986024255780832,1011355033941246950,1674758550445817873,16573499572070965504,16168169408634474181,5484932309929091168,7904908123250232140,9179425660463431158,16172034800852274078,535938935739244723,4464690014100383518,4463069570946456776,17327386192368427140,17575786557531238338,13381567207918288835,17428946500857737225,810091329909821024,16163062057082568363,64679745184345736,18302963011320589230,4754358708924721929,3100444674542973664,12889374679291054990,18307663579408576482,2953830496841294339,3738219953722011147,1346548803800264707,4242737393209434030,2245936728638480702,15784583859740217569,17580022948754402,16153999413833490779,1369059887834329151,4464106143284449134,16144906455207633368,18310228818418262074,17353459710169178130,12890401911230119593,13033432969046330931,3566815733367829477,17523806205594433054,14068668214311909437,2178020638831165027,7953890969090924022,2805995649839292027,16081792305932185824,13970214864376696163,4468668144001807042,8867027903985541206,3995784492290400302,6040416777845860126,4251516855467958062,1025096835398875872,279540800435055903,16577195947756151326,15704174909494853120,1005393769795550623,16144030208819748492,5621030824521556003,8002501675926167115,882314160698868199,17350977385772589535,8015845150716652061,10588773194525734647,2159086935410109230,13236192460552857115,936231056845890055,1015247453231768064,2160006116846478560,4604171968446334267,3612590473402855968,1050149066101679662,7128859428177182690,1036148831674985502,885913962230277851,16313920480459077182,2766723758048808545,4259829867351842294,8031871310535455974,6437101871537475591,17503624833430791934,1009443891543190541,280945058560519597,136847426390283838,6777299246845246318,13897827782777094367,10583552247254090219,2198566043901146080,17428966704555094240,4611939447316291190,7268913573041413636,7930524492030436320,10367320419079302747,5620597755048024817,2243039378033588193,16153872466507075309,4502313206922739986,231902023650]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_2 : List (List Nat) := [[QJ,Qb,Q5,Qa,Qc,Qe,Qf],[QJ,Qb,QE,Qa,Qc,Qe,Qf],[XF,Qb,Qd,Qa,Qc,Qe,Qf],[J9,Qd,Qa,Qj,Qc,Qe,Qf],[XG,Qb,Qd,Qa,Qc,Qe,Qf],[XH,Qb,Qd,Qa,Qc,Qe,Qf],[XI,Qb,Qd,Qa,Qc,Qe,Qf],[XJ,Qb,Qd,Qa,Qc,Qe,Qf],[JI,Jz,Qb,Qd,Qa,Qc,Qf],[JI,Qo,Qb,Qd,Qa,Qc,Qf],[JI,Qb,Qd,Qa,Qc,Qh,Qf],[JI,Qb,Qd,Qa,Qc,Qg,Qw,Qf],[JI,Qb,Qd,Qa,Qc,Qw,Qf],[JI,Qb,Qd,Qa,Ql,Qg,Qf],[XK,Qb,Qd,Qa,Qc,Qe,Qf],[QP,QA,Qb,Qd,Qa,Qc,Qe,Qf],[QP,Qv,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[QP,Qv,Qb,Qd,Qa,Qc,Qe,Qf],[QP,Qy,Qb,Qa,Qc,Qe,Qh,Qf],[QP,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[QP,Qb,Qd,Qa,Qc,Qe,J2,Qf],[QP,Qb,Qd,Qa,Qc,Qe,K8],[QP,Qb,Qd,Qa,Qc,Qe,Qn],[QP,Qb,Qd,Qa,Qc,Qe,Qn,Qh],[QP,Qb,Qd,Qa,Qc,Qe,Qx],[QP,Qb,Qd,Qa,Qc,Qe,Qx,Qg],[QP,Qb,Qd,Qa,Qc,Qe,Qw,Qf],[QP,Qb,Qd,Qa,Qc,Qh,Qg,Qf],[QP,Qb,Qd,Qa,Ql,Qe,Qg,Qf],[QP,Qb,Q5,Qa,Qc,Qe,Qh,Qf],[QP,Qb,Q5,Qa,Qc,Qe,Qg,Qf],[QP,J0,Qd,Qa,Qc,Qe,Qf],[Jz,Qb,Qd,Qa,Qc,QV,Qe,Qf],[XL,Qb,Qd,Qa,Qc,Qs,Qe,Qf],[XM,Qb,Qd,Qa,Qc,QV,Qe,Qf],[Jn,Qi,Qb,Qd,Qa,Qe,Qg,Qf],[Jn,Qb,Qd,Ks,Qc,Qe,Qf],[Jn,Qb,Qd,Qk,Qa,Qc,Qe],[Jn,Qb,Qd,Qa,Qc,QV,Qe],[Jn,Qb,Qd,Qa,Qc,Qe,QW,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_2 : LevelN true c0_T 8 c0_d_8_2 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 857 [2809781409071228279,5426274738014256649,5756167663402512357,16149343281743031808,13714566702913236574,16131420980992992223,16114413537744279473,16526836186639804081,16155394946554891795,16361012386920332817,17713747667196837400,16185467537945804298,18302681527691903689,18304290865322708758,16141743809957473288,2225585372377584079,13826400501528403710,16257434109542518275,17743650242867191403,1016601712571489053,12816996501630620128,2296881018517905512,18305691192989627568,424089460019290627,18314415796815913502,2521495585931386884,280930676008622560,17282247233043038943,2189277452480552544,1005376799909275136,14969894392666201149,2157470575567433962,13236607531780825835,3310148896847367671,16194419656312807499,12889881215621926440,2176898942895006945,4268178948344659515,3331532455431776486,819851833877663468,16556897654882218214,2026040278262145203,814710292836911462,13478180751750063627,16599758688197273134,16358760527075245621,2802091081177701888,10655285837588018174,12915749649030786561,3450231540079802336,16085519079931641344,3737706413877867155,16302532839505800716,6565737747756213177,11668984827796186654,18302681541114772286,1108975390659583767,4495414523078818574,16625284367085092539,2368956342183289802,16176408567644284462,2174444793665588065,1216005522874930150,16594372651378486785,17072124094989626291,2189559075544555547,207784669725640160,13186678388608810480,3325281380648286135,1009899231862964703,3740064600035295464,4259901561391550067,2195049513927501630,14361431345239820518,16171990742639227365,16149455159968515522,11597015462632876978,16171919250615562976,16613219107111568183,17374262707504217602,4674523120081643325,5629745970896835055,2165613232905989787,200895847378951067,229458154809629502,16202981844115495726,200552983685885986,2441195235364101950,16839777309692538370,3312430515068396210,16839213804543863012,13969916723867615280,2159509015497925079,2097901587524544620,12539727121609678491,12538848077735932895,16374553746877243867,2953836764088639743,1009620430457021409,5624402786268345064,6808613539996769784,1504]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_3 : List (List Nat) := [[Jn,Qb,Qd,Qa,Qe,Qg,Qf],[Jn,Qb,Qd,JO,Qc,Qe,Qf],[Jn,Qb,YQ,Qa,Qc,Qe,Qf],[Jn,Qb,QE,Qa,Qc,Qe,Qf],[YR,Qb,Qd,Qa,Qc,Qe,Qf],[YR,Qb,Qd,Qa,Q7,Qe,Qf],[Kk,Qi,Qb,Qd,Qa,Qe,Qg,Qf],[Kk,Qb,Qd,Qa,Jk,Qc,Qe,Qf],[Kk,Qb,Qd,Qa,Qc,Qe,QW,Qf],[Kk,Qb,Qd,JO,Qc,Qe,Qf],[Kk,Qb,QE,Qa,Qc,Qe,Qf],[QO,Qy,Qb,Qa,Qc,Qe,Qf],[QO,Qb,Qd,Qa,Qc,Qe,Qn],[QO,Qb,Q5,Qa,Qc,Qe,Qf],[YS,Qb,Qd,Qa,Qc,Jm,Qe,Qf],[YS,Qb,Qd,Qa,Qc,Qe,Qf],[XN,Qb,Qd,Qa,Qc,Qe,Qf],[XO,Qb,Qd,Qa,Qc,Qe,Qf],[YD,Qd,Qa,Qj,Qc,Qe,Qf],[VJ,Qb,Qd,Qa,Qc,QW,Qf],[VJ,Qb,QE,Qa,Qc,Qe,Qf],[QF,QX,Qb,Qd,Qc,Qh,Qf],[QF,Qy,Qb,Qa,Qc,Qh,Qf],[QF,Qb,Qd,Qk,Qa,Qc,Qz,Qf],[QF,Qb,Qd,Qk,Qa,Qc,Qh,Qf],[QF,Qb,Qd,Qk,Qc,Qh,Qf],[QF,Qb,Qd,Qa,Qc,Qn,Qh],[QF,Qb,Qd,Qa,Qc,Qn,Qh,Qf],[QF,Qb,Qd,Qa,Qc,Qz,Qf],[QF,Qb,Qk,Qa,Qu,Qc,Qe,Qf],[QF,Qb,Qa,Qu,Qc,Qe,Qf],[QF,Qd,Qk,Qa,Qj,Qc,Qe,Qf],[QF,Qd,Qa,Qj,Qc,Qe,Qf],[XP,Qb,Qd,Qa,Qc,Qe,Qf],[XQ,Qb,Qd,Qa,Qc,Qe,Qf],[QL,QA,Qb,Qd,Qa,Qc,Qe,Qf],[QL,Qb,Qd,Qa,Qc,Qe,Qn],[QL,Qb,Qd,Qa,Qc,Qe,Qn,Qh],[QL,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QL,Qb,Qd,Qa,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_3 : LevelN true c0_T 8 c0_d_8_3 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 905 [1090602620751642144,18313256623562170598,136143818533568516,13616037048467055214,3450344447270594273,1890938860737587136,16146247423378632928,16154121574599630333,17866589369485113522,12538563082795878142,3316500762363879567,8061600760823855587,1007363889531387392,2751129523508535229,16945685362249764507,14631789756753764366,57155479920155595,8867178381134192669,13238296326626339707,2209910923892572167,3350687903443878628,13970032867883220708,3334867004944289419,16752561513379929771,3737723799469293603,15266937011184115210,62221353635229272,6679084719423283229,1239339811876119550,1505308462083805491,1648336374647161598,17428931650269686270,18303244498611734845,8494203679143795460,16149486325644315470,14666867205685063188,16334325032312102974,1153062109387292719,18334875231354687489,10367323718892380163,6533286265206017616,6683869399371569829,4602712148654298366,3242101213295271744,1005112759880191499,841616502822068221,1283010088593791230,10565410702203326434,1360892058593649169,12913427277886151630,137517306362150405,2157470643261723103,17501601687573299452,2440990091496132162,15122814737707823150,1675185081978589184,16203017266815623294,17424953892465337777,10257808802099285611,1217975217725227487,2442128967359978590,18366061202380825054,17352336379146940226,3321260557601545794,6571285909248078895,16757681195732446299,6565758906115735599,13295441619307388942,1022851137484555488,5622099686106984539,16192078791054446815,1049270401966075573,6583114893752328283,12961252023449531104,2227977842237431985,2364916620227313163,13582440786402730162,9287300652025639100,9627742185035021808,17435072289467135200,16667062587025055519,846932010419633666,16177739686676920334,14055378943620017090,16490998510671274219,18304307641779619313,13556465027165061632,428382653282115772,11394925498920254494,2809719378972435339,5630319078548579811,2216322847603565795,76818165901794203,16068894120473538032,17086109300560367601,4463664600708866334,762198150682386365,2369163050564467502,17370348608429355745,3322763580325018909,1009616716924444416,856129497446875750,16069142544014766366,2160269727271619025,17366141767417651709,5625472779083177277,16194408629562192096,135389524343774993,2160832677174432223,4465914974142455822,4534433429581864941,18312184610477325280,783887048016650246]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_4 : List (List Nat) := [[XR,Qb,Qd,Qa,Qc,Qe,Qf],[JE,Qb,Qd,Qk,Qa,Qc,Qe,Qf],[JE,Qb,Qd,Qa,Qc,Qe,Qz,Qf],[JE,Qb,Qd,Qa,Qc,Qe,Qf],[QA,Qy,Qb,Qa,Qc,Qe,Qf],[QA,Qb,Qd,Qk,Qa,Qc,Qe,Qf],[QA,Qb,Qd,Qk,Qc,Qe,Qh,Qf],[QA,Qb,Qd,Qa,Qc,Qe,Qn],[QA,Qb,Qd,Qa,Qc,Qe,Qn,Qf],[QA,Qb,Qd,Qa,Ql,Qe,Qf],[QA,Qb,Qd,Qa,Qe,Qh,Qg,Qf],[QA,Qb,Qd,Qa,Qe,Qg,Qw,Qf],[QA,Qb,Qd,Qa,Qe,Qg,Qf],[QA,Qb,Qd,Qa,Qe,Qw,Qf],[QA,Qb,Qd,Qa,Qh,Qg,Qf],[Qi,Qo,Qb,Qd,Qk,Qa,Qc,Qe],[Qi,Qo,Qb,Qd,Qa,Qg,Qf],[Qi,Qo,Qb,QE,Qa,Qc,Qe,Qf],[Qi,QK,Qb,Qd,Qk,Qa,Qc,Qe],[Qi,KR,Qb,Qd,Qa,Qc,Qe,Qf],[Qi,Qv,Qb,Qd,Qa,Qe,Qg,Qf],[Qi,Qy,Qb,Qa,Qc,Qe,Qh,Qf],[Qi,Qm,Qb,Qa,Qe,Qg,Qf],[Qi,Qb,Qd,Ks,Qk,Qc,Qe],[Qi,Qb,Qd,Ks,Qa,Qe,Qg,Qf],[Qi,Qb,Qd,QC,Qa,Qe,Qg,Qf],[Qi,Qb,Qd,Qk,Qa,Jk,Qc,Qe],[Qi,Qb,Qd,Qk,Qa,Qc,Qe,QW],[Qi,Qb,Qd,Qk,Qa,Qc,Qe,Qz],[Qi,Qb,Qd,Qk,Qa,Qc,Qe,Qh],[Qi,Qb,Qd,Qk,Qa,Qs,Qe],[Qi,Qb,Qd,Qk,Qa,Qe,Qg],[Qi,Qb,Qd,Qk,JO,Qc,Qe],[Qi,Qb,Qd,Qk,Qc,Qe,Qh],[Qi,Qb,Qd,Qa,Vb,Qc,Qe],[Qi,Qb,Qd,Qa,JO,Qe,Qg,Qf],[Qi,Qb,Qd,Qa,Jk,Qg,Qf],[Qi,Qb,Qd,Qa,QD,Qc,Qe,Qh,Qf],[Qi,Qb,Qd,Qa,Qc,JR,Qe,Qf],[Qi,Qb,Qd,Qa,Qc,Qe,K5,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_4 : LevelN true c0_T 8 c0_d_8_4 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 1461 [1720461906323312864,2189864186773579518,16553013419653955116,16591013557358300672,17356941562967351041,2157470644940336669,613017720824324142,14043950071127902222,3352338449433494210,17502780484603110912,2170160972988567069,10808743479004623592,3192522128260593855,359834928161218606,17734621755861040684,18307676554047929885,10168548383653776138,16261968232651501793,1363964933693169620,2228540757081250935,3310249187632677345,9159742062523646032,16153867477984784608,15874645673233030642,17299416948087330780,1730190471758454045,1509232601704095502,17428682175164710397,1013908075740863989,4467826744633716205,16253242507836600545,13695488252061883890,16230670957699585248,17428650051984290047,17144359420579155983,1288062801016656096,16086377717878106878,2157539003991989457,17357266649495003566,500022691565231901,18010421649180242406,16354854965288734493,16100053774240538209,1017498914060025057,1865017109740723702,7850301256997140065,17428911994914332895,18270562255521642093,18251764648756792078,1184172918534282030,5405725467189339103,13826000161385602990,12750218302579601364,4548065947219485876,13771429247889508081,11095709765962494063,1492027253064896481,16275753958312632094,17428699741849345565,12937821443272214,1288048451514724463,1241651397594832958,16144863922893216988,3522152463739325968,16104874334668915423,17504564639060364290,17275248381668302523,1292022331250446336,13543710228126354318,17274403954372575486,3386918223331655939,2162271185238094062,4468102160942236875,18427802463531742184,271274704780358957,16153845283648572174,16150504208311831499,12949511453857937544,16086300635062349315,1005203297980706016,16366413043562766286,1359948412611448772,17790359825008303745,5657335037153298733,16216901388549175777,1009343295588408838,16355931651364357154,12397894184260939248,17271847596028853022,2210174523682699697,16203744948574098143,1359930054618887149,16225903289980403640,1359976078400987615,3319692539690203849,1195249269286719003,4475084528785347039,2512792186332439003,2512852658800538549,16085471594783499448,12820537244815439394,13970055681663480553,13455553622892657333,1045103307177114010,14629941378323041835,13808564095021687519,3312882560340602364,13511130896285014994,16983335543233979103,4656687099767041522,16070248912248889518,5624752800793505858,12322409610056322562,167441894965567518,2512743601415175344,2162554520185268724,13399018425084224223,2196365718564424448,17502896775044754540,66905146930270765,16141795998504647675,3310483134543255024,8897791292477595683,3390630959899342052,4611947286627803182,16172051331478843406,13972450894543798287,4893217267669401827,7124414115293559008,4485841269157441548,5639053090405349376,17878728569790841824,7124466891080281869,5971547973355434813,16407426181351116349,16104888258493644802,2162059877432559922,16082602364870147586,4490897209533808226,16243921804929315230,16158383517873679857,16426367213900722479,16426085732830850293,16081792706116714559,18356303648383699250,17298021743040615725,9371747690788082477,6582911552868463327,17647794320588799391,71662806866294317,16935274006223720171,3312539275859517422,17308142063398652083,17375696092705813293,17879903992899633709,16079027130828022573,865499822241547074,1008253343233487583,4683709109575222244,17032365357775396356,15856676643766776752,16778720746325205262,16370005484672774176,6829140678912785908,5971548731533189855,3310151373459176252,955095112996356116,16079027082424029919,1065952325382554434,16142870199373969376,13537854337220217013,148141135251784172,13398457382198968862,3665716795362174014,13398432964170489357,4746827791224553230,13969894663618027470,10308159998093575179,8371618770210251822,17343694190565920427,16077358096623612717,16213274853474452802,17510245137835938225,1027000894794785837,12746363495381877729,14684935098587824620,4818793662432599808,11461082590934252727,16150154667063566366,16159467418085756550,10151287966063989281,66129985362871007,222]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_5 : List (List Nat) := [[Qi,Qb,Qd,Qa,Qc,Qe,KS,Qf],[Qi,Qb,Qd,Qa,Qc,Qe,QW,Qh,Qf],[Qi,Qb,Qd,Qa,Qc,Qe,Kb,Qf],[Qi,Qb,Qd,Qa,Qc,Qe,Qn],[Qi,Qb,Qd,Qa,Qc,Qe,Qn,Qh],[Qi,Qb,Qd,Qa,Jm,Qe,Qf],[Qi,Qb,Qd,Qa,Q7,Qe,Qf],[Qi,Qb,Qd,Qa,Qe,QW,Qg,Qf],[Qi,Qb,Qd,Qa,Qe,Qh,Qg,Qf],[Qi,Qb,Qd,Qa,Qe,Qx,Qg],[Qi,Qb,Qd,Qa,Qe,Qg,Qw,Qf],[Qi,Qb,Qd,Qa,QW,Qg,Qf],[Qi,Qb,Qd,Qa,Qh,Qg,Qf],[Qi,Qb,QE,Qk,Qa,Qc,Qe],[Qi,Qb,QE,Qa,Qc,Qe,Qh,Qf],[Qi,Qb,QE,Qa,Qe,Qg,Qf],[Qi,Qb,Qk,Qa,Qu,Qc,Qe],[Qi,Qb,Qa,Qu,Qc,Qe],[Qi,Kc,Qd,Qa,Qc,Qe,Qf],[Qi,VE,Qd,Qa,Qc,Qe,Qf],[Qi,Qd,Qk,Qa,Qj,Qc,Qe],[Qi,Qd,Qa,Qj,Qc,Qe],[XS,Qb,Qd,Qa,Qc,Qe,Qf],[VF,Qd,Qk,Qa,Qj,Qc,Qe,Qf],[VF,Qd,Qa,Qj,Qc,Qe,Qf],[XT,Qb,Qd,Qa,Qc,Qe,Qf],[XU,Qb,Qd,Qa,Qc,Qe,Qf],[Qo,Qm,Qb,Qa,Qc,Qg,Qf],[Qo,Qb,Qd,QC,Qa,Qc,Qg,Qf],[Qo,Qb,Qd,Qk,Qa,Qc,Qg,Qf],[Qo,Qb,Qd,Qa,Qc,JU,Qf],[Qo,Qb,Qd,Qa,Qc,QV,Qe,Qf],[Qo,Qb,Qd,Qa,Qc,Qs,Qe,Qf],[Qo,Qb,Qd,Qa,Qc,Qx,Qg,Qf],[Qo,Qb,Qd,Qa,Ql,Qg,Qf],[Qo,Qb,QE,Qa,Qc,Qe,Qf],[Qo,Qb,Qa,Qu,Qc,Qe,Qf],[Qo,Qd,Qa,Qj,Qc,Qe,Qf],[QK,Qb,Qd,Qk,Qa,Qc,Qg,Qf],[QK,Qb,Qd,Qa,Qc,Qs,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_5 : LevelN true c0_T 8 c0_d_8_5 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 1336 [16152791118278206448,4081449454030384,17296284976695755254,1049130766109277859,14684895047898377600,5971525211995398288,16442093518262832624,4900002366474567157,16433073069809001472,3477587457940828271,1143955184720994051,11808207350814154288,16142658066364182021,503900633690967072,2170137591212478432,1009616716841606912,16073397724397834854,7074575701822544211,4818603184198062081,11183420841934532089,1153185075255311150,17505413603332128782,12745470615080075002,12626668406110618092,16460513954680270003,3450652349844893189,503918217379835056,9287722062647996384,12731645422324730638,9819122622546247914,9596594973221842495,14627782707678744907,4633871825760022542,1066077357115855839,3312367546778209099,13021238181084474226,3310483135238180028,14177968104712363985,868151613910167044,17502336440427168479,16126315609201620013,1526148725216168274,13380735145636716424,18360057469074664377,3313315476609883905,14319545567117381,4497859742897085936,12745920985681349836,16112642646829050297,16840283624881897169,18176477716038009849,76080894370008003,493200095173086875,3310316344449080142,16459563705834565076,16113504649201380529,16072241921776092690,17389207053472369202,3311470302340259555,2157225187879046053,14212784710155845902,16479485554493051871,2512848385581446129,14645226473061016760,1359823527387983886,5491064375092633358,5491345837517589294,15820584623057067822,5659618221048737760,18305980986814836208,383614307047497490,11808224925813971742,10655268246210530051,16263308105336179535,455671703659023873,13682117284809858830,10655236187656962531,5225385786584719117,13108778659229196235,568223971932290493,3313717649325183711,16121744470868340960,16077493457314886994,11520466704558438738,10030768573001545136,12889571711265016830,1359821269035322942,16999837608179629618,4468108151945384671,770181768634109579,3310954992420760491,3350945170679787749,139346668438971103,3317134081062276878,16072792726693612003,11271950640540944083,18302878537525919968,2193511326492581649,13537981973552558304,11271951740052570860,63615402268419391,346864995315421694,16377109091182184446,13704721340788781296,15195415819956784779,1359821269303758388,16068859105797701171,613991679641126498,14988668812717941471,1024959102974821588,12889502441963662832,3317107709447712248,16090517124716323551,2160221687522840690,2370249595206609499,144084668707244030,9840632265899631294,4463324249709409551,11259267415541849341,6812407413308711502,17936182024042300133,14621567585313165136,3367600297666527723,12673479528337419932,10232864321325190688,6557292036265910241,5439950189720915937,15921316183356060905,12963924282056993566,8277611699056210656,13076515915425705919,1049869769506237951,16658241879780830971,4187770005584281135,1504706749798941151,207615480774197758,2161975271392206654,15857539652566149995,16255793364582007521,8277350102121766659,17364488196500434445,17357023107464828973,7941007097996558381,9808278005485533921,18312167415358672685,1009407211969110274,16144863102564701410,16230467212155890961,3402520040969207839,12818104576378942195,13035671181097438726,10384731060132771302,937556923717918494,17980321940073323,16099840296125529616,16081809895918014594,18305733595892683394,16149906113565510400,819368494841785523,6582923385187525566,6579249912460075022,7506926314588201819,14619792895513923163,1061757370495843387,18006303908834567135,4484401881885681709,13971044262197341681,17501848780061670347,14245662725675090221,11537644031104630221,137924796031561758,3310398270437777166,1135154325185814712,9863160321211031310,18315873607313460744,16158408527663194082,3671806261519725299,12690567482339765292,16083184264035230526,229452697230835074,3810458638]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_6 : List (List Nat) := [[QK,Qb,Qa,Qu,Qc,Qe,Qf],[QK,Qd,Qa,Qj,Qc,Qe,Qf],[QS,Qb,Qd,Qk,Qc,Qe,Qh,Qf],[QS,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QS,Qb,Qd,Qc,Qe,Qh,Qf],[KR,Qb,Qd,Qa,Qc,Qe,QW,Qf],[KR,Qb,Qd,Qa,Qc,Qe,Qf],[VG,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[VG,Qb,Qd,Qa,Qc,Qe,Qf],[XV,Qb,Qd,Qa,Qc,Qe,Qf],[Qv,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[Qv,Qm,Qb,Qa,Qc,Qe,Qf],[Qv,Qb,Qd,QC,Qa,Qc,Qe,Qf],[Qv,Qb,Qd,Qk,Qa,Qc,Qe,Qg,Qf],[Qv,Qb,Qd,Qk,Qa,Qc,Qe,Qf],[Qv,Qb,Qd,Qa,Q8,Qc,Qe,Qg,Qf],[Qv,Qb,Qd,Qa,Q8,Qc,Qe,Qf],[Qv,Qb,Qd,Qa,Qc,Qe,Qx,Qf],[Qv,Qb,Qd,Qc,Qe,Qh,Qg,Qf],[Qv,Qb,Qd,Qc,Qe,Qh,Qf],[Qv,Qb,Qd,Qc,Qe,Qg,Qw,Qf],[Qv,Qb,Qd,Qc,Qe,Qw,Qf],[Qv,Qb,Qd,Qc,Qh,Qg,Qf],[Qv,Qb,Qd,Ql,Qe,Qg,Qf],[Qt,Qb,Qd,Qk,Qa,Qc,Qe,Qg,Qf],[Qt,Qb,Qd,Qk,Qa,Qc,Qe,Qf],[Qt,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[Qt,Qb,Qd,Qa,Qc,Qe,Qf],[QX,Qy,Qb,Qc,Qe,Qh,Qf],[QX,Qm,Qb,Qa,Qc,Qe,Qg,Qf],[QX,Qb,Qd,Qk,Qa,Qc,Qe,Qg],[QX,Qb,Qd,Qk,Qc,Qe,Qh],[QX,Qb,Qd,Qa,Vb,Qc,Qe],[QX,Qb,Qd,Qa,Qc,QV,Qe],[QX,Qb,Qd,Qa,Qc,Qe,Qn],[QX,Qb,Qd,Je,Qc,Qe,Qf],[QX,Qb,Qd,Qc,Qe,Qn,Qh],[QX,Qb,Qd,Qc,Qe,Qh,Qg,Qf],[QX,Qb,Qd,Qc,Qh,Qg,Qf],[JS,Qb,Qd,Qa,Qc,Qe,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_6 : LevelN true c0_T 8 c0_d_8_6 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 1063 [7727597405144849931,5634266882210008667,3311752869591604059,16366413042055797736,3745041121098480590,66358773178874910,13875558674236826430,13548507930202880971,10583384358036698398,4481946803925740480,15293644968014590951,16082889861175174935,17513104145096162194,10583193119398000941,17549997715766505589,17526089942846095661,8006124008508696877,16358760587156395745,16235038927261577393,3330010461782543928,1801001622934933479,3319400017304702475,16090925474941628903,10008192959505201554,7965148167092305982,2660785013714370529,7750943371658601214,1342881292216173390,720038142535065646,16252930784783893730,18307660451303792799,1037502361791094812,17271564471770217318,4466369848892516021,6850289954828214112,2287754543456002278,3311859549983092214,17646997325578813354,11664231414889148717,17383443701448306612,18185781306674883117,16077477016918672909,1635904387245012898,6498118817730306783,18144552038474049201,2427967044048593470,16095578171589960415,7934975167706179602,16158372169725865068,1504926824428240405,7855657305996779582,1279474390948503586,11736117514389302769,1235869598880282302,3255379166837681648,16069372467290703073,12394006427387959986,14611330930734981150,11736117966379287082,17992125819172950311,1359821746188557069,1864680102849590970,6775350081339912334,16145931791550513890,13970234955209565872,16623877016915935722,7745645528309829638,3942547099809091646,11736205050145947121,11393527691426535017,18207809093717849697,1015895499104970442,17338826021519798123,2494960281540813209,4474011846234189294,13158988111787208182,7751523522206178921,18307667058868031967,1175406684866715392,4603022132868394398,3310956246067719665,16315608836314096097,3216378369447215183,4692177630667670782,12881072008648200671,11743913244493743541,6642241771121998876,126908998321627132,11743910162635600607,17566484303757565982,17431969471130311725,137975223859289762,3315188911239782158,987096463669441247,13973033209653550958,14609930983872836079,6844361343973322698,4538571394030158560,16099080237734879083,16072902369942615234,225988863270257346,17649543074290773006,3183466458344355629,16916048786258570315,17294665877391581941,12876318034056121389,13988989324524006918,16262844854185107946,16335597884346138142,10508518469549547991,1542397810000468326,17018528408883764726,16073946178040962603,1158465100721291202,17357384149798936336,1579550573592251921,2166232622143300126,79622834999916000,71533004820963950,2225831624887374051,16001324538517513006,135423587279486946,2175889402830328318,16315996985049879010,157593406327882547,16559984929686741454,15267518697617686048,16408268461081241061,16311496022530653712,359748871107371410,613582661746672351,18307946969455021102,16216982945066639113,5481436966470676767,2193567418268901694,12684408002130606048,16527944583782752540,3311236847276781573,12478904826596296077,536234723018976]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_7 : List (List Nat) := [[KQ,Qb,Qd,Qa,Qc,Qh,Qf],[KQ,Qb,Qd,Qa,Qc,Qf],[XW,Qb,Qd,Qa,Qc,Qe,Qf],[Qy,Qb,JA,Qa,Qc,Qh,Qf],[Qy,Qb,Qk,Qa,Qc,Qe,Qh,Qf],[Qy,Qb,Qk,Qc,Qe,Qh,Qf],[Qy,Qb,Qa,Qc,Ql,Qe,Qf],[Qy,Qb,Qa,Qc,Qe,Qn],[Qy,Qb,Qa,Qc,Qe,Qn,Qh],[Qy,Qb,Qa,Qc,Qe,Qn,Qh,Qf],[Qy,Qb,Qa,Qc,Qe,Qn,Qf],[Qy,Qb,Qa,Qc,Qe,Qh,Qg,Qf],[Qy,Qb,Qa,Qc,Qe,Qg,Qf],[Qy,Qb,Qa,Qc,Qe,Qw,Qf],[Qy,Qb,Qa,Qc,Qh,Qg,Qf],[Qm,Qb,K6,Qa,Qc,Qe,Qg,Qf],[Qm,Qb,QC,Qa,Qc,Qe,Qg,Qf],[Qm,Qb,QC,Qa,Qc,Qe,Qf],[Qm,Qb,Qk,Qa,Qc,Qe,Qg,Qf],[Qm,Qb,Qa,YG,Qc,Qe,Qg,Qf],[Qm,Qb,Qa,Qc,Qe,Qh,Qg,Qf],[Qm,Qb,Qa,Qc,Qe,Qh,Qf],[Qm,Qb,Qa,Qc,Qe,Qx,Qg,Qf],[Qm,Qb,Qa,Qc,Qe,Qx,Qf],[Qm,Qb,Qa,Qc,Qe,Qg,Qw,Qf],[Qm,Qb,Qa,Qc,Qe,Qw,Qf],[Qm,Qb,Qa,Qc,Qh,Qg,Qf],[Qm,Qb,Qa,Ql,Qe,Qg,Qf],[Jt,Qb,Qa,Qc,Ql,Qe,Qf],[Jt,Qb,Qa,Qc,Qe,Qh,Qf],[Jt,Qb,Qa,Qc,Qe,Qg,Qw,Qf],[Jt,Qb,Qa,Qc,Qe,Qg,Qf],[Jt,Qb,Qa,Qc,Qe,Qw,Qf],[Qb,Qd,JA,Qa,Qc,Qn,Qh],[Qb,Qd,Km,Qa,Qc,Qe,Qg,Qf],[Qb,Qd,Km,Qc,Qe,Qh,Qf],[Qb,Qd,XX,Qa,Qc,Qe,QW,Qf],[Qb,Qd,Ka,Qa,Qc,Qe,Qg,Qf],[Qb,Qd,QC,Qa,Qc,Qe,Qh,Qg,Qf],[Qb,Qd,QC,Qa,Qc,Qe,Qg,Qw,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_7 : LevelN true c0_T 8 c0_d_8_7 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 1300 [5661552368572964834,15194917268455501297,3642319124289445436,16431099832364556094,12674447440615694654,1324025309363825841,3157831626634883807,6128895386584154622,16293488959073481439,16370041363503308977,3328972522839502352,1958568506919968283,16082389323553627931,16225918824122233826,2157812335129800177,16380205311630434780,5637185317839811104,8961638658782511073,15200179111041220494,2441477440559889711,16347804118064226078,2869319744180130328,575947975606919903,1648966372797964859,16289188864331211486,16347850310152335407,16216960756004139956,16153002406208320435,3327582955080715810,1234441693031424947,635534233677213168,3692454037354111921,9084815644010887970,3311867631654547019,10655901744743147022,16097583475495003321,5408370998869124898,3312928448817882654,3728468055343960462,18314974043477781350,10716756100223027978,16334858646698793998,1029985294701814961,2737658266311040555,2174362171246245346,18308457053978442555,1649125871252070164,3335903082858199486,17072104181020358625,2165152985060748075,14403282520062569259,15842272521555407086,5471007467306216684,18360837302297247244,11736359653761664813,16153091265526628036,13479801111501136560,7714215272023799270,13166673094484203883,16108582001383489462,16099362267588904434,17500824775480534258,17719049209991001779,18325282652223672877,7822287827322575149,16545994094642419006,11808189918530102981,3164881746684231160,9091626620848168747,16965690910375665627,17789568129865480478,7994697851959097389,17779000626266182623,3476200426454371117,279012336701005803,17500721464008711669,17018523462075080463,16121495693823774443,16081780005347965474,14042983313651720123,5841775521236964078,13304441900377228651,12740347728038915782,13020668410229600484,14902066902630261428,5974422457155985040,17988185471094566390,10440670427278688317,16072902737991558329,5408370998869125922,17311263083931133470,1431981660490826719,1959923448845572960,12891925470002219774,5628107896356385761,6781225036217648095,2584905842343759403,1431981317880151240,77651271045750261,17060733507429654379,2512932789324521969,13478829159475112892,14710724697448494606,1431864223513960396,7775233819216592368,189959347039887109,5759202030472983263,13478180713986648752,14902060305561140927,7202064034143070640,13167015540866675423,13972025781616860774,7410340120161444032,13526107467854986742,9145704172634044011,12174047626572062476,3314564535008560638,16478977623661404074,7864093289275596274,4464876396202811148,1432022901851414401,1997017207769230694,13915228815683391967,17047037178894660590,13019941577163722137,3310401973725052404,6226775001810203983,5782042495554301425,16086377454643385537,2512778019248324065,15077476184480736446,17368446375041962975,16097207297643639101,14119391827698841249,18341739524881570606,17449799147456486145,13471074995658553133,2523106275704854969,2157832467228272143,13382890649504420523,4464514047684194137,15806541719009628002,16076757712463000078,11196219220381530147,1288657306408952287,10425799846664725038,2314816321631157801,1014965450827570014,4464947523179581003,13181506088444237347,3737801236286479977,3737815333518627540,648002735831168613,12847444872590515163,13021344761862299876,2171830897986311524,4603134201909952043,3737809717471329520,18314090958850047480,16090835770624831786,12695620101757349074,7786169000016085216,16072911602850062188,8355550581532058145,2163767416255340558,16608841938462973927,4465252226413579826,15050748496846186419,16158427177097371207,16131399016795741692,13251102117131051809,7736693906377728086,16099011938259220843,17311391931706031667,16216940203894375213,7786199361692512208,17500842446237458911,2581370787963455411,8871545778752061714]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_8 : List (List Nat) := [[Qb,Qd,QC,Qa,Qc,Qe,Qw,Qf],[Qb,Qd,QC,Qa,Qc,Qh,Qg,Qf],[Qb,Qd,QC,Qa,Q7,Qe,Qg,Qf],[Qb,Qd,QC,Qa,Ql,Qe,Qg,Qf],[Qb,Qd,QC,Qc,Qe,Qh,Qg,Qf],[Qb,Qd,QC,Qc,Qe,Qh,Qf],[Qb,Qd,QC,Qc,Qe,Qg,Qw,Qf],[Qb,Qd,QC,Qc,Qe,Qw,Qf],[Qb,Qd,QC,Qc,Qh,Qg,Qf],[Qb,Qd,QC,Ql,Qe,Qg,Qf],[Qb,Qd,KT,Qa,Qc,Qe,Qg,Qf],[Qb,Qd,YI,Qa,Qc,Qe,Qg,Qf],[Qb,Qd,Qk,Qa,KP,Qc,Qe,Qf],[Qb,Qd,Qk,Qa,Je,Qc,Qe,Qf],[Qb,Qd,Qk,Qa,JO,Qc,Qe],[Qb,Qd,Qk,Qa,Qc,Jm,Qe,Qf],[Qb,Qd,Qk,Qa,Qc,Jg,Qe,Qf],[Qb,Qd,Qk,Qa,Qc,Ke,Qz],[Qb,Qd,Qk,Qa,Qc,Qe,Qn],[Qb,Qd,Qk,Qa,Qc,Qe,Qn,Qz],[Qb,Qd,Qk,Qa,Qc,Qe,Qn,Qh],[Qb,Qd,Qk,Qa,Qc,Qe,VK],[Qb,Qd,Qk,Qa,Qc,Qe,Qz,Qg,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qz,QH,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qh,Qg,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qx],[Qb,Qd,Qk,Qa,Qc,Qe,Qx,Qg],[Qb,Qd,Qk,Qa,Qc,Qe,VL],[Qb,Qd,Qk,Qa,Qc,Qe,Qg,QH,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qg,Qw,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,QH,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qw,Qf],[Qb,Qd,Qk,Qa,Qc,Qz,Qg,Qf],[Qb,Qd,Qk,Qa,Qc,Qh,Qg,Qf],[Qb,Qd,Qk,Qa,Qs,Qe,Qg,Qf],[Qb,Qd,Qk,Qa,Ql,Qe,Qg,Qf],[Qb,Qd,Qk,Je,Qc,Qe,Qf],[Qb,Qd,Qk,Qc,Qs,Qe,Qh,Qf],[Qb,Qd,Qk,Qc,Ql,Qe,Qh,Qf],[Qb,Qd,Qk,Qc,Qe,Qn,Qh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_8 : LevelN true c0_T 8 c0_d_8_8 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 1348 [3324466113953165281,5631716481137968097,16696216069610537185,10583552526421655057,5620808525603147289,1009617399865230303,17503160650054295569,2163253386751660573,14114296766803164780,483772213593050630,16149463296603578219,13970260545715764772,4890669365123540672,2368908936794279461,9107932261820550658,13182844670993981164,15194981376021206502,16577464290548037305,16578645165956079088,7358330737801263873,2297691224417502000,16428343773224644080,2179517779659320019,13143741078772044774,17718952235924919270,16608003763398381341,3737968642671680241,1247124586717506258,17785523263576855263,2242215279874571565,4463075716268826285,3390671285720414980,12474458573567463403,4516441021121486670,16129974053159322591,3737707182279229074,16077477981758361102,16081982617143661297,12773298288110260786,8579489652930487,12623025597614910127,2192141099511848556,12691774873396588018,13237733123264558774,714139257608318983,8592290709522014078,3642471683113184,17573322801570733977,16169967613779149885,16871011342751096672,13252723570640641536,2157480676076992487,4464953888304283330,8885156962225777556,4463100237294579936,50629272152330142,6718951592905008592,6582888462713510718,856156985222897888,16144975742114051039,3319399414130298402,495974311285609952,17284882478678663646,9088233120005705248,1010464032179305968,17496768093425464287,16734820829302046460,2196452615399607809,17362466187826552610,30185927273800221,16081800935061282395,14035943360801146227,6582958642573799362,16164314000138339040,283482543714592693,149742496893755358,16154146034431179678,3476743930726571829,359789952486334254,16162956435429636320,8015830224177672207,12914269702082390079,16408548988237514211,9168751726921227778,1865531731073776609,3310483148646834911,16216900275082027369,18304847279256858168,4463880654997687568,16076543744102233743,3311943819997506419,6582906428103609595,4464931169003877088,3311041828549831867,12817260529922928891,12811401673490428679,7391740094272189118,2453386433263826751,4548071238671610112,13236285111120835295,16167391571842309367,9081726215365980463,2085232632497325023,3311799520939999695,969363664974045151,16180322982688585230,18393790829302112097,3593606457517421885,16515226631624590052,2449401729278516739,16086286010058546779,14912226697001254390,16069063570191135410,8299562664590295490,16077555862000349408,11181289981097352883,14828878865298227814,1011114050762699021,18392120465494356091,13839477950527169087,17754562518660806114,796856741872398386,12745348770982561918,351001362348842503,6835338387020348944,3322179884680087729,12745237664208126690,6850060726935351783,16339061388872647149,16205989897465511408,16072790777346241216,2199973295006024642,1010411469074723040,9084328754215484283,1170362924417170928,17367200543314670304,4463877897982468322,1153220632398324085,3665681616682934286,16069377212402449932,4340890461227381508,15789059559257991936,3386961173180309248,16072794775423036915,7295256711985497538,1009384696185891040,5616021891265388667,17199252216234631744,17438194982236208624,14042113253218322493,16285031814645366310,12992382909951488,8002401714259852034,16550898221396795368,16230510432627879951,17132789972560373172,5616849254006121907,4463966537583113056,2161977677336339292,4463100454760297263,356311096867675989,17132268091544362782,16357127585476567920,3666268129093422608,3606821319250199519,16306991260875301857,16297973455633047809,3399722890653797941,16407645050490593248,17718764985413136415,16111959661764098349,1034461487457220754,1197145992602050304,12404546318]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_9 : List (List Nat) := [[Qb,Qd,Qk,Qc,Qe,Qh,Qg,Qf],[Qb,Qd,Qk,Qc,Qe,Qh,Qw,Qf],[Qb,Qd,Qk,Qc,Qh,Qg,Qf],[Qb,Qd,Qa,Q8,Qc,Qe,Qg,Qf],[Qb,Qd,Qa,Q8,Qc,Qe,Qf],[Qb,Qd,Qa,K7,Qc,Qe,Qg,Qf],[Qb,Qd,Qa,K7,Qc,Qe,Qf],[Qb,Qd,Qa,Kn,Qc,Qe,Qg,Qf],[Qb,Qd,Qa,XY,Qc,Qe,Qf],[Qb,Qd,Qa,JN,Je,Qc,Qe],[Qb,Qd,Qa,JN,Je,Qc,Qe,Qf],[Qb,Qd,Qa,JN,Qc,Qe],[Qb,Qd,Qa,JN,Qc,Qe,Qf],[Qb,Qd,Qa,KP,Qc,Qe,Qf],[Qb,Qd,Qa,JO,Qe,Qg,Qf],[Qb,Qd,Qa,QD,Qc,Qe,Qh,Qf],[Qb,Qd,Qa,QD,Qc,Qe,Qf],[Qb,Qd,Qa,XZ,Qc,Qh,Qf],[Qb,Qd,Qa,Qc,YJ,Qe,Qf],[Qb,Qd,Qa,Qc,YK,Qe,Qf],[Qb,Qd,Qa,Qc,YL,Qe,Qf],[Qb,Qd,Qa,Qc,YM,Qe,Qf],[Qb,Qd,Qa,Qc,JU,Qh,Qf],[Qb,Qd,Qa,Qc,X0,Qe,Qf],[Qb,Qd,Qa,Qc,JT,Qe,Qh,Qf],[Qb,Qd,Qa,Qc,X1,Qe,Qf],[Qb,Qd,Qa,Qc,QT,Qw,Qf],[Qb,Qd,Qa,Qc,X2,Qe,Qf],[Qb,Qd,Qa,Qc,YT,Qe,Qf],[Qb,Qd,Qa,Qc,Q7,Qh,Qf],[Qb,Qd,Qa,Qc,YN,Qe,Qf],[Qb,Qd,Qa,Qc,QV,Ke,Qe],[Qb,Qd,Qa,Qc,QV,Qe,Qh,Qf],[Qb,Qd,Qa,Qc,QV,Qe,Va,Qf],[Qb,Qd,Qa,Qc,QV,Qe,Qw,Qf],[Qb,Qd,Qa,Qc,Qs,Qe,Qz,Qf],[Qb,Qd,Qa,Qc,Qs,Qe,Qh,Qf],[Qb,Qd,Qa,Qc,Qs,Qe,QH,Qf],[Qb,Qd,Qa,Qc,Ql,Qe,Qn],[Qb,Qd,Qa,Qc,Ql,Qe,Qz,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_9 : LevelN true c0_T 8 c0_d_8_9 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 877 [7985995823807987007,6583750230816826335,15876664169681116990,7725767817584991067,14042060752277450995,16130868412252163607,4818726041282266609,15914646087413734914,17640392890998610688,1577349559394034749,12762880484621672238,17495409171060617761,15339873892154137645,17504100891893961426,143785295460916947,16347942248150982400,16086537156208815558,18315956263389611603,311838966308448557,15856629532271227615,17133309048904605470,17428946896854840516,16484111279125701949,17864304936854914289,2161985961622200381,16102866999825236959,10380510228415375488,137410382993287097,16171136594949103374,13177544597954620096,181234004852206280,12442885990392267518,279082705433387436,17464401774471421465,12758946306481629197,9079505398937600743,18303721808748290017,16162874463735505153,16145754454489095976,5107150631980688112,2165084290564696574,1721465283981352651,6558083414956640254,2513024385710481755,2009695100876000286,16271044759043043518,2162272213310563764,3315461033180398306,7131700558978806498,713170704835797134,16586632474893804110,17986013154828041,12736144609048890222,16553226851383640805,2453615572579910900,6592755480628933344,16551822382221811886,143598434238725667,4481010201211956127,1507473323676722239,1434627094534357758,8931449097432654251,16155293871352071135,16268477374304050705,4965147761909436421,715589330047669758,17628282942705909264,10182149338409776189,9119179282681421630,16248471647915217380,16667604387240998143,16264255222474436097,13327805506005442053,16196701220816030462,10312738333911216841,964860082275790828,14979357429774363806,2441027955944697346,503973125707587614,4463601792904596235,16442393789872793111,16870288482804129289,16078499463980805634,936188177312262849,6909380538695479271,16154026999416791538,1720478488525274646,18302857508607112672,10439550223649070883,17499690417138656,8940176371660152972,16078942614528868060,499267211911899763,17429790396995860287,2945370100559019668,13477814045171774,2171264035240526110,2157755083231471376,16120421493805973060,16179232367584349811,63946969946579040,3472241288808510302,16221404983345004830,16210493538228448768,17134338407895523093,16176537465650181894,16112472760219322807,3278059654036194017,4477950349566533918,9502361979881138400,2368930791188988448,351900199743971342]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_10 : List (List Nat) := [[Qb,Qd,Qa,Qc,Ql,Qe,QN],[Qb,Qd,Qa,Qc,Ql,Qe,Va,Qf],[Qb,Qd,Qa,Qc,X3,Qe,Qf],[Qb,Qd,Qa,Qc,YH,Qe,Qf],[Qb,Qd,Qa,Qc,X4,Qe,Qf],[Qb,Qd,Qa,Qc,Qe,X5,Qf],[Qb,Qd,Qa,Qc,Qe,K5,Qf],[Qb,Qd,Qa,Qc,Qe,YU,J2,Qf],[Qb,Qd,Qa,Qc,Qe,YU,Qf],[Qb,Qd,Qa,Qc,Qe,X6,Qf],[Qb,Qd,Qa,Qc,Qe,KS,Qf],[Qb,Qd,Qa,Qc,Qe,QW,Qh,Qf],[Qb,Qd,Qa,Qc,Qe,K8,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,YV,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,Kb,Qf],[Qb,Qd,Qa,Qc,Qe,Qn,VK],[Qb,Qd,Qa,Qc,Qe,Qn,Qz],[Qb,Qd,Qa,Qc,Qe,Qn,Qz,Qh],[Qb,Qd,Qa,Qc,Qe,Qn,Qh,Qg],[Qb,Qd,Qa,Qc,Qe,Qn,Qh,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,Qn,Qh,Kd],[Qb,Qd,Qa,Qc,Qe,Qn,Qg],[Qb,Qd,Qa,Qc,Qe,Qn,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,Qn,Kd],[Qb,Qd,Qa,Qc,Qe,Qn,Qw],[Qb,Qd,Qa,Qc,Qe,Qn,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,Qz,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,Qz,QH,Qf],[Qb,Qd,Qa,Qc,Qe,Qh,Qx,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,Qh,Qx,Qf],[Qb,Qd,Qa,Qc,Qe,Qh,QN],[Qb,Qd,Qa,Qc,Qe,Qh,QN,Qf],[Qb,Qd,Qa,Qc,Qe,Qh,Kd,Qf],[Qb,Qd,Qa,Qc,Qe,X7,Qf],[Qb,Qd,Qa,Qc,Qe,Qx,Qg,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,Qx,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,VD,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,X8,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,QN],[Qb,Qd,Qa,Qc,Qe,Qg,QN,Qw]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_10 : LevelN true c0_T 8 c0_d_8_10 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 924 [5621022316710490082,2489927780927407074,1019470282778092768,8998253620131714528,16231815766131884286,11386260813606973487,10805208500809824994,3598342493293634270,17253076879568732238,16230418779501101263,3508280191115736255,9110468689620901118,3906416296651554507,3918144758794510694,4463173789387981158,16069685846368902918,1018341411002538755,65218503099213679,14854384704729021198,8031872938939904486,6808121040407838215,15194871356582783343,3463233818318485695,216140338759458686,18339768067860598270,6572550520034966282,4463601257892929550,7089755858465086342,16307028362380042081,6565729162116588477,2009514985715393070,16252978618846348030,7146750050004361059,2157543483985834975,2418184446358065581,2159018685894623842,11398035475366962842,5408301645478343088,4818598652929692127,7186342873481143497,3460106750700822006,16261985818096034051,1228921208054026242,1941578195132093360,16774518489686958560,792233255830991093,13852507321441779291,16153949046844211729,16772001549429768465,16072884779346632178,2755629087059196003,16807304195733577526,431784534189506059,16771984256833677506,13970216948227825411,306772729962300132,936224199079250990,1432197622310060000,16227381988960247550,16252695703998832783,16286984454371409967,16230604664285793543,7350474610583518816,3181339536504327771,4476004351568730926,280001514140238054,5491644898341706558,6980609555424601646,17748171701407920886,16937865439938498077,2211533927796313600,3155948776429182726,18393790693567970800,18023334369276075937,16663845983045738401,70441172964603488,6776198692079977440,3459018836059874015,5543383876006580704,8867205164891661870,12673426227693150222,16320513860368132289,14259221139372195318,2161745280694809064,16937825060282838513,14848895759535840785,4517378571239487714,16280000216604614625,17302286519672639492,16149892729254450493,282336023349801205,4746551006889447246,16286984712881902828,282954778143890933,2157869695435346911,16121486304376560575,194837718868946497,17357100691455241006,16144977392187634717,17573185332939187923,2157479325354762557,16196120676801723909,495412513426309360,69777404521877278,11419768988088882750,69489138902967782,17316315007081910094,10098170726929346877,1224997790646608398,16081945380432430048,16096111522050788817,4465000241000011619,7125067610982354033,1052468360842855391,7862725118622822879,14]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_11 : List (List Nat) := [[Qb,Qd,Qa,Qc,Qe,Qg,QN,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,QN,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,K9,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,QH,Qf],[Qb,Qd,Qa,Qc,Qe,QN],[Qb,Qd,Qa,Qc,Qe,QN,Qw],[Qb,Qd,Qa,Qc,Qe,QN,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,QN,Qf],[Qb,Qd,Qa,Qc,Qe,K9,Qf],[Qb,Qd,Qa,Qc,Qe,Kd,Qf],[Qb,Qd,Qa,Qc,Qe,X9,Qf],[Qb,Qd,Qa,Qc,Qe,Va,Qf],[Qb,Qd,Qa,Qc,Qe,QH,Qf],[Qb,Qd,Qa,Qc,Qn,Qh,Qg],[Qb,Qd,Qa,Qc,Qn,Qh,Qg,Qf],[Qb,Qd,Qa,Qc,Qz,Qg,Qf],[Qb,Qd,Qa,Qc,Qh,Qx,Qg,Qf],[Qb,Qd,Qa,JU,Qe,Qg,Qf],[Qb,Qd,Qa,JT,Qe,Qg,Qf],[Qb,Qd,Qa,Jm,Ql,Qe,Qf],[Qb,Qd,Qa,QT,Ql,Qg,Qf],[Qb,Qd,Qa,YT,Q7,Qe,Qf],[Qb,Qd,Qa,Q7,Ql,Qe,Qg,Qf],[Qb,Qd,Qa,Q7,Ql,Qe,Qf],[Qb,Qd,Qa,Q7,Qh,Qf],[Qb,Qd,Qa,QV,Ql,Qe,Qg,Qf],[Qb,Qd,Qa,QV,Qe,Qg,Qf],[Qb,Qd,Qa,Qs,Qe,Qg,Qf],[Qb,Qd,Qa,Ql,Qe,J2,Qf],[Qb,Qd,Qa,Ql,Qe,Qx,Qg,Qf],[Qb,Qd,Qa,Ql,Qe,VL,Qf],[Qb,Qd,Qa,Ql,Qh,Qg,Qf],[Qb,Qd,Kn,Qc,Qe,Qh,Qf],[Qb,JH,Qa,Qc,Qe,Qg,Qf],[Qb,Kl,Qa,Qc,Qe,Qg,Qf],[Qb,VH,Qa,Qc,Qe,Qh,Qf],[Qb,Q5,Km,Qa,Qc,Qe,Qf],[Qb,Q5,Qa,Kn,Qc,Qe,Qf],[Qb,Q5,Qa,Qc,JT,Qe,Qf],[Qb,Q5,Qa,Qc,Ql,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_11 : LevelN true c0_T 8 c0_d_8_11 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 917 [1180855657697632109,15190652202946263473,1085621291981803010,10465789475265842146,2157292992763830240,16200624268886409453,7862729519118341840,18293953755648090174,1360208145747497277,1432321561379201070,14330575428960575741,1431973032194612744,9430368961371038411,8048186373705786881,17322498302182285150,16634265977200924221,16285859079840997618,172893738019597825,8304058607601647120,3450054377558020065,2337334685424754176,3319947682781231998,1021536453583168015,216138963572937440,3417678825677522942,16144891402612953058,14468625534534543558,18315025873146143448,3183484339750035978,15448436673668571342,3173628317855307970,7380846396479309054,16211791174550344495,3255588294656975554,10100859547685147104,16267351438628310573,16218656288616562164,6921553411493928439,287687117662461430,279537964950557663,351595241257500944,17311293882117448159,16173585105805129005,15415826767570724036,16343021950268606462,6565768930504752627,14114538715257110619,5502039938832397026,5514162907114253374,6795074101752094510,16136747061801266672,1023406733232308259,239780398069842206,2207922633947930414,5405536570986064415,2440966807352565883,16069122888747129086,3323908515059081795,8863332557336110047,8586078267833254011,18027335775853573087,16077412929575320551,2185076156196093795,16296061898640463330,16293473568006468127,16226291348920995767,3315469695150063823,17992073898925091359,2462913614192591421,3323672076540057056,18303279670319747296,13812034154256261637,2202527260841365485,16401016864217535459,16069404366937210354,16288957872915490083,3006632971019721472,1009054815285813294,18314997180517187618,355421685805935366,2895236399615643168,10441611279109922848,8341193216558604784,8349443228081979618,17199370008132477176,17355465927959920126,3311041894462506813,16144047813550604344,11024867907849984915,4494859812159593371,6988869598873448928,16452176578175033918,14493673776286592197,2233911723376381132,9745209082058972682,1138509166957949152,2513024651593904134,3161595464598430718,1883594393375662174,1680932543677063070,12961825087075490238,18311644570409898212,16192097410105831212,13727250655394914997,9502419354184680415,9502419311266889063,882145544281787493,16335083881065544990,14428959011043521119,16126101104862695004,17420040473289950594,12820817839608838957,12808203868405892075,2314816322179836643,18326804661754870622,4611250490195697708,16158913778850624992,16151313972438397055,4124725376683208799,165712096]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_12 : List (List Nat) := [[Qb,Q5,Qa,Qc,Qe,Qh,Qf],[Qb,Q5,Qa,Qc,Qe,Qg,Qf],[Qb,YQ,Qa,Qc,Ql,Qe,Qf],[Qb,QE,Ks,Qa,Qc,Qe,Qf],[Qb,QE,JA,Qa,Qc,Qe,Qf],[Qb,QE,Qa,JO,Qc,Qe,Qf],[Qb,QE,Qa,Jk,Qc,Qe,Qf],[Qb,QE,Qa,Qc,Qe,QW,Qf],[Qb,QE,Qa,Qc,Qe,Qh,Qf],[Qb,Qk,Qa,Qu,Qc,Ke,Qe],[Qb,Qk,Qa,Qu,Qc,Qe,Qg,Qf],[Qb,Qk,Qu,Qc,Qe,Qh,Qf],[Qb,Qa,Vb,Ua,Qc,Qe,Qf],[Qb,Qa,Qu,Qc,Qs,Qe,Qf],[Qb,Qa,Qu,Qc,Ql,Qe,Qf],[Qb,Qa,Qu,Qc,Qe,Qz,Qf],[Qb,Qa,Qu,Qc,Qe,Qh,Qf],[Qb,Qa,Qu,Qc,Qe,Qg,Qf],[Q4,Qd,Qa,Qc,Qe,Qg,Qf],[Q4,Qd,Qa,Qc,Qe,Qf],[J0,Qd,Qa,Qc,Qe,Qf],[Kc,Qd,Qa,Qc,Qe,Qf],[Qd,Qk,Qa,Qj,Qc,QI,Qe,Qf],[Qd,Qk,Qa,Qj,Qc,Ke,Qe],[Qd,Qk,Qa,Qj,Qc,Qe,JG,Qf],[Qd,Qk,Qa,Qj,Qc,Qe,Qg,Qf],[Qd,Qk,Qj,Qc,Qe,Qh,Qf],[Qd,Qa,YF,Qj,Qc,Qe,Qf],[Qd,Qa,Qj,Qc,Qs,Qe,Qf],[Qd,Qa,Qj,Qc,Ql,Qe,Qf],[Qd,Qa,Qj,Qc,QI,Qe,Qf],[Qd,Qa,Qj,Qc,Qe,Qz,Qf],[Qd,Qa,Qj,Qc,Qe,Qh,Qf],[Qd,Qa,Qj,Qc,Qe,JG,Qf],[Qd,Qa,Qj,Qc,Qe,Qg,Qf],[Qk,Qa,Qj,Qr,Qc,Qe,Qf],[Qa,Qj,Qu,Qc,Qe,Qf],[Qa,Qj,Qr,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_12 : LevelN true c0_T 8 c0_d_8_12 := levelStep_fast (nl := 646) (nx := c0_x_7) (decHints c0_P 1215 [16176431912429019568,4465763111683045779,6657327261781387593,16077352926055509494,3125000171041305235,4466418610278701822,16810035226224365401,3310642033544093696,4520240262970335307,135736901300367840,6774170190520509006,5859148802950472671,12963268084074555902,9215495127152081120,4895944959721340418,18323423782585557006,3317814009056714536,2167935620314076127,13732565752976814820,9239765687394517484,26991675497964600,4463542089722109726,14645153903341199241,71577374737484595,16085567308367639008,215763343785571747,352887022051785184,63807339284552670,17294366526219814111,12339282499952720957,16206253792335872991,2026074147592551921,4466343634413404895,2198019069427179738,2165018525040505056,2175308858654928507,13682813127055754207,12743566246593626849,3310368093501136373,12818305765532172352,16672147951499292213,9286173971665781023,11037760560953164008,16383037705112583804,9145469705270505743,16211619388425842163,85541746413286832,14114016241400405918,16382703465939312132,17301983353513291791,13969984632265878333,9227791935005913103,16417078533576647135,12961140597792322993,14114055888098274871,16262621275692428854,16078180789433655059,17432045216114671825,6790956406359019565,3124996437125477343,17200588243337941246,17703698779937693440,882141150528432173,4466412725485902848,16942078908042376011,10284847161038322510,1063129629285481487,12281583254278039311,13904829195479017231,17010027889063878574,4464757094461750771,6919643248463836844,12889156095845123039,2190189718670360072,66444682438306831,17513938095507012475,12037874143075761213,6827721948197353231,1089489456030675939,4463080417127960490,5636769365479899181,720070069562187341,3358610278582541901,16145089060963747039,17311623595601820098,16106312600964364333,16068859215277347299,209923921982293602,215671425740976357,16988950394014523531,16989231591932886530,16844605277883170307,17658081282135969266,3745804741475901245,9936416588692668316,16112929686149513230,16503944186610144610,17641954394651954690,13312116990552150093,5552378710051390178,13546845606205710080,4466994545028010719,847485610497270015,6332182288463552302,16072786216311440796,3740153593249793890,3599185197805133630,13573345721493691198,2179161738636877619,17358297403718760453,5637926195171399469,4463099245276619743,3310395317407314014,3667019911273767814,16527811638455625038,16509810190187360719,17502429320156736459,18317793684875486765,5571480977991327512,2251224772878667566,3480701990848638453,18392121302244522208,16095359157283832032,8092392249121193732,16151493759754107872,16140986800100363766,16875354975862918080,9592097997053620479,3310232853564169722,8277506224050856072,1057697059083897280,2297681669204971164,6165697615224889090,17302332564738477960,3251027189291781949,17870563963057725192,2179006505141435933,6862909066288882620,3310215970597763811,8092391500301962031,5709985152003458787,17574469775411507733,16122673296813238061,5616270472803127812,16077342215075070208,17572825791587040866,17287701922709134901,16956580072099405648,936374647648894883,17503746774547733589,15137969706172855581,16730745013242183652,17315496418494907060,9430462861594836797,17293827928940736521,1030530513223260973,11947555007208749756,5557023003245157882,3312449539278814270,6137996992509501463,1026263121150169567,3310395320859419469,14869765426809398041,18328248465116234975,21706492257103875,16393188350626754787,5830425203110883471,5616162676742771727,3310395316819062992,4540999759811502919,16404412164687655757,6542637319068711588,3358694790710513146,2158581108504903307,16768435090199629165,1]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8 : List (List Nat) := ((((((((((((c0_d_8_0 ++ c0_d_8_1) ++ c0_d_8_2) ++ c0_d_8_3) ++ c0_d_8_4) ++ c0_d_8_5) ++ c0_d_8_6) ++ c0_d_8_7) ++ c0_d_8_8) ++ c0_d_8_9) ++ c0_d_8_10) ++ c0_d_8_11) ++ c0_d_8_12)
theorem c0_l_8 : LevelN true c0_T 8 c0_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append c0_l_8_0 c0_l_8_1) c0_l_8_2) c0_l_8_3) c0_l_8_4) c0_l_8_5) c0_l_8_6) c0_l_8_7) c0_l_8_8) c0_l_8_9) c0_l_8_10) c0_l_8_11) c0_l_8_12)
def c0_x_8 := toC16 c0_d_8
set_option maxRecDepth 32768 in
theorem c0_n_8 : 518 = c0_d_8.length := by decide +kernel
def c0_d_9_0 : List (List Nat) := [[J1,Qb,Qd,Qa,Qc,Qe,Qh],[Q1,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[Q1,Qb,Qd,Qa,Qc,Qe,Qf],[QU,QP,Qb,Qd,Qa,Qc,Qe,Qf],[QU,Qi,Qb,Qd,Qa,Qc,Qe,Qf],[QU,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[QU,Qb,Qd,Qa,Qc,Qe,Qf],[JV,QP,Qb,Qd,Qa,Qc,Qe,Qf],[JV,QX,Qb,Qd,Qa,Qc,Qe,Qf],[JV,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[JV,Qb,Qd,Qa,Qc,Qe,Qf],[Kj,QP,Qb,Qd,Qa,Qc,Qe,Qf],[Kj,Qb,Qd,Qa,Qc,Qe,Qf],[QJ,QP,Qb,Qd,Qa,Qc,Qe,Qf],[QJ,Qi,Qb,Qd,Qa,Qc,Qe,Qf],[QJ,Qo,Qb,Qd,Qa,Qc,Qf],[QJ,QX,Qb,Qd,Qc,Qe,Qf],[QJ,Qb,Qd,Qk,Qc,Qe,Qf],[QJ,Qb,Qd,Qa,Qc,JU,Qe,Qf],[QJ,Qb,Qd,Qa,Qc,Ql,Qe,Qf],[QJ,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QJ,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[QJ,Qb,Qd,Qa,Qc,Qh,Qf],[Ub,Qb,Qd,Qa,Qc,Qe,Qf],[JI,Qb,Qd,Qa,Qc,Ql,Qe,Qf],[JI,Qb,Qd,Qa,Qc,Qe,Qf],[QP,QO,Qb,Qd,Qa,Qc,Qe,Qf],[QP,Qb,Qd,Km,Qa,Qc,Qe,Qf],[QP,Qb,Qd,Qa,Kn,Qc,Qe,Qf],[QP,Qb,Qd,Qa,Qc,JT,Qe,Qf],[QP,Qb,Qd,Qa,Qc,Ql,Qe,Qf],[QP,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QP,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[QP,Qb,Q5,Qa,Qc,Qe,Qf],[Jz,Qb,Qd,Qa,Qc,Ql,Qe,Qf],[Jn,Qi,Qb,Qd,Qa,Qc,Qe,Qf],[Jn,QX,Qb,Qd,Qa,Qc,Qe,Qf],[Jn,Qb,Qd,Qa,Qc,Ql,Qe,Qf],[Jn,Qb,Qd,Qa,Qc,Qe,Qf],[Kk,Qi,Qb,Qd,Qa,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_0 : LevelN true c0_T 9 c0_d_9_0 := levelStep_fast (nl := 518) (nx := c0_x_8) (decHints c0_P 1619 [10368605471568756283,16252128888859124656,2158322905072792369,656952970982842169,16075828981864172941,13411140140559905169,16196042736971675407,16197305869479321072,9952375488051797763,13021773353488473868,761635023307587428,16649529937451081743,16080698337449263295,1012353469687841697,977808873574489952,16797862283119828464,117620299834298847,16081804646621776958,16141165011725765777,17802463455100141808,903866950672656445,1116387701856330558,16383545752954089447,14461868051562358209,17356945480645215205,17501039699905511197,12817154404287253533,16281040550518066700,17058434384624878334,280851222374524145,2665217148040843150,415140527037669470,14627862142644248526,503880833967501791,14188695964594802656,14511688014492463333,933053309309092837,12816973865809383903,3425864886448420299,16984958616794284796,16070249041639671280,12817031629832581297,18209930288488834509,16070667688929712669,12818867285416345249,16077493457348440556,2251442863751280305,10042177375143577070,5472118935651368540,4259831082068696112,13092491587101503967,215711000096272619,5646438664847957488,12889406251894775483,2157470734077911992,2158033662622359647,486915623456268428,16157573500536741646,12948271003766534641,1246996522120122867,1376463158052905229,2008643908810247422,16072811805933821854,2007427942274963299,16225376479745874942,6782456090823716391,6823503069758742331,16409062844137410107,1679689763776487187,12746272252540617695,5758731446127435251,16081792290821890992,4255345173399012801,4512887141417677283,12950910235416507107,16167536686197050931,2157227738566237682,17430534985373376716,1098369784413945504,10029010500571381242,1025699072489807935,215786797215200219,16382700996788269027,1581802373981140402,17525441563566530654,15122856676524248861,16207643550637305359,3472241636914225202,16070500443037960446,586276096413928802,16162016077254647566,16144874643150251512,10439534280351718962,792123841695395340,13889914872737620939,16111596047570902512,16811433226515921058,9215454398022936887,4674576129359492017,1292600291855580640,3726133916054073315,4674488146405154686,2157239859687602657,6575187145281351837,2513225071326012643,4106762667363131150,3162439691444037600,7790666480639279358,2503441259867025890,3162439691444037600,2802120996164614622,10242542208874521086,1863678741343778537,12555685975451287778,10803096872304107314,902195404614798478,2441167300592531774,847203421261182130,17027840964804274031,2159143827162435775,16793373395323578749,10168547420386696688,16077039170551333411,15122821509071962833,16081804644822597635,16676548076455903441,10584532513854787073,16117873098682744377,2176049227342165457,13705275754206253535,9094432149590639583,4483623692335573935,207377307069723113,18313571354804563760,2174361068551266340,16275743159976142304,3440200698144874535,5457832725216776949,4463083504092978672,215623043460427842,16180903437110730530,3594097888818815170,4475998451706753027,1359856215498109152,17501044768336195076,10439413334307516133,3580326532253874147,14406331303702131,8637970184575181581,11385768255633702686,14284838918573406951,1012397180008321767,11522316723772899807,17401882013684162050,6655350504742704701,12675340667085512448,6784093395586907650,18306484739336172256,226269657619881729,14988564358576258830,18302822272426968019,716599548187893533,10802533780647971086,4512435163710480142,8591526093170767667,15280147565810298355,3796617077841739248,936367131450030990,10943900060272848873,12618516144537659705,17752180318743298281,16081856849011731997,6871995361124398833,8349565896323143139,17234696039763558032,14249560942120279536,16984171272602606709,16383847620125255104,14461887293603877039,16111924933400851429,3935897541745220337,16556323010676515295,16985767861915688593,16985310462877834738,991318587912677557,7196480358325183455,873118705732574219,94550000912287168,17428699699353870126,2297168122632980749,5408289150045394096,18307378840089785314,17447759897454305850,16316791035310276125,2128845851632541235,16169380549720531006,3316303128320412848,3310955092001817311,3311236648581259392,8061477615910838368,15847606350118977024,4476348306002852577,3485752235615270114,18312537696758063678,16104336668380684322,16376197522884792691,2171790418650168869,16417031174478505184,15637306107899019767,17507746708537333937,2647875941915234531,16149642445274870745,3311023274638561327,206916119301010240,16365252022214386135,16374790249062068465,3734575076671879346,15052097641520488206,16145736660269592817,2176047865643664178,16153832287340720352,17370348608442921696,199282733]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9_1 : List (List Nat) := [[Kk,Qb,Qd,Qa,Qc,Qe,Qf],[QO,Qo,Qb,Qd,Qa,Qc,Qe,Qf],[QO,Qb,Qd,Qa,Qc,Vc,Qe,Qf],[QO,Qb,Qd,Qa,Qc,Ke,Qe,Qf],[QO,Qb,Qd,Qa,Qc,Qe,J2,Qf],[QO,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QO,Qb,Qd,Qa,Ql,Qe,Qf],[VJ,Qi,Qb,Qd,Qa,Qc,Qe,Qf],[QF,QX,Qb,Qd,Qa,Qc,Qe,Qf],[QF,Qb,Qd,Qk,Qa,Qc,Qe,Qf],[QF,Qb,Qd,Qa,Qc,Qh,Qf],[QA,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QA,Qb,Qd,Qa,Qc,Qe,Qf],[Qi,Qo,Qb,Qd,Qa,Qc,Qe,Qf],[Qi,Qb,Qd,Ks,Qa,Qc,Qe,Qf],[Qi,Qb,Qd,JA,Qa,Qc,Qe,Qf],[Qi,Qb,Qd,Qk,Qa,Qc,Qe],[Qi,Qb,Qd,Qa,JO,Qc,Qe,Qf],[Qi,Qb,Qd,Qa,Jk,Qc,Qe,Qf],[Qi,Qb,Qd,Qa,Qc,Qe,QW,Qf],[Qi,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[Qi,Qb,Qd,Qa,Qe,Qg,Qf],[Qi,Qb,QE,Qa,Qc,Qe,Qf],[Uc,QX,Qb,Qd,Qa,Qc,Qe,Qf],[Qo,QX,Qb,Qd,Qa,Qc,Qe,Qf],[Qo,Qb,Qd,Qk,Qa,Qc,Qe,Qf],[Qo,Qb,Qd,Qa,Qc,Ql,Qe,Qf],[Qo,Qb,Qd,Qa,Qc,Qg,Qf],[QK,Qb,Qd,Qk,Qa,Qc,Qe,Qf],[Qv,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[Qv,Qb,Qd,Qa,Qc,Qe,Qf],[QX,Qb,Qd,Qk,Qa,Qc,Qe],[QX,Qb,Qd,Qa,Qc,Ql,Qe,Qf],[QX,Qb,Qd,Qa,Qc,Qe,Qh,Qf],[QX,Qb,Qd,Qa,Qc,Qe,Qg,Qf],[QX,Qb,Qd,Qc,Qe,Qh,Qf],[Ud,Qb,Qd,Qa,Qc,Qe,Qf],[Qy,Qb,Qa,Qc,Qe,Qh,Qf],[Qy,Qb,Qa,Qc,Qe,Qf],[Qm,Qb,Qa,Qc,Qe,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_1 : LevelN true c0_T 9 c0_d_9_1 := levelStep_fast (nl := 518) (nx := c0_x_8) (decHints c0_P 1756 [17226066530824818224,3329266237074779699,16397856460499903467,17199440366470623474,3385870183191100981,10245900126668263907,1505186317748797409,18310197163424679166,1026504257387225935,9150485620974566896,15213124404112652259,4463137466329477359,16248480511249551670,16216952359139292399,16132314152250183216,2178300902408015409,3552830069521920737,3736821126030103263,12695619653162197983,16167414560619241453,4586403801872598464,10233270235191706597,424815405772491707,14676678329005956910,6049157575746392799,11385641578189031166,3310495447909589279,16296888710943871239,16217213893388345138,1222694511537618469,8638679438322557454,15344575636809060855,4629132875122236238,18217868764139175515,16959249096904490797,6833357981110655774,5759346850292703967,5921657515671425264,17358480375537459471,2586670523351818541,3311763188774789134,16551331030068255490,13372206080939388593,18337799966950291860,3319691484977621250,17595284665736028057,3312086028078936386,2158402085977251618,12912121280564551945,18307992428493083620,15699886048405244703,3665734474657652255,16267896817366281721,17148896774116795568,1599586503454955245,16253225048828013854,3310397238862800052,13020130350103153603,1292214384464113140,5405724835829056479,13821798736178643198,2220629955881737716,17148949043132363953,16126056475312381933,17056841391105948066,15006802159798740209,3594210319228415472,14649757627913784110,13570154896867150718,17355943742693749743,12713633500285965613,3311213570627227631,16125999362148742115,5035254111301058354,3386763193559015342,4917371154001317439,671845164180825088,7990808446580542222,8371616526942206432,3980604690338741984,1013295480777356000,14261978504819835615,17370348642801873638,10246793876692063533,9195789605312409291,1025771978310795488,1062480351801126635,4624617225129509599,16094461832619896304,7928575845048715842,1144054794503807711,14439349053973128128,16993257806795644899,221852806371210014,2157229916574375710,13709766416317734908,3399730033175970030,206899501361729039,16429206267599465992,4962420619305943807,283497039863604224,8349566287183425008,4774956910414212677,18208104743648370478,3770970784959572765,17296429369470530532,17055662169523099149,4750368875492367939,297006980556327166,5640198741270921951,16085483410882224075,3310200694248356273,17592236565650243717,7124665121068327981,17429016620010794562,3310397195971173953,1383700987107035990,16106330205881295646,17297407753087552035,4890649840014316077,4464269194313011216,18317532648559599456,13309336324415572750,16083177473855141860,5417332295205108802,14865034566251503374,13055356855061061179,2217730224958922555,3310407093715983323,206972334871076816,18211632491023838706,3313729800675255597,17128855953626221365,4818762382048151281,7124682713385397685,3314423787533704691,4818791256750743428,1070483128766561203,16768004980436053691,8349393414730608054,4324145994011959044,17322882612857794620,13672282330561256477,16070359556030574568,12953408078318862402,6790371450200915389,17861622476871807201,792092545402474001,18313237949548982499,16229581182174224420,3311016416887681055,3319699258314986489,3325593276680905443,13093006144110390079,6624001139601028021,16951388683031994382,3476756094182940469,359739375014305582,16555145246240796899,17705258597683527221,16370007277573981997,1897105089178559923,2733602170622376750,4477492690371535678,17573360384346104545,16072829070708190802,10716290291436758642,18342303566248139598,13813077886606436610,3707270698722864639,3406742219386330609,3665700277518983934,11664291141259832831,6573913494962189309,3310398286891531038,7940380174456871933,16374860108791145279,940759134770180159,13899207059496436990,13322592572014912959,17501848364506805685,13106916602584175661,17649524148044502511,18185781169231939085,1641222877177693709,16134196182104048351,18373292291713059570,4538405964919004932,17375484377499041714,2436974225855027501,4120214334575963131,18415746543617610463,13963461160488339997,17505405861352902170,2160261906101384237,2157763809305914366,6844167764993761258,6980507933956713969,2210273655857221116,16510104696073978591,2967293950101008447,1928341282316164594,3526845915923279793,3693002211364584590,17718074585522627419,16802350904050120205,3490256852881445091,1024536609513413902,16306973374117253089,3517277972256186164,16406116021111480846,4314882839823908369,16225975307993342270,17718034143664545823,17425075797105532485,17442987947717390381,16073789469399106109,4890763490575120002,8897789019771834676,16986894859127935711,16070248771056715248,2453930886913637522,15122812270822436337,3313436633156550931,12817560366111177689,3718532445488677867,10583281257076093730,12554631678803370942,17627897159409701599,3322551374380620333,4192273887890968123,16418978781693165115,16248880325708492272,16806925736307732559,2729531194758213169,431827637907810606,6709785765823353313,4308306552325873298,16080997410673652027,17387074148185478578,4256802006501509933,2158580877733584699,12889054872060801629,16874409129391304176,16075796449431850555,15721490916607308481,5556875277569757919,10057861448661592249,3146659285072441182,17501754432960246495,12881104019598474966,16076775328866865389,16103515411925931729,2157438488758057138,9430423467865530154,13588169023129595386,13061247261665563629,3310974619300368621,801062303560818651,111071]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9_2 : List (List Nat) := [[Qm,Qb,Qa,Qc,Qe,Qf],[Qb,Qd,Ks,Qa,Qc,Qe,Qf],[Qb,Qd,Ue,Qa,Qc,Qe,Qf],[Qb,Qd,JA,Qa,Qc,Ql,Qe,Qf],[Qb,Qd,JA,Qa,Qc,Qh,Qf],[Qb,Qd,Km,Qa,Qc,Qe,Qf],[Qb,Qd,QC,Qa,Qc,Qe,Qg,Qf],[Qb,Qd,QC,Qa,Qc,Qe,Qf],[Qb,Qd,Qk,Qa,Qc,Qs,Qe,Qf],[Qb,Qd,Qk,Qa,Qc,Ql,Qe,Qf],[Qb,Qd,Qk,Qa,Qc,Ke,Qe],[Qb,Qd,Qk,Qa,Qc,Qe,Qz,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qh,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qg,Qf],[Qb,Qd,Qk,Qc,Qe,Qh,Qf],[Qb,Qd,Qa,Vb,Qc,Qe,Qf],[Qb,Qd,Qa,Kn,Qc,Qe,Qf],[Qb,Qd,Qa,Je,Qc,Qe,Qf],[Qb,Qd,Qa,JO,Qc,Qe,Qf],[Qb,Qd,Qa,Qc,JU,Qe,Qf],[Qb,Qd,Qa,Qc,Uf,Qe,Qf],[Qb,Qd,Qa,Qc,JT,Qe,Qf],[Qb,Qd,Qa,Qc,Jm,Qe,Qf],[Qb,Qd,Qa,Qc,Ug,Qe,Qf],[Qb,Qd,Qa,Qc,Uh,Qe,Qf],[Qb,Qd,Qa,Qc,QT,Ql,Qe,Qf],[Qb,Qd,Qa,Qc,Q7,Qe,Qf],[Qb,Qd,Qa,Qc,QV,Ql,Qe,Qf],[Qb,Qd,Qa,Qc,QV,Qe,Qf],[Qb,Qd,Qa,Qc,Qs,Qe,Qf],[Qb,Qd,Qa,Qc,Ql,Ke,Qe,Qf],[Qb,Qd,Qa,Qc,Ql,Qe,Qh,Qf],[Qb,Qd,Qa,Qc,Ql,Qe,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,J2,Qf],[Qb,Qd,Qa,Qc,Qe,QW,Qf],[Qb,Qd,Qa,Qc,Qe,K8,Qf],[Qb,Qd,Qa,Qc,Qe,YV,Qf],[Qb,Qd,Qa,Qc,Qe,Qn],[Qb,Qd,Qa,Qc,Qe,Qn,Qh],[Qb,Qd,Qa,Qc,Qe,Qn,Qh,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_2 : LevelN true c0_T 9 c0_d_9_2 := levelStep_fast (nl := 518) (nx := c0_x_8) (decHints c0_P 1498 [14640631874571271819,10042705143320269279,11460814637350682398,4111290734111240942,3886218892819734398,868348313239195454,16365531832104072014,11520839197892273044,13898177087488784067,2171263327926238752,648055429988754656,2176339962074505193,3311240793493345247,16225916945183203194,17262084310242893361,1023746339013275823,16365645587318628315,14042069667383356921,2242290408974925577,8876015216337440739,14168851101944165087,16629941971622880960,9430374450537035451,16527943188578549691,7794937038974934784,16130818486611530463,16071045651540865234,18357480459202902225,30731306289593389,4470810951183278559,3310962396696092268,8867033201853230212,16132751476558716958,16629791845553457552,3884009308696736563,1097615928900587326,1025822217523478510,1023142534627262013,18320206636531717087,16135249223430102785,1012539017711759858,17295761399180288735,3882471344874471469,3328371099044709343,16144558302401754079,2369985485077738232,3313770125235707934,3868839393489444911,17357750391392895086,143669845129383530,22486973237115964,17574659647370092350,5633426853086301741,10446351926518853211,864287555749540718,14980011278448063203,16369474388189187632,16408552137030821302,1144722850896178739,16099856226947620699,17429915938840382946,3522623280267899949,9093298570897055550,16505480994954274063,4255408464809832703,16104371696066038782,1023356030606523155,3311239796695626553,16365618556232065887,17500845412782255605,17162638741327442448,3310676876986359473,17527497320988533700,9502452573423214125,17199475556414471672,12677264081532960241,1075039503466049008,4533759497586471647,16140388648638962523,6610191271400962355,4378306981362758367,18033503478268814047,10583242047529956669,12190674175572651511,3314296089339944891,17500845412751174447,15122817012469804528,18222372234581636537,15577384325161741869,6574951824018828208,2165741999499438878,3313446334919261019,10970194631498578830,12945383768593523983,3311023393191361763,6582912135863321423,3311051921012392671,11470096448483965929,10317181323036285916,3310677605290794972,3310959045647590149,6814174812211919727,4251521059737269215,18416027215154025184,154212039875594253,17501231048921846495,936264881157248301,16171333294464892429,16203619265962827538,2584813851944422900,16199979864752840467,6338219243660828441,4509199099176226046,17392159861910590175,278975343940938285,2323280180744830449,16074409058762690141,9159919103558357106,17424716125340487654,3311023290549501997,17406516205735325661,16447023922717656125,279016418231382771,18336390417455399925,14065551714539146252,8277372917918081216,16197288277282934325,3508372211227183910,4102782767411884046,4463120054499412990,1084962920752754706,16815979345014540257,3461858934896101372,17300347003191049712,14636124581361938493,1222135526759291996,18345395558108060764,17274211538126699276,17090582144490359570,17505410289233490863,89493208106255661,10813951195026154415,2098112487024656158,17934246439435867118,2103693397914746377,13705827914127848302,1032413990787182562,3122084303285939214,16079223127061880862,18439759623816618259,14081882189077669568,10670117755610674150,13898968733601555214,4463235724117093878,1049532424524804145,7196532293644576287,16141532119212793344,16072794101082238496,206884237755682801,12731647692925378053,1431932195298144238,3310396222408417079,12782305491296337162,167723357326345966,3311228814561239519,17574125551767862608,17200103491839393504,16085472343635178290,12854363965803607922,6043761696869438958,16418154113971379971,6214388111329525291,5977649025467072736,2157470603348542767,4463313995166703838,3331834713488941153,2135514454156316642,3319964773746402014,16075287376899227122,11393529687364737074,4463382047379206882,2095263480904999281,1505524850074926366,2801796437767340767,4463698454331199790,17407224815914377745,4463223510908637501,16257746250337739249,5419587305002545327,18243601677771551502,18234564786089223165,2584892729359195955,14982208490145127991,18024496196822680304,4464258838795365661,2258605741317239812,14101297103640916452,18358919363200490997,2453093862748447500,284539874733908955,3329551965388780334,17374637765482767007,16081859154794234429,5758939417031883042,3313826751676601072,17706977118822042673,17705255139303956013,14282004637246309181,17707911702067162616,17090892299620817949,2170351153297879183,12883987035732061682,6573873313460661749,16078208277031411518,2027428055837774114,3665675840844067212,16080878583541915430,18355896082797296593,3310342397182753558,13092867588375853851,12962168095810905013,3311184963171200499,17443940949523558714,338037419398996525,1159733937187922655,13055357954559521503,2158037525692890683,4257277900898581359,311775]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9_3 : List (List Nat) := [[Qb,Qd,Qa,Qc,Qe,Qn,Qf],[Qb,Qd,Qa,Qc,Qe,VK,Qf],[Qb,Qd,Qa,Qc,Qe,Qz,Qf],[Qb,Qd,Qa,Qc,Qe,Qh,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,Qh,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,Qx,Qg,Qf],[Qb,Qd,Qa,Qc,Qe,Qx,Qf],[Qb,Qd,Qa,Qc,Qe,VL,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,Qw,Qf],[Qb,Qd,Qa,Qc,Qe,Qw,Qf],[Qb,Qd,Qa,Qc,Qh,Qg,Qf],[Qb,Qd,Qa,Q7,Qe,Qf],[Qb,Qd,Qa,Ql,Qe,Qg,Qf],[Qb,Q5,Qa,Qc,Qe,Qf],[Qb,QE,Qa,Qc,Qe,Qf],[Qb,Qk,Qa,Qu,Qc,Qe,Qf],[Qb,Qa,Qu,Qc,Qe,Qf],[Qd,Qk,Qa,Qj,Qc,Qe,Qf],[Qd,Qa,Qj,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_3 : LevelN true c0_T 9 c0_d_9_3 := levelStep_fast (nl := 518) (nx := c0_x_8) (decHints c0_P 846 [792135520053181243,6582923704986219232,1886429779203075571,16071316021663972848,13312889185449476179,6571664707158930147,2158268696876694363,18343354674440977228,4273403619708166150,1198202735157176638,12822361605862937567,15257672029256455907,18319247997729694651,3725377133644477190,6565744361276159411,16094506506681660383,6043728711415677730,13993492265661809347,5637199805222544306,8211438416454165471,16080997405686307070,14640634709323715506,17431479548615373289,3311232240988052765,17371338914988744509,16104359837392902445,5409186188630956018,3312734936385689918,17667043977419508659,5480481321494110105,879994456351045902,1386530564900539148,16072867971817878495,4464687769594413969,12817070699826110387,12889043631032230244,16234401271187705364,2950666045467102759,2729677451257858878,16073869673818611502,2158017937695176755,2104271618001985865,13929607392610958110,14894213050129240044,4463083501238744044,13290931101101186995,2157387215264296438,17384984179421081802,18136157187691521085,14564428766349336109,16121565929965484012,17432224612148293730,16984958616794271517,13525912630357335541,17296917471181046267,17599487010499773245,40019957524590640,14752590634511285179,2160522695712619278,17059828784935385947,137657534394527887,613297703275978499,13505903562945389279,1512807010250516894,877638646118022731,5434769383889010251,16073950367513358910,3311784960451280578,3311151637823485549,15916529469758615881,13020436617440925398,17502319879043362292,12546448870358062637,931102482901684748,17734732385057063903,16097059100333931293,2159149287395424323,2238721251482496361,8948072260584910825,5273151882487810955,17502308746273940191,13699370358053520173,18249675989530628818,3293325389784400957,1494935328871538446,12889212295820767729,16086377503416050869,3518119512583222883,16074325764093760223,5483681061146588562,15217086879508344305,5419569722829654859,6043632011382480686,1554268865209646581,3434872077910758367,14115756724683034599,16797917441538521494,2205641075174227441,3183480808443733935,3310750886457921243,16080334325598576535,2518320784488937889,2157833029868987919,11089337815712895694,4464526638928502258,16079556428614065926,16096135613059544834,16096135613685562353,16590686812920921521,2161556158102639327,10790752111242234365,17542610297156337291,4370512475991275325,4124720421131967262,8349448234919258291,16422162671055081020,16404148315496066544,2512986151908716623,16085861908764413620,16082512498919721075,3311261996504792435,593910796014248887,3310677678035754987,16373186033683938438,18316406401438462192,4288516522247147264,17357972741548100878,568465369948424237,16093476788580484063,3310295525720219234,4464111964085485666,16361376501774869352,3806606278469677071,5556945454291190751,9502399024712221663,17739101559205740026,16090544797555745551,18186343566038849314,7728]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9 : List (List Nat) := (((c0_d_9_0 ++ c0_d_9_1) ++ c0_d_9_2) ++ c0_d_9_3)
theorem c0_l_9 : LevelN true c0_T 9 c0_d_9 := (LevelN_append (LevelN_append (LevelN_append c0_l_9_0 c0_l_9_1) c0_l_9_2) c0_l_9_3)
def c0_x_9 := toC16 c0_d_9
set_option maxRecDepth 32768 in
theorem c0_n_9 : 139 = c0_d_9.length := by decide +kernel
def c0_d_10 : List (List Nat) := [[QJ,Qb,Qd,Qa,Qc,Qe,Qf],[QP,Qb,Qd,Qa,Qc,Qe,Qf],[QO,Qb,Qd,Qa,Qc,Qe,Qf],[QF,Qb,Qd,Qa,Qc,Qe,Qf],[Qi,Qb,Qd,Qa,Qc,Qe,Qf],[Qo,Qb,Qd,Qa,Qc,Qe,Qf],[QX,Qb,Qd,Qa,Qc,Qe,Qf],[Qb,Qd,JA,Qa,Qc,Qe,Qf],[Qb,Qd,Qk,Qa,Qc,Qe,Qf],[Qb,Qd,Qa,Qc,Ql,Qe,Qf],[Qb,Qd,Qa,Qc,Ke,Qe,Qf],[Qb,Qd,Qa,Qc,Qe,Qh,Qf],[Qb,Qd,Qa,Qc,Qe,Qg,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_10 : LevelN true c0_T 10 c0_d_10 := levelStep_fast (nl := 139) (nx := c0_x_9) (decHints c0_P 612 [13889357841752779375,10511176069717564912,13186187015318716609,3311005561184132595,14835911621366706976,4187777628669353456,729006577081622207,885553236195274979,2158132251113763017,801061169810149321,12186164326307127100,18438264339891458527,16275914623977220381,17650134473820718532,16412741869368191261,14835912978138599057,16111004939070348789,16109907797883092641,17502053777314008993,4448907580912918104,10511172844207676921,16084520166479306225,16541500368814665216,15842289031370879039,16396231801294418702,11664098369947954609,16793674490392238585,17359440167191846384,16546112052347342352,2026049805061304367,16073612117015392489,7417966517430427569,3314013541183183710,8871518084804827985,17488004152796168671,15784586685337000733,18068969052669164604,16093927675346751533,12713633638292101569,18141026429476818925,8943572461419485469,17130780249820962364,13184263025864336323,4511956918064771305,16618170398004547085,2157736456420757551,2160013811139607435,2159933151320542477,5484804701103909165,2097989391358751209,6565671777060462067,17510803741037428147,7862708569957693725,4459619368008879676,16108564372178588127,17580960028848765649,11321470922050989341,15561313034293075741,17431647384850992382,15842289726936555293,13627321888183022569,10656044031947972083,13969941108588929838,16105204285348716182,16077353711914252562,16935784459300369938,2158296374060376043,3313208826260089723,4365063222665802640,16949545546371486175,11664109600243588595,7862707584502668784,16936945278561411051,11393530671593889340,12676982933223841340,17501515019288518128,16077039172717637405,15842393681804122337,15794455935998341599,3314633793413963598,12817114925832986369,2179107930202300305,15992809334206935519,13827897201702859731,16131645361661928384,16111630823964068529,16413898665833174689,14117055978669018769,13829269785004512739,2160832677022714352,16136148926686076893,11664204158240865457,16275936614179007475,11155943549159322557,2159840033458750175,84999957744667420,5421240979919162187,8014751453985848123,16134741547537787898,3312119209100441090,17565093536189004608,15784270237295151389,15851859243693966590,207043458468339518,15122969496686505466,17306760393030245874,17406939265013650143,13532786871920184605,15789219992841609147,13527565256485887790,13619694239620243935,1567763073987051]) c0_cfg c0_l_9 c0_n_9 rfl (by decide +kernel)
def c0_x_10 := toC16 c0_d_10
set_option maxRecDepth 32768 in
theorem c0_n_10 : 13 = c0_d_10.length := by decide +kernel
def c0_d_11 : List (List Nat) := [[Qb,Qd,Qa,Qc,Qe,Qf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_11 : LevelN true c0_T 11 c0_d_11 := levelStep_fast (nl := 13) (nx := c0_x_10) (decHints c0_P 28 [16130731393424550303,17767228137065543825,16089424126990592285,16130584475536181137,4340585110521625489,10511186284975985119,0]) c0_cfg c0_l_10 c0_n_10 rfl (by decide +kernel)
def c0_x_11 := toC16 c0_d_11
set_option maxRecDepth 32768 in
theorem c0_n_11 : 1 = c0_d_11.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0_L : LowN true c0_R c0_T 12 := lowSearch c0_B c0_l_11 (by decide +kernel)

def T_raw : Nat := 18370446788318388469
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [17]⟩, ⟨.or, [16, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := c0_T) (V := 14) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 37) (by decide +kernel) (by decide +kernel) c0_B (by change LowN true c0_R c0_T 12; exact c0_L) h hlt

end PEqualNP.Outside.V_meta_127915__k14

theorem PEqualNP.Outside.V_meta_127915__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370446788318388469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370446788318388469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127915__k14.upper, PEqualNP.Outside.V_meta_127915__k14.lower⟩
