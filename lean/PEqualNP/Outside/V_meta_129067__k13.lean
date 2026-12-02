import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129067__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 16204198715729174752
def w2 : Nat := 1012762419733073422
def w3 : Nat := 7378697629483820646
def w4 : Nat := 10995706271387654296
def w5 : Nat := 17361641481138401520
def w6 : Nat := 12297829382473034410
def w7 : Nat := 14757395258967641292
def w8 : Nat := 17216961135462248174
def w9 : Nat := 16927600444109941482
def w10 : Nat := 12153149036796881064
def w11 : Nat := 4340410370284600380
def w12 : Nat := 13889313184910721216
def w13 : Nat := 18229723555195321596
def w14 : Nat := 144680345676153346
def w15 : Nat := 11574427654092267680
def w16 : Nat := 723401728380766730
def w17 : Nat := 14468034567615334600
def w18 : Nat := 12587190073825341102
def w19 : Nat := 9259542123273814144
def w20 : Nat := 578721382704613384
def w21 : Nat := 3038287259199220266
def w22 : Nat := 18085043209519168250
def w23 : Nat := 18374403900871474942
def w24 : Nat := 9982943851654580874
def w25 : Nat := 5787213827046133840
def w26 : Nat := 868082074056920076
def w27 : Nat := 18374966859414961920
def w28 : Nat := 18446462603027742720
def w29 : Nat := 17506321826814554866
def w30 : Nat := 2459565876494606882
def w31 : Nat := 17940362863843014904
def w32 : Nat := 14178673876263027908
def w33 : Nat := 4919131752989213764
def w34 : Nat := 15914838024376868060
def w35 : Nat := 3472328296227680304
def w36 : Nat := 18413248040372076424
def w37 : Nat := 18442521884633399280
def w38 : Nat := 47851476196393130
def w39 : Nat := 11719107999768421026
def w40 : Nat := 12259548201515919906
def w41 : Nat := 12295014589755599520
def w42 : Nat := 2518113565017252594
def w43 : Nat := 14702225321705917448
def w44 : Nat := 18377781652132396810
def w45 : Nat := 18378344610675883788
def w46 : Nat := 18082791375345220338
def w47 : Nat := 38281180957114504
def w48 : Nat := 57421771435671756
def w49 : Nat := 67555025218437360
def w50 : Nat := 2814792717434890
def w51 : Nat := 14719114078010526788
def w52 : Nat := 17364456273855836410
def w53 : Nat := 3377751260921868
def w54 : Nat := 17365019232399323388
def w55 : Nat := 14754017507706719424
def w56 : Nat := 18384537154654240546
def w57 : Nat := 18422818335611355050
def w58 : Nat := 6124988953138320640
def w59 : Nat := 11936206888550919404
def w60 : Nat := 18446687779573189836
def w61 : Nat := 6845575888801652480
def w62 : Nat := 17361601744100969676
def w63 : Nat := 18446639212082995360
def w64 : Nat := 6510615555426900570
def w65 : Nat := 18084943866925588640
def w66 : Nat := 18445148686632244480
def w67 : Nat := 17699362593721861248
def w68 : Nat := 18442465603381939392
def w69 : Nat := 18422762114489437320
def w70 : Nat := 6124970261440644096
def w71 : Nat := 6510536081352036882
def w72 : Nat := 12321717518132545740
def w73 : Nat := 18084767257870336000
def w74 : Nat := 361920521702853836
def w75 : Nat := 22571255736578160
def w76 : Nat := 6848369782208220168
def w77 : Nat := 1085086035472220160
def w78 : Nat := 12297791853048793224
def w79 : Nat := 18419982652172987552
def w80 : Nat := 6148895926524396612
def w81 : Nat := 17361588498421825728
def w82 : Nat := 17699397915532911776
def w83 : Nat := 11598353319176020196
def w84 : Nat := 1083905752689200778
def w85 : Nat := 1085313419630857934
def w86 : Nat := 1106263144824192120
def w87 : Nat := 17361553176610775200
def w88 : Nat := 17721880591863956608
def w89 : Nat := 6848407311632461354
def w90 : Nat := 747362715275569774
def w91 : Nat := 17361411889366573088
def w92 : Nat := 18445336333753450410
def w93 : Nat := 1083924444386877322
def w94 : Nat := 18422537230001766400
def w95 : Nat := 18377782201888210826
def w96 : Nat := 6147506951280416000
def w97 : Nat := 17072280789786094828
def w98 : Nat := 18419947330361937024
def w99 : Nat := 18420003542893920160
def w100 : Nat := 18442518586098515184
def w101 : Nat := 225176545447116
def w102 : Nat := 17361376567555522560
def w103 : Nat := 1085262644527472800
def w104 : Nat := 22694950794731760
def w105 : Nat := 17699239998175335680
def w106 : Nat := 6848390681519087370
def w107 : Nat := 17699416607230588320
def w108 : Nat := 17721757996317431040
def w109 : Nat := 1083959766197927850
def w110 : Nat := 16107911905482034312
def w111 : Nat := 6872211557990727680
def w112 : Nat := 18374910784321932288
def w113 : Nat := 18422799643913678506
def w114 : Nat := 18446608305498326148
def w115 : Nat := 99342593579610
def w116 : Nat := 6510761257897483998
def w117 : Nat := 18084988019189401800
def w118 : Nat := 11598317997364969668
def w119 : Nat := 18446650250148948650
def w120 : Nat := 18422630688490149120
def w121 : Nat := 187647121205930
def w122 : Nat := 6848426003330137898
def w123 : Nat := 11574392332281217152
def w124 : Nat := 6872295447291972684
def w125 : Nat := 1085099281151364108
def w126 : Nat := 18445333370226015480
def w127 : Nat := 17699381285419537792
def w128 : Nat := 18084954904991541930
def w129 : Nat := 723578337436019370
def w130 : Nat := 18229670572478745804
def w131 : Nat := 17721934605372683680
def w132 : Nat := 868294004923223244
def w133 : Nat := 17361564214676728490
def w134 : Nat := 18085041001905977592
def w135 : Nat := 23925665083752516
def w136 : Nat := 11574511543393512684
def w137 : Nat := 11574286366848065568
def w138 : Nat := 360381428761908480
def w139 : Nat := 275951648832250
def w140 : Nat := 22573463349768818
def w141 : Nat := 14902075604643794638
def w142 : Nat := 723618074473451214
def w143 : Nat := 17723288258805613764
def w144 : Nat := 18445159724698197770
def w145 : Nat := 5787249148857184368
def w146 : Nat := 12321755047556786926
def w147 : Nat := 18377725568449432584
def w148 : Nat := 18377727776062623242
def w149 : Nat := 12659491613432581260
def w150 : Nat := 18445298048414964952
def w151 : Nat := 1083783157142675210
def w152 : Nat := 1085097073538173450
def w153 : Nat := 23962902450217506
def w154 : Nat := 17361464872083148880
def w155 : Nat := 11574445314997792944
def w156 : Nat := 723437050191817258
def w157 : Nat := 12297818344407081120
def w158 : Nat := 23978630620459120
def w159 : Nat := 17339070225401823360
def w160 : Nat := 1083748110209531690
def w161 : Nat := 17339123139398922400
def w162 : Nat := 1083695196212432650
def w163 : Nat := 11574429861705458338
def w164 : Nat := 6147506195366171728
def w165 : Nat := 17362995890485575876
def w166 : Nat := 17339105547212873888
def w167 : Nat := 18446674259016138880
def w168 : Nat := 278142082153720
def w169 : Nat := 1083691889087613960
def w170 : Nat := 3544386921074536736
def w171 : Nat := 11574427997689651440
def w172 : Nat := 724975017851330800
def w173 : Nat := 11574438692158220970
def w174 : Nat := 1080957369308960000
def w175 : Nat := 18442465328504032384
def w176 : Nat := 723543015624968842
def w177 : Nat := 4223009414906062
def w178 : Nat := 6510648669624760440
def w179 : Nat := 723399520767576072
def w180 : Nat := 18442464778748218368
def w181 : Nat := 723428219739054626
def w182 : Nat := 18377781789571350314
def w183 : Nat := 17654344739379533056
def w184 : Nat := 1083941074500251306
def w185 : Nat := 18422762080129698944
def w186 : Nat := 5787200581366989892
def w187 : Nat := 18377763097873673770
def w188 : Nat := 1083729418511855146
def w189 : Nat := 1083694096700804618
def w190 : Nat := 1107604033614315520
def w191 : Nat := 176609055252640
def w192 : Nat := 6291659522785179392
def w193 : Nat := 17721768991433711360
def w194 : Nat := 262705969688302
def w195 : Nat := 17723071912712929280
def w196 : Nat := 17361394228461047824
def w197 : Nat := 1013009672410427118
def w198 : Nat := 16204214169021509358
def w199 : Nat := 18084996849642164432
def w200 : Nat := 18446500132451983906
def w201 : Nat := 17723107234523979808
def w202 : Nat := 12659337080509235200
def w203 : Nat := 18442520991280201504
def w204 : Nat := 3399973773903864354
def w205 : Nat := 17506092235042726434
def w206 : Nat := 260498356497644
def w207 : Nat := 18446497924838793248
def w208 : Nat := 2314885530818453536
def w209 : Nat := 3399971566290673696
def w210 : Nat := 18419826933838667520
def w211 : Nat := 12659513689564487840
def w212 : Nat := 18442344931980762880
def w213 : Nat := 6872388167045980320
def w214 : Nat := 18422641726556102410
def w215 : Nat := 6125165562193573280
def w216 : Nat := 16131837570565786828
def w217 : Nat := 11574476221582462156
def w218 : Nat := 5497853135693827148
def w219 : Nat := 5208492444341520456
def w220 : Nat := 16059518370053021406
def w221 : Nat := 1302123111085380114
def w222 : Nat := 9548902814626120836
def w223 : Nat := 18446561945621322330
def w224 : Nat := 14954993707731570570
def w225 : Nat := 17723248521768181920
def w226 : Nat := 1085273682593426090
def w227 : Nat := 6872229218896252944
def w228 : Nat := 18422818189582466952
def w229 : Nat := 6125026336533673728
def w230 : Nat := 1085311212017667276
def w231 : Nat := 18442520853841248000
def w232 : Nat := 17654204001891144960
def w233 : Nat := 227384158637774
def w234 : Nat := 18084866600463915610
def w235 : Nat := 68962211123757252
def w236 : Nat := 17654326047681856512
def w237 : Nat := 71776995251257548
def w238 : Nat := 242837450972380
def w239 : Nat := 18446550907555369040
def w240 : Nat := 9838301035402668714
def w241 : Nat := 18413810998915563402
def w242 : Nat := 12659372402320285728
def w243 : Nat := 18377782339327164330
def w244 : Nat := 13455119822572105776
def w245 : Nat := 12297641735351828480
def w246 : Nat := 17338946530343669760
def w247 : Nat := 8463724059399893040
def w248 : Nat := 6148820867675914240
def w249 : Nat := 14954765516119080960
def w250 : Nat := 3491697086908661760
def w251 : Nat := 18446515585744318512
def w252 : Nat := 18446727516610621680
def w253 : Nat := 264913582878960
def w254 : Nat := 8102064036053536848
def w255 : Nat := 17072282997399285486
def w256 : Nat := 14954990400606751880
def w257 : Nat := 17216923606038006988
def w258 : Nat := 6149008514797120170
def w259 : Nat := 6125176600259526570
def w260 : Nat := 6148909172203540560
def w261 : Nat := 176952652636400
def w262 : Nat := 1085350949055099120
def w263 : Nat := 4919281870686178508
def w264 : Nat := 5787302131573760160
def w265 : Nat := 11574339349564641360
def w266 : Nat := 18427321411253763888
def w267 : Nat := 6149046044221361356
def w268 : Nat := 18422817605466914560
def w269 : Nat := 18442521541036015520
def w270 : Nat := 1080968364425240320
def w271 : Nat := 18422255377067868072
def w272 : Nat := 723595998341544634
def w273 : Nat := 8463671076683317248
def w274 : Nat := 18084919583180491402
def w275 : Nat := 12659524727630441130
def w276 : Nat := 18420003405454966656
def w277 : Nat := 18377781643542462216
def w278 : Nat := 12294977068921292928
def w279 : Nat := 6147544815712106352
def w280 : Nat := 6147507294877799760
def w281 : Nat := 18379132960513182732
def w282 : Nat := 18084917375567300744
def w283 : Nat := 723540808011778184
def w284 : Nat := 12659487198206199944
def w285 : Nat := 11574401162733979784
def w286 : Nat := 12321754755499010730
def w287 : Nat := 12249978636421081770
def w288 : Nat := 17723341241522189556
def w289 : Nat := 17723146971561411652
def w290 : Nat := 6872286616839210052
def w291 : Nat := 18085025548613642986
def w292 : Nat := 361770404005889092
def w293 : Nat := 18422818292661682080
def w294 : Nat := 6124999948254600960
def w295 : Nat := 6845564893685372160
def w296 : Nat := 18085029963840024302
def w297 : Nat := 12153113714985830536
def w298 : Nat := 6076556857492915268
def w299 : Nat := 14902110926454845166
def w300 : Nat := 18420003585843593130
def w301 : Nat := 2242511139975921664
def w302 : Nat := 15046755950319947984
def w303 : Nat := 3399936244479623168
def w304 : Nat := 11574251045037015040
def w305 : Nat := 17072245467975044300
def w306 : Nat := 5787390436101386480
def w307 : Nat := 3689292520605548544
def w308 : Nat := 15987159432502824140
def w309 : Nat := 13455272147882261178
def w310 : Nat := 1081144286285725440
def w311 : Nat := 18084855562397962320
def w312 : Nat := 18446473641093696010
def w313 : Nat := 17289262675069488332
def w314 : Nat := 5787196166140608576
def w315 : Nat := 17361652519204354810
def w316 : Nat := 11574515958619894000
def w317 : Nat := 6076574518398440532
def w318 : Nat := 278159262022908
def w319 : Nat := 13889366167627297008
def w320 : Nat := 12297652773417781770
def w321 : Nat := 14974412466062085324
def w322 : Nat := 6125175870115086080
def w323 : Nat := 12297866911897275596
def w324 : Nat := 18374967589559402410
def w325 : Nat := 18374779942438196480
def w326 : Nat := 12297677057162879008
def w327 : Nat := 47851330167505032
def w328 : Nat := 71776119077928960
def w329 : Nat := 12659529142856822446
def w330 : Nat := 12731852758595969184
def w331 : Nat := 17216698429492559872
def w332 : Nat := 15986934255957377024
def w333 : Nat := 5787125522518507520
def w334 : Nat := 88304527626320
def w335 : Nat := 9838338564826909900
def w336 : Nat := 18229445395933298688
def w337 : Nat := 14974187289516638208
def w338 : Nat := 13527593556008217258
def w339 : Nat := 12297917687000660730
def w340 : Nat := 18446744069414584320

def s0_T : Nat := 7523377975159973992
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0,1],[1],[1,0],[0],[0,1,0]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [1,2,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,6,15,4,1,8,35,5,2,54,10,11,14,25,26],[16,7,9,12,32,65,82,72,84,50,51,106,60,17,36,71],[55,57,58,63,53,70,13,22,90,27,49,78,80,134,108,86],[87,88,93,69,120,18,46,23,148,24]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3],[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 3 = s0_d_1.length := rfl
def s0_d_2_0 : List (List Nat) := [[w6,w7,w5],[w0,w8,w5],[w0,w9,w5],[w10,w7,w5],[w11,w6,w7],[w0,w6,w1],[w11,w6,w12],[w11,w6,w13],[w0,w1,w8],[w0,w1,w5],[w0,w1],[w2,w0,w8],[w14,w6,w12],[w0,w15,w12],[w16,w6,w17],[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2_0 : LevelN true s0_T 2 s0_d_2_0 := levelStep_fast (nl := 3) (nx := s0_x_1) (decHints s0_P 12 [35328275529984]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_d_2_1 : List (List Nat) := [[w16,w18,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2_1 : LevelN true s0_T 2 s0_d_2_1 := levelStep_fast (nl := 3) (nx := s0_x_1) (decHints s0_P 1 [6]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_d_2 : List (List Nat) := (s0_d_2_0 ++ s0_d_2_1)
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := (LevelN_append s0_l_2_0 s0_l_2_1)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 17 = s0_d_2.length := rfl
def s0_d_3_0 : List (List Nat) := [[w16,w15,w7,w5],[w16,w6,w7,w5],[w19,w6,w7,w5],[w6,w7,w9,w5],[w20,w6,w7,w5],[w21,w6,w7,w5],[w0,w6,w8,w5],[w0,w8,w5],[w0,w15,w7,w5],[w16,w6,w12,w7],[w16,w6,w7,w22],[w10,w7,w5,w13],[w10,w6,w7,w5],[w10,w7,w5],[w6,w7,w5,w23],[w2,w6,w7,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_0 : LevelN true s0_T 3 s0_d_3_0 := levelStep_fast (nl := 17) (nx := s0_x_2) (decHints s0_P 38 [7477884531522128240,13531849863504530299,14176129533156175992,13420667218438311372,1]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_1 : List (List Nat) := [[w2,w6,w7,w5],[w2,w6,w7],[w14,w6,w7,w5],[w0,w6,w7,w5],[w6,w18,w7,w5],[w24,w6,w7,w5],[w6,w7,w8,w5],[w16,w25,w6,w7],[w16,w26,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_1 : LevelN true s0_T 3 s0_d_3_1 := levelStep_fast (nl := 17) (nx := s0_x_2) (decHints s0_P 12 [13669492745366624433,5]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3 : List (List Nat) := (s0_d_3_0 ++ s0_d_3_1)
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := (LevelN_append s0_l_3_0 s0_l_3_1)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 25 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w6,w7,w5],[w6,w7,w8,w5],[w16,w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 25) (nx := s0_x_3) (decHints s0_P 48 [13987407319696931819,14040883528413918896,15335266592324961968,5246831195348711125,15911411869621792157,972733]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
theorem s0_n_4 : 3 = s0_d_4.length := rfl
def s0_d_5 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelN true s0_T 5 s0_d_5 := levelStep_fast (nl := 3) (nx := s0_x_4) (decHints s0_P 12 [1957730122785261136]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 6 := lowSearch s0_B s0_l_5 (by decide +kernel)

def s1_T : Nat := 9180727927185637224
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (71777214294589695,6,[0,1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(71777214294589695,6,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,5,6,9,10,11,12,13,14],[1,2,4,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,512,1024,2048,4096,8192,16384]
def s1_QM : List Nat := [2,4,16,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 9 4 16 4581298449 68719476735 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_6 : List (List Nat) := [[w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_6 : LevelN true s1_T 6 s1_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [28640]) s1_cfg (LevelN_nil true s1_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 7 := lowSearch s1_B s1_l_6 (by decide +kernel)

def s2_T : Nat := 8646760138075502216
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,7,9,10,12,17,18,19,20,24,25,26],[1,2,4,5,6,8,27])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,128,512,1024,4096,131072,262144,524288,1048576,16777216,33554432,67108864]
def s2_QM : List Nat := [2,4,16,32,64,256,134217728]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 127 12 7 128 (ofL [72624976668147841,132104]) (ofL [1152921504606846975,16777215]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_7 : List (List Nat) := [[w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_7 : LevelN true s2_T 7 s2_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [126944]) s2_cfg (LevelN_nil true s2_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 8 := lowSearch s2_B s2_l_7 (by decide +kernel)

def s3_T : Nat := 6221254864074593878
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16]
def s3_QM : List Nat := [1,8,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,2,5]]
def s3_d_1 : List (List Nat) := [[w6,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w6,w7,w13],[w6,w13],[w26,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 5 [274960]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 6365935209750747224
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16,64]
def s4_QM : List Nat := [1,2,4,32,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w6,w29],[w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w6,w5],[w30,w6,w5],[w6,w5,w13],[w26,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8680820740569200760
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64]
def s5_QM : List Nat := [2,4,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,1,2,5]]
def s5_d_1 : List (List Nat) := [[w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w6,w5],[w0,w5],[w30,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 3 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 3) (nx := s5_x_2) (decHints s5_P 5 [274960]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3761688987579986996
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,16,32]
def s6_QM : List Nat := [1,2,8,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w7,w31],[w32,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w7,w5],[w33,w7,w5],[w7,w5,w22],[w16,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8536140394893047414
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,16,32,64]
def s7_QM : List Nat := [1,8,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3]]
def s7_d_1 : List (List Nat) := [[w6,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w6,w7,w22],[w35,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 6944656592455360608
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [32,64]
def s8_QM : List Nat := [2,4,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2]]
def s8_d_1 : List (List Nat) := [[w15,w12],[w35,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w15,w7,w5],[w35,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [4896]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15625477333024561368
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [2,4,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 8599754710307075928
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(12297829382473034410,4,[2,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,2)]),(2,[(0,0,1)]),(3,[]),(0,[(0,0,1)]),(1,[]),(1,[(2,1,2)]),(3,[(1,0,2)]),(2,[(2,0,1)]),(2,[]),(0,[(2,0,1)]),(3,[(3,0,1)]),(0,[(2,1,2)]),(3,[(2,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6,8,9,10,13,14],[0,1,2,5,7,11,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,64,256,512,1024,8192,16384]
def s10_QM : List Nat := [1,2,4,32,128,2048,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 14 14 127 8 7 128 567382630219905 72057594037927935 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[5,3,9,0,2,1,4,7,6,15,17,20,21,8,16,18],[19,22,28,14,23,26,27,29,36,44,24,25,30,31,32,33],[37,40,41,45,10,34,35,38,39,42,43,11,12,46,47,48],[49,50,51,52,53,13]]
def s10_d_3 : List (List Nat) := [[w6,w7,w36,w37],[w38,w0,w7,w37],[w0,w39,w5,w27],[w0,w40,w5,w27],[w38,w0,w5,w36],[w0,w6,w36,w37],[w38,w0,w5,w37],[w38,w0,w37],[w0,w41,w5,w27],[w0,w41,w27,w37],[w42,w6,w27],[w6,w43,w5,w27],[w6,w7,w44,w37],[w38,w41,w7,w37],[w6,w7,w45,w37],[w6,w7,w46,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 12 [92652478682195]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 16 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w6,w7,w5,w31,w27],[w20,w6,w7,w5,w27],[w6,w7,w5,w27,w36],[w47,w6,w7,w5,w27],[w38,w0,w7,w5,w27],[w26,w0,w6,w5,w27],[w48,w0,w6,w5,w27],[w0,w6,w7,w27,w37],[w49,w0,w6,w7,w27],[w0,w6,w5,w31,w27],[w20,w0,w6,w5,w27],[w0,w6,w5,w27,w36],[w47,w0,w6,w5,w27],[w38,w0,w5,w27],[w0,w6,w5,w27,w37],[w0,w6,w27,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 16) (nx := s10_x_3) (decHints s10_P 64 [4185034900351004944,5423373009276195723,13135611721918601985,6143309062846421856,19274102593709659]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w49,w0,w6,w27],[w30,w6,w5,w27,w37],[w30,w6,w27,w37],[w49,w30,w6,w27],[w6,w32,w7,w5,w27],[w6,w7,w5,w27,w44],[w50,w6,w7,w5,w27],[w16,w6,w7,w27,w37],[w6,w51,w7,w5,w27],[w6,w7,w5,w52,w27],[w38,w6,w7,w5,w37],[w38,w6,w7,w37],[w39,w6,w7,w5,w27],[w6,w7,w5,w27,w45],[w53,w6,w7,w5,w27],[w26,w6,w7,w27,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 16) (nx := s10_x_3) (decHints s10_P 58 [8207077133030810340,5211430646230756231,3678053387773587468,12684312995750683221,344531827491]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := [[w40,w6,w7,w5,w27],[w6,w7,w5,w54,w27],[w41,w6,w7,w5,w27],[w6,w55,w7,w5,w27],[w41,w6,w7,w27,w37],[w50,w6,w7,w27,w37],[w6,w55,w7,w27,w37],[w53,w6,w7,w27,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 16) (nx := s10_x_3) (decHints s10_P 19 [13518437341512477872,23543883691]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ (s10_d_4_1 ++ s10_d_4_2))
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 (LevelN_append s10_l_4_1 s10_l_4_2))
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 40 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w6,w7,w5,w27],[w0,w6,w5,w27],[w30,w6,w5,w27],[w16,w6,w7,w5,w27],[w38,w6,w7,w5,w27],[w26,w6,w7,w5,w27],[w48,w6,w7,w5,w27],[w6,w7,w5,w27,w37],[w6,w7,w27,w37],[w49,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 40) (nx := s10_x_4) (decHints s10_P 219 [16157291701641281792,794328638902309906,14289844325415563696,13237235672730921648,3124961442550651980,13837611792574659628,13911937093098811674,1358921797340893989,14081648908480236305,13817888094253323063,13843220838747233086,210329016103672360,8227086078272798896,10111176760745538140,2531918134429209426,4017742428963123634,15388011805384628077,12487505522431156825,1507]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 10 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 10) (nx := s10_x_5) (decHints s10_P 28 [5409696242344135051,7717797618096910369,14770]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 8457889157348357472
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[5,6,8,10,12,13,14],[1,2,4,7,9,11,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,64,256,1024,4096,8192,16384]
def s11_QM : List Nat := [2,4,16,128,512,2048,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 127 7 7 128 4432676798593 562949953421311 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s11_d_3 : List (List Nat) := [[w6,w7,w1,w27],[w6,w7,w5,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w6,w7,w8,w5,w27],[w30,w6,w7,w5,w27],[w6,w7,w5,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 8 [1427182595]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 24 [9307782840853554,128867966978]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 4521683021287407296
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[6,7,9,10,12],[1,2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,512,1024,4096]
def s12_QM : List Nat := [2,4,8,16,32,256]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 5 6 64 17043521 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6 : List (List Nat) := [[w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [53216]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 4341536287371574336
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[6,10,11,12],[2,3,4,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,1024,2048,4096]
def s13_QM : List Nat := [4,8,16,128,256,512,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 4 8 256 16843009 4294967295 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_6 : List (List Nat) := [[w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [53216]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 18068717411758045888
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [64,128,2048,4096]
def s14_QM : List Nat := [4,8,16,32,256]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 4 5 32 33825 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 6152573921769182562
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[1,2,0],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,6,8,10,12],[0,2,3,4,7,9,11])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,64,256,1024,4096]
def s15_QM : List Nat := [1,4,8,16,128,512,2048]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 127 5 7 128 270549121 34359738367 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s15_d_3 : List (List Nat) := [[w6,w7,w5,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [4]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w6,w7,w5,w27],[w6,w7,w8,w5,w27],[w30,w6,w7,w5,w27],[w33,w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 12 [2619932480288]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 19 [2162292837555673203,35521505]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 6870914271708603424
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (264913582878960,4,[1,3,0],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (280375465148160,4,[0,2,1],false) := mkSlice (w := 8) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (14355442858917939,6,[0,2,4],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (67555025218437360,4,[1,0,4],false) := mkSlice (w := 4) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (18374966859414961920,7,[0,2,1,4],false) := mkSlice (w := 8) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (14757395258967641292,6,[0,2,4,3],false) := mkSlice (w := 2) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (3689348814741910323,7,[3,0,2,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (71777214294589695,7,[1,0,2,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,4,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(17294086455919964160,4,[0,1,4],false),(264913582878960,4,[1,3,0],false),(3674993371882992384,4,[0,2,4],false),(280375465148160,4,[0,2,1],false),(12249977906276641280,4,[1,2,4],false),(14757170082422194176,4,[0,2,3],false),(57421771435671756,4,[0,2,4],false),(3689292520605548544,4,[0,2,3],false),(14355442858917939,6,[0,2,4],false),(868082074056920076,3,[0,4,3],false),(67555025218437360,4,[1,0,4],false),(47851476196393130,4,[1,2,4],false),(18374966859414961920,7,[0,2,1,4],false),(14757395258967641292,6,[0,2,4,3],false),(3689348814741910323,7,[3,0,2,4],false),(71777214294589695,7,[1,0,2,4],false),(6148914691236517205,4,[1,2,4,3],false),(17361641481138401520,6,[0,1,3,4],false)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(1,1,2)]),(2,[(0,0,1)]),(3,[(0,0,1)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(5,[(3,0,2),(1,3,1)]),(6,[(0,1,2),(0,0,2)]),(7,[(1,0,2)]),(8,[(1,0,2),(0,3,1)]),(9,[]),(1,[(1,1,2),(0,3,0)]),(3,[]),(5,[(1,0,2)]),(10,[(1,0,2)]),(11,[(2,0,2)]),(11,[(1,0,2)]),(8,[(0,0,1),(0,0,2)]),(12,[(0,0,1),(1,2,3)]),(3,[(2,1,2)]),(8,[(0,0,1),(0,3,2)]),(5,[(3,0,2)]),(8,[(0,1,2),(3,3,0)]),(8,[(2,0,1)]),(12,[(1,2,3)]),(13,[(3,0,3)]),(8,[(0,0,1),(0,1,2)]),(1,[(2,1,2)]),(8,[(3,0,1),(0,0,2)]),(4,[(2,0,2),(3,3,1)]),(8,[(1,0,2),(2,3,1)]),(5,[(1,1,2)]),(14,[(1,0,1)]),(12,[]),(14,[]),(2,[(2,0,1)]),(12,[(2,2,3)]),(0,[]),(8,[(0,0,1),(1,3,2)]),(8,[(0,0,1)]),(15,[]),(12,[(3,0,1),(1,2,3)]),(4,[]),(8,[(0,0,1),(3,3,2)]),(12,[(0,0,1),(2,2,3)]),(16,[]),(8,[(0,0,1),(2,3,2)]),(3,[(2,0,1)]),(1,[]),(10,[]),(8,[(0,0,1),(1,0,1)]),(12,[(0,0,1),(2,0,3)]),(12,[(0,0,1),(2,4,3)]),(8,[(0,0,1),(2,0,1)]),(8,[(2,0,1),(0,1,2)]),(13,[(1,0,3)]),(12,[(2,0,1),(2,2,3)]),(8,[(1,1,2),(0,3,0)]),(8,[(3,1,2),(0,0,1)]),(13,[(2,0,1)]),(14,[(3,1,3),(1,0,1)]),(8,[(0,0,2),(3,3,1)]),(5,[]),(15,[(2,0,3),(0,1,2)]),(8,[(0,0,2)]),(12,[(1,2,3),(2,0,3)]),(8,[(1,0,1),(3,3,2)]),(8,[(1,0,1),(0,3,2)]),(0,[(2,1,2)]),(8,[(2,0,1),(2,3,2)]),(14,[(2,1,2),(3,4,3)]),(15,[(1,0,3),(0,4,2)]),(13,[(1,0,1)]),(13,[(2,0,1),(1,4,3)]),(1,[(0,0,1)]),(8,[(3,0,1),(2,0,1)]),(8,[(2,0,2),(0,0,2)]),(12,[(2,1,2),(2,4,3)]),(8,[(3,1,2),(2,0,1)]),(6,[]),(8,[(3,0,2)]),(12,[(1,2,3),(2,0,1)]),(8,[(3,1,2)]),(8,[(0,1,2)]),(8,[(2,1,2),(0,1,2)]),(15,[(2,0,3),(2,2,3)]),(15,[(2,1,3),(1,0,3)]),(14,[(0,2,3),(1,0,1)]),(14,[(3,2,3),(1,0,1)]),(15,[(2,0,3)]),(17,[(0,0,1),(1,4,3)]),(8,[(3,0,1),(0,3,2)]),(8,[(2,0,1),(0,3,2)]),(8,[(3,1,2),(3,3,0)]),(8,[(0,0,2),(1,0,2)]),(14,[(1,0,1),(0,1,2)]),(17,[(1,0,1)]),(8,[(2,0,2),(3,3,1)]),(14,[(1,0,1),(3,1,2)]),(14,[(0,1,2),(3,1,2)]),(12,[(2,0,2),(3,4,1)]),(8,[(1,1,2),(2,3,0)]),(17,[(2,0,1)]),(14,[(3,1,3),(3,1,2)]),(8,[(3,0,2),(3,0,1)]),(12,[(2,0,2),(1,4,3)]),(8,[(0,1,2),(1,3,0)]),(14,[(3,2,3),(1,4,1)]),(13,[(1,0,1),(0,4,2)]),(11,[]),(8,[(3,1,2),(1,3,0)]),(17,[(0,0,1)]),(17,[]),(8,[(3,0,1),(0,0,1)]),(8,[(3,0,1)]),(12,[(0,0,1),(1,4,3)]),(12,[(2,0,3),(3,4,1)]),(15,[(2,0,3),(1,2,3)]),(15,[(2,1,3),(3,4,2)]),(12,[(0,0,1)]),(8,[(1,0,2)]),(15,[(2,1,3),(2,0,3)]),(17,[(3,0,1)]),(12,[(2,1,2),(1,4,3)]),(14,[(3,1,3),(0,1,2)]),(14,[(1,1,2),(1,0,1)]),(15,[(1,0,3)]),(14,[(2,0,1),(1,1,2)]),(12,[(2,0,3)]),(8,[(1,0,1)]),(8,[(2,0,1),(3,3,2)]),(8,[(3,0,1),(3,3,2)]),(14,[(3,1,2),(3,4,3)]),(14,[(1,0,1),(1,2,3)]),(12,[(1,2,3),(0,4,1)]),(12,[(2,1,3),(3,4,0)]),(12,[(2,0,1)]),(15,[(2,2,3),(1,0,3)]),(15,[(0,2,3)]),(15,[(2,2,3),(3,4,1)]),(7,[]),(14,[(0,1,3),(1,4,2)]),(8,[(0,0,2),(1,3,1)]),(5,[(3,1,2)]),(14,[(3,1,3),(1,4,2)]),(8,[(3,0,2),(1,3,1)]),(14,[(3,1,3),(0,1,3)]),(12,[(2,1,2),(3,4,0)]),(8,[(0,1,2),(1,1,2)]),(12,[(1,2,3),(0,4,0)]),(14,[(3,1,3),(3,4,2)]),(8,[(1,1,2)]),(8,[(2,0,2)]),(13,[]),(12,[(2,0,2)]),(15,[(3,2,3)]),(15,[(2,1,3)]),(12,[(2,1,2)]),(14,[(2,2,3),(1,0,1)]),(12,[(2,1,3)]),(15,[(2,2,3)]),(8,[(2,1,2)]),(14,[(2,1,3),(3,1,3)]),(8,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,10,13,14,17,19,20,22,24,25,26,27,28,30],[0,1,2,3,4,6,7,8,9,11,12,15,16,18,21,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,1024,8192,16384,131072,524288,1048576,4194304,16777216,33554432,67108864,134217728,268435456,1073741824]
def s16_QM : List Nat := [1,2,4,8,16,64,128,256,512,2048,4096,32768,65536,262144,2097152,8388608,536870912,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 164 164 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[12,13,1,42,5,48,10,23,62,3,45,34,37,55,4,27],[14,24,32,39,40,33,64,17,49,95,9,21,153,83,25,44],[112,57,79,0,8,28,22,11,26,98,18,114,19,36,87,63],[76,80,20,38,82,71,89,93,128,59,16,120,41,121,61,43],[152,126,109,116,119,58,60,88,159,129,106,54,125,138,156,161],[50,85,151,72,97,118,29,6,56,46,30,75,160,69,115,117],[134,52,163,94,158,67,140,155,86,229,248,165,231,268,273,96],[102,164,166,172,176,235,250,297,320,347,362,365,107,154,173,180],[181,187,204,210,221,224,226,249,267,295,298,304,316,340,341,352],[366,100,101,178,179,182,183,184,225,241,246,253,255,256,260,261],[274,278,287,288,289,290,299,78,314,317,319,336,135,157,167,168],[170,171,15,185,201,216,220,234,244,251,269,277,293,296,300,301],[302,312,321,324,329,330,332,348,364,376,111,169,177,186,188,189],[203,207,209,213,218,219,222,223,227,230,232,233,240,242,245,247],[257,262,272,275,276,279,68,294,303,308,309,315,318,322,323,326],[331,333,335,342,344,351,358,359,368,385,386,105,174,175,190,191],[192,193,197,198,200,202,206,208,212,215,217]]
def s16_d_2 : List (List Nat) := [[w58,w59,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [140]) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 1 = s16_d_2.length := rfl
def s16_d_3_0 : List (List Nat) := [[w61,w6,w62,w63],[w58,w64,w63,w60],[w58,w15,w65,w60],[w15,w7,w66,w63],[w6,w5,w67,w63],[w61,w6,w68,w63],[w58,w5,w69,w63],[w70,w5,w69,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 1 [2]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w71,w6,w27,w60],[w15,w72,w73,w60],[w15,w66,w60],[w74,w58,w15,w60],[w15,w7,w66,w60],[w59,w6,w27,w60],[w75,w76,w6,w28],[w75,w6,w67,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 9 [16077866010146898143,429301953024]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_2 : List (List Nat) := [[w77,w78,w79,w28],[w80,w81,w82,w28],[w80,w83,w81,w28],[w84,w85,w6,w28],[w86,w6,w69,w28],[w6,w87,w88,w28],[w80,w89,w5,w28],[w90,w80,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_2 : LevelN true s16_T 3 s16_d_3_2 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 1 [3103]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3 : List (List Nat) := (s16_d_3_0 ++ (s16_d_3_1 ++ s16_d_3_2))
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append s16_l_3_0 (LevelN_append s16_l_3_1 s16_l_3_2))
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 24 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w6,w7,w91,w44,w28],[w6,w7,w91,w92,w28],[w93,w6,w7,w91,w28],[w6,w7,w91,w94,w57],[w6,w7,w91,w95,w28],[w96,w6,w7,w91,w28],[w58,w64,w7,w97,w28],[w6,w5,w98,w28,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 5 [10581621276895]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w6,w5,w98,w99,w63],[w6,w5,w98,w63],[w6,w5,w98,w79,w28],[w15,w6,w98,w100,w28],[w77,w61,w6,w63,w60],[w101,w61,w6,w102,w63],[w103,w61,w6,w7,w28],[w104,w6,w7,w105,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 5 [429333138582]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w58,w64,w7,w28,w63],[w64,w6,w27,w63,w60],[w58,w15,w22,w63,w60],[w58,w15,w7,w73,w63],[w58,w15,w7,w65,w28],[w15,w6,w65,w27,w60],[w106,w6,w5,w63,w60],[w106,w6,w7,w102,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 8 [8354801793780024308,1855]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w15,w6,w5,w69,w63],[w6,w5,w107,w63,w60],[w6,w7,w102,w107,w63],[w15,w6,w7,w108,w63],[w15,w6,w62,w27,w63],[w6,w5,w27,w98,w63],[w15,w6,w27,w68,w63],[w6,w5,w69,w57,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 6 [24752890341574640]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w6,w5,w69,w63],[w109,w6,w7,w5,w63],[w6,w7,w5,w108,w63],[w6,w5,w27,w69,w63],[w15,w6,w110,w5,w28],[w111,w15,w6,w5,w69],[w111,w15,w6,w7,w108],[w111,w6,w72,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 6 [92326160369]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w111,w78,w6,w5,w112],[w111,w6,w5,w113,w60],[w58,w64,w15,w28,w60],[w101,w58,w64,w15,w28],[w64,w6,w7,w27,w114],[w115,w64,w6,w27,w60],[w101,w64,w6,w27,w60],[w116,w6,w7,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 6 [566671413254]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w71,w6,w7,w27,w28],[w101,w116,w6,w27,w28],[w101,w71,w6,w27,w28],[w15,w72,w22,w28,w60],[w58,w15,w73,w60],[w58,w15,w117,w28,w60],[w58,w15,w7,w73,w60],[w0,w15,w73,w27,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 22 [17958987192110151743,14936597127994513692,2110354884629426]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_7 : List (List Nat) := [[w58,w15,w7,w117,w28],[w15,w78,w73,w27,w60],[w74,w15,w6,w27,w60],[w118,w6,w5,w28,w60],[w106,w6,w81,w28,w60],[w15,w5,w69,w28,w119],[w104,w15,w7,w120,w28],[w121,w15,w5,w69,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_7 : LevelN true s16_T 4 s16_d_4_7 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 8 [652107345326767451]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_8 : List (List Nat) := [[w122,w6,w5,w28,w60],[w123,w6,w5,w69,w28],[w124,w6,w5,w69,w28],[w15,w78,w5,w69,w28],[w80,w15,w81,w57,w28],[w80,w15,w5,w69,w28],[w15,w6,w81,w69,w28],[w125,w15,w6,w69,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_8 : LevelN true s16_T 4 s16_d_4_8 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 5 [6164481]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_9 : List (List Nat) := [[w76,w6,w5,w69,w28],[w15,w6,w69,w126,w28],[w75,w15,w6,w69,w28],[w15,w6,w5,w67,w28],[w6,w81,w107,w28,w60],[w6,w5,w67,w28,w60],[w6,w5,w67,w28],[w124,w6,w72,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_9 : LevelN true s16_T 4 s16_d_4_9 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 15 [17563123494244868043,9049403925970492805,204]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_10 : List (List Nat) := [[w80,w15,w72,w5,w28],[w6,w5,w127,w28,w60],[w58,w80,w15,w81,w28],[w15,w6,w108,w28,w60],[w6,w7,w87,w108,w28],[w15,w7,w108,w128,w28],[w129,w15,w7,w108,w28],[w15,w6,w108,w130,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_10 : LevelN true s16_T 4 s16_d_4_10 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 7 [148479200268]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_11 : List (List Nat) := [[w6,w7,w108,w131,w28],[w58,w15,w128,w130,w28],[w132,w58,w15,w128,w28],[w15,w6,w133,w27,w60],[w123,w6,w5,w113,w28],[w78,w6,w5,w98,w28],[w78,w6,w5,w79,w28],[w15,w78,w134,w112,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_11 : LevelN true s16_T 4 s16_d_4_11 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 6 [278435943140383]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_12 : List (List Nat) := [[w15,w78,w27,w68,w28],[w15,w78,w62,w27,w28],[w77,w15,w78,w112,w28],[w78,w5,w79,w28],[w80,w5,w82,w28,w60],[w70,w80,w15,w81,w28],[w80,w83,w5,w28,w60],[w135,w80,w15,w81,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_12 : LevelN true s16_T 4 s16_d_4_12 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 14 [5749765173628978418,463969731761397]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_13 : List (List Nat) := [[w80,w15,w62,w27,w28],[w77,w6,w79,w28,w60],[w15,w6,w81,w113,w28],[w101,w136,w128,w27,w28],[w101,w137,w128,w27,w28],[w138,w15,w128,w130,w28],[w138,w132,w15,w128,w28],[w136,w7,w128,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_13 : LevelN true s16_T 4 s16_d_4_13 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 9 [1726651398684097]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_14 : List (List Nat) := [[w129,w96,w15,w7,w28],[w96,w15,w6,w130,w28],[w132,w96,w15,w6,w28],[w139,w6,w5,w69],[w6,w5,w117,w69,w28],[w140,w6,w5,w69,w28],[w6,w72,w5,w73,w60],[w6,w141,w108,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_14 : LevelN true s16_T 4 s16_d_4_14 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 9 [12826497157222419490,1204]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_15 : List (List Nat) := [[w142,w116,w6,w27,w28],[w6,w5,w143,w69,w28],[w6,w5,w67,w143,w28],[w16,w6,w81,w69,w28],[w6,w5,w67,w69,w28],[w75,w16,w6,w69,w28],[w6,w72,w5,w143,w28],[w118,w6,w5,w143,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_15 : LevelN true s16_T 4 s16_d_4_15 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 7 [2637735206367692]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_16 : List (List Nat) := [[w6,w7,w108,w144,w28],[w145,w6,w143,w27,w28],[w6,w5,w143,w113,w28],[w6,w146,w5,w143,w28],[w78,w6,w5,w147,w28],[w16,w145,w6,w112,w28],[w78,w6,w5,w148,w28],[w16,w78,w5,w113,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_16 : LevelN true s16_T 4 s16_d_4_16 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 5 [3406916556]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_17 : List (List Nat) := [[w6,w81,w148,w28],[w16,w6,w81,w113,w28],[w121,w25,w5,w69,w28],[w6,w149,w5,w69,w28],[w25,w78,w5,w69,w28],[w6,w5,w69,w150,w28],[w6,w87,w5,w69,w28],[w151,w6,w87,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_17 : LevelN true s16_T 4 s16_d_4_17 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 7 [623062527196]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_18 : List (List Nat) := [[w6,w87,w69,w28],[w152,w6,w69,w28],[w153,w6,w5,w69,w28],[w101,w151,w6,w87,w28],[w85,w6,w57,w28],[w6,w154,w5,w69,w28],[w145,w6,w5,w69,w28],[w155,w6,w5,w69,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_18 : LevelN true s16_T 4 s16_d_4_18 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 17 [1638409496324838321,63115583291]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_19 : List (List Nat) := [[w156,w80,w5,w57,w28],[w157,w6,w5,w69,w28],[w158,w6,w5,w69,w28],[w156,w6,w5,w69,w28],[w6,w159,w5,w69,w28],[w160,w6,w5,w69,w28],[w6,w161,w81,w69,w28],[w162,w6,w81,w69,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_19 : LevelN true s16_T 4 s16_d_4_19 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 6 [380640449]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_20 : List (List Nat) := [[w6,w81,w69,w126,w28],[w75,w6,w81,w69,w28],[w163,w6,w5,w69,w28],[w75,w125,w6,w69,w28],[w164,w5,w69,w28,w60],[w6,w5,w165,w69,w28],[w6,w159,w5,w113,w28],[w75,w6,w5,w113,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_20 : LevelN true s16_T 4 s16_d_4_20 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 8 [4680936209]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_21 : List (List Nat) := [[w6,w166,w5,w69,w28],[w75,w6,w159,w69,w28],[w75,w6,w5,w69,w28],[w6,w159,w5,w69,w167],[w6,w159,w69,w126,w28],[w164,w5,w69,w28],[w168,w6,w5,w69],[w75,w169,w6,w69,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_21 : LevelN true s16_T 4 s16_d_4_21 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 13 [12451544707779881729,207556923]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_22 : List (List Nat) := [[w58,w6,w133,w5,w60],[w77,w58,w6,w87,w60],[w6,w87,w131,w28,w60],[w170,w6,w87,w131,w28],[w121,w6,w5,w108,w60],[w156,w58,w80,w5,w28],[w171,w6,w7,w108,w28],[w157,w6,w7,w108,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_22 : LevelN true s16_T 4 s16_d_4_22 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 6 [36493336352]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_23 : List (List Nat) := [[w157,w7,w108,w28],[w172,w6,w7,w108,w28],[w6,w87,w65,w27,w60],[w173,w6,w87,w27,w60],[w174,w6,w133,w5,w60],[w6,w87,w175,w28],[w176,w85,w6,w27,w28],[w177,w85,w6,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_23 : LevelN true s16_T 4 s16_d_4_23 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 16 [12824391063573367193,801554968001773343]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_24 : List (List Nat) := [[w129,w35,w96,w7,w28],[w178,w6,w27,w28,w60],[w179,w145,w6,w112,w28],[w145,w6,w62,w27,w28],[w77,w145,w6,w112,w28],[w145,w6,w5,w113,w28],[w129,w78,w5,w112,w28],[w78,w6,w5,w180,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_24 : LevelN true s16_T 4 s16_d_4_24 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 4 [64707585713]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_25 : List (List Nat) := [[w173,w78,w5,w112,w28],[w70,w155,w6,w81,w28],[w155,w6,w62,w27,w28],[w156,w70,w80,w5,w28],[w135,w156,w80,w5,w28],[w181,w80,w5,w27,w28],[w156,w80,w5,w182,w28],[w156,w80,w5,w183,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_25 : LevelN true s16_T 4 s16_d_4_25 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 4 [27097952448]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_26 : List (List Nat) := [[w184,w6,w5,w28,w60],[w157,w6,w5,w185,w28],[w173,w5,w113,w28,w60],[w181,w186,w5,w27,w28],[w6,w81,w5,w187,w28],[w156,w6,w5,w147,w28],[w156,w6,w5,w187,w28],[w156,w6,w5,w113,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_26 : LevelN true s16_T 4 s16_d_4_26 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 4 [835600]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_27 : List (List Nat) := [[w188,w6,w5,w113,w28],[w6,w166,w81,w113,w28],[w189,w6,w81,w113,w28],[w190,w6,w5,w113,w60],[w6,w5,w165,w113,w28],[w138,w6,w87,w130,w28],[w191,w129,w96,w7,w28],[w129,w96,w171,w7,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_27 : LevelN true s16_T 4 s16_d_4_27 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 4 [8705]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_28 : List (List Nat) := [[w192,w6,w5,w130,w28],[w96,w171,w6,w130,w28],[w132,w96,w171,w6,w28],[w157,w6,w7,w193,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_28 : LevelN true s16_T 4 s16_d_4_28 := levelStep_fast (nl := 24) (nx := s16_x_3) (decHints s16_P 0 []) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_4 : List (List Nat) := ((((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ ((s16_d_4_3 ++ s16_d_4_4) ++ (s16_d_4_5 ++ s16_d_4_6))) ++ ((s16_d_4_7 ++ (s16_d_4_8 ++ s16_d_4_9)) ++ ((s16_d_4_10 ++ s16_d_4_11) ++ (s16_d_4_12 ++ s16_d_4_13)))) ++ (((s16_d_4_14 ++ (s16_d_4_15 ++ s16_d_4_16)) ++ ((s16_d_4_17 ++ s16_d_4_18) ++ (s16_d_4_19 ++ s16_d_4_20))) ++ (((s16_d_4_21 ++ s16_d_4_22) ++ (s16_d_4_23 ++ s16_d_4_24)) ++ ((s16_d_4_25 ++ s16_d_4_26) ++ (s16_d_4_27 ++ s16_d_4_28)))))
set_option maxRecDepth 16384 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append (LevelN_append s16_l_4_3 s16_l_4_4) (LevelN_append s16_l_4_5 s16_l_4_6))) (LevelN_append (LevelN_append s16_l_4_7 (LevelN_append s16_l_4_8 s16_l_4_9)) (LevelN_append (LevelN_append s16_l_4_10 s16_l_4_11) (LevelN_append s16_l_4_12 s16_l_4_13)))) (LevelN_append (LevelN_append (LevelN_append s16_l_4_14 (LevelN_append s16_l_4_15 s16_l_4_16)) (LevelN_append (LevelN_append s16_l_4_17 s16_l_4_18) (LevelN_append s16_l_4_19 s16_l_4_20))) (LevelN_append (LevelN_append (LevelN_append s16_l_4_21 s16_l_4_22) (LevelN_append s16_l_4_23 s16_l_4_24)) (LevelN_append (LevelN_append s16_l_4_25 s16_l_4_26) (LevelN_append s16_l_4_27 s16_l_4_28)))))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 228 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w194,w111,w6,w7,w5,w27],[w194,w6,w7,w5,w195,w27],[w16,w6,w7,w196,w27,w28],[w6,w7,w1,w102,w57,w28],[w77,w6,w7,w1,w57,w28],[w6,w7,w196,w5,w57,w28],[w197,w6,w7,w5,w57,w28],[w109,w6,w7,w8,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 10 [557261869209764113]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w173,w7,w8,w5,w57,w28],[w6,w7,w198,w5,w57,w28],[w6,w7,w5,w199,w27,w28],[w6,w7,w91,w22,w27,w28],[w6,w7,w5,w73,w27,w200],[w6,w7,w5,w201,w27,w28],[w16,w6,w7,w91,w27,w28],[w6,w202,w7,w5,w27,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 14 [13132386635450750896,24911]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w6,w7,w91,w5,w57,w28],[w6,w7,w91,w57,w28],[w6,w7,w91,w128,w27,w28],[w176,w6,w7,w91,w27,w28],[w6,w7,w91,w203,w28],[w204,w15,w6,w7,w27,w28],[w16,w6,w7,w205,w27,w28],[w6,w7,w5,w205,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 47 [11249904780641282939,7005339595419226524,13006285908784165361,62964611924758015,13814239834462621170,8840983063160665711]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w109,w30,w6,w7,w5,w28],[w204,w6,w7,w5,w57,w28],[w206,w6,w7,w5,w99,w28],[w77,w6,w7,w97,w99,w28],[w206,w111,w6,w7,w5,w27],[w64,w6,w7,w97,w27,w28],[w106,w6,w7,w97,w5,w28],[w6,w7,w5,w99,w28,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 16 [6337041185909485680,107140699]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w77,w208,w6,w7,w99,w28],[w209,w15,w6,w7,w27,w28],[w15,w6,w202,w7,w27,w63],[w6,w5,w99,w28,w63,w60],[w6,w5,w99,w63,w60],[w101,w6,w5,w99,w28,w63],[w6,w7,w87,w99,w28,w63],[w6,w7,w5,w210,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 26 [4568504239211839385,13135149328792506216,131381689]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w191,w101,w6,w5,w99,w28],[w15,w6,w5,w98,w28],[w15,w6,w211,w7,w99,w28],[w61,w6,w5,w28,w63,w60],[w61,w6,w5,w63,w60],[w61,w6,w7,w102,w28,w63],[w77,w61,w6,w7,w28,w63],[w61,w6,w7,w87,w28,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 42 [7047958659913796733,4251510425897623677,13348556470212086988,8603726805295074591,7232515600799]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w191,w77,w61,w6,w7,w28],[w61,w111,w6,w5,w60],[w77,w61,w15,w6,w28,w60],[w15,w6,w7,w212,w28],[w61,w15,w6,w211,w7,w28],[w213,w6,w7,w5,w27,w63],[w213,w6,w7,w5,w27],[w6,w7,w5,w105,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 34 [15327509798779357279,7371350576372907463,13450397647815199820,644107733433]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w64,w6,w7,w27,w28,w63],[w58,w15,w7,w22,w28,w63],[w15,w6,w22,w27,w63,w60],[w15,w6,w7,w73,w27,w63],[w15,w6,w7,w65,w27,w28],[w106,w6,w7,w5,w28,w63],[w15,w6,w5,w57,w63,w60],[w15,w6,w7,w102,w57,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 24 [13112898014820648180,13112370665851145311,3913392732520826356,6937344223737]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w6,w7,w5,w107,w28,w63],[w58,w15,w6,w5,w63,w60],[w58,w15,w6,w7,w102,w63],[w77,w15,w6,w27,w63,w60],[w6,w5,w27,w99,w63,w60],[w15,w6,w27,w37,w63,w60],[w101,w15,w6,w102,w27,w63],[w101,w15,w6,w87,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 24 [11957138315268803058,7852377337957774287,4728662850792192209,312571]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w15,w7,w128,w27,w28,w63],[w103,w15,w6,w7,w27,w28],[w103,w15,w6,w7,w27,w63],[w6,w5,w57,w63,w60],[w6,w7,w102,w5,w57,w63],[w58,w6,w5,w63,w60],[w58,w6,w7,w102,w5,w63],[w6,w5,w27,w57,w63,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 37 [16086322238656634774,1709029286303699904,10199963270649534415,14469915236142615564,6376257744]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w38,w6,w5,w27,w63,w60],[w101,w15,w6,w154,w27,w28],[w6,w7,w5,w214,w28],[w215,w6,w7,w5,w28],[w15,w6,w216,w5,w57,w28],[w58,w15,w6,w216,w5,w28],[w111,w15,w6,w5,w57,w60],[w58,w111,w15,w6,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 25 [17994609368671916209,17632123545376132321,5444053151258030748]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w58,w111,w15,w6,w7,w102],[w58,w111,w6,w5,w60],[w217,w6,w5,w27,w60],[w111,w78,w6,w5,w27,w60],[w80,w111,w6,w5,w27,w60],[w111,w6,w5,w112,w60],[w218,w64,w6,w7,w27,w28],[w58,w64,w15,w7,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 53 [17586357533345295602,9007206390779191104,292581092375273597,7444240167673494790,1016489705501422607,18144902085684992324,105]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w64,w15,w6,w27,w28,w60],[w101,w64,w15,w6,w27,w28],[w219,w64,w6,w7,w27,w28],[w64,w6,w7,w220,w27,w28],[w221,w64,w6,w7,w27,w28],[w64,w222,w6,w7,w27,w28],[w64,w6,w7,w27,w28,w223],[w115,w64,w6,w7,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 16 [8643741346709885881,8788155637903869599]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w64,w6,w7,w27,w28,w60],[w64,w6,w27,w28,w60],[w101,w64,w6,w7,w27,w28],[w101,w64,w6,w27,w28],[w58,w15,w22,w28,w60],[w58,w15,w7,w73,w28],[w15,w6,w7,w73,w27,w60],[w15,w6,w7,w117,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 68 [18247243710214289487,5754742502301430843,4916669613806160376,14982614921321103931,4298678402415981499,17956444703083461881,11195839131653059341,12246494214641786777,12641092979103]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_14 : List (List Nat) := [[w15,w78,w22,w27,w28,w60],[w15,w6,w73,w27,w60],[w15,w6,w117,w27,w28,w60],[w0,w15,w7,w73,w27,w28],[w106,w15,w7,w5,w28,w119],[w106,w15,w6,w5,w28,w60],[w101,w106,w15,w6,w5,w28],[w106,w15,w6,w7,w102,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_14 : LevelN true s16_T 5 s16_d_5_14 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 44 [18273786437287104347,11041582715032023529,8059538965868165620,3022961765936439259,258481179461974859]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_15 : List (List Nat) := [[w106,w6,w5,w28,w60],[w106,w6,w7,w102,w28],[w15,w5,w57,w28,w119,w60],[w101,w15,w5,w57,w28,w119],[w15,w7,w5,w120,w28],[w121,w15,w5,w57,w28,w60],[w121,w101,w15,w5,w57,w28],[w15,w6,w7,w224,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_15 : LevelN true s16_T 5 s16_d_5_15 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 50 [12951401845845945211,2206120931064347027,12408215158783558747,11191246935552665010,11200747701957905161,5443063]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_16 : List (List Nat) := [[w124,w6,w7,w5,w57,w28],[w15,w6,w7,w81,w57,w28],[w15,w6,w7,w5,w69,w28],[w123,w6,w5,w57,w28,w60],[w124,w6,w5,w57,w28,w60],[w15,w78,w5,w57,w28,w60],[w80,w15,w5,w57,w28,w60],[w15,w6,w81,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_16 : LevelN true s16_T 5 s16_d_5_16 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 39 [1282360480719615408,5624429396993880523,16859137705234329723,17368975971559141650,53686694308]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_17 : List (List Nat) := [[w125,w15,w6,w57,w28,w60],[w15,w6,w5,w69,w28,w60],[w15,w6,w5,w69,w28],[w15,w6,w5,w130,w57,w28],[w109,w15,w6,w7,w5,w28],[w15,w6,w211,w7,w57,w28],[w15,w6,w5,w107,w28,w60],[w15,w6,w7,w102,w107,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_17 : LevelN true s16_T 5 s16_d_5_17 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 64 [1288856419346674011,14573586755737616031,16074119129395870924,9157156006690491616,14633307606471651337,17153645697994194271,5598111739720850329,2593525769059658555,28517327]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_18 : List (List Nat) := [[w6,w5,w107,w28,w60],[w6,w7,w102,w107,w28],[w58,w15,w7,w5,w225,w28],[w15,w6,w72,w5,w28,w60],[w58,w123,w6,w5,w28,w60],[w58,w124,w6,w5,w28,w60],[w58,w15,w78,w5,w28,w60],[w58,w80,w15,w5,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_18 : LevelN true s16_T 5 s16_d_5_18 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 60 [2427196361623974834,2938812817592599180,15128191598105601227,11460689342219824415,12670876242699744197,13187648976795498451,4326899140722214604,3935]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_19 : List (List Nat) := [[w58,w15,w6,w102,w28,w60],[w77,w58,w15,w6,w28,w60],[w58,w15,w6,w81,w28,w60],[w125,w58,w15,w6,w28,w60],[w15,w6,w7,w5,w108,w28],[w58,w15,w6,w5,w130,w28],[w15,w6,w7,w102,w108,w28],[w15,w6,w7,w108,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_19 : LevelN true s16_T 5 s16_d_5_19 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 58 [3299345194326641394,6862091908464441612,13020061531084956607,5704969956336077860,14827174600516809724,5530980130447290813,17963923212538606799,15138410810547]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_20 : List (List Nat) := [[w58,w6,w7,w102,w87,w28],[w58,w15,w7,w102,w128,w28],[w129,w58,w15,w7,w102,w28],[w58,w15,w6,w102,w130,w28],[w58,w15,w6,w211,w7,w28],[w77,w15,w6,w27,w119,w60],[w226,w15,w6,w7,w27,w28],[w15,w6,w7,w133,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_20 : LevelN true s16_T 5 s16_d_5_20 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 26 [501242061006196527,17351946238027559135,17962926070728170246,19478]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_21 : List (List Nat) := [[w121,w15,w6,w102,w27,w60],[w227,w6,w7,w5,w27,w28],[w77,w15,w78,w7,w27,w28],[w77,w80,w15,w7,w27,w28],[w80,w123,w6,w5,w27,w28],[w123,w6,w5,w112,w28],[w124,w78,w6,w5,w27,w28],[w78,w6,w5,w99,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_21 : LevelN true s16_T 5 s16_d_5_21 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 36 [2383073477855482223,13128264202895486333,9018166296828170470,25600782699793166]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_22 : List (List Nat) := [[w80,w15,w78,w5,w27,w28],[w15,w78,w6,w5,w112,w28],[w15,w78,w134,w27,w28,w60],[w15,w78,w5,w228,w28,w60],[w229,w15,w78,w5,w28,w60],[w15,w78,w27,w37,w28,w60],[w77,w15,w78,w27,w28,w60],[w15,w78,w5,w112,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_22 : LevelN true s16_T 5 s16_d_5_22 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 52 [10138167768853676491,10733692781038692175,895313712449257951,13163760331768449883,13598339660570609170,12772035927939842412,112156908]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_23 : List (List Nat) := [[w80,w15,w6,w81,w27,w28],[w70,w80,w15,w5,w28,w60],[w135,w80,w15,w5,w28,w60],[w77,w80,w15,w27,w28,w60],[w80,w15,w81,w27,w28],[w15,w128,w27,w28,w60],[w230,w15,w6,w27,w28],[w15,w6,w211,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_23 : LevelN true s16_T 5 s16_d_5_23 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 66 [9231815598860197101,10384724325179833727,2593315895052468703,13641280254622756113,11053683027737994770,11598568486743554363,17947302981935959910,2464]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_24 : List (List Nat) := [[w15,w6,w62,w27,w28,w60],[w15,w6,w62,w27,w28],[w77,w15,w6,w112,w28,w60],[w15,w6,w81,w112,w28],[w6,w5,w79,w28,w60],[w15,w6,w5,w113,w28,w60],[w15,w6,w146,w5,w28,w60],[w101,w15,w128,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_24 : LevelN true s16_T 5 s16_d_5_24 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 81 [1739125863729263073,18288495288599248329,14272669961149157879,14844391477605392621,2158948384449220557,7718309835711080048,15856595380953593451,56523479043740271,17591788549471067963,17527]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_25 : List (List Nat) := [[w101,w15,w6,w211,w27,w28],[w129,w6,w7,w87,w27,w28],[w129,w15,w7,w128,w27,w28],[w15,w6,w128,w130,w27,w28],[w132,w15,w6,w128,w27,w28],[w15,w128,w130,w27,w28],[w132,w15,w128,w27,w28],[w138,w15,w7,w102,w128,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_25 : LevelN true s16_T 5 s16_d_5_25 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 37 [10561063801581424564,3745189943431852255,17462418835117794889,1458782148]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_26 : List (List Nat) := [[w101,w15,w7,w128,w27,w28],[w129,w15,w6,w7,w231,w28],[w129,w15,w7,w102,w232,w28],[w129,w15,w7,w231,w28],[w15,w6,w130,w231,w28],[w132,w15,w6,w231,w28],[w96,w15,w6,w7,w102,w28],[w6,w7,w5,w117,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_26 : LevelN true s16_T 5 s16_d_5_26 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 48 [9194936313795995823,11053693032767206391,14181765474599473705,2769597850283134413,1810934199698652]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_27 : List (List Nat) := [[w6,w7,w5,w22,w69,w28],[w139,w6,w5,w57,w60],[w6,w5,w117,w57,w28,w60],[w6,w5,w22,w69,w28,w60],[w6,w5,w22,w69,w28],[w6,w72,w5,w22,w28,w60],[w58,w6,w5,w73,w60],[w139,w58,w6,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_27 : LevelN true s16_T 5 s16_d_5_27 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 72 [4261103965927420363,9303864740800033038,17060687350928105232,1287973122230456560,17341939173888412857,64088337149976556,4296748451955294431,162374793578577755,212084180350779]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_28 : List (List Nat) := [[w58,w6,w5,w117,w28,w60],[w78,w6,w5,w73,w27,w60],[w74,w6,w5,w27,w60],[w6,w5,w73,w112,w60],[w6,w5,w117,w112,w28],[w233,w6,w5,w57,w28],[w6,w141,w102,w57,w28],[w233,w58,w6,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_28 : LevelN true s16_T 5 s16_d_5_28 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 80 [6906638755928461115,13398209046280028383,13821586898717564677,1607210582127541,2067404840954380511,3419840387830463291,2518126963570315898,17387871611744111394,2519117213182135330,5174130057970]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_29 : List (List Nat) := [[w58,w6,w141,w102,w28],[w16,w6,w149,w7,w27,w28],[w16,w6,w149,w27,w28,w60],[w142,w25,w6,w27,w28],[w6,w7,w5,w143,w57,w28],[w16,w6,w7,w81,w57,w28],[w16,w6,w7,w5,w69,w28],[w6,w5,w143,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_29 : LevelN true s16_T 5 s16_d_5_29 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 36 [4488876195823071771,2500056421869902683,8913181248687569695,15117196141467973584,2477276460213751]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_30 : List (List Nat) := [[w6,w5,w143,w57,w28],[w16,w6,w81,w57,w28,w60],[w16,w6,w5,w69,w28,w60],[w16,w6,w5,w69,w28],[w142,w6,w5,w57,w28],[w58,w6,w5,w143,w28,w60],[w58,w6,w5,w143,w28],[w16,w6,w72,w5,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_30 : LevelN true s16_T 5 s16_d_5_30 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 75 [3096451319977499426,1688587830675868812,14370934862491995743,14705012210570087628,4309043248425007215,10049550351565049036,17807991531524715042,16072884350884993993,4380300150529438497,2671]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_31 : List (List Nat) := [[w16,w58,w6,w81,w28,w60],[w16,w6,w7,w108,w28],[w6,w7,w154,w234,w27,w28],[w235,w6,w7,w5,w143,w28],[w78,w6,w5,w143,w27,w28],[w80,w6,w5,w143,w27,w28],[w6,w5,w236,w143,w28,w60],[w235,w6,w5,w143,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_31 : LevelN true s16_T 5 s16_d_5_31 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 32 [140946140915026511,5422929821774320095,1797090849931870795,7777026457420401675,374668]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_32 : List (List Nat) := [[w6,w5,w143,w112,w28],[w237,w6,w5,w143,w28],[w123,w6,w5,w143,w27,w28],[w156,w6,w5,w143,w27,w28],[w6,w5,w236,w143,w28],[w235,w6,w5,w143,w28],[w78,w6,w5,w44,w28,w60],[w16,w145,w6,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_32 : LevelN true s16_T 5 s16_d_5_32 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 63 [1348191126434962267,14866232198774328923,1799039379863730376,6596785157441543052,14399622844925066477,14247358172755244475,1048313472487847800,14119223712867072943]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_33 : List (List Nat) := [[w16,w78,w6,w5,w112,w28],[w16,w80,w6,w81,w27,w28],[w16,w6,w81,w112,w28],[w6,w5,w148,w28,w60],[w16,w6,w5,w113,w28,w60],[w16,w6,w146,w5,w28,w60],[w142,w137,w6,w5,w27,w28],[w238,w6,w202,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_33 : LevelN true s16_T 5 s16_d_5_33 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 59 [14754914702803565867,9364599657041652591,5256006110263860059,10668463809078451035,10345909592943902943,13219956915506099635,14973558982629437208,1006478582487966963,5715]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_34 : List (List Nat) := [[w6,w7,w102,w5,w57,w239],[w58,w6,w7,w102,w5,w239],[w121,w25,w7,w5,w120,w28],[w25,w7,w5,w120,w28],[w121,w25,w5,w57,w28,w60],[w121,w101,w25,w5,w57,w28],[w25,w24,w7,w5,w57,w28],[w25,w6,w7,w224,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_34 : LevelN true s16_T 5 s16_d_5_34 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 11 [1929105570574093108,759]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_35 : List (List Nat) := [[w6,w149,w7,w5,w57,w28],[w25,w78,w7,w5,w57,w28],[w25,w6,w7,w5,w69,w28],[w6,w149,w5,w57,w28,w60],[w25,w78,w5,w57,w28,w60],[w25,w6,w5,w69,w28,w60],[w25,w6,w5,w69,w28],[w25,w240,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_35 : LevelN true s16_T 5 s16_d_5_35 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 35 [6907108727450574000,14754830729937490864,13491398128233857980,13862022735271231760,5829562]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_36 : List (List Nat) := [[w129,w25,w7,w5,w57,w28],[w25,w6,w5,w130,w57,w28],[w109,w25,w6,w7,w5,w28],[w58,w6,w149,w5,w28,w60],[w25,w6,w72,w5,w28,w60],[w25,w58,w78,w5,w28,w60],[w25,w6,w7,w5,w108,w28],[w129,w25,w58,w7,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_36 : LevelN true s16_T 5 s16_d_5_36 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 4 [3702274875]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_37 : List (List Nat) := [[w25,w58,w6,w5,w130,w28],[w25,w24,w7,w5,w241,w28],[w6,w242,w7,w5,w27,w28],[w25,w78,w7,w5,w228,w28],[w6,w149,w5,w112,w28],[w25,w78,w5,w228,w28,w60],[w25,w229,w78,w5,w28,w60],[w25,w78,w5,w112,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_37 : LevelN true s16_T 5 s16_d_5_37 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 26 [17857814583966479883,2263833278965050160,774723665423813480]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_38 : List (List Nat) := [[w129,w25,w7,w5,w243,w28],[w129,w25,w7,w5,w232,w28],[w6,w244,w7,w5,w57,w28],[w245,w6,w7,w224,w5,w28],[w6,w87,w5,w57,w28,w60],[w6,w87,w57,w28,w60],[w152,w6,w57,w28,w60],[w6,w5,w69,w28,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_38 : LevelN true s16_T 5 s16_d_5_38 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 70 [8552950418465860475,10453304689374918929,1291109850835792351,2386818814604075540,1152939112651281905,17423320759155236336,73801278043132154]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_39 : List (List Nat) := [[w101,w6,w87,w5,w57,w28],[w101,w6,w87,w57,w28],[w101,w152,w6,w57,w28],[w151,w6,w7,w87,w5,w28],[w151,w6,w7,w87,w28],[w6,w7,w154,w5,w120,w28],[w6,w154,w5,w57,w28,w60],[w101,w6,w154,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_39 : LevelN true s16_T 5 s16_d_5_39 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 37 [3593666073968318253,2459321786101273671,3593647231403862852,10109810559383]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_40 : List (List Nat) := [[w6,w5,w120,w28,w60],[w6,w7,w246,w5,w120,w28],[w104,w6,w7,w5,w120,w28],[w121,w6,w5,w69,w28],[w247,w6,w7,w5,w57,w28],[w248,w6,w7,w224,w5,w28],[w10,w6,w7,w102,w57,w28],[w10,w7,w102,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_40 : LevelN true s16_T 5 s16_d_5_40 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 52 [1225278171905739595,10600894956644814608,15085085811248143281,13021902892531974405,22961192051124]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_41 : List (List Nat) := [[w24,w6,w7,w102,w57,w28],[w77,w24,w6,w7,w57,w28],[w6,w7,w249,w224,w5,w28],[w250,w6,w7,w224,w5,w28],[w6,w7,w224,w102,w5,w28],[w6,w7,w224,w102,w28],[w77,w6,w7,w224,w28],[w6,w7,w102,w5,w57,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_41 : LevelN true s16_T 5 s16_d_5_41 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 45 [509417417056657602,2238807795546812701,2094422114790609360,15883933227498459601,18685457]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_42 : List (List Nat) := [[w109,w35,w6,w7,w5,w28],[w145,w6,w7,w5,w57,w28],[w6,w7,w159,w5,w69,w28],[w6,w7,w5,w69,w126,w28],[w75,w6,w7,w5,w69,w28],[w169,w6,w7,w5,w69,w28],[w145,w6,w5,w57,w28,w60],[w78,w6,w5,w69,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_42 : LevelN true s16_T 5 s16_d_5_42 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 28 [13603897834678045552,14657828563847310102,8578925382400]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_43 : List (List Nat) := [[w78,w6,w5,w69,w28],[w155,w6,w5,w57,w28,w60],[w80,w6,w81,w5,w57,w28],[w80,w6,w5,w69,w28],[w157,w6,w5,w57,w28,w60],[w6,w5,w69,w28,w252],[w253,w6,w5,w69,w28],[w156,w6,w5,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_43 : LevelN true s16_T 5 s16_d_5_43 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 97 [14685067391227801361,12807035599554806032,6894202609309495580,12736123448763480561,4254476754006488764,17302389328415101227,13475051564368073190,1156512286530191121,17365881266949042636,66288218682]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_44 : List (List Nat) := [[w6,w159,w5,w57,w28,w60],[w160,w6,w5,w57,w28,w60],[w6,w161,w81,w57,w28,w60],[w162,w6,w81,w57,w28,w60],[w6,w81,w5,w69,w57,w28],[w6,w81,w5,w69,w28],[w163,w6,w5,w57,w28,w60],[w125,w6,w5,w69,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_44 : LevelN true s16_T 5 s16_d_5_44 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 62 [13769394737349128315,8716355052751240178,4320908890670363327,13636637632157383807,4746663096931370678,14716580833885794581,1212583989404046527,1257663167547981569]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_45 : List (List Nat) := [[w6,w159,w5,w69,w28,w60],[w6,w5,w69,w126,w28,w60],[w75,w6,w5,w69,w28,w60],[w169,w6,w5,w69,w28,w60],[w6,w5,w69,w113,w28],[w6,w159,w5,w69,w28],[w6,w5,w69,w126,w28],[w75,w6,w5,w69,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_45 : LevelN true s16_T 5 s16_d_5_45 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 107 [13603280472073407489,16098980446021446422,1998394885448529217,13604124724611190475,16354453807917243587,17780068018630389691,1995512384060187677,16126383046387302540,4259493463562440160,4525000507757027276,14706142508523340255,17488519352597945841,17776014204353724267,7778577869100281357,512180518636748]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_46 : List (List Nat) := [[w169,w6,w5,w69,w28],[w101,w157,w6,w5,w57,w28],[w254,w6,w7,w5,w57,w28],[w173,w7,w255,w5,w57,w28],[w6,w256,w5,w28],[w6,w257,w5,w120,w28],[w58,w258,w7,w5,w28],[w58,w245,w7,w87,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_46 : LevelN true s16_T 5 s16_d_5_46 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 57 [15271966666188897228,14754726822663684368,13958837961214403324,2003200351112641740,3797343795229799904,690249112466161667]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_47 : List (List Nat) := [[w245,w6,w72,w5,w28,w60],[w77,w58,w6,w5,w119,w60],[w58,w6,w87,w5,w28,w60],[w58,w6,w87,w28,w60],[w152,w58,w6,w28,w60],[w6,w7,w5,w108,w28,w119],[w226,w58,w6,w7,w5,w28],[w58,w6,w7,w133,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_47 : LevelN true s16_T 5 s16_d_5_47 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 49 [904381530894173905,12776957935032046431,14500345812609122243,12952283002291930032,55182350696560053,1167654241222447]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_48 : List (List Nat) := [[w77,w58,w6,w7,w87,w28],[w6,w7,w87,w5,w131,w28],[w6,w7,w87,w131,w28],[w259,w6,w7,w154,w5,w28],[w58,w6,w154,w5,w28,w60],[w121,w58,w6,w102,w5,w60],[w121,w6,w7,w5,w108,w28],[w248,w6,w72,w5,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_48 : LevelN true s16_T 5 s16_d_5_48 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 35 [2468458254426110732,10085619909527282244,2733733488723379451,15040786836899363263,6]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_49 : List (List Nat) := [[w80,w6,w72,w5,w28],[w6,w72,w102,w5,w28,w60],[w77,w6,w72,w5,w28,w60],[w145,w58,w6,w5,w28,w60],[w58,w155,w6,w5,w28,w60],[w58,w80,w6,w81,w5,w28],[w6,w5,w108,w28,w60],[w129,w58,w6,w5,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_49 : LevelN true s16_T 5 s16_d_5_49 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 46 [4312183190059432763,17494753747022842939,5899534835579849776,13764890198346298873,13975989059223418041,807618658348]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_50 : List (List Nat) := [[w58,w157,w6,w5,w28,w60],[w58,w157,w5,w28,w60],[w58,w260,w5,w28,w60],[w58,w173,w6,w5,w28,w60],[w156,w58,w6,w5,w28,w60],[w58,w163,w6,w5,w28,w60],[w6,w7,w5,w108,w128,w28],[w129,w6,w7,w5,w108,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_50 : LevelN true s16_T 5 s16_d_5_50 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 47 [877757891148302546,7807848216176315148,55182488140213100,10745021112537636608,13453588195653386434,12368084713977]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_51 : List (List Nat) := [[w6,w5,w108,w130,w28],[w253,w6,w7,w108,w28],[w261,w6,w7,w102,w108,w28],[w96,w6,w7,w5,w108,w28],[w261,w6,w7,w5,w108,w28],[w261,w6,w7,w108,w28],[w6,w7,w108,w28,w252],[w58,w6,w5,w128,w130,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_51 : LevelN true s16_T 5 s16_d_5_51 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 58 [2255109295098347135,13975994263707452860,18167480214961790795,12973386537395504397,18167452678708224501,4594230308657384289,2254896361823073470,499904716174390460,12]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_52 : List (List Nat) := [[w129,w58,w6,w5,w130,w28],[w58,w157,w6,w7,w102,w28],[w58,w157,w7,w102,w28],[w262,w58,w6,w7,w28],[w258,w6,w257,w5,w27],[w263,w258,w6,w5,w27],[w258,w6,w5,w27,w60],[w101,w258,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_52 : LevelN true s16_T 5 s16_d_5_52 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 35 [16845989125738610464,13479062832663082165,2907153001392651020,1026]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_53 : List (List Nat) := [[w245,w6,w87,w27,w60],[w6,w7,w87,w65,w27,w28],[w264,w258,w6,w7,w5,w27],[w258,w265,w6,w7,w5,w27],[w6,w244,w7,w5,w266,w28],[w267,w78,w6,w5,w27,w28],[w78,w6,w5,w268,w28,w60],[w245,w6,w5,w113,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_53 : LevelN true s16_T 5 s16_d_5_53 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 36 [9491763484981059345,1131781323280603451,17784938179191687039,84867403921584]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_54 : List (List Nat) := [[w173,w6,w5,w27,w119,w60],[w6,w133,w5,w27,w60],[w77,w6,w87,w27,w60],[w6,w87,w269,w28,w60],[w270,w6,w87,w28,w60],[w101,w6,w87,w5,w269,w28],[w101,w6,w87,w269,w28],[w85,w6,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_54 : LevelN true s16_T 5 s16_d_5_54 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 105 [9836529011595591424,17944612235679915777,10982458931720819115,7636762892632298236,4296351139128800921,18157139788519898009,4910271574772022205,17776265315410113787,3899548965921562609,7564674848229764895,1234568141945830175,2]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_55 : List (List Nat) := [[w173,w6,w7,w87,w27,w28],[w174,w6,w7,w133,w5,w28],[w270,w77,w6,w7,w87,w28],[w258,w6,w7,w154,w5,w27],[w10,w6,w7,w102,w271,w28],[w272,w6,w7,w5,w27,w28],[w24,w6,w7,w102,w241,w28],[w77,w24,w6,w7,w241,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_55 : LevelN true s16_T 5 s16_d_5_55 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 17 [8049163622242295732,1175137756923]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_56 : List (List Nat) := [[w77,w273,w24,w6,w7,w27],[w6,w7,w5,w274,w27,w28],[w6,w7,w102,w274,w27,w28],[w24,w6,w7,w102,w231,w28],[w129,w35,w6,w7,w231,w28],[w35,w96,w6,w7,w102,w28],[w145,w6,w7,w5,w228,w28],[w77,w145,w6,w7,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_56 : LevelN true s16_T 5 s16_d_5_56 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 19 [16080589253886551585,16121967482589096528,7052563027295192161,4]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_57 : List (List Nat) := [[w78,w7,w5,w128,w27,w28],[w78,w275,w7,w5,w27,w28],[w77,w155,w6,w7,w27,w28],[w129,w80,w7,w5,w27,w28],[w80,w173,w7,w5,w27,w28],[w78,w6,w5,w276,w28,w60],[w123,w6,w134,w27,w28,w60],[w123,w6,w5,w228,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_57 : LevelN true s16_T 5 s16_d_5_57 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 14 [6205385995545805057,3807385010]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_58 : List (List Nat) := [[w229,w123,w6,w5,w28,w60],[w123,w78,w6,w5,w112,w28],[w78,w6,w5,w134,w112,w28],[w78,w6,w5,w277,w28,w60],[w179,w145,w6,w27,w28,w60],[w179,w78,w6,w5,w112,w28],[w145,w6,w5,w228,w28,w60],[w145,w229,w6,w5,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_58 : LevelN true s16_T 5 s16_d_5_58 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 33 [13597968083447152012,18213418351369549052,10337653394330300445,17761559151585402354,220631288002890536]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_59 : List (List Nat) := [[w145,w80,w6,w5,w27,w28],[w145,w78,w6,w5,w112,w28],[w77,w145,w6,w27,w28,w60],[w145,w6,w5,w112,w28],[w78,w6,w5,w69,w228,w28],[w278,w6,w5,w27,w28,w60],[w279,w6,w5,w27,w28,w60],[w41,w78,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_59 : LevelN true s16_T 5 s16_d_5_59 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 35 [18262021682134135025,15432455356760716848,7052571003103279303,15522724317551276281,13978827713399]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_60 : List (List Nat) := [[w280,w78,w5,w27,w28,w60],[w78,w6,w5,w27,w68,w28],[w78,w6,w5,w27,w281,w28],[w6,w5,w282,w27,w28,w60],[w283,w6,w5,w27,w28,w60],[w78,w5,w128,w27,w28,w60],[w129,w78,w5,w27,w28,w60],[w78,w6,w5,w231,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_60 : LevelN true s16_T 5 s16_d_5_60 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 30 [13597334208223358059,7713437940469648230,7778825688047750647,13122925337160433917]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_61 : List (List Nat) := [[w230,w78,w6,w5,w27,w28],[w78,w6,w102,w5,w112,w28],[w6,w284,w5,w27,w28,w60],[w285,w6,w5,w27,w28,w60],[w78,w275,w5,w27,w28,w60],[w173,w78,w5,w27,w28,w60],[w78,w6,w62,w5,w27,w28],[w77,w78,w6,w5,w112,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_61 : LevelN true s16_T 5 s16_d_5_61 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 45 [5827555623726099632,13502318928545697900,863855295450890204,17570143911241682690,9664159170281995590,141229264]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_62 : List (List Nat) := [[w78,w286,w5,w27,w28,w60],[w287,w78,w5,w27,w28,w60],[w78,w6,w5,w113,w28],[w80,w6,w81,w288,w27,w28],[w70,w155,w6,w5,w28,w60],[w135,w155,w6,w5,w28,w60],[w80,w155,w6,w81,w27,w28],[w77,w155,w6,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_62 : LevelN true s16_T 5 s16_d_5_62 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 37 [17469200570916206187,8015078285853365789,1111417576444705979,17298536566376216532,358581764]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_63 : List (List Nat) := [[w70,w80,w6,w81,w5,w28],[w135,w80,w6,w81,w5,w28],[w6,w5,w289,w27,w28,w60],[w129,w80,w5,w27,w28,w60],[w230,w80,w6,w5,w27,w28],[w290,w6,w5,w27,w28,w60],[w80,w173,w5,w27,w28,w60],[w80,w6,w62,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_63 : LevelN true s16_T 5 s16_d_5_63 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 37 [17734595131282905899,5754466468701471199,17351633455804410749,13069199896856725184,154374627077]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_64 : List (List Nat) := [[w80,w81,w5,w291,w27,w28],[w156,w80,w6,w5,w27,w28],[w156,w80,w81,w5,w27,w28],[w156,w80,w5,w27,w28],[w129,w6,w5,w232,w28,w60],[w129,w6,w5,w112,w28,w60],[w283,w230,w6,w5,w27,w28],[w292,w230,w6,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_64 : LevelN true s16_T 5 s16_d_5_64 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 38 [1824484609573137389,1401146318188097894,16101414018865307121,16126559100040322128,6971836989665602640,27423]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_65 : List (List Nat) := [[w6,w102,w5,w113,w28,w60],[w157,w6,w5,w293,w28,w60],[w294,w157,w6,w5,w28,w60],[w295,w173,w6,w5,w28,w60],[w173,w6,w5,w112,w28,w60],[w181,w6,w5,w27,w28,w60],[w285,w6,w62,w5,w27,w28],[w6,w62,w5,w296,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_65 : LevelN true s16_T 5 s16_d_5_65 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 36 [17780616060076154683,4251516303391282973,8556152540120579335,6560828951821934337,163901]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_66 : List (List Nat) := [[w181,w6,w62,w5,w27,w28],[w186,w6,w62,w5,w27,w28],[w77,w6,w5,w113,w28,w60],[w6,w81,w5,w291,w112,w28],[w156,w6,w81,w5,w112,w28],[w156,w6,w5,w182,w28,w60],[w156,w6,w5,w183,w28,w60],[w156,w6,w5,w112,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_66 : LevelN true s16_T 5 s16_d_5_66 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 49 [16093035436896006177,14267733915882207089,12531536105959699131,10889126044947478118,12789497003975334763,7354867183113412082,3955978719]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_67 : List (List Nat) := [[w6,w81,w5,w113,w28],[w6,w166,w5,w113,w28,w60],[w189,w6,w5,w113,w28,w60],[w6,w5,w94,w113,w28,w60],[w101,w157,w6,w5,w293,w28],[w297,w7,w5,w128,w27,w28],[w297,w5,w128,w130,w27,w28],[w298,w5,w128,w130,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_67 : LevelN true s16_T 5 s16_d_5_67 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 32 [5259643475176845935,8630900172858174893,2157525380825444831,17417950224371585015,13649087545233836061,1644]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_68 : List (List Nat) := [[w6,w87,w128,w130,w27,w28],[w138,w6,w5,w128,w130,w28],[w132,w6,w87,w128,w27,w28],[w138,w6,w7,w102,w87,w28],[w191,w6,w7,w102,w232,w28],[w191,w129,w6,w7,w231,w28],[w129,w6,w5,w232,w130,w28],[w129,w298,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_68 : LevelN true s16_T 5 s16_d_5_68 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 22 [13375338173128687513,13975509653098001151,4227604258]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_69 : List (List Nat) := [[w129,w297,w5,w130,w27,w28],[w129,w298,w5,w130,w27,w28],[w129,w96,w6,w7,w5,w28],[w129,w96,w7,w5,w28],[w6,w7,w299,w5,w243,w28],[w297,w6,w7,w5,w231,w28],[w96,w6,w7,w5,w130,w28],[w297,w6,w5,w130,w231,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_69 : LevelN true s16_T 5 s16_d_5_69 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 19 [13024338655368115200,3315882837319097844,4955839102891]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_70 : List (List Nat) := [[w298,w6,w5,w130,w231,w28],[w96,w6,w5,w130,w28],[w132,w96,w6,w5,w28],[w96,w171,w6,w7,w102,w28],[w294,w157,w6,w7,w102,w28],[w6,w7,w255,w5,w300,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_70 : LevelN true s16_T 5 s16_d_5_70 := levelStep_fast (nl := 228) (nx := s16_x_4) (decHints s16_P 32 [10329038682136259682,5827459101282059440,8027699272550110907,17546551109133137078,540959267778156573]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := ((((((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ s16_d_5_7))) ++ (((s16_d_5_8 ++ s16_d_5_9) ++ (s16_d_5_10 ++ s16_d_5_11)) ++ ((s16_d_5_12 ++ s16_d_5_13) ++ (s16_d_5_14 ++ (s16_d_5_15 ++ s16_d_5_16))))) ++ ((((s16_d_5_17 ++ s16_d_5_18) ++ (s16_d_5_19 ++ s16_d_5_20)) ++ ((s16_d_5_21 ++ s16_d_5_22) ++ (s16_d_5_23 ++ (s16_d_5_24 ++ s16_d_5_25)))) ++ (((s16_d_5_26 ++ s16_d_5_27) ++ (s16_d_5_28 ++ s16_d_5_29)) ++ ((s16_d_5_30 ++ s16_d_5_31) ++ (s16_d_5_32 ++ (s16_d_5_33 ++ s16_d_5_34)))))) ++ (((((s16_d_5_35 ++ s16_d_5_36) ++ (s16_d_5_37 ++ s16_d_5_38)) ++ ((s16_d_5_39 ++ s16_d_5_40) ++ (s16_d_5_41 ++ (s16_d_5_42 ++ s16_d_5_43)))) ++ (((s16_d_5_44 ++ s16_d_5_45) ++ (s16_d_5_46 ++ s16_d_5_47)) ++ ((s16_d_5_48 ++ s16_d_5_49) ++ (s16_d_5_50 ++ (s16_d_5_51 ++ s16_d_5_52))))) ++ ((((s16_d_5_53 ++ s16_d_5_54) ++ (s16_d_5_55 ++ s16_d_5_56)) ++ ((s16_d_5_57 ++ s16_d_5_58) ++ (s16_d_5_59 ++ (s16_d_5_60 ++ s16_d_5_61)))) ++ (((s16_d_5_62 ++ s16_d_5_63) ++ (s16_d_5_64 ++ s16_d_5_65)) ++ ((s16_d_5_66 ++ s16_d_5_67) ++ (s16_d_5_68 ++ (s16_d_5_69 ++ s16_d_5_70)))))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3)) (LevelN_append (LevelN_append s16_l_5_4 s16_l_5_5) (LevelN_append s16_l_5_6 s16_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_8 s16_l_5_9) (LevelN_append s16_l_5_10 s16_l_5_11)) (LevelN_append (LevelN_append s16_l_5_12 s16_l_5_13) (LevelN_append s16_l_5_14 (LevelN_append s16_l_5_15 s16_l_5_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_17 s16_l_5_18) (LevelN_append s16_l_5_19 s16_l_5_20)) (LevelN_append (LevelN_append s16_l_5_21 s16_l_5_22) (LevelN_append s16_l_5_23 (LevelN_append s16_l_5_24 s16_l_5_25)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_26 s16_l_5_27) (LevelN_append s16_l_5_28 s16_l_5_29)) (LevelN_append (LevelN_append s16_l_5_30 s16_l_5_31) (LevelN_append s16_l_5_32 (LevelN_append s16_l_5_33 s16_l_5_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_35 s16_l_5_36) (LevelN_append s16_l_5_37 s16_l_5_38)) (LevelN_append (LevelN_append s16_l_5_39 s16_l_5_40) (LevelN_append s16_l_5_41 (LevelN_append s16_l_5_42 s16_l_5_43)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_44 s16_l_5_45) (LevelN_append s16_l_5_46 s16_l_5_47)) (LevelN_append (LevelN_append s16_l_5_48 s16_l_5_49) (LevelN_append s16_l_5_50 (LevelN_append s16_l_5_51 s16_l_5_52))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_53 s16_l_5_54) (LevelN_append s16_l_5_55 s16_l_5_56)) (LevelN_append (LevelN_append s16_l_5_57 s16_l_5_58) (LevelN_append s16_l_5_59 (LevelN_append s16_l_5_60 s16_l_5_61)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_62 s16_l_5_63) (LevelN_append s16_l_5_64 s16_l_5_65)) (LevelN_append (LevelN_append s16_l_5_66 s16_l_5_67) (LevelN_append s16_l_5_68 (LevelN_append s16_l_5_69 s16_l_5_70)))))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 566 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w111,w6,w7,w8,w5,w27,w28],[w194,w15,w6,w7,w5,w27,w28],[w77,w15,w6,w7,w8,w27,w28],[w6,w7,w8,w5,w195,w27,w28],[w194,w16,w6,w7,w5,w27,w28],[w16,w6,w7,w8,w102,w27,w28],[w6,w7,w1,w5,w57,w28],[w194,w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 117 [14778068525704806577,4545771489640311553,17297134301108171110,3878008237900677635,1075038431358480733,13742660306608829051,13741694892423376567,5184627526085933754,8867895218985744304,3768310824222454305,3103282619623003601,17]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w6,w7,w8,w102,w5,w57,w28],[w77,w6,w7,w8,w5,w57,w28],[w245,w6,w7,w1,w5,w27,w28],[w301,w6,w7,w1,w5,w27,w28],[w6,w7,w1,w102,w27,w28],[w77,w6,w7,w1,w27,w28],[w6,w7,w196,w5,w27,w28],[w129,w6,w7,w8,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 133 [17592044231025760177,1391335240970269799,18311362035560686719,1099418357390325315,1233356824341211146,1747725970926214600,1748699537444390497,17482347324177969451,288540505021222727,13263304445568434020,12761265658328224240,4686481091996855145,500314452240]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w197,w6,w7,w5,w27,w28],[w173,w6,w7,w8,w5,w27,w28],[w6,w7,w198,w5,w27,w28],[w15,w6,w7,w302,w27,w28],[w16,w6,w7,w302,w27,w28],[w6,w7,w302,w5,w57,w28],[w245,w6,w7,w302,w5,w27,w28],[w248,w6,w7,w302,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 178 [12790516561735626928,701077998847074832,9303253504372752404,9509153048439602120,850394112993200333,9836174775472425933,701077998763437005,1206629048737505300,7160969330004598436,1921516744002113014,18060597696749281579,17015237121814834946,12441835752473291819,3110839526590872492,17298616077604794860,13843204056731246437,8498552166522054142,6980427749786909120,136]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w303,w6,w7,w302,w5,w27,w28],[w15,w6,w7,w5,w27,w28,w200],[w6,w7,w5,w22,w27,w28,w200],[w16,w6,w7,w5,w27,w28,w200],[w25,w6,w7,w5,w27,w28,w200],[w6,w7,w5,w57,w28,w200],[w245,w6,w7,w5,w27,w200],[w6,w7,w91,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 158 [8938793969896254507,2891059648111096299,13907448866191385295,3373652465780788473,5049929434261432415,8865249725604184502,8882359678748662208,12763523840518068145,1881971070445096177,17883700267872854315,9836693379477340290,7520779337924001720,1206877529760052303,12763123261380346268,76732287899577193,2165841659]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w6,w7,w91,w27,w28],[w30,w111,w6,w7,w5,w27,w28],[w77,w30,w15,w6,w7,w27,w28],[w30,w6,w7,w5,w73,w27,w28],[w30,w6,w7,w5,w195,w27,w28],[w16,w30,w6,w7,w102,w27,w28],[w30,w6,w202,w7,w5,w27,w28],[w30,w6,w7,w102,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 118 [13112898198505095580,9302201502959386550,11249914636995953052,6916397766298116017,1130719856874811324,9178531342423425436,12682682939733516696,521398167947744253,3022216663894327708,8138005716100034994,13983701371555219807,972258075]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w77,w30,w6,w7,w5,w57,w28],[w6,w7,w5,w205,w27,w28],[w204,w6,w7,w5,w27,w28],[w6,w7,w97,w5,w99,w28],[w111,w6,w7,w97,w5,w27,w28],[w15,w6,w7,w97,w22,w27,w28],[w15,w6,w7,w97,w5,w57,w28],[w206,w15,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 156 [10147198962131552752,7273325495828049679,860452202977763087,18126917098735137009,11236745961166017042,5191255090287153307,1956865376021845233,17870583057168964588,16577174768566435604,4776272513279807249,10044869300819053547,17727534528734700171,16933829178184130620,2252286265814478945,1220109090516836021,14924400775658474475,1708070851]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w77,w15,w6,w7,w97,w27,w28],[w24,w15,w7,w5,w27,w28],[w15,w6,w7,w5,w27,w28,w207],[w208,w6,w7,w5,w99,w28],[w208,w111,w6,w7,w5,w27,w28],[w77,w208,w15,w6,w7,w27,w28],[w15,w6,w7,w5,w27,w28,w239],[w25,w6,w7,w5,w27,w28,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 104 [12254870642021584113,18059486913233855018,16514945459272241933,12165279084835737440,12297473418626539185,13897835546960853643,10044869726842888355,12799301542893850102,1089231163854120478,366778636693147130,5051701797675277072]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w101,w25,w15,w6,w5,w27,w28],[w15,w6,w202,w7,w27,w28],[w25,w15,w6,w7,w27,w28,w63],[w25,w111,w15,w6,w7,w27,w28],[w25,w15,w6,w27,w28,w60],[w101,w25,w15,w6,w27,w28],[w25,w6,w5,w27,w28,w60],[w15,w6,w7,w5,w99,w28,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 123 [8140702462530733090,5497937763410155727,10418063732867438916,12736110543177649654,12949365952475022259,7222476061747668579,3895036850133491935,10685999870984799158,18175158397023679557,13119332065264187063,17353414153992289059,41489017545344016]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w6,w7,w5,w99,w28,w63],[w191,w6,w7,w5,w99,w28],[w111,w15,w6,w7,w5,w99,w28],[w15,w6,w5,w99,w28,w60],[w101,w15,w6,w5,w99,w28],[w15,w6,w7,w102,w99,w28],[w77,w15,w6,w7,w99,w28],[w61,w304,w6,w7,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 206 [3671329806902536401,7833615701041221110,10394372601666954955,12298008606635389743,7132154774541486882,7363212741977286047,340383194219648847,575487757320857962,2188756470424407542,18229558143107146299,18229687344225347225,5480471502896466764,13640362326438480716,5614654082956367856,14164827319886761036,16851507267287750301,14525318051119817924,13024655643928794308,6482007875892485789,15548630123727542528,9011222578051119063]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w61,w15,w6,w7,w5,w28,w63],[w61,w6,w7,w5,w28,w63],[w191,w61,w6,w7,w5,w28],[w61,w111,w15,w6,w7,w5,w28],[w61,w111,w6,w7,w5,w28],[w61,w15,w6,w5,w28,w60],[w61,w15,w6,w7,w102,w28],[w77,w61,w15,w6,w7,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 197 [16776431319754908463,3402129395080808882,8707952662915110066,18426565181861058445,12128012601233456397,8631086337074536362,7935169894748430842,15797702309847199263,21563145197087307,14792976451259810041,17633691185518724279,4682137764111276866,14321393771734409035,965841150428563647,9940770855966078539,17430719858435672006,14828552346550037773,14827174600505216877,17741481716338374253,5480559536337466992,11069215586293284827,17892696840426183643,691335651292]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w129,w15,w7,w5,w27,w28],[w15,w6,w305,w5,w27,w28],[w306,w15,w6,w7,w27,w28],[w304,w6,w7,w5,w27,w63],[w129,w6,w7,w5,w27,w28],[w58,w304,w6,w7,w5,w28],[w15,w6,w7,w22,w27,w28,w63],[w15,w6,w7,w5,w57,w28,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 165 [12272847893997600432,9012162595877358240,1875687508940586330,11439084410618513944,14177969482231623710,6172746969587525956,18433139428350761642,2381015566947625625,11212732627114754290,12245424954791010784,17025940248689920,12200172165046268023,12492785597900627748,2601030935263745]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w58,w15,w6,w7,w5,w28,w63],[w15,w6,w5,w27,w28,w63,w60],[w15,w6,w5,w27,w63,w60],[w101,w15,w6,w5,w27,w28,w63],[w15,w6,w7,w102,w27,w28,w63],[w15,w6,w7,w102,w27,w63],[w77,w15,w6,w7,w27,w28,w63],[w15,w6,w7,w87,w27,w28,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 110 [17634593447868686559,7635783760918519778,10188925310040671509,6182589988254775798,3437643263643095392,10024556745496131182,4595905920115406571,17784167342027018650,11284989178488762311,16639109159359964696,4546811504710520306,16203829842194443505,157495148]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w15,w6,w7,w87,w27,w28],[w15,w6,w7,w5,w27,w28,w63],[w6,w7,w5,w57,w28,w63],[w58,w6,w7,w5,w28,w63],[w245,w6,w7,w5,w27,w63],[w6,w5,w27,w63,w60],[w6,w7,w102,w5,w27,w63],[w6,w7,w87,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 259 [7220452472350940213,17740599443714056115,12165119354259948451,2313472028852839937,1707180784425703872,1170989989926465915,10165093965115626287,5451846736881510609,5404934483726484666,15532203562709748877,4913199332796934904,12275301312477438144,15444366495792614026,10220919220623838712,6402008812618878559,15587266759061178582,1228102266130366744,9588919086946623665,10378691941689498645,797334170839818475,12942013800375916993,4913445926929936618,594323]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w6,w7,w87,w27,w28],[w15,w6,w7,w154,w27,w28],[w191,w111,w6,w7,w5,w27],[w191,w101,w15,w6,w5,w27,w28],[w191,w77,w15,w6,w7,w27,w28],[w6,w7,w154,w5,w27,w28],[w191,w6,w7,w5,w57,w28],[w191,w58,w6,w7,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 178 [5274915024023011651,1734189609941834817,5301046803095106043,11822151400355375681,14100606213700587946,6531946354194355396,4247467920874624426,16203760015260994892,11818018395815524653,5841462358146253050,4686482198397786399,1733630430935130384,1598605218922493487,4356305427712047662,2240030150154495804,13893076038147891710,0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_14 : List (List Nat) := [[w15,w6,w216,w5,w27,w28],[w111,w15,w6,w7,w5,w57,w28],[w58,w111,w15,w6,w7,w5,w28],[w111,w15,w6,w5,w27,w60],[w111,w15,w6,w7,w102,w27],[w58,w111,w6,w7,w5,w28],[w121,w111,w6,w7,w5,w27],[w111,w6,w7,w5,w27,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_14 : LevelN true s16_T 6 s16_d_6_14 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 194 [1825560298000162,17735833253141006278,2206411726284148722,12251120634220714801,14683129746461727551,17356846527099309492,7210076234176890460,2473011150582669312,10837184173156840438,17985522694445211286,43700062566076173,923308309790913712,5405497161742009280,5404320029654097920,729025276442705930,7210118970361249803,5918873034180018422,1089819616]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_15 : List (List Nat) := [[w111,w6,w5,w27,w60],[w64,w15,w6,w7,w27,w28],[w64,w6,w7,w27,w28],[w58,w15,w7,w22,w28],[w121,w15,w7,w22,w27,w28],[w15,w6,w7,w22,w27,w28,w60],[w15,w6,w22,w27,w28,w60],[w101,w15,w6,w22,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_15 : LevelN true s16_T 6 s16_d_6_15 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 233 [17501078474839686112,5931768642170613510,14137955109598244610,16115796609970312388,9198337506838524417,8044326264601028011,134944106896639731,5999983283771809271,3766192594199642591,17455762233110049604,3762177075344170999,3766350981558755764,16083796438284547124,3765936903963751169,5427388541513834315,2279414272817839947,3721184635023373221,4274463874261277354,13009480332078261535,18247450941281215053,12633643342995610527,10642163784217510841,4748235757973649007,17602022428800668148,6075905534252609565,4803660]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_16 : List (List Nat) := [[w15,w6,w7,w73,w27,w28],[w106,w15,w6,w7,w5,w28],[w106,w6,w7,w5,w28],[w15,w7,w5,w57,w28,w119],[w121,w15,w7,w5,w57,w28],[w35,w15,w6,w7,w5,w57,w28],[w15,w6,w7,w5,w57,w28,w60],[w15,w6,w5,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_16 : LevelN true s16_T 6 s16_d_6_16 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 245 [12654164360577044258,10679153167126729786,5519601764681095497,13094707075241756942,1006402499382662590,11870035014843595308,9303859978915098847,12762631873710071290,5489459803991623643,2194578744838420300,4500426663157773754,13623915862992622047,252515989222438069,13742575800605159968,15614878978466747470,2499144506899366820,16114411110453534634,3521589568592282416,13005246865634989811,16967224949950695991,2440688902344479099,12617706263223910068,14488606740128605388,18306553819766529535,4262922159782933489,10880153403486059298,18117869137789516863,17004743752034548792,235]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_17 : List (List Nat) := [[w101,w15,w6,w5,w57,w28],[w307,w15,w6,w7,w5,w57,w28],[w15,w6,w7,w102,w5,w57,w28],[w15,w6,w7,w102,w57,w28],[w253,w15,w6,w7,w5,w57,w28],[w77,w15,w6,w7,w57,w28],[w15,w6,w7,w5,w107,w28],[w6,w7,w5,w107,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_17 : LevelN true s16_T 6 s16_d_6_17 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 211 [18224744150207294331,76689604897358882,5523374050410054180,108027266700712268,15776851672263491888,1410489948445822187,2134654675070295540,9123664558259231889,5445450359011610188,11066527982567789057,2141983964432780364,14637348178245951729,11190685524950748043,12907793836764171762,3593621312054831294,14635347617773041842,12905946207893556107,12872178016559288824,13311717702180057644,12865421551632091937,12836097806005424632,35359777]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_18 : List (List Nat) := [[w58,w15,w245,w7,w5,w28],[w58,w248,w15,w7,w5,w28],[w58,w15,w6,w5,w28,w60],[w58,w15,w6,w7,w102,w5,w28],[w58,w15,w6,w7,w102,w28],[w253,w58,w15,w6,w7,w5,w28],[w77,w58,w15,w6,w7,w28],[w15,w6,w257,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_18 : LevelN true s16_T 6 s16_d_6_18 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 219 [13460075691818922699,13451192968248866500,16480286999551193572,5418757391631621297,12996056692649221963,2182913262936083253,18229703717628644249,4268134501539851915,17359108057871475440,4292807802613042950,15489203702374838107,16100117972472164543,3094152185290632372,15914537428605778480,17491942031628644831,17513386568471862331,1004514710571238280,17984082720457618639,12519371177394467869,13020120774139905099,12918937837875817908,17705261541990711533,1145877555317444512,48611280429359658,13402890069174111136,2206411744508781500]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_19 : List (List Nat) := [[w15,w6,w5,w27,w28,w119,w60],[w101,w15,w6,w5,w27,w28,w119],[w15,w6,w7,w102,w27,w28,w119],[w77,w15,w6,w7,w27,w28,w119],[w121,w15,w6,w5,w27,w28,w60],[w121,w101,w15,w6,w5,w27,w28],[w121,w15,w6,w7,w102,w27,w28],[w121,w77,w15,w6,w7,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_19 : LevelN true s16_T 6 s16_d_6_19 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 78 [10367600749684261104,5018126467058042217,10345355205357291842,2102909170764226585,4248304029915508560,2424894834581982540,10321000832872256959,657563816474]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_20 : List (List Nat) := [[w15,w6,w7,w5,w225,w27,w28],[w6,w7,w5,w225,w27,w28],[w15,w6,w308,w5,w27,w28],[w15,w309,w7,w5,w27,w28],[w15,w6,w7,w5,w27,w28,w251],[w123,w6,w7,w5,w27,w28],[w124,w6,w7,w5,w27,w28],[w15,w78,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_20 : LevelN true s16_T 6 s16_d_6_20 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 211 [4918884198291403524,6129593754160472299,13454989408193479475,7859257378704787898,1227169076699429956,13817999558453642080,4980757166998262862,4980810898088342562,14659462442484031332,12244138838461193910,12902708168768921786,13245257596216978345,9034475778101780704,810911817339614274,12351889135257989668,16097007463767776171,1963840347146613793,13451316063696415787,14675580461001048492,4013077333587470]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_21 : List (List Nat) := [[w80,w15,w7,w5,w27,w28],[w77,w15,w6,w7,w27,w28,w60],[w15,w6,w7,w81,w27,w28],[w123,w6,w5,w27,w28,w60],[w124,w6,w5,w27,w28,w60],[w15,w78,w6,w5,w27,w28,w60],[w15,w78,w5,w27,w28,w60],[w80,w15,w6,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_21 : LevelN true s16_T 6 s16_d_6_21 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 210 [3104693402024031075,4955945266870051652,13827209684942879734,15857561450716045559,7356655127137268403,1070851489507206364,7450903671254339014,27268670178070123,17761361260323950438,5958587589957850397,8554225114917773883,17753201874056556550,17502717812487085864,12921354139457556288,18186983480761610123,17464914258850066315,7025947892430058805,17821270813165183254,2159028871731765147,13598280304850331301,9782873684308115164,18396988128142815855,53945196299]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_22 : List (List Nat) := [[w80,w15,w5,w27,w28,w60],[w15,w6,w102,w27,w28,w60],[w77,w15,w6,w27,w28,w60],[w15,w6,w81,w27,w28,w60],[w125,w15,w6,w27,w28,w60],[w15,w6,w5,w112,w28,w60],[w237,w15,w6,w5,w28,w60],[w15,w6,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_22 : LevelN true s16_T 6 s16_d_6_22 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 310 [16128830566708786925,9324249702023429713,12391156550068475489,2480481598364213094,10642314956979640470,7750573323512275423,7089192900072766614,14972563539787111577,2474197980737935775,10455414472274939385,11150812750552825455,3110691405112654841,4278725729017291697,7822583348134361958,13793898222429652063,4261445822989495756,1735687004317416700,18018654098088849685,7052508816208255904,12611794289391351992,18258350869837641317,7160595409406417755,17756496412334779967,18188855055883200203,18227193345984608198,1585565292246633246,13315107485063841304,17560142653959018083,575487746454125584,12836303548677691414,13072155108155375555,247381960]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_23 : List (List Nat) := [[w101,w15,w6,w102,w27,w28],[w101,w77,w15,w6,w27,w28],[w15,w7,w5,w128,w27,w28],[w15,w6,w5,w130,w27,w28],[w6,w7,w102,w87,w27,w28],[w15,w6,w7,w102,w128,w27,w28],[w15,w7,w102,w128,w27,w28],[w15,w7,w128,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_23 : LevelN true s16_T 6 s16_d_6_23 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 247 [17449720493651857116,1737404141612808611,5520790036651309385,1091592917668698382,11046287844614705386,2469275487308937506,3622058849992048739,1609511521775858755,1587454779146525537,7462423858248680728,10665918780179343836,1295798404514353042,11095630621233453457,16110596295559813225,10916529508632622401,17972061166289435100,6854076700684588829,16112075235146287509,1095558004400350065,4914346631821844375,2158475324380018323,10706240021275625910,4]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_24 : List (List Nat) := [[w129,w15,w6,w7,w102,w27,w28],[w129,w15,w7,w102,w27,w28],[w15,w6,w102,w130,w27,w28],[w132,w15,w6,w102,w27,w28],[w15,w6,w7,w102,w231,w28],[w310,w15,w6,w7,w102,w28],[w15,w6,w7,w102,w27,w28],[w15,w6,w211,w7,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_24 : LevelN true s16_T 6 s16_d_6_24 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 192 [13806160623301334049,16110384527982403060,8583285748123919985,1614841258161873385,11065750964691656593,4512201767665484255,11069770240355798748,10552461270523156188,2458571160952626329,16818293231219980646,5148141682014763329,18004521568237460985,5519685388507649821,11067202440156470306,10597289187836139391,10706064090064524307,1953323710987561436,3593666454403927961,7052436133535555057,55539]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_25 : List (List Nat) := [[w6,w7,w5,w22,w57,w28,w60],[w6,w5,w22,w57,w28,w60],[w101,w6,w5,w22,w57,w28],[w139,w6,w7,w5,w57,w28],[w58,w6,w5,w22,w28,w60],[w58,w6,w7,w5,w73,w28],[w139,w58,w6,w7,w5,w28],[w121,w6,w7,w5,w311,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_25 : LevelN true s16_T 6 s16_d_6_25 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 222 [13194967470384329339,1090473319118795282,7737450495613811489,17354372614885220971,16138400722207303453,12762956286617956481,2468555286514727719,15191446189173391938,554267867118313995,4734605794885701666,12767191960739975602,1025531497781345059,13195049357536378559,2158547706014794675,17598726194191003704,13677495510544480013,13020820539885787913,8340732481663726596,17703651217267421296,1124545974237507681,17705373567135712322,873209367723524130,2717276638386708299,10776819]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_26 : List (List Nat) := [[w6,w7,w5,w311,w27,w28],[w78,w6,w7,w5,w22,w27,w28],[w6,w7,w5,w73,w27,w60],[w6,w7,w5,w117,w27,w28],[w78,w6,w5,w22,w27,w28,w60],[w6,w5,w73,w27,w60],[w139,w6,w5,w27,w60],[w6,w5,w117,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_26 : LevelN true s16_T 6 s16_d_6_26 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 219 [1202754963030155315,11217247979121938261,13416131642655900688,11740978164787449331,12685232824042270532,17303970992709848576,6149857960102255522,12838126151301076171,11742392049872864512,795372120349741611,9358314752569991179,7927378926886059397,13574094722869100479,7502422897313799683,1360669905409023472,4261056923183026706,4043655993751625486,12831408702372426008,13525810956616798597,4271697225230269203,6299246641749830459,6566811965697493760,11743170506354718751,2607]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_27 : List (List Nat) := [[w6,w5,w22,w112,w28,w60],[w237,w6,w5,w22,w28,w60],[w6,w141,w5,w57,w28],[w58,w6,w141,w5,w28],[w233,w6,w5,w27,w28],[w6,w141,w102,w27,w28],[w6,w7,w5,w57,w28,w312]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_27 : LevelN true s16_T 6 s16_d_6_27 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 272 [18247243577468804093,6590373427551107103,2259408527321210352,4277059643291213304,4281580996709916475,4268159258425244523,4255905718298980623,3161795472948064385,2383098483035977489,12763959393266635303,17449410663494573842,13218646692706035741,14176688806307880562,17357933681049029536,13095484612527503389,1752553468437837236,5919184749237050287,3439335601650463279,12619700924940033522,17372671925152797227,13439268073784037889,6129998407355202993,12836689480239930149,2454780318979043921,2454936855215453362,1958546535476830587,12329362720714523168,34]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_28 : List (List Nat) := [[w58,w6,w7,w5,w28,w312],[w58,w6,w7,w5,w195,w28],[w121,w6,w7,w5,w195,w27],[w16,w25,w6,w7,w27,w28,w60],[w16,w25,w6,w27,w28,w60],[w101,w16,w25,w6,w27,w28],[w16,w6,w7,w5,w57,w28,w60],[w16,w6,w5,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_28 : LevelN true s16_T 6 s16_d_6_28 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 189 [13671156870884405787,8409540623897769145,6578434645367212860,13093687346511694683,13384052335717789492,46167070288316861,17704178383753067530,333277514342707297,215471153072767136,6141567798192329947,16725792537552597541,5777840094941363003,4252229339208188383,4764860376456224581,2389361577849799204,10511156965708698079,1058218515913429490,17551054560684023842,2466608592487336221,2159073460685738463,1921813625]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_29 : List (List Nat) := [[w101,w16,w6,w5,w57,w28],[w16,w6,w7,w102,w57,w28],[w16,w58,w6,w5,w28,w60],[w16,w58,w6,w7,w102,w28],[w16,w6,w7,w87,w27,w28],[w16,w6,w7,w154,w27,w28],[w6,w7,w5,w143,w27,w28],[w16,w6,w7,w81,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_29 : LevelN true s16_T 6 s16_d_6_29 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 262 [2484623293099747195,15128192491582201719,2468666542825545867,12617729541110960786,2427917531964654127,16101971424600781858,6578355751137688593,2158831380082308528,10511171124523556761,2158830288891000251,13623916480729406409,4488901484523863492,5425668898781245979,1557178237650357060,3837985199404729624,6134521864721078779,9343458665577652035,12268387760663820961,18365351904573277269,656950107980522509,5767792486673187039,5934491468442902704,11212599737629944613,795372120448294827,17654657181621702667,17600102446816949633,2257910565649193245,140352]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_30 : List (List Nat) := [[w6,w5,w143,w27,w28,w60],[w6,w5,w143,w27,w28],[w16,w78,w6,w5,w27,w28,w60],[w16,w80,w6,w5,w27,w28,w60],[w16,w6,w81,w27,w28,w60],[w16,w6,w5,w112,w28,w60],[w237,w16,w6,w5,w28,w60],[w142,w6,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_30 : LevelN true s16_T 6 s16_d_6_30 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 273 [2158229034141292117,1881940452247199641,8586708566135673387,12731806673646247787,13313944381545980416,2692824210241149125,17843789409399207250,13313926787732544029,10098518581679037941,14467991783607249090,2356802428350373368,11664153859116611778,13411141390645246906,3133444753406687116,2161403220993352159,3104406577092060634,14492009182812388177,6565724561640382445,2234347084132245485,2159295107465524656,3104587285946034170,18256285888365385137,9141359324695748443,11664302536548158967,10127587823251207614,13957182514390657916,266767672005604280,18363639871446761489,2368766115050183197,8264632181889882319,5931897303752143442,8613448711156129618,2460410667844392231,161573]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_31 : List (List Nat) := [[w6,w202,w7,w34,w5,w27,w28],[w238,w25,w6,w7,w5,w27,w28],[w25,w6,w5,w27,w28,w239,w60],[w101,w25,w6,w5,w27,w28,w239],[w6,w7,w5,w57,w28,w239],[w58,w6,w7,w5,w28,w239],[w6,w7,w102,w5,w27,w239],[w25,w6,w313,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_31 : LevelN true s16_T 6 s16_d_6_31 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 128 [4877925125863816897,12816985359363607532,145314962561121123,5412747838149955892,4948078009011699953,5423542356301001491,8124708356434971395,18023137819244087100,12817045656504109634,4260968770104595797,76626065846679057,4279461649009849270,16655]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_32 : List (List Nat) := [[w58,w6,w202,w7,w5,w28],[w121,w25,w7,w5,w57,w28],[w35,w25,w6,w7,w5,w57,w28],[w25,w6,w7,w5,w57,w28,w60],[w25,w6,w5,w57,w28,w60],[w101,w25,w6,w5,w57,w28],[w307,w25,w6,w7,w5,w57,w28],[w25,w6,w7,w102,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_32 : LevelN true s16_T 6 s16_d_6_32 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 168 [2374526524351290112,8574919918909410096,13989503018483073776,8871514482379206350,12817019140452623172,5169771406855708152,17040244065855779295,17062764547376091515,5670559611844943852,1157696368865458978,4261460443095186177,2159671593650942898,16076757690211056396,17040473379256201921,1147367789440189563,1206169949688250913,4943577950921696260,17298594182730090944,13969955260496151680,30432235259436532]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_33 : List (List Nat) := [[w253,w25,w6,w7,w5,w57,w28],[w25,w58,w245,w7,w5,w28],[w25,w58,w6,w5,w28,w60],[w25,w58,w6,w7,w102,w5,w28],[w253,w25,w58,w6,w7,w5,w28],[w25,w6,w257,w5,w27,w28],[w121,w25,w6,w5,w27,w28,w60],[w121,w101,w25,w6,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_33 : LevelN true s16_T 6 s16_d_6_33 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 120 [14173672568248205572,16090143533105363658,5023126313511864241,12746233042381227188,2158266299497253896,13969935400348749692,11249415401709298616,2161094820788618299,18141026260063481947,14173965132621466653,13524622707566884016,13458445708080237475,1091015648608402211,16117330331722383569,2481]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_34 : List (List Nat) := [[w25,w24,w6,w7,w5,w27,w28],[w25,w24,w7,w5,w27,w28],[w25,w6,w7,w5,w27,w28,w251],[w6,w149,w7,w5,w27,w28],[w25,w78,w6,w7,w5,w27,w28],[w25,w78,w7,w5,w27,w28],[w314,w6,w5,w27,w28,w60],[w6,w149,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_34 : LevelN true s16_T 6 s16_d_6_34 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 147 [16113931602337314847,17774038129246927537,17730112071906828802,5110492596762231042,2158978196518518470,435503421696630744,13381055558649068288,8058734183772175034,12442394328595697142,13407640462120656378,16919955489157832988,534639135562640480,4879120486726896395,2161307667607567286,8512475869216890875,7184279392062237547,5192076841126424534,6]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_35 : List (List Nat) := [[w25,w78,w6,w5,w27,w28,w60],[w25,w78,w5,w27,w28,w60],[w25,w80,w5,w27,w28,w60],[w25,w6,w5,w112,w28,w60],[w237,w25,w6,w5,w28,w60],[w25,w240,w6,w7,w5,w27,w28],[w129,w25,w6,w7,w5,w27,w28],[w129,w25,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_35 : LevelN true s16_T 6 s16_d_6_35 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 133 [16072254112796833823,2168034754854894017,4268054678498041634,13459788879412197036,12770820288226177715,12818966628682906386,8129234321110578755,15122918304205111568,17797446428570508128,14609975231618891037,1221514603726436026,12686938946407551247,955808258583126291,18062887125843422274,15122839247018478621,93461346590196]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_36 : List (List Nat) := [[w25,w6,w5,w130,w27,w28],[w6,w257,w5,w57,w28],[w306,w6,w7,w5,w57,w28],[w259,w6,w7,w5,w28],[w35,w245,w6,w7,w5,w57,w28],[w6,w5,w57,w28,w119,w60],[w101,w6,w5,w57,w28,w119],[w6,w7,w87,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_36 : LevelN true s16_T 6 s16_d_6_36 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 224 [1178536119958394402,14708182171083154945,266322310903578895,555596497546305723,554267875710001275,16154678644745939712,11950923783958366650,54647720768439074,1716398124480716686,1042053855120507,16075829625624788993,12682326894786456017,72070590056393478,12686641324031547313,18014692562795335,4774621675697020400,205990049505792479,12788871930828689076,17929357002107100183,2157482278367055133,10455445472302626813,51]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_37 : List (List Nat) := [[w6,w7,w87,w57,w28],[w152,w6,w7,w57,w28],[w121,w6,w7,w5,w315,w57,w28],[w121,w6,w7,w154,w5,w57,w28],[w6,w7,w154,w5,w57,w28],[w121,w6,w7,w5,w120,w28],[w6,w7,w5,w120,w28],[w121,w6,w5,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_37 : LevelN true s16_T 6 s16_d_6_37 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 247 [14129079783644152131,2157526674234776601,16083537558014652829,12980554192389247201,2427917503467035425,2428359477609794596,16073939793854181908,2387262046340061905,2170155655890253839,13262997525494893104,2159493067798838039,12370122574412242734,78830039940007951,11168960189829950992,6710627356326732561,9726309622541779728,12797823294886857547,12811365120130222524,842540495799438108,1174153202798813663,3323078323617206273,17848072843278016257,1153203885699096470,1153060171669307649]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_38 : List (List Nat) := [[w121,w101,w6,w5,w57,w28],[w6,w308,w5,w57,w28],[w316,w6,w7,w5,w57,w28],[w35,w248,w6,w7,w5,w57,w28],[w10,w6,w7,w5,w57,w28],[w10,w7,w5,w57,w28],[w317,w7,w5,w57,w28],[w6,w7,w102,w13,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_38 : LevelN true s16_T 6 s16_d_6_38 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 215 [4475999828232049019,12029132204962790145,4805345201004065247,2462112214933447489,16175530960072223489,12682271869980913338,2160567060091767482,12837424555508105614,4343642395376533175,14635328998977114231,16135037557613335243,8342849817570032353,3164881734934929682,13699371898407423723,2660573231880188450,13997514971032535474,12773594942208618190,4477748747162530082,2503471371005063700,4404937320973409099,76807888417]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_39 : List (List Nat) := [[w318,w6,w7,w5,w57,w28],[w24,w6,w7,w5,w57,w28],[w6,w7,w224,w5,w28],[w6,w7,w5,w57,w28,w251],[w35,w6,w7,w102,w5,w57,w28],[w35,w6,w7,w102,w57,w28],[w77,w35,w6,w7,w57,w28],[w78,w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_39 : LevelN true s16_T 6 s16_d_6_39 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 258 [2340484393144034337,5413936683374743163,1246972295014720124,2861957447947090923,8264124045381060530,8264869990778141303,16657539442629468639,17805880656064354738,11393527716924865309,16657458716998808295,16275747292742906289,17415720964545519103,5362780381738250013,1237101306697425473,1437175048962777723,8133237572650498833,17328470036216224443,1956727193616715549,12838884985919566303,2157735569496977879,8869753501326172447,15068218490312793373,15544088152164343057,17424727274726224145,2098059229986369309,3061245980448371425,13236145809128365554,14689367572316498695,205794091667915]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_40 : List (List Nat) := [[w6,w7,w81,w5,w57,w28],[w6,w7,w5,w69,w28],[w78,w6,w5,w57,w28,w60],[w80,w6,w5,w57,w28,w60],[w6,w5,w57,w28,w60,w252],[w253,w6,w5,w57,w28,w60],[w6,w81,w5,w57,w28,w60],[w125,w6,w5,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_40 : LevelN true s16_T 6 s16_d_6_40 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 297 [1809868223001804075,2378598804686089645,13055672799185288466,17667348348716382906,14639815568267088210,17478997675096190907,701630924390656797,12807053351367520273,842572713104238258,10312671339956084208,7716555878862287327,8952222702457736977,18176294153623154748,4256230478005865501,3110807695162864095,13686966080668548027,12709429412982339443,1217026671068776375,3165781991256429489,3117250429560236859,16644407791980635,284632094351618,1259644166255063147,2859821409109017106,9288811939149745,4315839325263814416,15389327378567332575,206903826579634906,556106937418561204,1301945109990006562,3139059460769767201,3027227243952422187,12828424032486124322,13924611940651514098,194265200569742008]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_41 : List (List Nat) := [[w6,w5,w69,w28,w60],[w6,w5,w69,w28],[w101,w6,w5,w57,w28,w252],[w101,w253,w6,w5,w57,w28],[w240,w6,w7,w5,w57,w28],[w6,w319,w7,w5,w57,w28],[w129,w6,w7,w5,w57,w28],[w6,w5,w130,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_41 : LevelN true s16_T 6 s16_d_6_41 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 211 [2159073462480401551,1227155126899911452,3110600522522817200,18231380258047652319,17487496109250043949,206931571879546925,18139286668368590523,13970017738622623576,842929675382496754,1237909897056342495,293542328049734367,13165904212920435423,17400545222412281531,16149912809187962946,1303706859037590225,203453632209813760,12760865844368908034,8915724036565050023,16167144336777116416,34641741704602276,16146102856071166640,17341127004290881461,17645284492625174697,193956830804648666,557848361784500284,188539]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_42 : List (List Nat) := [[w109,w6,w7,w5,w28],[w157,w6,w7,w5,w57,w28],[w320,w6,w7,w5,w57,w28],[w275,w7,w5,w57,w28],[w173,w6,w7,w5,w57,w28],[w173,w7,w5,w57,w28],[w6,w321,w5,w57,w28],[w245,w6,w7,w5,w120,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_42 : LevelN true s16_T 6 s16_d_6_42 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 206 [17762123048484379392,16171333287743044665,12837475893252336577,986774577658442007,12758951465889218577,2996321876074951089,2452130497840621489,5413892039772307232,4836339879588798847,2727070998403907,792072449044897947,986468788280693115,1955155758337215774,13608313666382782669,12835737091799364129,2457605374397054465,3098795587458547739,16175530960073338352,13531910128905814043,1238500603543094448,3161932712779]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_43 : List (List Nat) := [[w121,w58,w245,w7,w5,w28],[w58,w245,w6,w257,w5,w28],[w58,w6,w257,w5,w28],[w306,w58,w6,w7,w5,w28],[w58,w245,w7,w5,w28,w119],[w58,w245,w6,w5,w28,w60],[w58,w6,w5,w28,w119,w60],[w58,w6,w7,w102,w5,w28,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_43 : LevelN true s16_T 6 s16_d_6_43 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 212 [5425532832711839488,17346526584530558211,8984857984760844589,13021237734961513648,13532115989068209667,13478354152551336891,4252441157193907387,13167311708555525130,17514387920380756700,3527179927076641584,3526318928939646983,12695650713780069135,864868347183760180,3311072936554889968,5628919796042779569,17348197798621657856,13174946459596206290,337783217732170932,4281646369539293387,881311346282478348,1359871450814419679,3387320394484790207,2512854401522877373,13298885805607010369,4]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_44 : List (List Nat) := [[w77,w58,w6,w7,w5,w28,w119],[w58,w6,w7,w87,w5,w28],[w58,w6,w7,w87,w28],[w152,w58,w6,w7,w28],[w121,w259,w6,w7,w5,w28],[w121,w58,w6,w7,w5,w315,w28],[w121,w58,w6,w7,w154,w5,w28],[w58,w6,w7,w154,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_44 : LevelN true s16_T 6 s16_d_6_44 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 208 [923569920873069324,3310631380445307615,5563128862140472146,14356478031616553076,18149838485579681715,16072234952471138372,3311047549866165282,3693870006912737122,4848990173657314356,17378811385440423859,3310357693743299340,12917549976056607810,13021522520107236789,12985061024013698229,16072303922466010164,11169506844688302114,2512765212819217664,2162605240258408503,6578477222500195234,700907444753665962,5425617411986553375,17880098713452180423,13245749439121]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_45 : List (List Nat) := [[w121,w58,w248,w7,w5,w28],[w121,w58,w6,w5,w28,w60],[w121,w58,w6,w7,w102,w5,w28],[w121,w77,w58,w6,w7,w5,w28],[w58,w6,w308,w5,w28],[w58,w316,w6,w7,w5,w28],[w58,w248,w6,w5,w28,w60],[w6,w72,w5,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_45 : LevelN true s16_T 6 s16_d_6_45 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 201 [5407711138965097472,339142382866072651,12950139071209606206,877870905739197299,14493391793665848240,5407752425452675312,2512829423770280671,419052128273837561,14174020156774401054,14393583332329552967,4324370731031084099,203724883488426827,12683151724631078064,2036619658153268,1324586174116911,16085451471994664811,12682219038478895906,881302206592367547,8952148065761689675,18127516179700506475,3310357708839816221,17431125332906097842,868299922983030368,131331036947167]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_46 : List (List Nat) := [[w58,w78,w6,w5,w28,w60],[w58,w80,w6,w5,w28,w60],[w58,w6,w102,w5,w28,w60],[w58,w6,w5,w28,w60,w252],[w253,w58,w6,w5,w28,w60],[w77,w58,w6,w5,w28,w60],[w58,w6,w81,w5,w28,w60],[w125,w58,w6,w5,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_46 : LevelN true s16_T 6 s16_d_6_46 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 274 [14636341635498847163,13093810257938594747,8015064864981659125,4340409063815519741,13166110180389931835,3311206633282188978,14319194859256770,881363074734600311,4882239405415992891,8102594612998176828,946564251819099312,16070164391998447419,412600328262453538,14043824577537919744,4840794214561700720,17704694343567335259,25627441453818669,8342737395828311087,12683460034928512075,1005622161934349749,12685596765513780376,6557458895156807093,25622137951989872,16094458679839081152,3679925226110498,15504677238145921115,3311190877357911418,16085953099507645315,14246487021467189554,8343980110508306624,10605400650700774235,12865848841969097563,6578452131248063205,1011563534]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_47 : List (List Nat) := [[w6,w7,w102,w5,w108,w28],[w6,w7,w5,w108,w28],[w58,w6,w7,w102,w5,w128,w28],[w129,w58,w6,w7,w102,w5,w28],[w129,w58,w6,w7,w5,w28],[w58,w6,w102,w5,w130,w28],[w58,w6,w5,w130,w28],[w253,w58,w6,w7,w102,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_47 : LevelN true s16_T 6 s16_d_6_47 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 217 [12880025772431191536,13888189952974127108,15217087752709098242,5468264901506612656,13822668495240544256,775146734487909555,774393597296245424,14176136054866780895,201468788749812914,12834980537188933420,5409999562316128756,951067985151128752,2163033138754429424,10353510785131823583,13597262228922565816,8277823116121784064,2374534033748474940,17297131960250646528,3665651645372183341,4818573170107483580,12703374845862489587,6775015573262154756,4349206596975090523,13094091696323443803,54254431630007797,13836383724238560060,5407710768874636979,17293905698297416779,1654572496995597]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_48 : List (List Nat) := [[w58,w6,w7,w102,w28,w252],[w58,w157,w6,w7,w5,w28],[w58,w157,w7,w5,w28],[w58,w260,w7,w5,w28],[w58,w320,w6,w7,w5,w28],[w253,w77,w58,w6,w7,w28],[w58,w173,w6,w7,w5,w28],[w58,w6,w321,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_48 : LevelN true s16_T 6 s16_d_6_48 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 240 [15801723872949099264,5425540324639720159,4818652589694693856,7789938844147403527,13031003259847793516,13094812315915453445,14137607696182197685,7789939195259399670,11584592729639354622,12747092617603214411,4961659793977912820,12985483236907631787,3772683069047452725,14176686994208633908,13021234041492549104,18401509856339408053,5438742753883501079,3528359714176580668,17324867970331243696,885884270299280429,15913152676813975643,2519118403105222668,3310152004019483652,14245945300131827059,560053529578156995,13093580063377480572,271823136151571469,21210679570361148]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_49 : List (List Nat) := [[w6,w7,w257,w5,w268,w28],[w6,w257,w5,w268,w28],[w322,w6,w257,w5,w28],[w245,w6,w257,w5,w27,w119],[w263,w6,w5,w268,w28],[w263,w245,w6,w5,w27,w119],[w258,w6,w7,w5,w27,w28],[w245,w6,w5,w27,w119,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_49 : LevelN true s16_T 6 s16_d_6_49 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 210 [57143907367719355,13452272038655894203,2498285143581962250,16146008425052168251,13523759645472917171,2864817481494265019,9435063075307653058,16616106931985925,13484564239474178875,12683300521927685088,1126462511935495,13105549683522285044,13455271024338710800,2679951565689733129,288407594827178034,3310297745931640323,4259847880465252532,6032571954400740063,12718169418186809147,3259]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_50 : List (List Nat) := [[w101,w245,w6,w5,w27,w119],[w245,w6,w7,w87,w27,w28],[w258,w245,w6,w7,w5,w27],[w258,w6,w7,w5,w27],[w258,w7,w5,w27,w28],[w6,w244,w7,w5,w27,w28],[w267,w6,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_50 : LevelN true s16_T 6 s16_d_6_50 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 240 [4648546108563523631,17311839352440963072,11281941035959451778,10679329296212687355,16110388694376271801,11080031532924095250,9224284651262603513,667341654428500703,3676924113496048901,16442073996175011844,3761687664915570517,4059347396968072244,2475221786606711552,7783625336832155141,16099557217545454612,12682383618973154944,9286157084350347696,15568365706428398014,2669274554849940824,1889718693293394,2371775441713935,10455600878146271,12160093050576]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_51 : List (List Nat) := [[w267,w6,w5,w27,w28],[w245,w78,w6,w5,w27,w28,w60],[w80,w245,w6,w5,w27,w28,w60],[w245,w6,w5,w112,w28,w60],[w6,w323,w5,w27,w28],[w77,w6,w5,w27,w119,w60],[w6,w87,w5,w27,w28,w60],[w6,w87,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_51 : LevelN true s16_T 6 s16_d_6_51 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 240 [16171587482001099535,7867230144481132723,18136649767385567200,12734974731853239597,325302043761487883,535944208387693313,39322190279961856,16193688896373033904,266316884121205937,810090627967531822,17870569550370439344,15072967795329226029,78063482486228992,4278455915943415936,9826312188323558325,9331589685982949656,11509405943147446353,9588592772145027093,2159823008434208696,14136229619639237021,16113800555591669777,10484828889207773010,10356328162941883103,67640592657]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_52 : List (List Nat) := [[w152,w6,w27,w28,w60],[w101,w6,w87,w5,w27,w28],[w101,w6,w87,w27,w28],[w101,w152,w6,w27,w28],[w129,w6,w7,w5,w27,w28,w119],[w226,w6,w7,w5,w27,w28],[w173,w6,w7,w5,w27,w28,w119],[w6,w7,w133,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_52 : LevelN true s16_T 6 s16_d_6_52 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 251 [5849657780681909170,4268195416017974610,1313662966639370975,2301886432477207329,13813097645649932479,2158443184502401887,16346187443424525261,12992797037247061936,2287742828464902559,11815469735993277435,5330930300404122708,11511117794115910465,17722226517894011153,17600614844484138285,2604753980952429041,15122880970106020901,12691497935531275342,1228108330295099471,12365618977443025163,2512733340266699691,16077293196614373378,6625322936715572306,1228093671541497605,2387813801516724353,13383944785592256948,15881]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_53 : List (List Nat) := [[w77,w6,w7,w87,w27,w28],[w152,w6,w7,w87,w27,w28],[w6,w7,w87,w5,w269,w28],[w270,w6,w7,w87,w5,w28],[w6,w7,w87,w269,w28],[w270,w6,w7,w87,w28],[w6,w7,w154,w5,w324,w28],[w6,w7,w154,w5,w325,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_53 : LevelN true s16_T 6 s16_d_6_53 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 300 [11281941038977905737,2512887777130516987,17985517835014707348,1557177033935152429,1266430911687804184,13951064379775664569,6589034652774389017,3761684504035529435,7149177915727114163,3670604394216903391,10876489939051284015,13201422422168482275,17273494233129481060,7331331935118293857,3761700114418073823,5274915024188421196,7580477585502960451,18102681794174735071,4590457306911661971,18100793405292346142,12930102196626846563,1006008040197845999,1128785166637856504,17874524231461347832,9293946054952192128,11939061857774404624,1678518445149235884,12744513020294074647,310198139883785]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_54 : List (List Nat) := [[w121,w248,w6,w7,w154,w5,w27],[w129,w6,w7,w154,w5,w27,w28],[w6,w154,w5,w27,w28,w60],[w101,w6,w154,w5,w27,w28],[w121,w248,w6,w5,w27,w60],[w121,w101,w248,w6,w5,w27],[w121,w258,w6,w7,w5,w27],[w121,w6,w102,w5,w27,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_54 : LevelN true s16_T 6 s16_d_6_54 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 169 [5810197740297081567,16081824259119186442,1227067532684855330,17951216302585615040,368892682574957457,1810233873615483906,9300004749557554129,13479133093271186928,9491401120229425411,612490323187238976,12151239835679491460,4180188449638163880,3310286477296146191,17310478235382915413,17294113429167998392,8871254955021]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_55 : List (List Nat) := [[w247,w6,w7,w5,w27,w28],[w248,w24,w6,w7,w5,w27,w28],[w248,w78,w6,w7,w5,w27,w28],[w6,w323,w5,w27,w28,w60],[w248,w78,w6,w5,w27,w28,w60],[w248,w6,w5,w112,w28,w60],[w10,w6,w7,w5,w271,w28],[w10,w6,w7,w102,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_55 : LevelN true s16_T 6 s16_d_6_55 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 195 [63249484246107371,9228167809060155568,2418678801378611423,3103492332470210034,14991553733083975719,49833969353357830,2473523187036979387,49747060008381189,4470873420307170560,15614244259231763403,7711857665662062079,16672701108193131,2432179590724872,14646309362692989549,10082189647226641355,17920582373593625323,3312895678285022765,1994564624449657862,14257360876825469407,454810717]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_56 : List (List Nat) := [[w6,w309,w7,w102,w5,w27,w28],[w24,w6,w7,w5,w241,w28],[w273,w24,w6,w7,w5,w27,w28],[w24,w6,w7,w102,w5,w27,w28],[w24,w6,w7,w102,w27,w28],[w77,w24,w6,w7,w27,w28],[w326,w6,w7,w5,w27,w28],[w6,w7,w102,w5,w27,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_56 : LevelN true s16_T 6 s16_d_6_56 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 198 [15781243162085684230,3130765976702885675,3098776277024535671,3110711349636736887,2822370906849291767,802875346182999536,3129351092676420319,2672906139841662455,2751118965042180127,14852291162366087199,3310180364493750303,11291364773619310454,143991797842509711,17537825944492513297,8003323572998641862,2048998108454329852,66158763212644529,700792156720897004,1217882981270994961,7328192808505231041,1525402273003598303,9607604426284929569,30410838]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_57 : List (List Nat) := [[w35,w6,w7,w5,w128,w27,w28],[w129,w35,w6,w7,w5,w27,w28],[w35,w6,w7,w102,w128,w27,w28],[w129,w35,w6,w7,w102,w27,w28],[w35,w6,w7,w102,w231,w28],[w78,w6,w7,w5,w134,w27,w28],[w145,w78,w6,w7,w5,w27,w28],[w145,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_57 : LevelN true s16_T 6 s16_d_6_57 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 111 [8192341390323119169,13548827762471932401,13555057600170499855,3313465984203948529,3178745438516672134,2102161649161735709,2097998125499704031,6596701372856278460,18060295881867575994,2356143611630822957,1196738879533457585,3527991826049988097,200308520187406]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_58 : List (List Nat) := [[w78,w6,w7,w5,w228,w28],[w78,w6,w7,w102,w5,w27,w28],[w77,w78,w6,w7,w5,w27,w28],[w155,w6,w7,w5,w27,w28],[w80,w6,w7,w102,w5,w27,w28],[w77,w80,w6,w7,w5,w27,w28],[w6,w7,w5,w128,w27,w28,w60],[w129,w6,w7,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_58 : LevelN true s16_T 6 s16_d_6_58 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 165 [14468459972170337041,76732493262630392,14680604616035078443,12263021114236320529,12877669725174957600,15008261086067101180,3310722637849046519,16973576474876817590,12338090844100801092,7148408950465607182,17297871930376229087,17619155807864382477,17328805391038346797,796902968903614528,17764377813204741618,12822013168951019053,1202726031616831606,18042561337140621489,3166500397]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_59 : List (List Nat) := [[w6,w275,w7,w5,w27,w28,w60],[w173,w6,w7,w5,w27,w28,w60],[w6,w7,w81,w5,w291,w27,w28],[w156,w6,w7,w81,w5,w27,w28],[w156,w6,w7,w5,w27,w28],[w123,w78,w6,w5,w27,w28,w60],[w78,w6,w5,w134,w27,w28,w60],[w179,w78,w6,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_59 : LevelN true s16_T 6 s16_d_6_59 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 120 [16073541755396828656,1228090378578642048,18015540990060227339,13267433394189174573,2239482169635551778,828010142442017520,12228031793253294362,12294845716189810347,16135601207389178534,17460982520097780082,17614386520686733101,10115690791372513031,16106422438794411867,11664247680459499122,10893633247664856864]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_60 : List (List Nat) := [[w145,w78,w6,w5,w27,w28,w60],[w145,w6,w5,w27,w28,w60],[w78,w6,w5,w27,w228,w28,w60],[w78,w6,w5,w228,w28,w60],[w327,w78,w6,w5,w27,w28,w60],[w229,w78,w6,w5,w28,w60],[w80,w78,w6,w5,w27,w28],[w78,w6,w5,w27,w57,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_60 : LevelN true s16_T 6 s16_d_6_60 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 153 [16115900336670991890,2438468261171297138,1227067532773601551,17428853720797488048,3312053576208100858,3530666936646985447,13509592424507191542,17926793214884432654,12947867653602256685,1995853099833826802,16080955887911506609,3133515486830771441,13486991341766011901,16072850965857553166,8627690919182054514,877390460899622253,13487097586075450380,14644505094870739723,14352392015988902843,8655420568050072891,758575845043051]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_61 : List (List Nat) := [[w38,w78,w6,w5,w27,w28,w60],[w78,w6,w5,w27,w37,w28,w60],[w49,w78,w6,w5,w27,w28,w60],[w78,w6,w102,w5,w27,w28,w60],[w77,w78,w6,w5,w27,w28,w60],[w328,w78,w6,w5,w27,w28,w60],[w78,w6,w5,w112,w28],[w80,w6,w5,w288,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_61 : LevelN true s16_T 6 s16_d_6_61 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 144 [13216935893303474027,3312035449498728123,9430317914844684072,7735894618846133172,843992506430335835,3172258756787929823,17900263565779923920,15577384325173983277,10583450525542919664,8277372654333799920,3312579073940478734,3311433114491251513,1021115929149033305,17758501562465219295,14697266475524134701,13167318831518048187,4554827900451351484,12957383884032311262,13531925703451081660,18211355937549183163,13527884824111011885,3126545725629119420,1881928189963591661,43]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_62 : List (List Nat) := [[w80,w155,w6,w5,w27,w28,w60],[w155,w6,w5,w27,w28,w60],[w70,w80,w6,w5,w28,w60],[w135,w80,w6,w5,w28,w60],[w80,w6,w102,w5,w27,w28,w60],[w77,w80,w6,w5,w27,w28,w60],[w80,w6,w81,w5,w27,w28],[w6,w5,w128,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_62 : LevelN true s16_T 6 s16_d_6_62 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 239 [7607388500856648626,4263510210070954929,4268041544669933046,1666074608451611495,16077274197961891846,7751503527967470303,4281563404869623582,13556643277905275691,8591611544594657507,12951598124756581307,14496510797655814339,4340128034023785532,13313679674197355323,16081011770215968243,17487806191631580753,13732283416511764781,10583242532344062467,17330030446867351663,16080715944194742829,13902618352873841570,5882227964829534911,10583215553201078053,15966069566019808762,3311450704818983626,7822605415595827034,16136148935950333023,9849643769861275954,12682201675635488059,4274964443043180547,4255456345743630632,1258806604727443568,64676232507]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_63 : List (List Nat) := [[w129,w6,w5,w27,w28,w60],[w230,w6,w5,w27,w28,w60],[w230,w6,w5,w27,w28],[w6,w102,w5,w112,w28,w60],[w157,w6,w5,w27,w28,w60],[w260,w6,w5,w27,w28,w60],[w6,w275,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_63 : LevelN true s16_T 6 s16_d_6_63 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 268 [11736115006680473856,3310454151462127368,9430256364551165417,18140509894195359226,11322630788026697773,483767985486236427,15012186410851241728,5810452247828363273,11357236589799559168,11736216401722012640,707238439756238699,2460687184520284990,16140058830163861589,14745594025666283938,16622787362122758146,12881079821567817472,3152520295377272837,7771574646145552322,367069790099136270,17294631174583161275,9588591535191769901,14323849010740812120,8554226835197588006,2178373031607075088,6864532822751064799,16640018556891143,5925382252315841247,16730295236440031503,1438830639889]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_64 : List (List Nat) := [[w173,w6,w5,w27,w28,w60],[w6,w62,w5,w27,w28,w60],[w6,w62,w5,w27,w28],[w77,w6,w5,w112,w28,w60],[w6,w81,w5,w291,w27,w28,w60],[w6,w5,w291,w27,w28,w60],[w156,w6,w81,w5,w27,w28,w60],[w156,w6,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_64 : LevelN true s16_T 6 s16_d_6_64 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 251 [17358755332341562368,17501064215571528237,2162327754502174765,3310150480092934879,805563812678917913,1958489416836041984,3310289488678346555,16191217687137847337,12732749271727276304,180518996607839744,3111411008907521024,6175243553064858335,16153336563859022303,12685300980878418625,12686652442247290368,6610143796355167926,13274691887709991647,13264703281985226165,15322054501629500933,4286069988508652222,3115131101840139190,1153967601529106962,4287974476409270587,5961311455981334772,1614737139041171046,16072902434367154978,16073889267042450098,3665701595668371361,11736360125525319384,13613744760727460807,188]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_65 : List (List Nat) := [[w6,w81,w5,w112,w28],[w6,w329,w5,w27,w28,w60],[w163,w6,w5,w27,w28,w60],[w6,w5,w113,w28,w60],[w6,w146,w5,w28,w60],[w101,w6,w5,w128,w27,w28],[w101,w129,w6,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_65 : LevelN true s16_T 6 s16_d_6_65 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 268 [10028944292842905078,16094558624909341407,16923598173512756897,16337441927054233072,14036267286608403152,9633977966274264178,2572183354911579016,12842911279957293883,1585566645868761330,2520927705309205425,17393033018976137487,206921908258623744,2160844715305676282,16102466195422133142,3128081936605582162,17560587947991771921,7723094041304230701,3310905149831175979,13164042460516258299,16624964866963321110,12683176353118024688,14101830035077857475,8936188154243172291,4340169265924308027,14038533402442598203,18378920976796553027,4611761567404736752,3245921208334875392,845563053714691086,853747835521220284,383334548839861805,188]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_66 : List (List Nat) := [[w101,w157,w6,w5,w27,w28],[w101,w260,w6,w5,w27,w28],[w101,w6,w275,w5,w27,w28],[w101,w173,w6,w5,w27,w28],[w6,w330,w7,w5,w27,w28],[w254,w6,w7,w5,w27,w28],[w129,w6,w7,w5,w128,w27,w28],[w6,w7,w5,w128,w130,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_66 : LevelN true s16_T 6 s16_d_6_66 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 209 [2670190451160214539,16343777313936117426,17780809536397629120,6848735956882444589,4765847338470162615,292941977517681408,798531402666730530,368426406441140,2607219147492303908,12817452541234990879,2516104833674558672,16194308523497950164,4620951606355952161,12338090844099752756,11284895937125415694,12758891542015659957,11547521617155963552,290798118581120506,17779085768344465648,1458340808361253933,507915]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_67 : List (List Nat) := [[w6,w5,w128,w130,w27,w28],[w132,w6,w5,w128,w27,w28],[w6,w7,w102,w87,w128,w27,w28],[w138,w6,w7,w102,w5,w128,w28],[w191,w129,w6,w7,w102,w27,w28],[w129,w6,w7,w102,w5,w232,w28],[w129,w6,w7,w5,w130,w27,w28],[w129,w6,w5,w130,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_67 : LevelN true s16_T 6 s16_d_6_67 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 142 [17295319493506982367,234995337823988781,3172031752042635088,558547706212007185,1084225051880787774,23968382652772367,3438149632788590832,10511525710451987100,4634041486223269780,11758318618272147327,17362998202355019776,17943733054866644924,14042207118671449133,12406843517408642232,12957159437649502140,52967849467302208,3310955155943150113,18213365399708745900,528058409868333]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_68 : List (List Nat) := [[w129,w132,w6,w5,w27,w28],[w129,w6,w7,w5,w231,w28],[w129,w310,w6,w7,w5,w28],[w129,w6,w7,w299,w5,w27,w28],[w129,w6,w7,w5,w243,w28],[w129,w6,w7,w5,w232,w28],[w297,w6,w7,w102,w5,w27,w28],[w298,w6,w7,w102,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_68 : LevelN true s16_T 6 s16_d_6_68 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 168 [17450919691164630027,2214678132370366609,13575744963987133696,1139958616363221727,2445651607558991880,6158423955018215904,5769043910966042368,13529341712426099423,2513562181085170105,1881947538602199583,15195039622931603211,16184541234820988064,14395578131036626849,18089464410810989175,16069019792253256207,7061841921666959522,3312347747732815280,276443659770035485,14162502372638338548,7]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_69 : List (List Nat) := [[w6,w7,w5,w130,w231,w28],[w297,w6,w102,w5,w130,w27,w28],[w298,w6,w102,w5,w130,w27,w28],[w6,w5,w130,w231,w28],[w310,w6,w5,w130,w28],[w132,w6,w5,w231,w28],[w96,w6,w7,w102,w5,w28],[w157,w6,w7,w102,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_69 : LevelN true s16_T 6 s16_d_6_69 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 194 [5062559312806438444,3422178411176340976,12369981403557846821,441420022673140480,16104252340265213740,199882680568366034,18109220238413513439,17677242680582360365,16081796623124282669,631594822903137746,6548370670132161390,2864988781283886370,13559419478425196000,3244478356962157250,16081797169827405648,2238063473218946770,290432557467152450,2157501495756205555,6714286696314194855,16089961596466188511,2305925473844070754,14537928366102253842,1604090249462357657,24209]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_70 : List (List Nat) := [[w262,w6,w7,w27,w28],[w157,w6,w7,w5,w293,w28],[w294,w157,w6,w7,w5,w28],[w173,w6,w7,w255,w5,w27,w28],[w173,w6,w7,w5,w300,w28],[w295,w173,w6,w7,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_70 : LevelN true s16_T 6 s16_d_6_70 := levelStep_fast (nl := 566) (nx := s16_x_5) (decHints s16_P 137 [1268992558006805797,2310311923456073884,7812689842839557826,1953192712459063451,18276415545334107756,1976142470783241261,15522901253315833452,7803516445329307060,7848135852618898284,15194875886378210015,15195089069553874889,16184543791134068137,3014726885704225,6579046330579033805,6582857547991663151,55291600640]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_6 : List (List Nat) := ((((((s16_d_6_0 ++ s16_d_6_1) ++ (s16_d_6_2 ++ s16_d_6_3)) ++ ((s16_d_6_4 ++ s16_d_6_5) ++ (s16_d_6_6 ++ s16_d_6_7))) ++ (((s16_d_6_8 ++ s16_d_6_9) ++ (s16_d_6_10 ++ s16_d_6_11)) ++ ((s16_d_6_12 ++ s16_d_6_13) ++ (s16_d_6_14 ++ (s16_d_6_15 ++ s16_d_6_16))))) ++ ((((s16_d_6_17 ++ s16_d_6_18) ++ (s16_d_6_19 ++ s16_d_6_20)) ++ ((s16_d_6_21 ++ s16_d_6_22) ++ (s16_d_6_23 ++ (s16_d_6_24 ++ s16_d_6_25)))) ++ (((s16_d_6_26 ++ s16_d_6_27) ++ (s16_d_6_28 ++ s16_d_6_29)) ++ ((s16_d_6_30 ++ s16_d_6_31) ++ (s16_d_6_32 ++ (s16_d_6_33 ++ s16_d_6_34)))))) ++ (((((s16_d_6_35 ++ s16_d_6_36) ++ (s16_d_6_37 ++ s16_d_6_38)) ++ ((s16_d_6_39 ++ s16_d_6_40) ++ (s16_d_6_41 ++ (s16_d_6_42 ++ s16_d_6_43)))) ++ (((s16_d_6_44 ++ s16_d_6_45) ++ (s16_d_6_46 ++ s16_d_6_47)) ++ ((s16_d_6_48 ++ s16_d_6_49) ++ (s16_d_6_50 ++ (s16_d_6_51 ++ s16_d_6_52))))) ++ ((((s16_d_6_53 ++ s16_d_6_54) ++ (s16_d_6_55 ++ s16_d_6_56)) ++ ((s16_d_6_57 ++ s16_d_6_58) ++ (s16_d_6_59 ++ (s16_d_6_60 ++ s16_d_6_61)))) ++ (((s16_d_6_62 ++ s16_d_6_63) ++ (s16_d_6_64 ++ s16_d_6_65)) ++ ((s16_d_6_66 ++ s16_d_6_67) ++ (s16_d_6_68 ++ (s16_d_6_69 ++ s16_d_6_70)))))))
set_option maxRecDepth 16384 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 s16_l_6_1) (LevelN_append s16_l_6_2 s16_l_6_3)) (LevelN_append (LevelN_append s16_l_6_4 s16_l_6_5) (LevelN_append s16_l_6_6 s16_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_8 s16_l_6_9) (LevelN_append s16_l_6_10 s16_l_6_11)) (LevelN_append (LevelN_append s16_l_6_12 s16_l_6_13) (LevelN_append s16_l_6_14 (LevelN_append s16_l_6_15 s16_l_6_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_17 s16_l_6_18) (LevelN_append s16_l_6_19 s16_l_6_20)) (LevelN_append (LevelN_append s16_l_6_21 s16_l_6_22) (LevelN_append s16_l_6_23 (LevelN_append s16_l_6_24 s16_l_6_25)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_26 s16_l_6_27) (LevelN_append s16_l_6_28 s16_l_6_29)) (LevelN_append (LevelN_append s16_l_6_30 s16_l_6_31) (LevelN_append s16_l_6_32 (LevelN_append s16_l_6_33 s16_l_6_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_35 s16_l_6_36) (LevelN_append s16_l_6_37 s16_l_6_38)) (LevelN_append (LevelN_append s16_l_6_39 s16_l_6_40) (LevelN_append s16_l_6_41 (LevelN_append s16_l_6_42 s16_l_6_43)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_44 s16_l_6_45) (LevelN_append s16_l_6_46 s16_l_6_47)) (LevelN_append (LevelN_append s16_l_6_48 s16_l_6_49) (LevelN_append s16_l_6_50 (LevelN_append s16_l_6_51 s16_l_6_52))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_53 s16_l_6_54) (LevelN_append s16_l_6_55 s16_l_6_56)) (LevelN_append (LevelN_append s16_l_6_57 s16_l_6_58) (LevelN_append s16_l_6_59 (LevelN_append s16_l_6_60 s16_l_6_61)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_62 s16_l_6_63) (LevelN_append s16_l_6_64 s16_l_6_65)) (LevelN_append (LevelN_append s16_l_6_66 s16_l_6_67) (LevelN_append s16_l_6_68 (LevelN_append s16_l_6_69 s16_l_6_70)))))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 562 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w15,w6,w7,w8,w5,w27,w28],[w16,w6,w7,w8,w5,w27,w28],[w6,w7,w8,w5,w57,w28],[w245,w6,w7,w8,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 243 [6967826878728735606,1254103736611456119,5058684684976305727,1984833333325510835,284664474265506587,13253261971781805123,4939194540259063666,4031025404292903991,15507990510231319415,17519538227990462174,12819413047176348231,4702733570722162610,3349318226515032955,9163433788988685099,13382361304374389573,1347703954975734455,5697480084444694143,13480031800958129203,17599896984879041291,13494042029679932995,1494011706260370379,2458116266673814337,562853579955]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w6,w7,w1,w5,w27,w28],[w6,w7,w331,w5,w27,w28],[w194,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 231 [4542740643248311275,12913015522186750836,3589241134369994940,10019360780581595960,16972813464450624395,10082183578081029067,10064291293532400523,12694787428496165803,4897815500264958140,12762278564753879455,3613306429987553292,13474965661529387744,1309615108657971648,12704654666354111456,15932856538233875209,795818755313307827,1276912378918212273,15758564835425908763,9301357498234247605,7490433085300817757,1107097240508364243,3103285607196089621,6715813908957827528,13176242456]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w6,w7,w8,w102,w5,w27,w28],[w77,w6,w7,w8,w5,w27,w28],[w6,w7,w302,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 228 [7247967872299318572,13263303402471026847,14449818285374619826,19227607241588866,15780854459257143144,7454236062598105216,816546006419183773,5190399329576233752,5121056737007255595,1063123019768186484,11351843837355226943,9374792653081184273,1587659996984476082,17009511037548620824,17739908390063521547,18068684006999015349,9412256780323946341,859109092804551928,3110839637794106155,3164919674490850796,11217493664841198620,476164037768033887,14294255869938495976,6893997257322891370,6]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w6,w7,w5,w27,w28,w200],[w6,w7,w332,w5,w27,w28],[w30,w15,w6,w7,w5,w27,w28],[w30,w6,w7,w5,w22,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 279 [4392310363132101020,14946586037271196879,9804666302269290432,13951034589344477199,1225244613792463897,1202789923456927787,8947263433054296107,1006696458877726927,1983855089039571004,12797959161129715144,1093014728203016986,3099526243086619,12684421365145555493,17294016130423204608,123251041151034032,698246004643398912,1977283305568514510,10055199581764759735,14577507639747789242,5330726274112196852,12734122745068747354,8614131703184257840,11979215141741588762,17928655194188319651,15366038395155455761,6620559850165964080,17600383075923849947,17523799791440716561,8939072635753336705,785]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w16,w30,w6,w7,w5,w27,w28],[w30,w25,w6,w7,w5,w27,w28],[w30,w6,w7,w5,w57,w28],[w30,w245,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 261 [12799424419722917746,795860787775900584,14920885054584891187,17672021700388534137,3048077260393785285,8641694627528341303,17068910735246989303,3763532445483681004,12913339447643914452,17371354870093754640,7053590516050750636,12876549427168181005,17366195140995787537,16695601277753799020,7961010756050461600,3625132147229817643,1319401794641536243,12878624482728608049,11466916389945281280,9947251716275612850,12799424823442981087,12063546885257542418,4373900667676413883,4304521754815744955,805503218449]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w30,w248,w6,w7,w5,w27,w28],[w30,w6,w7,w102,w5,w27,w28],[w77,w30,w6,w7,w5,w27,w28],[w15,w6,w7,w97,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 267 [2487187321436188687,9801754104123569743,3508501002585157904,5408747523256235327,15481179876109401652,15856600892677325779,13137583438586981249,612526922831757453,17978197791965628477,805030714868968537,17539006156687720721,1180251641672287012,11723292595436671984,795902462774000179,10092497438904629009,9634676363582013853,1083257285217210368,8427712152450604428,7026013272752853405,1075000329074609133,10055247109974353419,13311105360981298123,10053431188191621560,5566080703015729803,10039597652234816588,14481035]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w208,w15,w6,w7,w5,w27,w28],[w25,w15,w6,w7,w5,w27,w28],[w25,w15,w6,w7,w27,w28],[w25,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 256 [7677415393489316843,15615326875547917151,12590557844155115700,10064620103136752305,9156285045927362255,10043283057456876458,16948992693487072782,1969086732343987277,14286336852928949262,1959940247791816922,14282114775631934300,4846774848165469285,5707242996215628867,1095558018686475321,3766192623370084263,3895036727004508996,3762429779993666806,14029886227346037572,12342876307794899134,4850025175211592116,3765928597000401971,4966359796814725955,13893849815224020140,12414948306392368202,4]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w15,w6,w7,w5,w99,w28],[w61,w15,w6,w7,w5,w28],[w304,w15,w6,w7,w5,w27,w28],[w304,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 259 [17076077444752674331,17341586353652206475,12747999700832018393,14065601571169286712,10032395490933117172,1102340194330643227,8043300377363976441,13122093993286323227,10037557050521667569,5589240593214148491,10037902679462480779,10037832309648608651,17761266643516489146,1007927667757550960,1945520816423566046,12517491125986757579,14659492150235952859,13600412978725505931,17356832753104939192,4248775427384576675,5522784643697077162,9016868958298753295,17859587317343878566,12259537103228983971,3112919283701082,12704655307710667819,11212556431888396297,3316094804947357696,359730665922366543]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w15,w6,w7,w5,w27,w28,w63],[w6,w7,w5,w27,w28,w63],[w191,w15,w6,w7,w5,w27,w28],[w191,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 290 [10207966693097049429,16083186465947975071,11866803452908199136,9203657085756462465,8026288899692105214,7977822593655705072,16097465024979858223,12905969574496657921,5498134615231045105,12246787599788772778,2159708221935398797,1569601302325753200,15099752413936294675,1736165152187224344,3672917153957458187,6346005090588480303,374110009238048648,1923489546611267800,6530406961227444123,5522784781410739947,12269769711027538191,16354311505826672922,6521681674822885290,17302255954916409823,798643993094321711,12768822600137380529,10241092208953942777,11938513822907734939,12155182384613306278,17429477985628583185,17739645884611760482,1288583995589533538,1583]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w111,w15,w6,w7,w5,w27,w28],[w111,w6,w7,w5,w27,w28],[w15,w6,w7,w22,w27,w28],[w15,w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 287 [12638767015431522037,13959218428431480153,1090621308746354005,1106934709855702260,17586554405719697908,2476418903904881178,12318869618801835167,2630108579207509,126857256525103107,360289825616235294,1080874564957417627,16164022973551830004,17339172965045050866,16071959345717649984,18018369043632622609,2158298573007092345,6535842847269274593,4846791515473990131,4848247264830223156,18045808211431539508,4955169346350604113,1964487753957776883,16945816935402826510,12650876952198198139,645544883304001708,1959557039260614320,10353299704142050062,10447995168259566386,18397182010718153548,2183149919505738678,17415524332283989787,21551479249638173]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w58,w15,w6,w7,w5,w28],[w15,w245,w6,w7,w5,w27,w28],[w15,w6,w7,w5,w27,w28,w119],[w121,w15,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 299 [10030393721140251531,13032490281723301771,13031364364701325496,4020340676800011176,8078891418049116723,10073304549418830586,3736764414694771595,14667040890152020730,13311714923920477067,10600908058432577016,13306549934245113819,12444356967276879873,9231804881873641472,13447958953269526698,17723249710597843134,4086130784316213837,18211057928599551155,1856417534005892074,1096361539901082049,17524723534206603520,13722210718266373092,17541361239484459838,5569911897516612406,1953178823551957580,13959662110733148320,10445195872000450997,15066188523003763276,17442336753047368501,6026130695737417777,12261317376752199791,17491756072468173626,59]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w248,w15,w6,w7,w5,w27,w28],[w35,w15,w6,w7,w5,w27,w28],[w15,w6,w7,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 243 [17743816623206140147,1964047950777365323,1090613612164959571,8138004746854267019,2469035883409770195,10684039369606503988,3112281509311777561,3981708970926271243,7268456549087485862,16093812111247478604,12766321807119968321,12862152335515758776,1971604003080337592,10082182889275127323,831887595803293198,795882776332801547,1587370094851682518,1628322479894103576,13143960637537983019,13792990692996650744,10045478580558117429,10055389579219565820,16097672626632939701,13309497845626289729,1062490037872284872]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w15,w6,w5,w27,w28,w60],[w101,w15,w6,w5,w27,w28],[w307,w15,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 236 [18430853609446925653,9106150267479091987,16109077757835630095,7787250467684772097,8021050998286673855,14659212988812514650,6719113312734148799,5899546346480816607,3888166818506548723,17682668283490989397,5899587953675242395,1048112886557753289,10055143699321129963,16972813464456891371,10055216266037922699,5552329191769595455,15191981653978205373,2159501242913249460,9175331220782864624,13030254642117596667,15124429869753986904,14185584420938616660,5814981218932147412,4578852624114100672,13030255971557645150,7425697674209406654,5766041380811485184,11006434562598827554,30]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w15,w6,w7,w102,w5,w27,w28],[w15,w6,w7,w102,w27,w28],[w253,w15,w6,w7,w5,w27,w28],[w77,w15,w6,w7,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 312 [15345276902433111330,13114489654013343834,24101423551619581,2683440981350413626,6263226279299867941,6258980685166328511,13030405282331970846,13065432667611312568,11369452079968246929,15868862250998511350,12621048968794147577,15881623583080416901,7052397451559706105,11368094132003544563,3166522666397769135,11086908730535311001,17985627579110877660,2159841716571244061,6136331645026158998,16958906186911580977,15331595494595357541,7579296020713025972,3414280528470630901,6873146506431960577,5886685634781978096,14092709481404128348,5519544664767356053,1084835294857499849,18004160926600191226,2314279832751290823,17928676159425903352,15491741784982805408,18004153103699408633,3358930918008471403]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_14 : List (List Nat) := [[w6,w7,w5,w22,w57,w28],[w58,w6,w7,w5,w22,w28],[w121,w6,w7,w5,w22,w27,w28],[w6,w7,w5,w22,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_14 : LevelN true s16_T 7 s16_d_7_14 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 285 [12978003804338471199,1293153362354746177,13236689704270633762,17445567560875635377,12804337780820824024,11187471555563206849,17445572945013066418,1953227548234282525,5310928908688045108,3761829727066240171,3693870179491361588,5133458942448645195,18284580353740076092,13020880366801516301,5418981669060588725,17879028777355473375,17525509413615509377,6589034652774385437,2612719145935127771,17294402262266138973,4287976317854486560,18307089557286639983,13052242010830034717,1203036330327269616,17442992983945622197,5932773578259697425,5865689957769374578,3103674063812251777,5601931870470286101,5050190511862875]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_15 : List (List Nat) := [[w6,w5,w22,w27,w28,w60],[w101,w6,w5,w22,w27,w28],[w6,w7,w5,w73,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_15 : LevelN true s16_T 7 s16_d_7_15 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 216 [6579542811319052021,12888162711733484347,6134949561697366611,2826894032723227276,10889123710949342059,2158634513179431506,2716711066218443447,2158268430005952347,18306925854131621847,1296491201551200785,18307098334682214923,17680586645962703889,17601489309811421725,12634605024556565589,2509680558618846251,2674929281419838141,4764233600635714095,16090813706451039522,370037271076798833,16143998045623857163,13033583476453350901,698585825365790465,16184700113057921712,6]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_16 : List (List Nat) := [[w139,w6,w7,w5,w27,w28],[w15,w6,w7,w5,w27,w28],[w6,w141,w5,w27,w28],[w6,w7,w5,w27,w28,w312]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_16 : LevelN true s16_T 7 s16_d_7_16 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 307 [1347151402473041361,2428033029447397931,1957291961026255632,16076499517344685083,2391730749581672289,6346154280500734403,2457595083556024799,12887914391511638450,858813736493478321,12370140182533690163,8001378780336466764,2011855091610782340,5517178669722821043,10082306033209477965,13708829633479920875,4563503102918441150,5498134615230730687,8485258567231417116,6877523785590890267,8629661231762601352,1977837258216161973,13212465444704704283,15803735394637060977,5924518285251952411,2493871047557916689,802293092514995633,12876366725802382001,14202983349825444641,14202995392856084517,12869909710255558949,1776426]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_17 : List (List Nat) := [[w6,w7,w5,w195,w27,w28],[w16,w25,w6,w7,w27,w28],[w16,w6,w7,w5,w57,w28],[w16,w58,w6,w7,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_17 : LevelN true s16_T 7 s16_d_7_17 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 257 [7209693246882463967,17645370453449003557,2472573081061705757,792827168767871749,16148604299046403296,3810215754971417009,6636957591272289116,1964486111332866908,4846350062050417500,3761425782330750019,3761687956788884533,8655345096528687940,12804917045042737199,2157982548313149681,12804432459239437031,17438556910834006209,2427923586718216955,2822123605091097371,17445567805756502450,3135032532884494365,3207089747035026060,17859994211079822114,2159435852520733386,17635451497157486583,8395236697291044893,3690064076278231479,15572871261249031131,6578452733197858679,219]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_18 : List (List Nat) := [[w16,w6,w7,w5,w27,w28,w119],[w121,w16,w6,w7,w5,w27,w28],[w16,w6,w7,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_18 : LevelN true s16_T 7 s16_d_7_18 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 225 [4900191019487042613,3819351555255054387,2459847081462153695,2158162467028940629,15129792332417872632,2344720845577593146,6494668582921531936,12474720081503359455,17715498585734919031,2376226943114621776,11926058522700808991,6148316543452882227,8266113811789951627,8578912365367855883,12763959258410651911,6335981322814614866,11792561403731647989,8224267201821352563,13052877104925726039,511569641073]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_19 : List (List Nat) := [[w16,w6,w5,w27,w28,w60],[w101,w16,w6,w5,w27,w28],[w16,w6,w7,w102,w27,w28],[w25,w6,w7,w34,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_19 : LevelN true s16_T 7 s16_d_7_19 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 300 [13165583508370767701,5931806274690181926,17677387321438458370,16092809888633141533,17837817070789023617,16056900434049292317,17924696911280414206,10511213660446266637,9880324906747766055,803742558025467788,8217785879186240887,17665568916622176830,8587558353385542368,5932650636716981693,8626678034894167541,2460410667844392231,13800527840893105957,12849247290627585326,9154111734165086801,16076684304021848569,2689467143001586817,15788243546710078802,18239386841440712018,1953196489445640205,3104175055558259122,1417564798203924204,3689632184093187569,12740918861987332918,10511231845866958529,92]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_20 : List (List Nat) := [[w333,w6,w7,w5,w27,w28],[w25,w6,w7,w5,w27,w28,w239],[w6,w7,w5,w27,w28,w239],[w334,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_20 : LevelN true s16_T 7 s16_d_7_20 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 253 [12817275510506324736,773123841706688688,3761684367929966763,5919170284254147107,11093381904830844896,3688539711102730723,16129956475089208117,1973053717132267153,11093229670001984684,11664098704955224915,4454371263375290704,1734188332857694659,1092985687685247256,17895071923226104631,11205819334600536371,4842551689105578673,15344661892874547467,1852293684102119999,3765928769093714819,1230682376080474435,4702691587417905176]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_21 : List (List Nat) := [[w25,w6,w202,w7,w5,w27,w28],[w6,w202,w7,w5,w27,w28],[w25,w6,w7,w5,w57,w28],[w25,w58,w6,w7,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_21 : LevelN true s16_T 7 s16_d_7_21 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 278 [9286206454362559266,3769517492374140212,6828656817870222387,12805156424190139894,533558087429201,4237663502480760067,4187770273302484213,16148829643030266624,12704654664776331441,2472476861325683465,4733762793088548357,1095355388649452411,3479510834906176329,4850041173614498271,3689603894972003308,18357163306405196596,2161379500429695517,16107719997352173418,12258221059206134177,11188124762501144347,14083938326351137460,16083278628840553539,14137718017759592609,12408600268088061002,11664109399781356596,15762839272933245772,11664055912298585584,944794107326]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_22 : List (List Nat) := [[w25,w245,w6,w7,w5,w27,w28],[w121,w25,w6,w7,w5,w27,w28],[w35,w25,w6,w7,w5,w27,w28],[w25,w6,w7,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_22 : LevelN true s16_T 7 s16_d_7_22 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 272 [4373994359850393427,6828389648800156858,12805156424188108278,14141543370715278417,2160253628411165386,7981316652182877386,17596754266576088774,6706243794897841264,3675236504562700195,17529227135151977299,15038280098130107165,3775717710201491632,1953237455409897316,985177001087003884,1588393097805110773,12805857312848793899,1971480839607883121,12807887415311442399,12951806439433530813,796340072716787888,4616479250977437195,12817075399727715894,6233508920714047702,2159048439895597535,17354072854913901707,15050679067668975376,15049554092699749712,16281204206656]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_23 : List (List Nat) := [[w25,w6,w5,w27,w28,w60],[w101,w25,w6,w5,w27,w28],[w307,w25,w6,w7,w5,w27,w28],[w25,w6,w7,w102,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_23 : LevelN true s16_T 7 s16_d_7_23 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 276 [1113442713450468667,16069889361215289009,11177357788923530641,5722581849519403702,1221519451450856378,6746919161558442463,16121512223598305083,17356224111287975089,961050258695065360,18352695203723268367,1012741597245148432,17009322555671105716,940667438002605380,17675308080028206316,3263936052015628256,9551732246742647508,9808265308198895365,16088279831877121093,5386839157361099441,13857772825668224172,5696297897298252617,14900938142522219355,8072574104488686126,13896316105001402640,305550145876782174,4563835630281553248,5882228149012401599,2158662511356039173,11664228605509133356,5824821436018421454,985255002324985189,458559003]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_24 : List (List Nat) := [[w253,w25,w6,w7,w5,w27,w28],[w245,w6,w7,w5,w57,w28],[w6,w7,w5,w57,w28,w119],[w121,w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_24 : LevelN true s16_T 7 s16_d_7_24 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 266 [3757695373126476609,4948424564383962404,10588271889151105964,5873081362822864726,18022837956458653264,12744342917035963733,13236607397343178759,25928614488506375,12374268553261227504,2502644608366478114,17528364922013467103,16154696650650301668,17366742193974024642,13005006611665751069,3463552887809997634,3754678010389381599,4625200170636620211,278408097788768411,17400522137417527552,13969914332138561366,18289348846183783934,3643309919713697053,1156812810284556090,62377604289397507,4403941186716372433,809313804226000]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_25 : List (List Nat) := [[w248,w6,w7,w5,w57,w28],[w6,w7,w5,w13,w57,w28],[w35,w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_25 : LevelN true s16_T 7 s16_d_7_25 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 191 [347304022068888320,16068845325891894046,698246004643399121,3738040751335097088,647962894849454320,15122853469269728891,3110618117896532663,12831080208045830835,12891468960502035431,10099537564281583538,1957688296583847714,2500063127567252146,3110599832392946143,12877969269067557651,13452722313097843175,16073379857314607794,8875323258894491345,8600219362323611406,16696763424523951607,12877963637673145008,16276005883394240743,12759400461622161680,1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_26 : List (List Nat) := [[w6,w7,w5,w57,w28,w60],[w6,w5,w57,w28,w60],[w101,w6,w5,w57,w28],[w307,w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_26 : LevelN true s16_T 7 s16_d_7_26 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 175 [5727306777811947131,7740031867052611839,12767174921815131831,16695601277805734674,13164276482641998512,1225514219281778151,3110600520090120880,13165395959330269979,17359048582701835962,13232103093341015990,15122960133948924150,7934764967866261250,640038354824470123,7759172136223760863,3344993776427982654,10334489538897968763,3281468244545721843,275246913856482749,1072384331368898093,18311055543554285101,17293852256029356155,8863272129055952669,16172595715294662478,65214295860242354,158]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_27 : List (List Nat) := [[w6,w7,w102,w5,w57,w28],[w6,w7,w5,w57,w28,w252],[w253,w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_27 : LevelN true s16_T 7 s16_d_7_27 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 204 [17307333631487262525,16078654367867084573,12961397045102247041,8865248107914341127,18239000891266055424,12330307191050396127,9080367213789753515,9286160026550460443,1225469144509587893,1953191913110499760,121878781334004147,8867831886479498737,12691153382224372402,3075988835449025025,2697394205519163419,1347274572719661843,770345269786554923,1266340190756074155,15058807758763981103,1308628848351441199,16073576803604692239,144144938808842465,1081093639807965984,13]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_28 : List (List Nat) := [[w77,w6,w7,w5,w57,w28],[w58,w245,w6,w7,w5,w28],[w58,w6,w7,w5,w28,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_28 : LevelN true s16_T 7 s16_d_7_28 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 210 [17428682098123682272,2157980718537317879,475022169858207,5707463769912422571,12804333188647993591,1955039543061917441,12889331846084682207,512233622600635,12734978855022571211,13187419039573085371,13478695203020676603,12743862879795002315,16986648917286188221,11664099510810815665,3512559198231458620,12943110435486667,3761420805909560267,12984796042116674612,4846792026935831369,3693870061293876035,13907923850713828603,4339011277017579760,17523556662147941087,12913003550550999085,56209143160637]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_29 : List (List Nat) := [[w121,w58,w6,w7,w5,w28],[w58,w248,w6,w7,w5,w28],[w58,w6,w5,w28,w60],[w58,w6,w7,w102,w5,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_29 : LevelN true s16_T 7 s16_d_7_29 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 285 [7790650246772421407,11799650229106449914,15816692437447302460,2178056529006951866,1107077323566341597,3599254753577480690,15723705804684050959,16077353629784449957,17349502687544466178,15000910662998016045,5383097939094604812,3797717783723815067,3706518856252195636,3492316369092009788,12898330083037600587,4950857813159261243,5435194036706296579,7884977411707661643,17730514394083445504,6986788871650473824,17825517871398084855,18284441992414027616,16068894037823707165,3310447953305268482,5849599852915997745,17875595548182319839,13653245970324689197,12691704166387220487,1360000423382950393,15790166317618281916,2445491971204194123,18180763151837675739,1086176618381300013,2158548817601043955,3310711833117188072,16069456945379475664,5457302849974944034,5849598398212885292,85324498717387964,5418443869362335707,3674350303]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_30 : List (List Nat) := [[w58,w6,w7,w5,w28,w252],[w253,w58,w6,w7,w5,w28],[w77,w58,w6,w7,w5,w28],[w121,w245,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_30 : LevelN true s16_T 7 s16_d_7_30 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 294 [3417179844888170011,12983837435744859572,18281722445919109885,7785611517492960066,5407710772507401179,6580372573213876187,14277219901444568499,7002517732276487606,7799209220363460460,5418443869361786295,17635458627443317723,1014141944573451026,3513735194396440095,881662574807146315,12835015043803728700,1366313685449817524,2239121027799119391,13123228687473507766,17604816186229722612,14177228132398633757,885884511667400896,5422880164136553547,18281445371184078667,14046941598406705709,16130539532091169627,11686264673073039650,990147292784546752,17707079902802616283,14048334432505125826,13608147291488371440,3310387461294380797,6618985013612568368,11370886668645080539,2512968235945286400,733529435792903352,5833797625375294395,224898565716070480,11736470970831035696,50611957472752]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_31 : List (List Nat) := [[w121,w245,w7,w5,w27,w28],[w121,w6,w7,w5,w27,w28],[w245,w6,w7,w257,w5,w27,w28],[w245,w6,w257,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_31 : LevelN true s16_T 7 s16_d_7_31 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 186 [9430627929471782352,9214384791215923328,6345766673520331536,13677602575296344347,11212610612983696058,2374421361127183153,3472557002193833424,9295711247357777360,1225558541825233137,849785859805811680,12682332461045141584,12739452905255055371,2474130213835038859,360288776301870597,16081804663299376384,370046937065327906,3318628316808863534,1340101157]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_32 : List (List Nat) := [[w6,w257,w5,w27,w28],[w263,w245,w6,w5,w27,w28],[w306,w6,w7,w5,w27,w28],[w245,w6,w7,w5,w268,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_32 : LevelN true s16_T 7 s16_d_7_32 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 207 [2158720380803164956,2160514287220603659,842935277030244575,842186028292443056,14635585756237990832,18005597068348607419,3310955310277984336,3316094771225878770,1956918354311508155,2500952587517252149,12324857510840238091,1081093648824666546,1104827723365283427,17230194995236036355,17294683839482758480,2306703949114462256,2512760161867670016,17450880872529145339,43628642865098752,13487721381466094512,22483166685225008]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_33 : List (List Nat) := [[w322,w245,w6,w7,w5,w28],[w248,w245,w6,w7,w5,w27],[w248,w6,w7,w5,w27,w28],[w245,w6,w7,w5,w27,w28,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_33 : LevelN true s16_T 7 s16_d_7_33 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 194 [3602000896257077248,536457023953023456,13527880896102849280,14640647199720123579,4458616410790214434,5993732699027946976,2029716104363771170,5764637209859764704,3458934984036518320,229124127215203380,1153209568177826575,3458852818364514312,13921434795407110144,2157280160005828889,17452256732507538431,633666900046246018,374416983140290645,878]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_34 : List (List Nat) := [[w245,w6,w7,w5,w27,w119],[w245,w7,w5,w27,w28,w119],[w35,w245,w6,w7,w5,w27,w28],[w245,w6,w7,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_34 : LevelN true s16_T 7 s16_d_7_34 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 227 [16105700071654818691,3967390002979340338,3761691180882277087,6354297613204866100,3459666401923663919,17871688514516763699,135528007138571053,9223802909350856030,3719978975817313781,13599657015984828970,13480031594799453451,9204046271847140107,2160523226012957618,13487351570376473468,795730866488456635,361696103971695376,13174946460216649392,11798023686324992139,16193550851842911155,4470873419686421841,203]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_35 : List (List Nat) := [[w245,w6,w5,w27,w28,w60],[w101,w245,w6,w5,w27,w28],[w121,w6,w7,w5,w27,w119],[w248,w7,w5,w27,w28,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_35 : LevelN true s16_T 7 s16_d_7_35 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 193 [7718612309001635840,16081797980881334379,17501078473566714162,3310955117769916461,2667641760773015731,843264752862158885,13532115989728981179,842983177175413451,13620292669527101184,854505264817974528,3665661484598437120,3753776875588283907,3761653788169803828,1855936265439163460,4914329081098605635,3008601372221367347,4770259789845880850,3661874]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_36 : List (List Nat) := [[w6,w5,w27,w28,w119,w60],[w101,w6,w5,w27,w28,w119],[w6,w7,w102,w5,w27,w28,w119],[w77,w6,w7,w5,w27,w28,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_36 : LevelN true s16_T 7 s16_d_7_36 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 269 [10096490076823597407,1162823637878567856,272932580896264,16109150325511880719,9608452968875524162,521043189008843487,1729672532118761835,1346869927159591304,1081132195500831019,1157144664360357648,68692092040379136,17313056218365759668,230491722298203165,9228174360310898817,6360565102739145439,3245921181852950405,3311280769760824276,9223938143694876772,76562227083088352,844429363348432,1535115666653199,4648524421699755909,1124774560995225072,6876878081178337536,581245861270400496,630777455376806623,13052885561709527120,536065]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_37 : List (List Nat) := [[w6,w7,w87,w5,w27,w28,w119],[w6,w7,w87,w5,w27,w28],[w6,w7,w87,w27,w28,w119],[w6,w7,w87,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_37 : LevelN true s16_T 7 s16_d_7_37 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 280 [13971101948670313283,4591562327551220761,68522596243817603,9302242493157671184,2178408371201520451,249162028151995192,17430047790405465846,12935274926049569821,13813305368696815807,13813454543993682015,3833739758996217743,12370196503142857523,404087927186897587,18157139581822063080,18132668532230800885,4847073055094292403,13951082109668438836,5742397491518915353,1262994937389519683,3765364826868735800,8014225577105175604,4305968129944706867,18102276095315291635,3312674582258487224,3311266696523676436,17907543520680326116,273602552877]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_38 : List (List Nat) := [[w152,w6,w7,w5,w27,w28,w119],[w152,w6,w7,w27,w28,w119],[w152,w6,w7,w27,w28],[w245,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_38 : LevelN true s16_T 7 s16_d_7_38 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 245 [70303976433397827,4417808038156567364,11248234996461417524,1248416529892111697,12917198129533416277,1856402458730150085,3823929111130119192,3766157394430345951,4914329017161823044,1388040105016525073,1275701886149989432,1971593354520238904,17434871575222800159,16082843285174563715,18280587790792218114,6065784782353987825,796521415010532789,194278015679232,773123841706688539,13527880897371242667,16154617669673462971,5489164430514]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_39 : List (List Nat) := [[w121,w6,w7,w5,w315,w27,w28],[w121,w6,w7,w154,w5,w27,w28],[w6,w7,w154,w5,w27,w28],[w121,w6,w7,w5,w324,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_39 : LevelN true s16_T 7 s16_d_7_39 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 269 [17691576541975275554,15806377682797091635,3314018065145571928,6131036665384632960,5769394861088240097,9804817258148041205,373227089767138581,3497068397867272207,9624242975888353850,9804641852720304863,1225278307273150225,3310626236622473503,2158736597127737141,1151828555951371785,10517462424970306040,10516670439696283659,9293195019412905861,17951142703468247583,9293663950652921133,9801411284040159147,11671095480957207864,18023266045516077141,1087645788736061568,15011306256094431253,11750352336250024445,3530877027837031331,1156820104874934320,1215128423783469277,11777]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_40 : List (List Nat) := [[w121,w6,w7,w5,w325,w28],[w6,w7,w5,w27,w28,w119],[w121,w248,w6,w7,w5,w27,w28],[w121,w248,w6,w7,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_40 : LevelN true s16_T 7 s16_d_7_40 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 278 [9327372744732556170,1071035573576867256,1127537173341372843,2376455695201931175,15086362827538604831,5832584903997394709,1261587552823877873,4846789383708287224,11253935886908523268,4248581917841857,3459656289492877489,4734448638429954320,12324579896314764083,3665657683306547636,369958241673736193,36310340789405742,1268957386291613533,793441689120481875,17331631333847532544,5971547569996723501,6524178742908215096,3778787281627065850,4836306361315767043,11592041153436009283,52790248572242]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_41 : List (List Nat) := [[w121,w248,w7,w5,w27,w28],[w121,w6,w5,w27,w28,w60],[w121,w101,w6,w5,w27,w28],[w121,w6,w7,w102,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_41 : LevelN true s16_T 7 s16_d_7_41 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 248 [16164020364281507968,16146013518953459842,1464478591530569855,17837965835805046791,12766318120316469600,17353198060470391792,1156302364667292957,3425006792534581000,581409851453927437,1004304095034495256,1103647441041567508,49910068253100821,15084013071487041792,5832741153393530891,5833585453982399933,17388667606404124913,9587901987330264912,16069423098271979407,17330133188756833233,1225558541825242413,10677454740629214432,2445598497674700881,15000910172024090632,1175703787114856576,14987997154577870977,809584207790093]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_42 : List (List Nat) := [[w121,w77,w6,w7,w5,w27,w28],[w248,w6,w7,w308,w5,w27,w28],[w248,w6,w308,w5,w27,w28],[w6,w308,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_42 : LevelN true s16_T 7 s16_d_7_42 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 181 [1119356644548075272,17330660957559620892,6701498085214783682,3310237806961427727,72147616837697760,360493643403562830,13584755052461573,5919240661393801219,51457159447629933,2540948892015396096,369946298837819458,17522146522450233103,8936498316448060235,3121752932111811295,15038275804943359100,3316145194142531766]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_43 : List (List Nat) := [[w248,w335,w6,w5,w27,w28],[w316,w6,w7,w5,w27,w28],[w35,w248,w6,w7,w5,w27,w28],[w248,w6,w7,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_43 : LevelN true s16_T 7 s16_d_7_43 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 246 [1407387770318080,491502653638151685,16155221322446807934,3107683244975491930,770286304180773557,58812993471361707,230566648656335071,373800065934152159,2184351400591315493,5594461193232464,5188237708515008344,7904093388460600820,797424450418835464,1953243583306869525,2159151370502609781,3102746012110122349,792917010158021997,360482248206258187,13176331507451259653,14208276832084573059,15037787300566586500,492810067197100038,724798]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_44 : List (List Nat) := [[w248,w6,w5,w27,w28,w60],[w101,w248,w6,w5,w27,w28],[w10,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_44 : LevelN true s16_T 7 s16_d_7_44 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 191 [7710168059700316160,16370018752937199280,3314951550480396837,4288480533325173471,16081793871939392480,3665656113958621010,15162822865684050170,263884622399190,202711511994466384,16171632432247734461,16965819261957516786,796727067396705035,3312601746045144043,11208276035284740870,2201111251932154523,16108192088723262443,14666970049671641041,10082306033669659275,16941569743115766763,3311776901207133067,13598826563670186774,8]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_45 : List (List Nat) := [[w317,w6,w7,w5,w27,w28],[w6,w7,w102,w13,w27,w28],[w6,w7,w5,w336,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_45 : LevelN true s16_T 7 s16_d_7_45 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 216 [14029886203038446260,5238543164049146046,5201738609929663643,16263681389802471475,4734581860207903808,13745743483493369139,13961931572888125890,13050124144350507230,6134977000511392449,17419278298091020114,12835560396846509341,5963083333724525840,17663729157509730621,1016444407757517377,4404821861291139506,16176982639451127057,12685234021985026756,195308496721288194,1963007246999751518,16184541439786070496,4]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_46 : List (List Nat) := [[w318,w6,w7,w5,w27,w28],[w6,w309,w7,w5,w27,w28],[w24,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_46 : LevelN true s16_T 7 s16_d_7_46 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 253 [795802263882904193,17496750681975231154,3004188064416992065,10588722154078646699,2157707753799888657,10588544520746179517,12763619260477088799,1956746633982057554,4760627079573873954,16083495748185828139,3761425105041966913,12901476899960328692,12336655981482285888,3693015164183557291,1293290790433452104,1085914803670559556,9810579380446413502,12876552730479063263,8120525712479685496,8770491406964723467,11202611141714076383,8576088302661667483,2159468293061273372,8632589009391050555,16653359774617807015,17940236874842254836,511140575]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_47 : List (List Nat) := [[w6,w7,w5,w27,w28,w251],[w6,w7,w337,w5,w27,w28],[w35,w6,w7,w102,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_47 : LevelN true s16_T 7 s16_d_7_47 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 247 [6359609829388026220,2160444551152213493,5842701396372152301,5867126542089727480,17396304884350263148,3104984629328417137,1204465557805142193,7833745450415909931,13195412222728613365,14412938353081807344,1923489407093829910,1093014728381357979,2666271923062763804,193667076338147410,1309438084516982812,475037308204000,16184541439786070027,7124556496691716184,3121288300535484965,13835213858774495243,6167167272170421682,13127423791415347200,5839810807457011045,4418615972960406315,9159009998458437042,15121893142857695666,1620481246608321]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_48 : List (List Nat) := [[w35,w6,w7,w102,w27,w28],[w77,w35,w6,w7,w27,w28],[w78,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_48 : LevelN true s16_T 7 s16_d_7_48 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 251 [13919590047595108481,2094369368278483122,4431965929712958488,16124626032493056385,2093643801385098594,9298557866314902716,13915299055881947965,7124445146229342482,1286294197032309214,13967282949047747025,12734451378753155541,16105303356662276560,15911641693579581282,13903036190354931993,15911729726517792157,1284048990514516441,12813042006827209179,12811529053387141346,7124581335229516555,1670255412984390079,13455263043172408267,13478070517206137531,13531923055433730827,16094733377811168028,14666849561140503921,10068848906262929339,13532115989225666728,2070472457974430667,16126189305981549515,14680550916918641522,187]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_49 : List (List Nat) := [[w80,w6,w7,w5,w27,w28],[w6,w7,w102,w5,w27,w28,w60],[w77,w6,w7,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_49 : LevelN true s16_T 7 s16_d_7_49 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 243 [4738546755401069236,16082833773233746736,12336673612411127154,3472473272850429099,13327068026804841283,5202575886288958516,8943070999037270799,7904083164699503428,17908127272473492523,3208863421252269869,13859275292260380144,13146816038382204930,193562012617472,13852296234303562028,31526188186934786,1536047155945003472,16069920854983753768,1156029873150429810,7740281487042404395,7780487917717340640,3312543154834021637,1098324503733312887,1520829435364809996,13903703602642288680]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_50 : List (List Nat) := [[w6,w7,w81,w5,w27,w28],[w78,w6,w5,w27,w28,w60],[w80,w6,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_50 : LevelN true s16_T 7 s16_d_7_50 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 258 [11022045779263761213,16658249266526712543,7102703647332365878,14615640109537898413,13961918266803062866,3110647049427661777,14031768187502248917,12881369993381073591,13055842217635795426,809815791649798874,9596235477832150277,16336015644824360325,17656412881206849008,12935146443424208941,7740377338965319547,17832053283698934495,17346652694255951712,16076874500716684589,6421568534456693073,9430462625792897503,3313447022117133817,13714269137573961521,13513101198271623618,9430462613176419039,2029763460214945933,2070455128304629947,12810431672095904479,16112505024329986283,10583222926708527506,7726876200885154739,4283968566406078267,2021046266330024832,12853050264265458399,12951703675719982579,17587364940328345075,3310642398421041965,4286331916829731720,8731908509414685755,13961654392681848604,12876549756145877943,15126979]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_51 : List (List Nat) := [[w6,w102,w5,w27,w28,w60],[w6,w5,w27,w28,w60,w252],[w253,w6,w5,w27,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_51 : LevelN true s16_T 7 s16_d_7_51 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 216 [47619782449426432,5849598536339043829,9860681895445918176,483769586962305759,13343588316481585259,6135360667144458975,5963857554952085544,16094466360029328674,16093632531362022930,634887560386391698,369620968569589792,14411809471846190126,2265857529527840888,3103176041560102183,7712150480465515137,12766333514721732272,16071518441892547362,5796464745034746081,2308517981435987985,2163171653051240960,2252346820997513439,4]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_52 : List (List Nat) := [[w77,w6,w5,w27,w28,w60],[w6,w81,w5,w27,w28,w60],[w125,w6,w5,w27,w28,w60],[w6,w5,w112,w28,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_52 : LevelN true s16_T 7 s16_d_7_52 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 259 [1886427701899554816,16090805873420535040,6134619527791375010,1095182852664718048,16175010082243927808,11736184926684467286,17699955209030942212,17765062221729065517,10511214016808262429,15361670705488833895,2029747223584124410,8849822550148979755,9248051036293608751,5979326016421309451,3121757076793775407,12489320510186673422,14614940251141905581,3072263452537045447,10120198777070608213,801836457357914731,6581204483699397890,11614209188084965260,14018610711829947730,5959021335729742376,3110611145429926443,2159847514765597836,6987311860845502407,3665755237303231199,12723477212740581517,17825517871325889202,3310643404908058925,13213833006808771482,129855974]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_53 : List (List Nat) := [[w237,w6,w5,w28,w60],[w6,w5,w27,w28,w60],[w101,w6,w102,w5,w27,w28],[w101,w6,w5,w27,w28,w252],[w101,w253,w6,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_53 : LevelN true s16_T 7 s16_d_7_53 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 256 [6988151473974504299,17983400902081008095,2029763456462289693,15505643013792336000,3344966114193928946,12808996766704207375,7733439986654314982,14110024687236288302,4411889294516601810,2162505039160812226,10326771137761944287,4752388512161288748,13618934763318414288,2240293522753577149,6508498723664407,2819007837800174639,16070021400226820363,17654410095883128289,3394357275825146669,15289560228242137092,1531771623568452875,2239449071280583179,2252347653710159636,5945125475597615124,3243384192096031361,441161609284758482,76633719004127711,207253895978681887]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_54 : List (List Nat) := [[w101,w77,w6,w5,w27,w28],[w6,w338,w7,w5,w27,w28],[w240,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_54 : LevelN true s16_T 7 s16_d_7_54 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 204 [1125267672940874192,16185265438794512860,16068846437728651730,15000658923733648306,5921479104623852802,12985531781512769029,14640015632187618,3509445588560314420,11187858136830882527,15218801177105468080,34950846858660621,558447426491559979,12733318682136807360,13410412575543644642,3389440124006675185,13381618762777279163,13101165781999946505,419047931646431714,12231782151482237407,3098578984459001088,14989615980912689840,12358294533]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_55 : List (List Nat) := [[w6,w319,w7,w5,w27,w28],[w6,w7,w102,w5,w128,w27,w28],[w6,w7,w5,w128,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_55 : LevelN true s16_T 7 s16_d_7_55 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 229 [13343947739783442332,2157360913770017458,3389462022150668303,8935142425444950201,12829358626473423003,12838400444775337761,10589417389374816946,7926933487095645215,16091750553977533151,3679923684594273,17361650010642952927,4432628775474207533,68388192470237192,12334784336681238576,12889124035553993823,16083272649815498507,918316455427665,6849693781595521796,12982541491156942607,16106893101934783280,15344624448086014354,3459669632035857395,12324868608377488720,4471462225350728500]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_56 : List (List Nat) := [[w129,w6,w7,w102,w5,w27,w28],[w129,w6,w7,w5,w27,w28],[w6,w7,w102,w5,w130,w27,w28],[w6,w102,w5,w130,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_56 : LevelN true s16_T 7 s16_d_7_56 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 250 [17511880872956542208,16081797170516577069,482693636218097074,384320955031346944,16072980790980252383,3311553937966616498,7931808168542422,17346245105969540592,6386310716632808493,700929812169980443,16121948828649964255,11773585834831885762,6737292454157484253,2157403175066017274,4818571162168311839,13598106684269265062,14596975182665006080,6128202874682486267,17848573476269638368,16107243011936676653,12389090866235330,14994981821472707264,8935151293761061043,13692394313488673792,13785535720301572831,14042092367531823659,13836533600471690762,16081804250982514866,5971817452051369154,8160]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_57 : List (List Nat) := [[w6,w5,w130,w27,w28],[w132,w6,w102,w5,w27,w28],[w253,w6,w7,w102,w27,w28],[w253,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_57 : LevelN true s16_T 7 s16_d_7_57 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 188 [3110611012155693759,3312327359552584732,8947574023832240146,12694240507338980352,4407965403078377650,3180317854595727404,877622051689127980,198967989818356992,3318522764247441214,2401001898447822343,373236578537973781,16150521752057549212,12829371203884421375,12324576468845865746,1266340190752549552,17352633667773684015,17375611872123891553,7057213120791511137,12949704809644544]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_58 : List (List Nat) := [[w6,w7,w102,w5,w231,w28],[w310,w6,w7,w102,w5,w28],[w6,w7,w102,w27,w28,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_58 : LevelN true s16_T 7 s16_d_7_58 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 129 [2030543095965967916,17501081758729106688,3310299855127112749,2504016523434311868,58821539485578533,16150465579166075312,52965866272066229,2158631786143314160,14041950705323156118,14033827955256788748,14042464560056589826,2162610589087154457,5917132141698493941,6332075567127332882]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_59 : List (List Nat) := [[w157,w6,w7,w5,w27,w28],[w260,w6,w7,w5,w27,w28],[w6,w339,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_59 : LevelN true s16_T 7 s16_d_7_59 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 251 [7794502491444088347,13169470894218197515,12329637156274172345,12141891210425065324,1992498458304888920,13038447705090448414,11899318821526042305,3345196789782645384,7804934826907741688,13050301619557374747,1953227116585076161,1960204050212008116,12342876307794887707,5142882296292985268,4914610546637288259,8499562657024761651,3312527213613030171,12988861928653152249,4842289015316355921,4770511865503699779,802400681438946611,5382535204497896018,2666784205813953195,16303648706844181330,9027]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_60 : List (List Nat) := [[w320,w6,w7,w5,w27,w28],[w6,w7,w102,w5,w27,w28],[w253,w77,w6,w7,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_60 : LevelN true s16_T 7 s16_d_7_60 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 183 [5958856229400553562,12849458147670143157,9286329156670658553,11538699785600736091,17401809257420763048,2820062298288840477,9203121185025579605,16078384119697840113,17461056441413479296,4407946776523366167,2518626001054871552,3098673219342884949,3180614463225790912,43642982116803266,6776151280100354987,1333361455635357723,18303107036425298258,9380420645387607040,15599616]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_61 : List (List Nat) := [[w6,w275,w7,w5,w27,w28],[w173,w6,w7,w5,w27,w28],[w6,w321,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_61 : LevelN true s16_T 7 s16_d_7_61 := levelStep_fast (nl := 562) (nx := s16_x_6) (decHints s16_P 211 [12905939132612882432,234194816521667649,12982526099688784704,5026495588125422384,4614417939929537347,3873572529608121651,5695415232455705344,1946030035297840625,11723946110393081349,3873625338026904875,12730457119664413645,16069014562043460826,15732477368827787330,9159741981945895852,658334567120182768,13957144321913531888,3313368253179366613,1945584741723917594,13961918271350395312,716599040204190133,12878553892146831228,3099234931806028465,1947736503380319499,11781]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_7 : List (List Nat) := (((((s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2)) ++ ((s16_d_7_3 ++ s16_d_7_4) ++ (s16_d_7_5 ++ s16_d_7_6))) ++ (((s16_d_7_7 ++ s16_d_7_8) ++ (s16_d_7_9 ++ s16_d_7_10)) ++ ((s16_d_7_11 ++ s16_d_7_12) ++ (s16_d_7_13 ++ s16_d_7_14)))) ++ ((((s16_d_7_15 ++ s16_d_7_16) ++ (s16_d_7_17 ++ s16_d_7_18)) ++ ((s16_d_7_19 ++ s16_d_7_20) ++ (s16_d_7_21 ++ s16_d_7_22))) ++ (((s16_d_7_23 ++ s16_d_7_24) ++ (s16_d_7_25 ++ s16_d_7_26)) ++ ((s16_d_7_27 ++ s16_d_7_28) ++ (s16_d_7_29 ++ s16_d_7_30))))) ++ ((((s16_d_7_31 ++ (s16_d_7_32 ++ s16_d_7_33)) ++ ((s16_d_7_34 ++ s16_d_7_35) ++ (s16_d_7_36 ++ s16_d_7_37))) ++ (((s16_d_7_38 ++ s16_d_7_39) ++ (s16_d_7_40 ++ s16_d_7_41)) ++ ((s16_d_7_42 ++ s16_d_7_43) ++ (s16_d_7_44 ++ s16_d_7_45)))) ++ ((((s16_d_7_46 ++ s16_d_7_47) ++ (s16_d_7_48 ++ s16_d_7_49)) ++ ((s16_d_7_50 ++ s16_d_7_51) ++ (s16_d_7_52 ++ s16_d_7_53))) ++ (((s16_d_7_54 ++ s16_d_7_55) ++ (s16_d_7_56 ++ s16_d_7_57)) ++ ((s16_d_7_58 ++ s16_d_7_59) ++ (s16_d_7_60 ++ s16_d_7_61))))))
set_option maxRecDepth 16384 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2)) (LevelN_append (LevelN_append s16_l_7_3 s16_l_7_4) (LevelN_append s16_l_7_5 s16_l_7_6))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_7 s16_l_7_8) (LevelN_append s16_l_7_9 s16_l_7_10)) (LevelN_append (LevelN_append s16_l_7_11 s16_l_7_12) (LevelN_append s16_l_7_13 s16_l_7_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_15 s16_l_7_16) (LevelN_append s16_l_7_17 s16_l_7_18)) (LevelN_append (LevelN_append s16_l_7_19 s16_l_7_20) (LevelN_append s16_l_7_21 s16_l_7_22))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_23 s16_l_7_24) (LevelN_append s16_l_7_25 s16_l_7_26)) (LevelN_append (LevelN_append s16_l_7_27 s16_l_7_28) (LevelN_append s16_l_7_29 s16_l_7_30))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_31 (LevelN_append s16_l_7_32 s16_l_7_33)) (LevelN_append (LevelN_append s16_l_7_34 s16_l_7_35) (LevelN_append s16_l_7_36 s16_l_7_37))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_38 s16_l_7_39) (LevelN_append s16_l_7_40 s16_l_7_41)) (LevelN_append (LevelN_append s16_l_7_42 s16_l_7_43) (LevelN_append s16_l_7_44 s16_l_7_45)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_46 s16_l_7_47) (LevelN_append s16_l_7_48 s16_l_7_49)) (LevelN_append (LevelN_append s16_l_7_50 s16_l_7_51) (LevelN_append s16_l_7_52 s16_l_7_53))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_54 s16_l_7_55) (LevelN_append s16_l_7_56 s16_l_7_57)) (LevelN_append (LevelN_append s16_l_7_58 s16_l_7_59) (LevelN_append s16_l_7_60 s16_l_7_61))))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 226 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w6,w7,w8,w5,w27,w28],[w30,w6,w7,w5,w27,w28],[w15,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 226) (nx := s16_x_7) (decHints s16_P 215 [4554897540119272971,3710811024085956400,800565459015109432,14029978497637358654,12334122917384536513,9350229975631375228,9829096512083375487,12732170792380627007,3815043401376711106,8841334329491048887,12812602138231945007,16190934206678794690,5726713430067352560,9823748470355215602,2020721446201899615,10042871378307649035,1034742658284111352,10023932989047507851,17994330907124059915,10064297198838075280,1006219564997522639,17856574670355095340,13348497740435349388,4176612627534640584,12463915445373177739,10069201871718118815,11514845428589759324,10446297045370468535,15050850227433999134,10446302812109075910]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w6,w7,w5,w22,w27,w28],[w16,w6,w7,w5,w27,w28],[w25,w6,w7,w5,w27,w28],[w6,w7,w5,w57,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 226) (nx := s16_x_7) (decHints s16_P 272 [13099228986060258831,17416365656657114561,1097083038467300263,2025225518256861630,15788243546564987675,6435609763318988303,1968553653050301467,11176715035573197595,6637120531510049269,8813364546461440987,8197041012986371083,13382266368415173468,11194957677496808897,17680036701174242203,1971552408941361113,3394436232600575068,8501091026111263166,17854503882923034395,1004787055518774691,6636988347528992648,16071998818699932087,17748416807425920480,12946506096884469561,3580359564847013689,6859215263975013983,1005927534068911929,6862064427704998990,16082087483373039423,17355535704088695600,500131765456789479,12902022202344398684,18050312921662059511,17469206703562915810,8876627815227842394,13163818265516618607,17431947625874071031,12844218832522285085,490]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_2 : List (List Nat) := [[w58,w6,w7,w5,w28],[w245,w6,w7,w5,w27,w28],[w6,w7,w5,w27,w28,w119],[w121,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_2 : LevelN true s16_T 8 s16_d_8_2 := levelStep_fast (nl := 226) (nx := s16_x_7) (decHints s16_P 275 [3419067465155189659,9167919954563616631,17832846058042957311,3419146305114666866,646741032862446327,16071948568061736559,797663923076462865,14916116287651298076,11172605901490117718,8001401939346660848,9204116257220704695,13544001202487514355,2160162082147800816,8001400544694492978,842185987566820280,52638637000817839,5708365369446846651,2158124099622223671,9521136493582249952,1149818061085162559,1081131298312949632,12686503325546016640,17523522765191322672,431693935958855424,6860604162962436575,1151512683866168830,4157855145300856624,12639066753941239979,14419541622069075450,14353499215236911345,12907196813967056005,2282161365585427929,17392835758458080243,17987337389245171792,18290718826195890169,4578664828075368241,1118317635763693308,9587937098113163141,15984154169553517887,15212944004812321277,14496253]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_3 : List (List Nat) := [[w248,w6,w7,w5,w27,w28],[w6,w7,w5,w13,w27,w28],[w35,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_3 : LevelN true s16_T 8 s16_d_8_3 := levelStep_fast (nl := 226) (nx := s16_x_7) (decHints s16_P 219 [2159633298754630899,4746632499377937492,13861058073046593719,12324857510157737813,17540785104051177904,2314269886777193381,16645109851584180016,7897333343127531967,13328075166399360256,16191250266141492944,3128860197799441857,1981093312594717468,13080800978980241887,14114476673335411680,13240397203428860081,13243594164951325521,2158662567536728954,2029746232277871381,2157718738446704412,14396239023529790261,13382217021785815729,6881995776961135289,6659118371889524915,8250373457515065180,13898312476180150063,800526977566367921,2159686519804655374,9183542751040145525,2]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_4 : List (List Nat) := [[w6,w7,w5,w27,w28,w60],[w6,w5,w27,w28,w60],[w101,w6,w5,w27,w28],[w307,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_4 : LevelN true s16_T 8 s16_d_8_4 := levelStep_fast (nl := 226) (nx := s16_x_7) (decHints s16_P 208 [14919030405668277771,5113476483405294076,2065173712272029547,17420418902377714143,2021565497858565405,16192146063252721163,17828461686184522181,3158463638026553571,7743578215546628892,13382353296412572087,9185637762994391734,13163858300103542779,15274925590281412854,18068191140462327231,7052432464608455520,5052461958660759025,1111088340102224924,7737455446052632246,5730300493039713471,16081718648443475192,4103499934501885697,16122091915536037775,13679960265925589345,13836449769644211501,7052367756562657729,17734600408359574536,5623759029918173616,16071041454152339679,10235283925907212289,3316145142713158428]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_5 : List (List Nat) := [[w6,w7,w102,w5,w27,w28],[w6,w7,w5,w27,w28,w252],[w253,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_5 : LevelN true s16_T 8 s16_d_8_5 := levelStep_fast (nl := 226) (nx := s16_x_7) (decHints s16_P 239 [13793663833551044396,3971597017298705917,16092920566686551536,649045021521542368,12682909820619518495,2158756799460089328,2017814332763221095,8439174776730940716,14150279174722421279,10889139365537521138,12324868640189909424,17709772884269276656,6661350911465422881,2272191295673601679,2157714284823557575,17709711024193215392,16094840440894510877,12807595341875641969,17806975769624313265,800264261270107635,6661350911461405128,2007299609589455708,11176715035304729563,9005049259039763227,584893894701293045,811195249674204191,13623277903704746229,6655292966890623226,17678547044592550943,15059280487815048973,2257463778278568239,2239130209128361860,6584789604524744580,16786344064194769199,18234814305882887621,855826]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_6 : List (List Nat) := [[w77,w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_6 : LevelN true s16_T 8 s16_d_8_6 := levelStep_fast (nl := 226) (nx := s16_x_7) (decHints s16_P 83 [17709772456957691328,2157723149619185693,13956849540042702936,698246004643399109,14545605916937338716,878022003022097653,13788034180576117311,17996203908574977283,3899550543687647426,13096497403661225885,33052983842241]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := ((s16_d_8_0 ++ (s16_d_8_1 ++ s16_d_8_2)) ++ ((s16_d_8_3 ++ s16_d_8_4) ++ (s16_d_8_5 ++ s16_d_8_6)))
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append (LevelN_append s16_l_8_0 (LevelN_append s16_l_8_1 s16_l_8_2)) (LevelN_append (LevelN_append s16_l_8_3 s16_l_8_4) (LevelN_append s16_l_8_5 s16_l_8_6)))
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 22 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w6,w7,w5,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 22) (nx := s16_x_8) (decHints s16_P 44 [4032761307877228299,13453799836856480895,3238597433466251257,840777961475489547,17604302207159569307,13112898387247340372,48303382368615519]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def stop_T : Nat := 2242721967018520224
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,4,3,0,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,10,[2,1,4,3,0],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[2,4,3,0,5],false),(4294967295,10,[2,1,4,3,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[5,9,10,17,20,26,33,34,36,39,40,47,48],[1,2,4,8,14,16,18,22,38,55,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,512,1024,131072,1048576,67108864,8589934592,17179869184,68719476736,549755813888,1099511627776,140737488355328,281474976710656]
def stop_QM : List Nat := [2,4,16,256,16384,65536,262144,4194304,274877906944,36028797018963968,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 2047 13 11 2048 (ofL [36046397799139329,1126449931223104,4098]) (ofL [1152921504606846975,1152921504606846975,8388607]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w6,w7,w5,w27,w28,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 24 [72340176814276609,13185566441729]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 2242721967018520224
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [12, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 10) (p1 := 14) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129067__k13

theorem PEqualNP.Outside.V_meta_129067__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242721967018520224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242721967018520224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129067__k13.upper, PEqualNP.Outside.V_meta_129067__k13.lower⟩
