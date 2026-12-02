import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129070__k13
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


def wBank : List (List Nat) := [[0xf000f000f000f000,0xff000000ff000000,0xffff000000000000,0x8888888888888888,0xcc00cc00cc00cc00,0xff00ff0000000000,0xcccccccc00000000,0xf000f000f000f00,0xff000000ff0000,0xcccccc00cccccc,0xcccc0000cccc0000,0xff00ff00000000,0xff00ff00ff00,0xcc00cc00cc00cc,0xffffff00000000,0xff00000000000000],[0xffffff00ff00ff00,0xffff888888888888,0xfff00000fff0000,0xff000000ff00,0xcc00cc0000000000,0xffffff0000000000,0xcc000000cc000000,0xaaaaaa00aaaaaa,0xff888888ff888888,0x4444444444444444,0x30303030f0f0f0f0,0xffffaaaaaaaaaaaa,0xcccccccccccc,0xffffff00ffffff00,0xcc88cc8888888888,0xf030f030f030f030],[0xcf00cf000f000f00,0xffff00000000,0xf000f0f0f000f0f0,0xcc00cccccc00cccc,0x33003300ff00ff00,0xaaaaaaaaaaaa,0xcccc000000000000,0xf000f000f000f0,0xaaa0aaa0aaa0aaa,0xcccc0000cccc,0xf888f888f888f888,0xff000000ffff0000,0xff330000ff330000,0xffaaaaaaffaaaaaa,0xf000f000f0f0f0f0,0xff00ffff00000000],[0xff003300ff003300,0xff0000ffff0000,0xccc0ccc0ccc0ccc,0xfff0fff00000000,0xfaaafaaafaaafaaa,0xfc00fc00f000f000,0xfcfcfcfcf0f0f0f0,0x3300ff00ff00ff00,0xfffff000fffff000,0xf0f0f0f000000000,0xc0c0c0c0c0c0c0c0,0xff00f000ff00f000,0xff33ff3300000000,0xcc00cccccccccc,0xffff00ff00000000,0xcc00cc00cccccccc],[0xffaaffaaaaaaaaaa,0xff88ff8888888888,0xaa00aaaaaaaaaa,0xfffff000f000f000,0xff000000000000,0xcc888888cc888888,0xffff0000ffff00,0x33ff33ff00000000,0xf0f0f000f000f000,0xfff0f000fff0f00,0xcccc888888888888,0xff000000ff00ff00,0x33ff000033ff0000,0xcc00cccccccccccc,0xf0f00000f0f0000,0xa0a0a0a0a0a0a0a],[0xfff000000000000,0xc000ccccc000cccc,0xf000ff00f000ff00,0xf0f00000f0f00000,0xfcccfcccf000f000,0xffccff00ff00ff00,0xff000f00ff000f00,0xf0fff0f0f0fff0f0,0xaaaa0000aaaa0000,0xf0fff0fff0f0f0f0,0xf0fcf0fcf0fcf0fc,0xff0f0000ff0f0000,0xcf000f000f000f00,0xf000ffff00000000,0xffff00cc00cc00cc,0x3030f0f0f0f0f0f0],[0xf0f0f000f0f0f0,0xfffff0f0fffff0f0,0xffff0f0f00000000,0xcc444444cc444444,0xcccc00cccccc00cc,0xf0f00000f0f0,0xc888c888c888c888,0xffff00ff00ff00,0x30f030f0f0f0f0f0,0xc000cccccccccccc,0xf0f0f0f0f0f0,0x3300ff003300ff00,0xcccccc00cccccc00,0xaa00aa00aa00aa00,0xcc0ccc0ccc0ccc0c,0xfcccf000f000f000],[0xcc00cc00000000,0xcc00cccc00000000,0xcccccc0000000000,0xf0f0f0f00000000,0xff003300ff00ff00,0xcccc00000000,0xaa88aa00aa88aa,0xffccff00000000,0xff444444ff444444,0xc000c000c000c00,0xc000cc00c000cc00,0xff88f888ff88f888,0xffffcc0000000000,0xeeeeaaaaaaaaaaaa,0xc0c0ccccc0c0cccc,0xff33000000000000],[0xc0ccc0ccc0ccc0cc,0xfff0fff0fff0fff0,0xf5f50000f5f50000,0xcc00ff00cc00ff00,0xcfcccfcc0f000f00,0xf0f0f000f000f00,0xff88888888888888,0xcccccc00cc00cc00,0xcc000000cc00,0xcc00cc00cc00,0xcccccc00000000,0xccc00000ccc0000,0xc000c000c000c000,0xcccc00cc00cc00cc,0xffff00ccffff00cc,0xf0f0f000f0f0f000],[0xffff333300000000,0xffccccccffcccccc,0xc0c0f0f0c0c0f0f0,0x3333000033330000,0xcc00cc8888888888,0x770077007700,0xaaffaa00aaaaaa,0xff88000088880000,0xffffff88ff88ff88,0xff00ffaaaaaaaaaa,0xcfcc0f000f000f00,0x30ff3030f0fff0f0,0xfffff00000000000,0xffccccccff000000,0xffffcc00cc00cc00,0xaaaaaaaaaa],[0xcccc444444444444,0x44444400444444,0xff00330000000000,0xcccccccccccccc,0xff00f000ff00f0,0xff00ff00ff00ff0,0xcc00cccc0000cccc,0xff33333300000000,0xf0f0f000f0f0f00,0xfcf00000fcf0000,0xfcf00cc0fcf00cc,0xfff00000f0f0000,0xcc000c00cc000c00,0xfcf0fcf0f0f0f0f0,0xccc0ccc0ccc0ccc0,0xff0fff0f00000000],[0xf0000000f0000000,0xcc000000cc0000,0x30f030f030f030f0,0xff00fff0ff00fff0,0x5500550055005500,0xc444c444c444c444,0xcc88000088880000,0xfc00f000f000f000,0xff00ffccff00ff00,0xffffcc8888888888,0xcc0c0c0ccc0c0c0c,0xf000f0f0f0f0f0f0,0xff000f000f000f00,0xffff444444444444,0x88888800888888,0xaaaaaaaaaaaaaa],[0xcc0ccc00cc0ccc,0xcccccc0000cccc,0xcccccc00cc00cc,0xccffff00000000,0xffff0000000000,0xccc00cc0ccc00cc,0xccc0c0c0ccc0c0c,0x33ff0000ffff0000,0x33ffffff00000000,0xcc00000000000000,0xcc000000cccc0000,0xcc000000cccccccc,0xcc000000ffff0000,0xcc00ffff00000000,0xff00330033003300,0xff33000033330000],[0xffff00ffffff0000,0xfff0f0000000000,0xfff0f0f00000000,0xeeaaeeaaaaaaaaaa,0xfcfcf0f0f0f0f0f0,0xcc00c000cc00c000,0xff0000000000,0xf0f0000000000000,0xcccc0c0ccccc0c0c,0xf000f0f0f0f0f0,0xfcf0fcf0fcf0fcf0,0xffffcc00ffffcc00,0xff00ffffff00ff00,0xffffff00ffff0000,0xff000f0000000000,0xeeeeeeeeeeeeeeee],[0xfcfcccccfcfccccc,0xfa00fa00fa00fa00,0x3000fc00f000f000,0xcf0003000f000f00,0x77777700000000,0xff008800880088,0xffaaaa00aaaaaa,0x3ff03ff00000000,0xfff0aaa0aaa0aaa,0x303030f0f0f0f0f0,0x3030fcfcf0f0f0f0,0x30ff30ff00000000,0x3377337700000000,0xfc00fcfcf000f0f0,0x88ff888888888888,0xfcccfc00f000f000],[0xafffaaaaaaaaaaaa,0xcc00cc0088008800,0xff00880088008800,0x444444444444,0xcc00cccccccc,0xcc00ff00ff00,0xccff000000ff0000,0xff00fff0fff0fff0,0x77000000770000,0x88aaaa0088aaaa,0xaa0aaa00aa0aaa,0xcc44cc4444444444,0xff00ffffff000000,0xccffff00cc00cc,0xffcccc00ffcccc,0xffccff0000cccc],[0xff0000ff00000000,0xccc0c000ccc0c00,0xc000c0ccc000c0cc,0xf000f0ff00000000,0x2222aaaaaaaaaaaa,0x22aaaaaa22aaaaaa,0x33ff333300000000,0x33ffff0033ffff00,0xcf0f0000cf0f0000,0xcc00cc0ccc00cc0c,0xcc00ccc0cc00ccc0,0xcc00cccccc00cc00,0xcc00fcf0cc00fcf0,0xcc0ccc00cc0ccc00,0xcf0fcc00cf0fcc00,0xcc000000cc00cc00],[0xcc000000ff00ff00,0xcccc00cc00000000,0xccff00ff00000000,0xf000fffff000f000,0xffff00ffff000000,0xff33f030ff33f030,0xffff00cc00000000,0xff0f0f0f00000000,0xff0f00000f0f0000,0xeeaaaaaaeeaaaaaa,0xf444f444f444f444,0xffaaaaaaaaaaaaaa,0xffbbaaaaffbbaaaa,0xffff0aaa0aaa0aaa,0xf0ccf0ccf0ccf0cc,0xffffff8888888888],[0xcccccccccc,0xc0cccc00c0cccc,0xccc0cc00ccc0cc,0xfff0ff00000000,0x3333ffff00000000,0xff0fff00ff0fff00,0xcccc0000cccccccc,0xccccc0c0ccccc0c0,0xffff00f000f000f0,0xc0c0c0c0c0c0c0c,0x8a8a8a8a8a8a8a8a,0xf2f2f2f2f2f2f2f2,0xa0aff0a0a0aff0a,0xf5f5f500f5f5f500,0xf0f000f0f0f000f0,0xfff0ff00fff0ff00],[0xaff0a0a0aff0a0a,0xfeccfeccfeccfecc,0xf00ff000f00ff00,0xfcccfcccfcccfccc,0xf500f500f500f500,0xfafafafafafafafa,0xb0b03030b0b03030,0xc000f000c000f000,0x4444cccc4444cccc,0xeeeecccceeeecccc,0xaaaa2222aaaa2222,0xaaaa8888aaaa8888,0xf0f03030f0f03030,0xffffccccffffcccc,0xccff000088880000,0xf088f888f088f888],[0xccccccc0cccccc,0x30ffffff00000000,0x4000444444444444,0xffffcf0000000000,0xcf00cfcc0f000f00,0xcc00cc44cc44cc44,0xccff000088ff0000,0xccffccff88888888,0xfc88fc88f888f888,0xf000f0aafaaafaaa,0xff88c888ff88c888,0xf080f080f080f080,0xf080f0f0f080f0f0,0xff0000aaffaaaaaa,0xfeeefaaafaaafaaa,0xcf0000000f00],[0x3030f030f030f030,0xcccc0ccc0ccc0ccc,0x70707000707070,0xaafaaa00aafaaa,0xcc00cc0ccc0ccc,0xcccc0000cccc00,0x30333030f0fff0f0,0xfcccfcfcf000f0f0,0xffaaaaaaaaaaaa,0xfff00000fff000,0xcc0000cccc0000cc,0xffff00ffff0000,0xffff00ffffff00,0x2aa02aa0aaa0aaa,0x3000f000f000f00,0xcc00cc00cc00cc0],[0xfaa0aaa0faa0aaa,0xfaa0faa0aaa0aaa,0xc00cc00cc00cc00c,0xfff0f000f000f00,0x3000f000f000f000,0x30fc30fcf0f0f0f0,0x30ff0000f0ff0000,0x3300330077007700,0x3377000033770000,0x3377000077770000,0x33ffcc0033ffcc00,0x3cf03cf03cf03cf0,0x4400444444444444,0x8800888888888888,0xccffcc0000ff0000,0xcf0000000f000000],[0xffffcf00ffff0f00,0xcfcfcf000f0f0f00,0xf0003000f0f0f0f0,0xff33f000ff33f000,0xf0303030f030f030,0xffff3300ff003300,0xf0fff000f000f000,0xfc30fc30f0f0f0f0,0xff88ff88ff88ff88,0xfffffaaafaaafaaa,0xf0808080f0808080,0xf8888888f8888888,0xff00aaaaaaaaaaaa,0xff88888800000000,0xcc00cc00cc,0x888888888888],[0x8888aaaaaaaa,0xf000f000f000,0xf0f000f000f000f0,0x44004444444444,0x88008888888888,0x880088aaaaaaaa,0xcc0000cccc0000,0xcc0000cccccccc,0xcc0000ffff0000,0xa8a0a8a0a8a0a8a,0xfabafabafabafaba,0xf0303030f0303030,0xccf0fc00ccf0fc,0xf0f0f0f0f0f0f0,0xf0ffff00000000,0xccffcccc00ff0000],[0xff000f00000000,0xfff0ff0000f0f0,0xccccccc0ccccccc,0xfcc0fcc0fcc0fcc,0xf00ff00ff00ff00,0x22aa22aaaaaaaaaa,0x30f0f0f030f0f0f0,0x33ff000000000000,0x33ff000033330000,0x33ff30f033ff30f0,0xc000ff00c000ff00,0xcc00ff000000ff00,0xcc00ffffcc00cc00,0xcc0c0000cc0c0000,0xf030f0f0f030f0f0,0xccccc000ccccc000],[0xf000fcccf000fccc,0xfcccf000fcccf000,0xff00ffcc00000000,0xff00ffcc0000cccc,0xff00fff000000000,0xff00fff00000f0f0,0xff0f000000000000,0xff330000ffff0000,0xff33ffff00000000,0xffcc0000ff000000,0xffccff0000000000,0xfff0ff00ff00ff00,0xff44ff4444444444,0xffbbffbbaaaaaaaa,0x33330000ffff0000,0x3f003f003f003f00],[0x3f3f00003f3f0000,0x3f3f3f3f00000000,0xc0c0c0c0cccccccc,0xf000f00000000000,0xf000f000ff00ff00,0xf300f300f300f300,0xff00ffccff00ffcc,0xff0cff0cff0cff0c,0xff0fff0fff00ff00,0xffc0ffc0ffc0ffc0,0xffccff00ffccff00,0xffccffccff00ff00]]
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
def n0_d2_0 := decStates n0_I wBank 9 1 [3]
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
def n1_d3_0 := decStates n1_I wBank 9 1 [7]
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
def n2_d3_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2e2e2e2e2e2e2e2e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x20]
def n3_QM : List Nat := [1,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d2_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 := lowSearch n3_B n3_l2 (by decide +kernel)

def n4_T : Nat := 0x3e3e3e3e3e3e3e3e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x10,0x20]
def n4_QM : List Nat := [1,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 7 5 3 8 0x1249 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x6a6a6a6a6a6a6a6a
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,8,0x20,0x40]
def n5_QM : List Nat := [1,4,0x10,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x2e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x6e6e6e6e6e6e6e6e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x20,0x40]
def n6_QM : List Nat := [1,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x1e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x7e7e7e7e7e7e7e7e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x10,0x20,0x40]
def n7_QM : List Nat := [1,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 3 6 2 4 0x555 0xfff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0,11,7,1,2,9,6,10,15,8,3,12]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d2_0 := decStates n7_I wBank 9 3 [0x12b172a1cdf0194]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxHeartbeats 0 in
theorem n7_len2 : 3 = n7_d2.length := by decide +kernel
def n7_d3_0 := decStates n7_I wBank 9 3 [0x6f8f018f278f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 3) (nx := n7_x2) (decHints n7_P 4 [0x21]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxHeartbeats 0 in
theorem n7_len3 : 3 = n7_d3.length := by decide +kernel
def n7_d4_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 := levelStep_fast (nl := 3) (nx := n7_x3) (decHints n7_P 12 [0xba9280176543]) n7_cfg n7_l3 n7_len3 rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 := lowSearch n7_B n7_l4 (by decide +kernel)

def n8_T : Nat := 0xacacacacacacacac
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 := lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0x8a008a008a008a0
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n9_B n1_B n1_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [0x20,0x80,0x800]
def n9_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d4_0 := decStates n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0x7e0]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0xaea0aea0aea0aea
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800]
def n10_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d3_0 := decStates n10_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0xaf80af80af80af8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n11_B n2_B n2_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x200,0x800]
def n11_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d4_0 := decStates n11_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 2 [0x5e0]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 := lowSearch n11_B n11_l4 (by decide +kernel)

def n12_T : Nat := 0xafc0afc0afc0afc
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n12_B n2_B n2_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n12_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d4_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x5e0]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 := lowSearch n12_B n12_l4 (by decide +kernel)

def n13_T : Nat := 0xafe0afe0afe0afe
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n13_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 := lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0xeea0eea0eea0eea
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n14_B n4_B n4_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[2]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800]
def n14_QM : List Nat := [1,4,0x10,0x100,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := decStates n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 := lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x2acc2acc2acc2acc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n15_B n2_B n2_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,0x40,0x80,0x200,0x800,0x2000]
def n15_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x5e0]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0x2aea2aea2aea2aea
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n16_B n3_B n3_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x2000]
def n16_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d3_0 := decStates n16_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 1 [0]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 := lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0x2aee2aee2aee2aee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800,0x2000]
def n17_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x2afc2afc2afc2afc
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n18_B n7_B n7_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x2000]
def n18_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d5_0 := decStates n18_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 2 [0x8fe0]) n18_cfg (LevelN_nil true n18_T 4) rfl rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x2ce02ce02ce02ce0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n19_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n19_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n19_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n19_B n2_B n2_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [0x20,0x40,0x80,0x400,0x800,0x2000]
def n19_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x1000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0,2,3,1]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d5_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 12 [0x1e27e11e035e0300]) n19_cfg (LevelN_nil true n19_T 4) rfl rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 := lowSearch n19_B n19_l5 (by decide +kernel)

def n20_T : Nat := 0x2ef02ef02ef02ef0
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,1],false),(0x3333333333333333,3,[0,2,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n20_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n20_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 2) n20_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n20_B n3_B n3_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n20_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0,2,3,4,1,6,7,5]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d4_0 := decStates n20_I wBank 9 3 [0x7c083a071f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 6 [0x213211]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxHeartbeats 0 in
theorem n20_len4 : 3 = n20_d4.length := by decide +kernel
def n20_d5_0 := decStates n20_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 := levelStep_fast (nl := 3) (nx := n20_x4) (decHints n20_P 20 [0x21251212149e0400,0x73362]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 := lowSearch n20_B n20_l5 (by decide +kernel)

def n21_T : Nat := 0x2efc2efc2efc2efc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n21_B n7_B n7_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n21_QM : List Nat := [1,2,0x100,0x1000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d5_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0xafe0]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 := lowSearch n21_B n21_l5 (by decide +kernel)

def n22_T : Nat := 0x3eee3eee3eee3eee
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n22_B n4_B n4_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[2]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n22_QM : List Nat := [1,0x10,0x100,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := decStates n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0x4e0]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0x3efc3efc3efc3efc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n23_B n7_B n7_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n23_QM : List Nat := [1,2,0x100,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d5_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 2 [0xcfe0]) n23_cfg (LevelN_nil true n23_T 4) rfl rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 := lowSearch n23_B n23_l5 (by decide +kernel)

def n24_T : Nat := 0x6aea6aea6aea6aea
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n24_B n5_B n5_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[1]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000]
def n24_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d4_0 := decStates n24_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0x8e0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 := lowSearch n24_B n24_l4 (by decide +kernel)

def n25_T : Nat := 0x7eee7eee7eee7eee
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n25_B n7_B n7_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[0],[0,2],[2]],[1,2,3,5,6,7,9,10,11,12,13,14],[0,4,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n25_QM : List Nat := [1,0x10,0x100,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d5_0 := decStates n25_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 2 [0xbfe0]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 := lowSearch n25_B n25_l5 (by decide +kernel)

def n26_T : Nat := 0xaac0aac0aac0aac0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n26_B n8_B n8_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[1]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [0x40,0x80,0x200,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d3_0 := decStates n26_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 1 [0]) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 := lowSearch n26_B n26_l3 (by decide +kernel)

def n27_T : Nat := 0xacecacecacecacec
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xeac8eac8eac8eac8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n28_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d3_0 := decStates n28_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 := lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0xa8eca000a8eca0
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[1,0,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n29_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n29_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n10_B n10_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[5,7,10,11,13,14,15,19,21,23],[0,1,2,3,4,6,8,9,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [0x20,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def n29_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0,1,2,4,5,6,3,7]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d4_0 := decStates n29_I wBank 9 3 [0xd83d048f42e3e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 0 []) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxHeartbeats 0 in
theorem n29_len4 : 3 = n29_d4.length := by decide +kernel
def n29_d5_0 := decStates n29_I wBank 9 4 [0xfc023f040fc263f,0x1d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := levelStep_fast (nl := 3) (nx := n29_x4) (decHints n29_P 8 [0x5164032]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxHeartbeats 0 in
theorem n29_len5 : 4 = n29_d5.length := by decide +kernel
def n29_d6_0 := decStates n29_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 4) (nx := n29_x5) (decHints n29_P 16 [0xe19e05e2121e11e0,0x43755]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 := lowSearch n29_B n29_l6 (by decide +kernel)

def n30_T : Nat := 0xaaafaea0aaafaea
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,6,22)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 2) n30_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n13_B n13_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,19,21,23,25,27],[0,2,4,8,10,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000]
def n30_QM : List Nat := [1,4,0x10,0x100,0x400,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 3 3 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0,1,2]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d5_0 := decStates n30_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 10 [0x1e210100110]) n30_cfg (LevelN_nil true n30_T 4) rfl rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 := lowSearch n30_B n30_l5 (by decide +kernel)

def n32_T : Nat := 0xafaffc00afaffc0
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,3,4,2],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0x5050505050505050,4,[1,3,4],false),(0x303030303030303,3,[0,3,4],false),(0x3333000033330000,3,[0,2,3],false),(0xff00ff00ff00ff,4,[2,4,0,1],false),(0x8888888888888888,5,[2,3,4],false),(0x1111111111111111,4,[2,3,4],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 1) n32_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 2) n32_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 4) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 3) n32_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 18) n32_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n32_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 5) n32_B n4_B n4_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(3,2,3)]),(0,[(3,2,3)]),(4,[]),(5,[]),(6,[]),(7,[(0,1,2)]),(1,[(3,1,2)]),(7,[]),(8,[]),(1,[(2,1,2)]),(9,[]),(10,[]),(1,[(1,1,2)]),(0,[(0,2,3)]),(7,[(0,0,2)]),(0,[(0,1,3)]),(11,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,2,3,4,5,16,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n32_QM : List Nat := [1,2,4,8,0x10,0x20,0x10000,0x40000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 21 21 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[3,6,7,0,1,2,11,8,12,15,21,9,18,22,5,23],[26,24,27,25,28,4,14,30,20,10,29,31,17,33,32,13],[34,36,19,35,16]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d3_0 := decStates n32_I wBank 9 1 [0xea084e62]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 0 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
def n32_d4_0 := decStates n32_I wBank 9 8 [0x13c4e722789c2672,0x208104e4109cb41d,0x2089c1d2d91e583e,0x4b47c1d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 := levelStep_fast (nl := 1) (nx := n32_x3) (decHints n32_P 3 [0xaaa]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxHeartbeats 0 in
theorem n32_len4 : 8 = n32_d4.length := by decide +kernel
def n32_d5_0 := decStates n32_I wBank 9 16 [0x1689e132f09c2657,0x20bc1d1395c9e27,0x49e5e2c020bc4f,0x160bc121f8749e5e,0xfe5c3b0e800ae01,0x2087d2f1f96c7eb3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 8) (nx := n32_x4) (decHints n32_P 86 [0xe01101a108608ba0,0x62b05ba2b19194b2,0x869b07b1086866b8,0x122110b86035402b,0x5b09354053919191,0x4481b81b81b0035,0x6b7b1e04b]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 16 = n32_d5.length := by decide +kernel
def n32_d6_0 := decStates n32_I wBank 9 10 [0xfc4e3f098fcca3f,0x7e581f13c7c08,0x3a3f008fca63f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 16) (nx := n32_x5) (decHints n32_P 357 [0x3551533100044410,0x9190022e0712c101,0x552300244421e011,0xb23c12000213325,0x72227bb2222b4c22,0x331000444102722a,0xe05c121000135515,0x1191900db04b1,0xb555ab30440a6b01,0x8beb0b7221001333,0x3bab3babab3beb5b,0x6c6e04443e02727,0x4b1e0682e681e63e,0x44de08b2b9b7b2e0,0x5e0682e681e63e04,0x400041405b22cb,0x9190053135153db0,0xc0100fb12100011,0x31b000400041b407,0xb007c01b531351b5,0x1000718c10111b11,0xbcb40407b0b0100,0x70b537350b530b1c,0x2273b72201011c0b,0x242404020229b9c7,0xc53235253222bbbb,0x2223b222701016b0]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
def n32_x6 := toC16 n32_d6
set_option maxHeartbeats 0 in
theorem n32_len6 : 10 = n32_d6.length := by decide +kernel
def n32_d7_0 := decStates n32_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := levelStep_fast (nl := 10) (nx := n32_x6) (decHints n32_P 34 [0x1e45b3e48b1e41e3,0x7b33352e353352e3,0xb2bcbfb0a09b04b0,6]) n32_cfg n32_l6 n32_len6 rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 := lowSearch n32_B n32_l7 (by decide +kernel)

def n33_T : Nat := 0xafcfecc0afcfecc
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,4,20)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,3,2,4],false),(0x5050505050505050,4,[1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0x3333000033330000,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x1010101010101010,3,[3,4],false),(0x2222000022220000,3,[2,3],false),(0x1111111111111111,4,[2,3,4],false),(0x2020202020202020,3,[3,4],false),(0xf0f00000f0f0000,3,[0,1,3],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x2222222222222222,4,[3,2,4],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n33_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 1) n33_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 17) n33_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n33_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 17) n33_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 5) n33_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 5) n33_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n33_B n5_B n5_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,27],[0,1,4,5,8,16,17,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n33_QM : List Nat := [1,2,0x10,0x20,0x100,0x10000,0x20000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 16 16 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[3,1,2,8,11,0,5,4,6,15,9,7,16,19,17,18],[20,13,12,10,14,21,22,23,24,25,26]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d4_0 := decStates n33_I wBank 9 5 [0x1b4b9301f2449e5c,0x4c5c25c00b809a91]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 0 []) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxHeartbeats 0 in
theorem n33_len4 : 5 = n33_d4.length := by decide +kernel
def n33_d5_0 := decStates n33_I wBank 9 11 [0xfc024f2f13c105e,0x4a64f009b4bd32,0x244025d700f6663d,0x1c23e9a0f9223d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 5) (nx := n33_x4) (decHints n33_P 61 [0xb6644b213041b13b,0x7ba33a37ba3380a2,0xb4b1b8b56b2baaa3,0x9995b11002244408,0x6622060011]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxHeartbeats 0 in
theorem n33_len5 : 11 = n33_d5.length := by decide +kernel
def n33_d6_0 := decStates n33_I wBank 9 9 [0xf89e3e040fc4e3f,0x14c7e001f9b47cb4,0x9a8f8023f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 := levelStep_fast (nl := 11) (nx := n33_x5) (decHints n33_P 265 [0x353a511022231,0x261000380006b773,0x773003580b511822,0xe177780b8681b678,0x6e42e03e1eb2e123,0x22203e21b663b5e0,0x94949490041e2111,0xe11e606060809b94,0x5e41e01e122e105,0x210123218662b5e,0x3303535ab3a59b00,0x210303006b773000,0x5006000600210126,0x83077a303535bb3a,0xb675b070003004b3,0x5dbcb0b562b21213,0x5b03030b70e0b50b,0x941e21e081e78777,0x1e062e0111949494,0x1e65e2fb2]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := n33_d6_0
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := n33_l6_0
def n33_x6 := toC16 n33_d6
set_option maxHeartbeats 0 in
theorem n33_len6 : 9 = n33_d6.length := by decide +kernel
def n33_d7_0 := decStates n33_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 := levelStep_fast (nl := 9) (nx := n33_x6) (decHints n33_P 32 [0x125b124b1db211e5,0x1b0ab9e521212b2,0x3b77cb070bb]) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7 : List (List Nat) := n33_d7_0
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := n33_l7_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 := lowSearch n33_B n33_l7 (by decide +kernel)

def n34_T : Nat := 0x2accea002accea00
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,2,18)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,4,3],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0x5555555555555555,5,[1,2,4,3],false),(0xaaaaaaaaaaaaaaaa,5,[3,1,4,2],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xaaaa0000aaaa0000,4,[3,1,2],false),(0x5050505050505050,4,[1,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[3,1,4],false),(0xf0f00000f0f0000,3,[0,1,3],false),(0x8888888888888888,4,[3,4,2],false),(0x4444444444444444,4,[2,4,3],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n34_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 10) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 20) n34_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 5) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 3) n34_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n2_B n2_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(0,2,3)]),(10,[]),(11,[]),(0,[(0,1,3)]),(12,[]),(13,[]),(14,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[9,11,13,14,15,18,19,22,23,25,27,29],[0,1,2,3,4,5,6,7,8,10,12,16,17,20,21,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [0x200,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000]
def n34_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 17 17 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[11,5,2,6,0,1,3,16,4,12,9,13,17,7,8,10],[18,19,20,21,15,14]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d4_0 := decStates n34_I wBank 9 1 [0x800da72]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 9 5 [0x178006d2d001685a,0x8876010016c026d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 1) (nx := n34_x4) (decHints n34_P 26 [0x33133310001e300,0x551e3111b1b11b0]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 5 = n34_d5.length := by decide +kernel
def n34_d6_0 := decStates n34_I wBank 9 5 [0xecda3e5a0f8103f,0x47e00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 5) (nx := n34_x5) (decHints n34_P 165 [0x5511344122166612,0x83331181888b2b15,0x62225e6888183b11,0x9ba717379009b91e,0xa0a0a90101b97aa7,0x71e0701e267e21a1,0x301a16b5e05b09e,0x901b9015b090909,0xb311330b0b30b2b9,0x3b2b55530b0b30b0,0x6b626213b17bab2b,0x2b84b44b44b3b4ba,0x11e81883b7b52b5]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxHeartbeats 0 in
theorem n34_len6 : 5 = n34_d6.length := by decide +kernel
def n34_d7_0 := decStates n34_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := levelStep_fast (nl := 5) (nx := n34_x6) (decHints n34_P 24 [0x625b6266b21e51e4,0xb888b5e57b5de462,1]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 := lowSearch n34_B n34_l7 (by decide +kernel)

def n35_T : Nat := 0x2aeefccc2aeefccc
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,4,2,3],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false),(0x3333333333333333,4,[0,2,3,4],false),(0xa0a0a0a0a0a0a0a0,5,[1,3,4],false),(0xaa00aa00aa00aa00,5,[1,2,4],false),(0xf000f000f000f00,3,[0,1,4],false),(0x3300330033003300,3,[0,2,4],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n35_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 5) n35_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 9) n35_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n8_B n8_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(3,1,3)]),(2,[(3,1,3)]),(6,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(7,[]),(8,[]),(8,[(3,0,2)]),(1,[(3,1,3),(2,2,4)]),(7,[(3,0,2)]),(9,[]),(10,[]),(2,[(1,1,3)]),(8,[(1,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,17,18,19,21,22,23,25,27,29],[0,1,4,5,8,9,16,20,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000]
def n35_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 20 20 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[4,0,1,2,11,12,3,17,5,8,7,24,21,22,20,18],[19,23,9,16,14,15,13,26,30,31,6,28,29,10,25,27]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d4_0 := decStates n35_I wBank 9 5 [0x15924582d4d8b05a,0x248a6839b94d0658,0x83]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 0 []) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxHeartbeats 0 in
theorem n35_len4 : 5 = n35_d4.length := by decide +kernel
def n35_d5_0 := decStates n35_I wBank 9 12 [0x15d24932d961265e,0x160bc589c1790693,0xfa743e9c960bc0a,0x4f076831ba48773b,0x6037]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := levelStep_fast (nl := 5) (nx := n35_x4) (decHints n35_P 41 [0xb9b30b8b22b51b4,0x8800e5b1177113b4,0x9b6bbb2b8b8ab1b,0x779000780]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 12 = n35_d5.length := by decide +kernel
def n35_d6_0 := decStates n35_I wBank 9 5 [0xfcb03e498fc523f,0x4f47e0a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 12) (nx := n35_x5) (decHints n35_P 147 [0x22007b0cb6011106,0xe0eb7033300db802,0x22fb800611677093,0x1ca2b333aa0c81b2,0xc61ea09092c3b7b9,0x4111565646466b63,0x5e4543b000b1e51e,0x228007b0b16163e5,0x600779009a973398,0x4b0a0009101614c0,0x3034b04b20284b]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 5 = n35_d6.length := by decide +kernel
def n35_d7_0 := decStates n35_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := levelStep_fast (nl := 5) (nx := n35_x6) (decHints n35_P 19 [0x6b1e31e21e12bae1,0x1e35e2321b3b0b]) n35_cfg n35_l6 n35_len6 rfl (by decide +kernel)
def n35_d7 : List (List Nat) := n35_d7_0
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := n35_l7_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 8 := lowSearch n35_B n35_l7 (by decide +kernel)

def n38_T : Nat := 0xeac8eac0eac8eac0
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[0,2]],[6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n38_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[0]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d4_0 := decStates n38_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 0 []) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 := lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0x30fffc88f088f888
def n39_R : List Nat := [0,1,2,3,4,5]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,11,27),(5,10,42)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := [(0x5555555555555555,8,[2,5,1,3,4],false),(0xcccccccccccccccc,8,[2,0,5,3,4],false),(0xaaaaaaaaaaaaaaaa,8,[2,1,5,4,3],false),(0xffffffff00000000,8,[2,0,1,4,3],false),(0x5555555500000000,6,[2,1,4,3],false),(0xa0a00000a0a00000,5,[1,3,5],false),(0xa0a0a0a0a0a0a0a0,6,[1,3,4,5],false),(0x4040000040400000,3,[3,5],false),(0xff00ff00ff00ff00,6,[2,0,1,5,4],false),(0xffff00000000,4,[3,1,0,2],false),(0xc0c0c0c000000000,4,[0,3,4],false),(0x5500550000000000,3,[2,1,4],false),(0x404040400000000,3,[3,4],false),(0xcc00cc00cc00cc00,4,[2,0,5,4],false),(0xcccc0000,3,[2,0,3],false),(0x1111000011110000,3,[2,5,3],false),(0x1111111100000000,3,[2,4,3],false),(0xc0c0c0c00000000,4,[0,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,5,4,3],false),(0xcccccccc,4,[2,0,3,4],false),(0x4444444444444444,6,[2,5,3,4],false),(0xa0a0a0a000000000,5,[1,3,4],false),(0xf0f0f0f0f0f0f0f,7,[1,5,0,4,3],false),(0xf0f00000f0f00000,6,[0,3,5,1],false),(0xaaaa0000aaaa0000,6,[2,5,1,3],false),(0xaaaaaaaa00000000,6,[2,1,4,3],false),(0xf0f0f0f000000000,6,[0,3,4,1],false),(0xaa00aa0000000000,3,[2,1,4],false),(0xaaaaaaaa,4,[2,1,3,4],false),(0x4040404000000000,3,[3,4],false),(0xffff0000ffff,5,[3,1,0,2,5],false),(0x4400440044004400,3,[2,5,4],false),(0x2222000022220000,3,[2,5,3],false),(0x2222222200000000,3,[2,4,3],false),(0x2222222222222222,4,[2,4,5,3],false),(0x4040404040404040,4,[3,4,5],false)]
set_option maxHeartbeats 0 in
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n39_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 2) n39_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 1) n39_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 21) n39_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 5) n39_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 22) n39_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n39_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 38) n39_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 40) n39_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 34) n39_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 10) n39_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 18) n39_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 16) n39_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 34) n39_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n39_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 2) n39_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 2) n39_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 37) n39_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 20) n39_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 17) n39_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 33) n39_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 36) n39_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 41) n39_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n39_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 38) n39_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 10) n39_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 17) n39_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 33) n39_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n39_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 6) n39_B n5_B n5_L (by decide +kernel)
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[(0,3,4)]),(9,[]),(4,[(0,2,3)]),(10,[]),(11,[]),(3,[(0,0,4),(0,3,4)]),(12,[]),(13,[]),(14,[]),(4,[(0,1,3)]),(15,[]),(16,[]),(5,[(2,0,1)]),(17,[]),(3,[(0,0,4)]),(18,[]),(19,[]),(1,[(0,2,4)]),(20,[]),(21,[(0,0,1)]),(1,[(0,3,4),(0,2,4)]),(3,[(2,3,4)]),(22,[]),(3,[(0,2,3)]),(21,[]),(23,[(0,1,2)]),(24,[(3,1,3)]),(4,[(3,2,3)]),(24,[(1,1,3)]),(5,[(1,1,2)]),(21,[(0,1,2)]),(5,[(0,0,1)]),(25,[(0,2,3)]),(21,[(2,1,2)]),(26,[(1,1,2)]),(3,[(1,3,4)]),(27,[]),(23,[(3,1,2)]),(5,[(3,1,2)]),(28,[]),(29,[]),(5,[(3,1,2),(2,0,3)]),(30,[]),(0,[(3,3,4)]),(23,[(2,1,2)]),(26,[(3,1,2)]),(31,[]),(3,[(3,3,4)]),(3,[(0,0,4),(3,3,4)]),(23,[(1,1,2)]),(32,[]),(1,[(0,2,4),(1,1,5),(0,3,4)]),(33,[]),(0,[(0,3,4)]),(25,[(3,2,3)]),(22,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(0,0,3)]),(21,[(2,0,2)]),(23,[(3,1,2),(2,3,4)]),(26,[(3,1,2),(2,3,4)]),(1,[(0,2,4),(2,3,5)]),(1,[(0,2,4),(1,1,5)]),(34,[]),(35,[]),(0,[(3,0,3)]),(21,[(0,0,2)]),(2,[(0,0,4)]),(0,[(0,0,3)]),(2,[(0,1,4),(0,0,4)]),(21,[(1,1,2)]),(3,[(2,2,3)]),(3,[(2,2,3),(2,4,5)]),(3,[(0,2,3),(2,4,5)]),(3,[(2,2,4)]),(2,[(2,1,4)]),(2,[(2,1,4),(2,2,5)]),(2,[(2,1,4),(2,3,5)]),(3,[(2,2,4),(1,3,5)]),(2,[(2,1,4),(2,0,5)]),(2,[(0,1,4)]),(3,[(0,2,4)]),(25,[(1,1,2)]),(1,[(2,2,3)]),(22,[(3,3,4)]),(22,[(0,3,4)]),(1,[(0,2,3)]),(22,[(2,3,4)]),(3,[(0,2,3),(1,3,4)]),(1,[(0,2,3),(1,1,5)]),(1,[(2,0,2),(2,3,5)]),(3,[(2,0,2),(2,4,5)]),(1,[(3,3,4)]),(1,[(0,0,3),(0,3,4)]),(0,[(0,2,3),(0,3,4),(0,0,3)]),(1,[(0,3,4)]),(1,[(3,3,4),(2,0,2)]),(22,[(1,3,4)]),(1,[(2,0,2),(3,3,4),(1,5,6)]),(3,[(2,2,3),(2,3,4)]),(0,[(3,3,4),(2,2,5)]),(3,[(2,3,4),(2,2,5)]),(22,[(1,3,4),(0,1,5)]),(22,[(0,3,4),(2,0,5)]),(21,[(1,0,1)]),(1,[(0,3,4),(1,1,5),(0,0,3)]),(2,[(0,0,4),(2,1,5)]),(25,[(3,1,3)]),(1,[(2,0,2),(0,3,4)]),(3,[(2,0,2),(0,3,4)]),(1,[(0,3,4),(1,1,5),(2,0,2)]),(1,[(0,3,4),(1,1,5)]),(0,[(0,2,3),(0,3,4)]),(24,[(1,2,3)]),(1,[(3,0,3)]),(1,[(0,0,3)]),(0,[(3,0,3),(0,2,3)]),(0,[(0,2,3),(0,0,3)]),(1,[(1,0,2),(0,3,5)]),(3,[(2,0,2),(2,2,3)]),(3,[(2,0,2),(2,4,5),(2,2,3)]),(1,[(2,0,2)]),(3,[(2,0,2)]),(1,[(1,0,2)]),(0,[(0,2,3)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[3,7,11,12,13,14,15,19,23,28,29,30,31,35,39,42,43,44,45,46,47,48,49,50,51,52,53,54,55,60,61],[0,1,2,4,5,6,8,9,10,16,17,18,20,21,22,24,25,26,27,32,33,34,36,37,38,40,41,56,57,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000,0x800000000,0x8000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000]
def n39_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 133 133 8589934591 31 33 8589934592 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[12,22,25,5,13,17,7,16,4,15,6,1,3,18,19,0],[8,2,27,33,28,11,51,24,45,55,20,72,103,31,39,36],[101,10,93,41,100,9,14,26,123,122,23,35,21,95,75,94],[119,91,42,65,37,69,62,63,54,34,29,40,56,76,58,49],[71,46,89,88,30,92,44,135,145,153,57,166,70,133,161,147],[157,102,48,52,138,139,141,142,150,151,152,64,265,268,82,83],[148,149,140,146,164,159,53,98,270,269,329,331,134,167,137,160],[143,144,162,165,168,154,155,158,163,66,177,105,351,215,218,216],[273,280,97,132,136,195,408,197,278,173,170,172,217,201,230,233],[239,247,360,266,271,336,298,358,371,370,156,309,178,314,111,171],[248,279,286,190,203,208,204,211,219,223,224,228,231,237,240,259],[274,272,330,337,277,275,281,342,346,285,376,289,402,415,297,74],[394,327,120,363,365,369,884,125,447,564,889,246,301,313,287,175],[169,176,185,181,182,187,192,189,193,191,282,348,209,262,212,214],[227,229,234,260,284,110,306,238,263,276,340,345,283,375,377,288],[290,399,295,398,404,412,416,267,321,395,396,397,420,372,359,362],[364,575,80,492,506,573,577,32,73,392,411]]
def n39_d3_0 := decStates xRoots6 wBank 9 3 [0x1440022010005100,0x235032000200801,0x88]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 0 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxHeartbeats 0 in
theorem n39_len3 : 3 = n39_d3.length := by decide +kernel
def n39_d4_0 := decStates xRoots6 wBank 9 36 [0x1333022010325504,0x22000304d0808890,0x3204110081818820,0x10a01cd801014009,0x120088040c074202,0xdc45c004540409,0x2433022010306908,0x35018dcf008804,0x1a20020080028035,0x50300d40080800c0,0x4f07180cb8010046,0x440014360e82001,0x22401100850cc,0x2205000111008804,0xa50cc01001286c0,0x4a00167c1e330040,0x43c660080a010007,0x3600454251b0024b,0x10001908088800c,0x810088040c82044,0x2818d84c04402064,0x2088046c06420223,0x400810440a010020,0x1040200408049900,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 := levelStep_fast (nl := 3) (nx := n39_x3) (decHints n39_P 17 [0x3f0e21f0c0f21f38,0xfc0fc0f921f913f1,0x313f21]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxHeartbeats 0 in
theorem n39_len4 : 36 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 36) (nx := n39_x4) hs n39_cfg n39_l4 n39_len4 rfl
def n39_d5_0 := decStates xRoots6 wBank 9 48 [0x14a9cc1103254dc,0x405008004aa1044,0x6070b91000cea7c0,0x4a0e1f09a0e1725,0x4d0c15048267500,0x300c26a40080624,0x6c01150266580800,0x440c133302204099,0x706260110004cea0,0x4d03830f10200c0,0x1660200818060c51,0x730440c0c370b80c,0x80310ac01100830,0x83006721b801000,0x633804050080084a,0x4070705d0a011dce,0x5d120d0382e6d00,0x382e85014000e,0x202804001750804,0x152c6701400963c8,0x480802001ea06020,0x208049d81a04024e,0x1b2000302c128891,0x301c12848681c09,0x1284808480933404,0x14000940c0400030,0x4049722004972020,0x127c0016a093e10,0x3e00063049f00033,0x399f824ba0011412,0x20a01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 := n39_g5 (decHints n39_P 43 [0x52f23f421f821f85,0x588ab55c0f13f62f,0x594fc0f6c0f13f55,0x833f43c33494f94f,0x4447443433f]) (by decide +kernel)
def n39_d5_1 := decStates xRoots6 wBank 9 48 [0x84c06a060182130,0x4042600002198,0x41b82a02020f4150,0x40f2d862760440c0,0x40ce5370041e1899,0x54040060182d1808,0xb46002000300c16,0x3a0005a06350300c,0x319c180302cdc009,0x4570688c558080ce,0x19cb30399cb30c11,0x4833966003396685,0x38dc0300c0e0e460,0x10060e4c006240,0x44d8000c03072300,0x38ce420389b1003,0x670600c0e3700463,0xc0373a30023c038,0x80a01000a1421a8,0x1191d22a021e4f80,0x150002864848289,0x1d4801050060746,0x181d18010040c03,0x70150100e7c0ac0c,0x6008073e05404039,0x6039f0110201cf80,0x11010180e8c0600,0x40e750440c0736,0x72e82205039b411,0x11040e6d218]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_1 : LevelN true n39_T 5 n39_d5_1 := n39_g5 (decHints n39_P 63 [0x52b2b2ab96290c60,0xab8962922441e2b4,0x13c4003460004000,0x160c40a1f4491f9b,0xa1f40f91f1e991f1,0x9b91fa1f440f6]) (by decide +kernel)
def n39_d5_2 := decStates xRoots6 wBank 9 48 [0x282062a02138f8,0x4018496002804,0x11f02a28848f8008,0x2008a824750a8081,0x2302a24974437417,0x243887b028003c33,0x348c008020601869,0x50061a3e02006018,0x60d1f01500868cb3,0x4cb08818346c0600,0x2e006ea2e02a0174,0x180300d367c078d0,0x2824d8800c0375a,0x43700401018910c1,0x63e01890dc1580c4,0x128486e054022431,0x2121b8181217802,0xc6e7c044484e044,0x1b9665c1b966360,0x6a372cd6e372cc4,0x23a600500079d88c,0x780c11cbc0080006,0x400195080069a11,0x4000f4033e004050,0x1401a60200a00cf,0x4000a00d180080,0x19f002008500686,0xf0001006980d428,0x2008000803580]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_2 : LevelN true n39_T 5 n39_d5_2 := n39_g5 (decHints n39_P 93 [0xf472f72f0c72f70c,0x2f52f082f0c1f9b1,0x25929543f9293b26,0x52fb1f3b595c1f29,0x5229299bcb022020,0x299699b44053f400,0x1f4913f53f40f92b,0xf309b39463f63f2b,0xfe1f2b3d0fd1f3d0,0xd0ff1f0a2bd0]) (by decide +kernel)
def n39_d5_3 := decStates xRoots6 wBank 9 48 [0x180e002000200d60,0x8034c096000200d,0x6c000401a602b000,0x80a000200d501,0x4033e002001f80d3,0x4200300d181a89,0x46004010001806a4,0x601a302b0001806,0x4010300d441f000,0x4020010300d14080,0x601a30011a818069,0xed0300cf8010d40,0x23002008d80c0352,0xd42080d80c03,0x3033b89c0101402,0x28818080a000b2,0x1840400634c04010,0x6e31ec04011a8190,0x2cc205c2ccaa5c2c,0x404dd0c404d9d040,0x2880b35c080b30a8,0x50080103a20f65,0x20643028040081a7,0x1800103010f00200,0x21601400818080a,0x210301014024840c,0x1814026385404012,0x6551a966555b9664,0x2a196ef1ec2aef26,0x284d8f8a84d80802,0xa9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_3 : LevelN true n39_T 5 n39_d5_3 := n39_g5 (decHints n39_P 56 [0xf0043f63fb1fae0f,0x1f073f0d0f31f482,0x1f083f941f0092f4,0x222d0f01f93f4004,0x1f82f73d0f3451e4,0xf447343362f52f04,0x39620df620d]) (by decide +kernel)
def n39_d5_4 := decStates xRoots6 wBank 9 48 [0x349f00034bc0f8,0x700100010cc9806c,0x78287c00046663,0x110a138180a1780,0x1130028003cf14c,0x7808980040045,0x30008a800044c00a,0x87c0600200022,0x43d02200021f0180,0x1100810ec008a80,0x14086e1ec76043d,0x7b02178860217811,0x70086e0088204370,0x1f978b902178b93,0x49427023452f03,0x1508cbc15000467c,0x7811119781811978,0x6430306e2f030ba2,0x20622a1802028796,0x78ec4e914bc0100,0x7c0168e1e3700b46,0x2000f2600f00078,0x3004050007918028,0x50f1b802028043c8,0x43c6e25c3c5e2e40,0x80006252300220,0x4a3700401031290c,0x4f128bc08018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_4 : LevelN true n39_T 5 n39_d5_4 := n39_g5 (decHints n39_P 84 [0x1fd1f229222cba31,0xf0c43342b2b5e1f9,0xe1f0ce0ff1fd1f72,0xb2220ce0f2b0cf1f,0x3f40f5230dfa3f53,0xb832b2b2662b2b5b,0x51f44f5f2b7b9b3a,0xb4242b2b51f51f44,0xab49a2f95c3fc3f2,0x29993]) (by decide +kernel)
def n39_d5_5 := decStates xRoots6 wBank 9 48 [0x2a001b0f808a1cbc,0xc8c06000063e0,0x6044000636022020,0x2064300418008190,0x2201031b8110100,0x79018dc088040c66,0xc6e008300637022,0x613011031b810088,0x1b018f8a40d40c7,0x4b85d0446c063603,0x379f4ba0d970ba3e,0x54003682b49001b4,0x80a011a001420a8,0x10085a0500801420,0xa10088005008014,0x4007506c04050080,0x3688201001e41100,0x24c800da0881400,0x6a94002e90c002e8,0x201104006d1ec005,0x1741811174181717,0x4c2e8f74b2e85452,0x4ce0ad340267062,0x7009320133822050,0x4410099c150c004c,0x4e608044027300,0x5d00882973393011,0xd9bcbaa71bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_5 : LevelN true n39_T 5 n39_d5_5 := n39_g5 (decHints n39_P 102 [0xf31f99699d1f992,0x94f73f48abab849c,0xf53fe1fc1f83f548,0xd3f44abab55a1f31,0x5873f699288ab21f,0x29299cb58d3f6992,0x959583f992f92529,0x1ff1f3433f51f343,0x1fe0fd1f93f301f3,0x1fe1f93f323fa3f0,0x3f693f39b23fb3f0,0xc3fd3f7]) (by decide +kernel)
def n39_d5_6 := decStates xRoots6 wBank 9 1 [0x1b01150da]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_6 : LevelN true n39_T 5 n39_d5_6 := n39_g5 (decHints n39_P 1 [0xa2f]) (by decide +kernel)
def n39_d5 : List (List Nat) := ((n39_d5_0 ++ (n39_d5_1 ++ n39_d5_2)) ++ ((n39_d5_3 ++ n39_d5_4) ++ (n39_d5_5 ++ n39_d5_6)))
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := (LevelN_append (LevelN_append n39_l5_0 (LevelN_append n39_l5_1 n39_l5_2)) (LevelN_append (LevelN_append n39_l5_3 n39_l5_4) (LevelN_append n39_l5_5 n39_l5_6)))
def n39_x5 := toC16 n39_d5
set_option maxHeartbeats 0 in
theorem n39_len5 : 289 = n39_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 289) (nx := n39_x5) hs n39_cfg n39_l5 n39_len5 rfl
def n39_d6_0 := decStates xRoots6 wBank 9 48 [0x14f99c150027cda,0x54be00071e67d054,0x5008001312a54114,0xc129f40706094f,0x952a0781c4a7d00,0x281c4a8d0080207,0x1a252f06e252f804,0x29f402008184a871,0x2008004a9503c002,0x50e0101400254680,0xc04a770080a0112,0x3442705e1297c02,0x24bb03a24bb00010,0x7a976007a176004,0xea5d80c34753e00,0x3ac0a00040a52310,0x1f8a4f9000c452,0x24eb01014002942c,0x48bc44293ac5e001,0x4070e1f20403870f,0x232020501c389489,0x2f870b9010180e1c,0x6e1c2f404240e1ba,0x3070f900010387c8,0x101000141c4a4002,0x141c3b4000a0e1f,0x4340400030711908,0x60e1ba020081838,0x280385e040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 := n39_g6 (decHints n39_P 129 [0x34433eb444ecfeb4,0x4ebeb444fcfeb444,0xb13f21f85a1f4554,0x229b944f20df444d,0xf44db83b38ab4424,0x91df8c0f4191dfc0,0xf0275ceb9848c0fd,0xf022021f0df22909,0xdf19f06f02202094,0x9f74394f031df331,0x33f122691f044732,0x4090ab920104419,0x69954b4b]) (by decide +kernel)
def n39_d6_1 := decStates xRoots6 wBank 9 48 [0x1b00070fa25070bc,0x2c9a6a2f4414f2ec,0x1404d2a0d020267,0x52a0014026758080,0xcc2685800061209,0x6780c48133f00400,0x80309a70021204c,0x6004040184d2c000,0x309a18000300c269,0x4000184d2a010180,0x15e0200018268580,0x133ac40132edec13,0x4050004d0b2e800,0x784ceb2180026758,0x65d80890133ac041,0x15c2a0004cfa2a04,0x7981c1a0c3cc2213,0x44061e60722030,0x4030f301820187b0,0x40c27cce0c2dc000,0x30fa000a0187d03,0x798100e0c3cc0607,0x207062460f03830,0x2c04050383113010,0x309030af00048187,0x4660c27c0033061b,0x7d17c185dd40185d,0x2190624c000c830,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_1 : LevelN true n39_T 6 n39_d6_1 := n39_g6 (decHints n39_P 96 [0x23b225223ba26b6b,0xf247ca1fa4e3fa1f,0x3b1f5df0df072fa4,0xf39f0563f461fb1f,0x565355ab51e088c1,0xf546c1fb1f2e5d0f,0x43bc53fc1fc1f82,0x572f1b4f53f341df,0x5d0f55563f88ab55,0xdf52fc4f4c5682f5,0xd1f44041f041f7c0,0xd1f]) (by decide +kernel)
def n39_d6_2 := decStates xRoots6 wBank 9 48 [0x3062380401830fc,0x4c0001830fa01018,0x1830f601004060c4,0x20c2f49a0c2f4020,0x1e602008181883d4,0x800189183c000c,0x1889804000c3cc04,0x60000c3ac0405000,0x35d830bb11030bb1,0x20e48061761f0617,0x830e701014020c,0x600c39d780c2dc20,0x616e1002830d7010,0x40c2f9400c2f9ee0,0x30fa1a000187d12,0xc2f97a0c2f83600,0x46010005c4295044,0x4884eb008001a214,0x80050214a8000,0x44296000080310a7,0x6214a8020401,0x2148c0016109d601,0x5800109d60100010,0x884ee0087c42758,0x27d02012a13b8300,0x1dc18a917c0004a8,0x5f061f05f06002f8,0x4af8fa0c390]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_2 : LevelN true n39_T 6 n39_d6_2 := n39_g6 (decHints n39_P 61 [0xff1f62fe1f58441f,0x30b2f62f52f4b62,0x4c74b0d0d4c0d4c0,0xf4442f1fe1f8523b,0x74e0f4e0f2be0fd4,0xdf616f401f844e0f,0xa91df6970df66970,0x3b0dff3faa3f6]) (by decide +kernel)
def n39_d6_3 := decStates xRoots6 wBank 9 48 [0x7211f42c003e4fa,0x74020281c848d03c,0x800849903c00423,0x60101400424680a0,0x1f47d0080a012121,0x3b1f4773b17c3b00,0x6c77288ec5f0c000,0x4000d0ba6402181,0x30ba64000485cfa0,0x4012305cee008001,0x1c1c173e88c172b,0xe0b9f4060705cde,0x5cde1c8382e6f000,0x50081c173380a0e0,0x2070ba540f0385cf,0x2000905d2a0100,0xb05cfa008682e7d,0xe0080008174c800,0x2e7d00802060ba,0x501402000ba640f0,0x174a804010005d2,0x76000b9f4380080,0xf85cfa008b82e7d,0x4e01014021743802,0x3c0ebf3e82a010b9,0xa99f40f002fcfa0,0xe05d8152c5f0040,0x7034f31a9c0bb10,0x2300800500d4c800,0x4001206a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_3 : LevelN true n39_T 6 n39_d6_3 := n39_g6 (decHints n39_P 135 [0xf43b3f4343449b3a,0xf993aaa48b3f38b3,0xebf5f97b9b39a3f5,0xb51f2e4eb43f3fa4,0xc343fa2f44c3f7ba,0xcfc0dfab33a2f4b8,0xf43f881e33b3bab8,0xcb4451f49bbbbb51,0x961f170dfc3f93b9,0xf43c9b83b93b3ab3,0x4aa331f43f431fa2,0xeb448331f8ccbcb3,0xaa444344ebeb4434,0x1e0d3f4473f4b8a]) (by decide +kernel)
def n39_d6_4 := decStates xRoots6 wBank 9 48 [0x7e069f20028834f9,0x3523078001a79800,0x8001a9180802000,0x27992c000d3cc700,0xa0006a263b0003,0x4c80234000353201,0x6aa1f22d008001a,0x74f30101c7a6d8d4,0x7808003d36c02001,0xfb1e97802008f4c,0x2bc00c02ec3c3d2f,0x145d81d145d91aaa,0x9760200a28cf002,0xc22ec00c12ec0ec,0x24ed1d020127680,0x578b410093b80c08,0x660605824dd18824,0x6918125780016093,0x40e0499e0607024d,0x24f9000a0127d00,0x7c8100e093e42c07,0x407049d60603824,0x1024af0004812758,0x4092e4021a049f21,0x58127c890125e86,0x7c804000404a6200,0xa049f20002024,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_4 : LevelN true n39_T 6 n39_d6_4 := n39_g6 (decHints n39_P 124 [0x9626f0831df0060,0x2f4392f392f349b0,0x6b2b5224444b4b09,0x252b422b24242b6b,0x5224442422b2b225,0xf83f7103b31001a4,0xab3423f423f76801,0x9fcb43bab93f76ab,0xf459fea0df040404,0x3ffb83f3b50f2759,0x83f3be4f36f3b3b9,0xf0f4f6bb36f43bfb,0x704761]) (by decide +kernel)
def n39_d6_5 := decStates xRoots6 wBank 9 48 [0x604a1a0003024f9,0x660203024cd01004,0x1000127581400093,0x4092ec7000049d60,0x41267888125d8b,0x92bc04050499e15,0x541247bf012578bc,0x131824fc0a824af0,0x48a093f0c6092f00,0x24fa22824bc00,0x465d8b400093e868,0x3b0cbb0028cbb03a,0x7e97600619760,0x9d070081006274d,0x5f0604e5f0080a01,0x620601910dc0c180,0x1021290001064084,0x3050c81076800143,0x109c01400330422,0x434083ac0c030d,0x344d820bbab020bb,0xc10980000803042,0x1018060847000040,0x798d80c03042700,0x4000a04246000a02,0x41763503020f302,0x844d08082ec40,0x2028]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_5 : LevelN true n39_T 6 n39_d6_5 := n39_g6 (decHints n39_P 198 [0xdfab46f23f36f04,0x1b83b883b7fb3bb3,0xf4f1e3bb30df001b,0x46f405f47759f46f,0xbeb1d34cb4cb405f,0x3b3beb705f3b1d83,0x73b7776eb1d77757,0xf3f4b4beb7b73b77,0x6b6b01f66fbebeb6,0x3b3b63bfb3b1e3aa,0xc3bfb01f3b1d16f,0xfa4a416fa469fa91,0xf68d461df634bc61,0xb222821df42361d,0x451e42225241e20e,0xd83f20220056f061,0x46474448b0df0002,0x447747b0df1e461f,0xf020479fab821020,0xf00334389f02421d,0x43bc06f004f89]) (by decide +kernel)
def n39_d6_6 := decStates xRoots6 wBank 9 48 [0x7aab820bb2a020bb,0x8084c80066041,0x4a80245041dc340,0x400041f434000281,0x410770a8105f0a,0x110417c180417c18,0x4c626d8280e313ac,0x13ac0004189e6001,0x4bc180c4af000286,0x2f804401899c1e18,0x320200d487a045ca,0x1c168c004002805a,0x800240b48c0c030,0x66e018061a05a300,0x4001905a64031202,0x5a60140182cdc00,0x60182d180001006,0x382e0300c168c000,0x182d1800818060b4,0x60300c168c1640c0,0x4f300800060b4c86,0x800c0b36c001605,0xb36c02000302d13,0x465d0002cdb1a818,0x2cf31c004000b4,0x6990143c0b370600,0x4000b4c802340002,0x7315c180597c2d00,0x2f7f15f581f804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_6 : LevelN true n39_T 6 n39_d6_6 := n39_g6 (decHints n39_P 363 [0x99f3841df1330330,0x614f13101f6b99f3,0xf10c061df167b0df,0x1df6161df6668b0d,0x9f28ab96261df279,0x54542b452b0b0407,0xb2b52b25222b452b,0x545444545ab0df22,0x423e8452225a9f25,0x6d51df2e24422a9f,0x44cb0df28ab89,0x41e044101400444,0xf000444100015f40,0x5202220222922b9,0xb02b2001e20c9f02,0x200cf0df40010442,0xb220b222b2b9012b,0x1e402222b2522b2,0x14417111466f41e,0x441176f42e0401,0x212224486f001004,0x4c60112e25202022,0x2220222486f8d9f4,0x22290102e252020,0x9f020222025202e2,0xc9f00486f4f9f0e,0xdd0e9f0023f986f,0x222961df4730fb9f,0x22b2522b2b6b2b2b,0x60af649522b2b444,0xf4488fb4d9f691df,0x24344bb431e42c0d,0x442]) (by decide +kernel)
def n39_d6_7 := decStates xRoots6 wBank 9 48 [0x2181dccf001dcbb,0x401593ac00ff2ec,0x500b10cf23310af0,0x1c462bc02c42bc2,0x1918ae0080c8c77,0x5f5a2315e162315e,0x62bc1e462bc0c462,0x420672dcce3fc008,0x1ae15f5b1bcce3b,0x1c1c7d000500e3e8,0x636c0c07071b6030,0x401038390b0781c1,0x38eb0281c1c6d80,0x4d804340e36c0012,0x38fa120389f0d038,0x1004320e43800190,0x60e4700803071f80,0xc03071b8010300,0x18390e0000c1c7d,0x5b000101c7980802,0x3c000e36c0006071,0x642c0a0100039130,0x200071b602008001,0x38eb010001c6d81,0xe33c3e0e2ec7000,0x31838be0a804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_7 : LevelN true n39_T 6 n39_d6_7 := n39_g6 (decHints n39_P 90 [0xdf44434340f5f310,0xa4f34433e47444c0,0xf8c0dfc4f7c0df43,0x25f1e42e2bb6c0d,0x1f0051f025fec0df,0xdc0df02f93f2c3f7,0x6f21afac0df02f22,0x80b0b2ababa6f489,0x5fb6fac0df222528,0xb6f096fabb6f96f2,0x840043f3a2f4002f,0xfc0df]) (by decide +kernel)
def n39_d6_8 := decStates xRoots6 wBank 9 48 [0x3400038fa22838be,0x601c5f0b4000e3e8,0x31ad74ba0c038be3,0x6a06739b637af17,0x58507d124505d,0x507d004000414264,0x140200142640f000,0x3e80401000a12a0,0x42b000a0fa258005,0x508d0c000283e,0x7d0b000283e80405,0x2a00141b43e000a0,0x7976000200cf29c0,0x25d800a28b3e54b5,0x404bb24c04bb0031,0x323e44423631f200,0x48f9248c8bb0201c,0x480098323e4006b1,0x419262000b0c8f,0x25200118c8f90080,0x320c8f90e8001432,0x646d800d8323e400,0x3976370397615000,0x65d80c8e073e18e0,0x88c0181d386401,0x3a70040b00c0e9c,0x140181cf80205006,0x1006074e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_8 : LevelN true n39_T 6 n39_d6_8 := n39_g6 (decHints n39_P 143 [0xa99a6f1af971f63b,0x2d0df02af193331e,0x4cb443eb11eb4440,0x4c6f13c44cb3161f,0xbc6f48b314cbc6f1,0x34433eb4434eb44c,0xf3400411003af144,0x5d0df0461f115d0d,0x410104af340414af,0x9b0049b044407004,0xd2f70049b0c2f64,0x700401e4a9b40010,0x434f024f400]) (by decide +kernel)
def n39_d6_9 := decStates xRoots6 wBank 9 48 [0x74e000040181d30,0x80303a70010200c,0x39f03f0181cf8010,0x3700c0e7c08c060,0x40e8c0040c0303a7,0x3c06073e8040601,0x73e804010181d2a,0x4050181d1a1580c,0x10580e75b240e5d8,0x6cb03976ca039760,0x8280736d98072e,0x795301cbb3881cbb,0x2d9a072ec044d039,0x2039d602028280e8,0xe85a340e5d8bc1,0xac0c0736c040103,0x103a16100781cf3,0x20020081d2301014,0x10140e89b380e5d8,0x6072ecfe072ec200,0x1cbb010b00e75b3,0x72ec043c039b6a7,0x40e7d0a80e5d178,0x1039741803974180,0x40e5d04404073e88,0x2e80004019393808,0x230803d0a798a89c,0x40040142a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_9 : LevelN true n39_T 6 n39_d6_9 := n39_g6 (decHints n39_P 230 [0x6f19aa0060100109,0xf4cd0df61f1e011d,0xe41041f424f4dd0d,0x411044002e461e01,0x44f25f04ed0df1e0,0xf6fe6f69b2e01000,0x644f442e024f4466,0x44f1e0df445af00,0x424f2e0df07f15f4,0x7724f9b07044a014,0x77352f44db44006f,0xf15f7059f944f301,0x4a4db44034bcc4,0xb4a04db44a04a4db,0xe160c11941144db9,0x1166991e1d6f34f2,0xd0dfaa6cd0df8d64,0x1e4a4a4440f4496e,0x6dd0df994e6f407f,0xdf66f6f40f6aa66,0x7440f40f2e0df61e,0xc9410c116af0e2f,0xc0df2e16af1e1b4f,6]) (by decide +kernel)
def n39_d6_10 := decStates xRoots6 wBank 9 48 [0x283e0200202a1513,0x740100580fa0200d,0x607d527581401613,0xaa2ed1c1f549d62,0xd4a5d07d545d80,0x34940f9b1294bb,0xa075974005036c,0x2ec0a00281b6010,0xfa003c0a07d10ca,0xac5cab3ac360028,0x6b091d6d0172aceb,0x7001000642495000,0x1848fc0014406124,0x40001006124e0a20,0x6124a80803091f,0x4a40203091dc0100,0x69091f2000514424,0x4923000582475800,0x190247580400040,0x485804a400092460,0x400123ac045d0004,0x3ac0a01000492307,0x2b00048eb2580024,0x24858c000123ac,0x58b000123ac04050,0x4050919e3e00048e,0x48eb1d804247580,0x124a886122ec8602,0x400092542d00800,0xd8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_10 : LevelN true n39_T 6 n39_d6_10 := n39_g6 (decHints n39_P 75 [0x43cba4cb1e01e410,0x541df0004040002e,0xf940135f435f0009,0xdf0029641df9541d,0xf45f40e2f710b8e0,0x704b17f7af010517,0x3030700335f0317f,0xcba03]) (by decide +kernel)
def n39_d6_11 := decStates xRoots6 wBank 9 48 [0x2003a0fa15048ba,0x5400d136c92d12ec,0x30158cbb00344bb0,0x3249f4332497,0x75c08925d80c925d,0x760a249560005124,0x236e06492ec0c492,0x60f000ccdb17889a,0xcd0b02804003344,0x17800666d8080200,0x3336c7c00199b6,0x19b602008cccf0a8,0x2800668d10c043,0xbe0d80800334688,0x2ec0016829f43782,0x347c0dc345d8dec8,0x40c030d27014018,0x242c040601869180,0x60d1b602008183,0x68bb0e804347584,0x550d176b80d17674,0x34021a3e82a1a26c,0x31b97cbb0aba49b1,0x174102f976552f97,0x6a1ec365f2e8fa5f,0x5006683e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_11 : LevelN true n39_T 6 n39_d6_11 := n39_g6 (decHints n39_P 235 [0x1b4f0c9418e0df11,0x72f7af992e145f1e,0x4343cbbe0df4cb11,0x4004ce0df004db4a,0xd0df7eb31e477447,0x935f114007773775,0xa0c9cb27f4901093,0x2f020501df308af0,0x22250220228b29d,0x55f202093f0df022,0xf0df2920009af020,0x2202220220259224,0xb955f302555f237f,0xa4f3b037fb21df03,0xdf031df19f02f0df,0x1df06f0331df21f0,0xe2aaf5bafaaf6043,0x950f670df52f0df3,0x2aaf5bafaaf71f9b,0x1df8af0155f0df3e,0xfcb2001f21df01e2,0xb22681dfcb22581d,0x2209f2919fcaf5c,0x2265f29d2f020022,0x122122250221]) (by decide +kernel)
def n39_d6_12 := decStates xRoots6 wBank 9 48 [0x533417404019a0f8,0x3177651ec80682e9,0x69b1ec0c9b2ec416,0x7ace7e0800ceb36,0x243700203121f805,0x4e0200890cf0100c,0x78ac484f87402243,0xde0a8909f1f0909,0x8006b3ac360212,0x31b9f834001acfa,0x506e5d8006e5d818,0x63e8dcbe1b0dcbb6,0x245b41dc1b1b97,0xf3b0dc0287ad27e,0x187d014004c3cc0a,0x3178006397634001,0x67c0500647370070,0x203239f8000191,0x11cf30280c8e6e,0x5e018395f6a1bc02,0x4b58f60064177071,0x1f44d0c9784db617,0x800329903c0019,0x7a0100400194a80a,0x56000c9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_12 : LevelN true n39_T 6 n39_d6_12 := n39_g6 (decHints n39_P 245 [0x5229199cb9c2f010,0x92265fcb29bcb225,0x92265fcb29bcb522,0xdf0056f002200522,0x209f0df0a60dfa60,0x40f4422b75f50e2b,0xdf4ac0df04001df6,0xdf91e02b20009bf0,0x14499201df101,0xdf300b1fbf0df44,0xdfef0df470f4f9bf,0xf423aafdf0df3cf0,0x101ff0df99bef0d,0xaf2af01012247f28,0x6acbacbdaf47f20c,0xb2b223e2b224423b,0xdf8b22b2b2252222,0xb2242522b2b8b801,0x2523e2b4244220b0,0x111710447702222b,0x12f2b85f14412f00,0x2f72b2b442b23e2b,0x1e73beb00f41e71,0xa97724b4b277241e,0x22f0922f039]) (by decide +kernel)
def n39_d6_13 := decStates xRoots6 wBank 9 48 [0x193e80405000651a,0x405008650e008b8,0x6978100100432930,0x65e148f4033f09b6,0x178002880cf83d00,0x1c000fc033e0a203,0x58033f000040b00d,0x200d385600cbc2b2,0x400050067c000081,0x28033700214019f,0x19f0ad0a00cf801,0x3484010067e0d828,0x10069c004000401a,0x80008034c002000,0x69c014000401a600,0x8034e004000200,0x184000401a703800,0x4019f02e0200cf8,0xcf829010067e088,0x603c08033f11e040,0x33f004010200d2,0x1f82b0200cfc2581,0x1d810067e1580803,0x8034707604019e8,0x70b604019f802028,0x20200cdc1f010067,0x67e1f00803370c,0x3e02a04019b87c02,0x590200cf82b81006,0x2b408033e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_13 : LevelN true n39_T 6 n39_d6_13 := n39_g6 (decHints n39_P 394 [0xb7822f39cb922f73,0x2f00b44227b7b24e,0xe2f22000c06b6b0e,0x1110e2f1119aa000,0x1612200196b6b116,0xdf4e0e2f1119a01,0x996b6b1610b764d4,0x70df4d40df612211,0x11144af2f477100e,0x95f11001700057f4,0x95f2b77f3167f414,0xf20e2b322b54f22b,0x67f1e202221e2b03,0xa2b2b554f240024f,0x7f225202022022a2,0x2022022a2a022005,0xf700220057f22520,0x1df334487f00351d,0x1e61fa5f61f61ff4,0x7f064f12f95f7701,0xfeaf96fa7f4417f9,0x1017101411e411e0,0x251df1b7f144a7f1,0x7fb7feaf4a7f67f4,0x11e22e464f464f9,0x11e4010b002e11e4,0xba7f7b751df4602e,0x5d4f2beaf54ffaf2,0x17b851df100b166f,0xc0c551df0caa064f,0xf0006064f000b0b0,0x9cb924b7f2bc7f0b,0xd7feb73700611e29,0xf1e72277672276eb,0x7223e4222b7bb51d,0x21e40012e05e4227,0x22000c0caa00101e,0x60e70df2266]) (by decide +kernel)
def n39_d6_14 := decStates xRoots6 wBank 9 48 [0x3f019f0001f80cf8,0xcf8008fc067e0b8,0x32f212032f0b23f0,0x65e1c4065e4280,0x1180cfc8580cbc53,0x67e00046033e000,0x704423019f022118,0x11180cfc1c88c067,0x4067c00846033f00,0x19784d019785711,0x65e00574033f218,0x19f0013700cfc868,0x41b098067c0015c0,0xe4032f02a72019b,0x4380cbc0121c067e,0xc033e0006c019f0,0x6002000300d38100,0x601a180200018068,0x4010300d1c010040,0xcfc15818066e00,0x80080c03470e806,0xc033707c06019b8,0x19f0100300cdc0a8,0x11b018069c0d40c0,0x4fa010d80c034600,0x3c00033e8a40001,0x34a80a010000d32,0x20001a540200800,0x1c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_14 : LevelN true n39_T 6 n39_d6_14 := n39_g6 (decHints n39_P 498 [0x424f9f0011011144,0x42f9f2b0af012221,0xb0b446b6b012220,0x220b0b446b6b0422,0x42202b22246b6b41,0x2202b546b6b52244,0x220b0b446b6b2244,0x4414f4464061df44,0xdf1e4114e4644014,0x1e424261df4161,0x4220b0b26b6b21e4,0xdf71220b0b99cb94,0x4220b0b6b6b9361,0x2a2e0111404461df,0x247f209f022022a,0x422324022001bf22,0x6b522454442243e2,0x42202b22246b26b2,0x6b6b24571df52244,0x14671df1e4220b0b,0xd2f9099904343440,0xf2e094f2e0d2f000,0x42bf09afc9f09f0d,0x191e7f86fb6f095f,0x7f0044993bff7f91,0xc1fe7f441e13e016,0xab8ab8a71df83300,0xababd71dfb71df0e,0xdf54f0055f521df,0x88ab5544fe7f00bf,0x8f71df462f4bf448,0xb5ab5508f28c71df,0x5f76fcf0df50055a,0x1201f0df4522881,0xbf201024081df228,0xbdf0df1e2623584,0x43e24241e8639f0b,0x448824544420b0b2,0x3e40044437f621df,0xdfa048848224408f,0x57f00057f909281,0x5bf2d0df3e01bf1e,0x1df0321dfe9f089f,0x521df205bf02938,0x2025922481df292,0x1df000321df004e2,0x2fb4f025521df262,0x5f6bf4a7f418f00e,0xe7feaf8bf47bf09,0x97f7bf]) (by decide +kernel)
def n39_d6_15 := decStates xRoots6 wBank 9 48 [0x19f44b0000cfa,0xd1a1d800067d0ac,0x7000067d0080a000,0x4033e82a00019b43,0x21c011100cfa008b,0x80cce010140203,0x760800802034982a,0x7a1c032f02001019,0x7a2ec01022eddc3,0x1a4f900028a27c80,0x691f400692e40400,0x1925d80008803e4,0xb1d60500058f30,0xbb1c0002c758080,0x33c2a010b19e2e0b,0xf3e0588f010142c,0x7976150b15e150b1,0xcb2ec00ca2ec010,0x1985d802205d80,0x7310050bb00354bb,0x8001436c02000a1,0x50a1760200850cf0,0x879800c8043e46,0x80200022460f00,0x43cc70010001123,0x2b00010f325800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_15 : LevelN true n39_T 6 n39_d6_15 := n39_g6 (decHints n39_P 186 [0x64f49bf76f66fd4f,0x7f67f091df591df0,0x4981df7439f7bf4b,0x91df44344344772e,0xfabf28f84791df46,0xe4e91df74487bf54,0x8f4bfbbf553e4772,0xb426b07220b0baa0,0x544422821df2e246,0xf99641df0e2f0442,0xdf122440df111cb,0xf0438f04104a0044,0x83b5eb00f434cb38,0xf77eb3b738f1b00f,0x7eb3b775573beb00,0xb4a775573beb00f7,0x5f30395f300d2f99,0x2b54f3b5f7367f3b,0x57f9a2bb5f3b73,0x97fb5f7eaf0a7f70,0x66f0d4f7]) (by decide +kernel)
def n39_d6_16 := decStates xRoots6 wBank 9 48 [0x22263b00010f3,0x7a2f00010f301014,0x5804003f3ccbc042,0x4bb111c4bb001c4b,0x119f200531765738,0x7902800467980014,0x6c00cd2ec0400269,0x45d8804c5d9704c5,0x98bb5b898bb4d09,0x5c051766f1317635,0x28eb01014000a42c,0x5854000a32c5e000,0x66f051761500028e,0x3ac008d2ec01112e,0x15001c8db01000c8,0x54027233c00722ec,0x32160210018db0,0x62b00018db010040,0xc6d8f8000636,0x641c2a010319e15,0x2001031ae1001004,0x2818db008d40c798,0x40642dda062ec043,0x42036031b602008d,0x6f2eedc3f802245d,0x8b85d882]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_16 : LevelN true n39_T 6 n39_d6_16 := n39_g6 (decHints n39_P 160 [0x47f9f438fb7f064f,0xf4db4042d0403403,0xfe21df0033f9581d,0x31df36080df99b8a,0xa6091f648f501df4,0xbf9a2afe31df110c,0xfdaff31dfcafdbf1,0xeb377738f319781d,0x1010734af1e73eb3,0xbf44aaaf041df443,0xf0df45f0df34430d,0x7fb21df0009af3be,0x6f046fb5f241df9e,0x441df40341df39f7,0xef0df2f0df340aaf,0x5bf08f730f4bf3b,0xdf3e0321dfc21df0,0x9521df00421dfc21,0x621df0c21df3b00,0xf4b0df099b210410,0xf19681dfaf0df0a0,0xd1ff21df33]) (by decide +kernel)
def n39_d6_17 := decStates xRoots6 wBank 9 48 [0x3bb8080bb00880bb,0x50f6024d1761d101,0xbbb88f601421769,0x1d7030017630b9,0x6b01174006d804ba,0x14020041c0313001,0x3cc700f001d6020,0x405008010b0803c0,0x2260202804008180,0x80123010140200,0x6b4e00400758e00a,0x7002003cc8601001,0x3cc200200801231,0x63815800eb8a0040,0x3cd9c002ed44002e,0x218000eb028c000,0xdb1c0080a0042c,0x5a400a0036c7c050,0x605001b69c02800d,0x11316014007990,0x10bc006d8400405,0x56cf001767f00176,0x40b0007580858003,0x77300176a7001763,0x8780036e2a002e,0x5b180b8bb2f000bb,0x405111]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_17 : LevelN true n39_T 6 n39_d6_17 := n39_g6 (decHints n39_P 155 [0x1dfdc0df0e4f099b,0x1f0648f0baf2d013,0xf0ea0df099b11009,0x9f0429cb0055ec0d,0xdf30d31df30390b,0x58f22f7bf441347c,0xfbf3931f4ebf4c6f,0x5f38fc0f0cf3b3f3,0x31df3308b92fb5f0,0x3344015b301335f7,0x31df631df3331394,0x3831df3731df30f6,0x429f3034004a04a,0x1df4343038b329f7,0x26f4731dfb20df63,0xa4a026fdb44a4a01,0x4cb04831dfdb34a4,0x432]) (by decide +kernel)
def n39_d6_18 := decStates xRoots6 wBank 9 48 [0x6b0787cbb25dd0bb,0x6c961f2ec04010f9,0x33f87cbb010143e6,0x781f36c042c0f9d,0xf9768e0107ceb01,0x7c1f2ecbc1f2ee2c,0x3c907983c905d8,0x24848c0401241d61,0x40405241b6100100,0x241b610010149089,0x2f0a8041e6785404,0x40040500a0f00009,0x70099e028b804cf0,0x4cf010f002678095,0x41c86012bc049d00,0x105e16e100a80802,0x3c60578080a3033c,0x10c0e7ba8c0af1,0x2300533c203029c2,0x299e022d814cf01,0x586790c0a4f80858,0x51d67f2d176021e0,0x3010f0b46d808585,0xf602bb1765e2d17,0x3b378f6023797777,0x12a1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_18 : LevelN true n39_T 6 n39_d6_18 := n39_g6 (decHints n39_P 116 [0xd0db44cb41d044cb,0x148c0df4cbdb4db1,0x4620dfc31dfb31df,0xdf620df4db1b31df,0x1df9d4440d443c31,0xf0831df340419b3,0x10dc31df9dd31df3,0x7eb9d799d7029f38,0x343c77551e7eb9d7,0x1dfb20df426f81d4,0xb0db44a40db1d4d3,0x1cf0200224db4db9,0x70df0093a1df119,0x241df39]) (by decide +kernel)
def n39_d6_19 := decStates xRoots6 wBank 9 48 [0x3b0e950bb011509b,0x29f4551b176556a1,0x200010cc7c00400b,0x232163e80200331f,0xb1f43400058fa00,0x287d078285e0b400,0x7080000a1f400698,0x402879e27e104285,0x43c043f00245021f,0x22640225010fc02,0x10001132008d000,0x70400280008990b4,0x60a8085e0a800043,0x18021781800810f,0x4404043f082042f,0x340008cfa08810bc,0x400633e8364d2f0,0x20098cee0798cbe0,0x8a7e0143cb63f00,0x2f80200229f40103,0x76010048a7703c8a,0x14001e3eaf001229,0x70f1780500078f80,0x43c6e014021e3f01,0xf1783c0f1780202,0x4c7d000fa263e882,0x1b000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_19 : LevelN true n39_T 6 n39_d6_19 := n39_g6 (decHints n39_P 423 [0x3009995a1df00,0xdf0dbf0053f241df,0xf31df01e31df0441,0x911aa49f1cb90dbf,0x9f68f9b111331e19,0x68f69f19391df119,0xcb22aa222b2b99a4,0xf22b2b252529265f,0x2fcba42b222b9bf2,0x7b424222f2f9cbaf,0xb2b22b20e2b442b2,0xdf7b78f333c41df2,0xf7b2b22b20e2bd41,0x17b2b253b2cfe41d,0x41df4d41df3368f3,0xd6f34f142e13af1e,0xdff41df991145f1,0xf11142e13af1117b,0x1df99116af1d6f34,0x667ba5f118b0df35,0x22cd0df87f85f77f,0xb22b0bf442b2b42b,0x2b03f2b3bfbfb227,0xffafdd0df251df2b,0x22841df0e2bc7f63,0xb9b7bf3f9a950edb,0xb2b2fc0df8fb93b7,0x561dfab0df322b22,0x5f71f9b3b3cf38ab,0x41df16f170df48dc,0x9bc5ffbab83b686d,0x1df944f2f443b64b,0x44c41df944f2f4e4,0x7f449ba44cb801df,0xe488f444344cf442,0x228c23b74f245cf2,0x2252cd23c4cf2cba,0x2b22b2b288f5228c,0xf22b071df298f442,0x8b9b25561df2e61d,0x2222b2b9b58b5cf2,0xf2224a9f52252e23,0x44242b2b40e2b598,0x52522422b42b2442,0xb442b2b2242b5222,0x455f61df1e2ba44c,0x81df42b071df1e2b,0x9cb1cfcb7]) (by decide +kernel)
def n39_d6_20 := decStates xRoots6 wBank 9 48 [0xa3b83602000292a,0x380200a80ee0806c,0x1000947d0080c4a3,0x4a2f80401251dc0,0x21c1b010000c8d04,0x8190e010b40206,0x7c0806c0c6f06c04,0x7030062f03001031,0x6088189c088080c6,0x1f4180017c185817,0x8a8007d0063400,0x68003e83a2a001f4,0x280a011a00132078,0x4001f402008d0009,0x402028d0008d0ac6,0x3c007d0b068003e,0x3e85a0f001f51b,0x641b07800fa2003c,0x801321681402004,0x23c004007d1000a0,0x402004a83001001f,0x6c0401002540216,0x4680440028011a,0x382c001f41b01014,0x5104005d060005d4,0x202001f51d01000f,0x44005d474005d04,0x43001f4430d800fa,0x168045c7d5e4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_20 : LevelN true n39_T 6 n39_d6_20 := n39_g6 (decHints n39_P 299 [0xb28883b238fb9259,0x22ff0df22239b253,0xf9b58ba8f2252223,0x3a1f949525e5f2d5,0x3b9d9e5ffbab4a8f,0xf995a1df29a9d5f2,0x339b8c5fb30df3a8,0xdf8e5fc30dfb30df,0xdfa6fab88d5f92c0,0x77f3f0df381dfa71,0xbed0df2bf66001df,0xabf71dfa3fabd9fa,0x6ff7f3e2101df222,0xf081df240f52962e,0xdf923e85b71df2e1,0x2903f24f0df92481,0xf992925252201df9,0x69696559f6f6963b,0xfd0f55d71dfc71df,0xf21f181dfe71df79,0xfcba60e0c3e8cb0d,0xf99bf7af60c1f41d,0x1981dfce0df1671d,0xf3358f1958f1399a,0xf349b464cf449a58,0x5fafbf473f488feb,0x5cf0cf49ebf9b44a,0x170df40cf33fbf44,0xfaa170df170df87f,0x490c9bf66170df2b,0xbf4494491e4a4a44,0xcb94f7f44591df46,0xdf40ecbaacbcb6cb,0x9993bf99aa999251,0x99091df82f8bf996,0x44be0df4abe0df4]) (by decide +kernel)
def n39_d6_21 := decStates xRoots6 wBank 9 43 [0x2d0087cfa0daecba,0x62f45f06c041f3e8,0x301120fa1a478ba0,0x30392f836482e83,0x5f004545f006f65f,0x50e0c03cbe3c03c,0x1402870085a050,0x60d8080a01438044,0x10c012f80478009d,0xc004ee010600277,0x4013b882012f83a,0x97c1101004ee5e8,0x2f22f822012b8220,0x2f8f63b2faf83f04,0x324f0440a4f0600a,0x45f4be20a5cbe012,0x47e01060be430fc1,0x4e8b4be011049e3d,0x7c100897c1b2f17c,0x52793c1b2f930112,0x23e3f47c2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_21 : LevelN true n39_T 6 n39_d6_21 := n39_g6 (decHints n39_P 273 [0x491db11445cbaa22,0xecbaacb94116611,0x90c60c1351df4b64,0xbf98f339b8ebf89b,0xf933480cf48d3f8f,0xfabab8a71df4b61a,0xf686bf3e91df4c0d,0xbbf48b71dfeb9928,0xffbfb548c71dff1f,0xdfabc30dfc30dffa,0x51e0df8bfababd71,0xf13f1a1df44abab5,0xdb228abe71dfabab,0x4b0c0c9bf551dfdb,0xc7f2203f2288677f,0x2882e0df091df222,0xe51df71f2885abf2,0xf5f20df191df1e2,0x8571f225d91df224,0x751df2a1dff61df8,0x1df5af18f226b6b2,0xb0c0c851df0c88f7,0x1df0c9bf0c40f6b6,0x71df220bf0c60c99,0xf507f591df1e230,0xf8852a1df22528f4,0x9081df2571df853c,0xdf2a50df8258bbf6,0xcf82581a1df69181,0x4424422345e24282,0x46b2224425452425,0x4425442442e26b6b,0x42525]) (by decide +kernel)
def n39_d6 : List (List Nat) := ((((n39_d6_0 ++ n39_d6_1) ++ (n39_d6_2 ++ (n39_d6_3 ++ n39_d6_4))) ++ ((n39_d6_5 ++ (n39_d6_6 ++ n39_d6_7)) ++ (n39_d6_8 ++ (n39_d6_9 ++ n39_d6_10)))) ++ (((n39_d6_11 ++ n39_d6_12) ++ (n39_d6_13 ++ (n39_d6_14 ++ n39_d6_15))) ++ ((n39_d6_16 ++ (n39_d6_17 ++ n39_d6_18)) ++ (n39_d6_19 ++ (n39_d6_20 ++ n39_d6_21)))))
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n39_l6_0 n39_l6_1) (LevelN_append n39_l6_2 (LevelN_append n39_l6_3 n39_l6_4))) (LevelN_append (LevelN_append n39_l6_5 (LevelN_append n39_l6_6 n39_l6_7)) (LevelN_append n39_l6_8 (LevelN_append n39_l6_9 n39_l6_10)))) (LevelN_append (LevelN_append (LevelN_append n39_l6_11 n39_l6_12) (LevelN_append n39_l6_13 (LevelN_append n39_l6_14 n39_l6_15))) (LevelN_append (LevelN_append n39_l6_16 (LevelN_append n39_l6_17 n39_l6_18)) (LevelN_append n39_l6_19 (LevelN_append n39_l6_20 n39_l6_21)))))
def n39_x6 := toC16 n39_d6
set_option maxHeartbeats 0 in
theorem n39_len6 : 1051 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1051) (nx := n39_x6) hs n39_cfg n39_l6 n39_len6 rfl
def n39_d7_0 := decStates xRoots6 wBank 9 48 [0x3f0aa7cbe0aa7c9e,0xfe159013e02bf1,0x41cbf97c1c7997d2,0x852253b921802f,0x209894ee0e094be,0x304a5f00818253f8,0x41297c0206894fe0,0x4a7f0080e253e88,0x129dc261297c0202,0x7a010184a6f00814,0x381e252f80400129,0x202894de010044a7,0x4a5f04004253f80,0x1a20fc26220af08,0x125f80008883ec08,0x7a247f01224bf062,0x34752edea3fbd07,0x60a4ef0300cea7e,0x10293ac88292bc04,0x49de22040a4eb000,0x7178205277814102,0xb149f6311495,0x90a4eb000a0527d,0x293ec7e292f400,0x28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_0 : LevelN true n39_T 7 n39_d7_0 := n39_g7 (decHints n39_P 1242 [0x552e434346eb2264,0x265242eb23233343,0x553334421f32e235,0x442435513f324423,0xe24426b242225522,0x22442441e27b27b1,0x8582442284854244,0x1b1b5ad102225522,0x2422234226424db2,0x4e244e2525242424,0x26b4b4b252245444,0x421b2021224b6b6b,0x220b0b221b521b1b,0xb295224442e24223,0xa2cb223b589f23b4,0x23b2e252523b23b2,0xb29e3fc0f222523b,0x292922294b0df296,0x9288287b7b82423b,0x6b292269222523b2,0x2929923922828229,0x2257b87b8922fb42,0x1f55925292922882,0x939227b7b858225d,0x4b24b24b22922eb2,0x2294b0df29226b29,0x87b7b82423b29292,0x869222523b292882,0x5ab559b555353558,0x55453333f5585855,0x2bb2282584cd554c,0x4ccf0df4c9b4b34b,0x99b9b93b7b7b3b1e,0x91fa1f2882855822,0x4e1f29311f22bbbb,0x4223d1df2428bb52,0x9b2263f220e7b222,0x54443e2524299223,0xb993344a9b9b6642,0x69696339b9b39b39,0xf3b1f491f472f663,0x9b2b344333448bc1,0x93b7b825fb23beb2,0x9922392e292211f2,0x228869225253f242,0x8887b5fb95252929,0x69227b227b28857b,0x82823e822922eb29,0xb27b27b92223921e,0x569227b227b22527,0x4a32e9885d0f2eb9,0x4a1f482f5e938e94,0x499344952f33f41f,0x22abe84df2ab2234,0x72f82f299b27b27b,0xb8744dfab22524c2,0xffbfbab3338ab8b,0x533b1f41f9b9babd,0xbb4bb88ab4888ab5,0xdf282833ab62f4bb,0x2f231e2882888294,0x5222322888b5c1f5,0x39db88562f222422,0x44eb482584c2bb22,0xb47b0eeb4444b44b,0x4349b44949444eb7,0x58584824242244bb,0x6ae2df7628483244,0xb9b67b1e75575767,0x6771c1c610013b67,0x776553e633fb2b2b,0xdf5c6fb776f1f556,0xad20b777f1f5cf73,0x4b3b50f1b251b73b,0x2210013b3b4b6b6b,0x3b3b21b1b21b551b,0x224b6b6b4be0fa3f,0xb521b21b1b3b2021,0xb4b6b3f2e20b0b21,0x13b0b0b3b4b6b6,0xb21b1b21b551b221,0x2df0222b2ff5ffbf,0x29b2df22292cb23c,0xf29c3f022028b2df,0x1e2829802201e251,0x2843df242102200,0x251f01e2020cc22,0xdf05022001220222,0x7525252027fb29f0,0x773e271e20e0b222,0x7337007773737372,0x737737eb377d3f77,0x7737117773737a2f,0xa2feb320d1e792f7,0x55522292fed4d1df,0x522750b0b224b1df,0xf4437d1df4ed43f5,0xbcb4777031f1dc1d,0xe1512df4432e134c,0x1e1eb31131e13195,0x130011b82df31113,0x525b252b2b34e177,0x40df31f52251e254,0xdf4ec3df44322753,0xf43f3934d3df10d3,0x73fa2]) (by decide +kernel)
def n39_d7_1 := decStates xRoots6 wBank 9 48 [0x2e1497602000a4eb,0x3c52578080a2933c,0x1495e10010a4ef1,0x4101c2fc181c2fc2,0x3870bb0101c387d,0x741c2f4043a0e1fa,0x2070bd01010387e8,0x40a0e1da260e17a0,0x18386e828385e80,0x1c2ec04000e1f602,0x70bf010043877800,0x30e17c100e17e010,0x6653f019812fc3,0x221a8bf061a8bf02,0x401351de0f3517e,0x1a8bf01014d46f8,0x2006b1f6316b15e1,0x4cee01034267781,0x5781810133bc0608,0x76001404cfa1884c,0x48267580064133,0x4132ec0033099f60,0x1302657890265f86,0x3099f8040184cfc,0xc267d018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_1 : LevelN true n39_T 7 n39_d7_1 := n39_g7 (decHints n39_P 926 [0x3001d3df3111344,0x100110091931e101,0x545cb513173f771e,0x2223e3df5452e1,0x8227511011225112,0x204df5252200258,0xed73f203e2323222,0xdf52522272232202,0xd3f0b0b222525304,0xd05504df222727ed,0x9d7779d022201eb9,0xb0b7707007604df7,0xb273272727223e70,0x1b3b222cd4c0b423,0x9b6bb103b2734202,0x23f001f6e3f03000,0xaae3fa0c461e093f,0x352df44e0f001f4,0xb20006083f0018e,0x200023b920229e3f,0x2002000101222002,0xfb223b50f0b22b01,0x45b727b3b7b7b3b2,0xf223b3b221124422,0x9f12e24b1e283f05,0x201fe4f220246f25,0x25255fb2fb3e2522,0xb2269f2623fea0df,0xb220b4b0b25522f,0x9f25522253b1120b,0x1b1b8288222bb564,0x3f1e2f4f222593e2,0x516f23b0df0093ff,0xe4f999f131003902,0xc0fa949f3fea0df1,0xdf44a3f2e1e4f4aa,0x5f4e10011100fc3,0xb3ab1e10011149f1,0x1b36016ffb9ab301,0xb42023b9e3fab202,0x3b69f4240b3b722d,0xa2cb2220013b0df2,0x4b8285282db250f2,0x2e3f288286b6b26b,0x1e289fe3f225250f,0xd4ccd05e3fe3f99f,0xd4c4c0d56fbe0dfa,0x3df7117b197b17d0,0x14111103df3b1173,0xf110e2b1100813df,0x161110099aae13d,0x4c56fbf0df010160,0xb0df09cb243c100d,0x2f229cb2abdd108,0xb0260f030933abdd,0x1014104df438b231,0xe27e1df5230019d0,0xdfbcbc48b441e242,0x54c96f3fd44633d3,0x1e54e4377ed1df43,0x79f3451e1df3e474,0xcb4441e5452242e5,0x8d31aa0f161134cb,0xf2e366812df11344,0xf1103ab0df3443a0,0x4f336922df1d12d,0xdf37c31313482df3,0xc0dfa9f434333e82,0x11033a0f33cb0df8,0xc9f3a9f8a2df18b,0xc5522595cb505a0f,0x57c0dfa0f2002557,0xdf002ad055579f1e,0x6f56c0df53a0f3d2,0x57677ce2df76e9f8,0xb0b67b667b1e7554,0xb2b6441c610013b0,0x577551e633d13df2,0x5686d9f64466b9f5,0x52551c5100120028,0x566553a43df25888,0x45562c0df5586f1e,0x3436455a4f5554c5,0x445c310053df1600,0x6ec0df33953df003,0xf33362c0df6b9f63,0x34c0df3443cb0d]) (by decide +kernel)
def n39_d7_2 := decStates xRoots6 wBank 9 48 [0x4099f6020184cee,0x4cfb010102677800,0x58080c1333c00060,0x400099d6050004cf,0x7c265d8b8265d80,0x2f0995e020284ccf,0x34185f84004133bc,0x722030bf13830bf0,0x16e080617e440616,0x5d8080e0c3ec100c,0x7c020c830fe03830,0x7008060c3f8320c2,0xbf1d030bf01830b,0x61de260617e0406,0x185f828185f80814,0x617e0203030df468,0x5d808000c3ec000,0x30bf6b830bf0003,0xf0616e0f0617f82,0x4185f808020c3bc,0x10616e0200830e70,0x4186b8080a0c37c0,0x61fc100617e0202,0x427706c185f06c04,0x10b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_2 : LevelN true n39_T 7 n39_d7_2 := n39_g7 (decHints n39_P 747 [0x3858555ab5005588,0x5d9f5655fc0df565,0x45334c0df55a4f55,0x73df15c013554c55,0x9ffbfb5777b9f5cf,0xf0e93df0033b557d,0xfdc0df2c0df7a3d,0xd50055050588c4fa,0x5334e5a4f565355f,0x13576c4f1e5e9f55,0xf44633d3df1bcbc0,0xbc308b0a3df34425,0xdf334c0df030344,0x33f0fc4f3333f3ab,0x44c9ff0fa9fac0df,0x22545cb533f0f25f,0x52002557c5108b15,0xcb4555455a0f5335,0x5c610a0f160064cb,0x6a0f660f3df00644,0x5588696f644633,0x53531e5ac51b51b5,0x53554c5ed25f533e,0x55454443e543e545,0xc1e53b6f4db1bbb5,0xf3ca6f4f0df7d24,0xafad4ccd454e1dff,0x1af2d0df3f0df7d7,0xe26e1df25d0df2bb,0xaf2f0df7d451e254,0xbbbbb2f1e5bbb2f3,0x7d033040dc6f220d,0xd0dfd6f1af34f91f,0xf00e0f4aa4017d0c,0x303403c34fd42d,0x6f15f7d44ff0f7d3,0x825877d7db2fb2fa,0xb6b207f22cd001df,0x13b0b0b3b6b7b7,0xf4c4c28828558221,0xf82584220d0d7d5a,0x8e0df2235f4c101d,0xb0b0b3b4b4c4c4b2,0xc288285582210013,0x4c4cad6af4c4ccd4,0x122c6f45f44f17f,0x6af3b0b20b0b3b10,0xb2e0df7d4ccd715f,0xb050551b24c02751,0xb7021e0df7dad3b0,0x1ce0dfadb2f35f51,0xdf0d4ccd1001200,0xdf133047df6f4ced,0xaf2d0df27fa1fff0,0x3df00a3f4aa437fc,0x31340bc27f10a1f9,0x4fef0df5af17f300,0xfdd0df1f0df7d7d2,0xff0f3af55fe6ff0,0xcd7d104ccd0130ff,0xb24c4af434f27f4c,0x4cab3451b2252e24,0x9fbb65f4cd6fcaf,0x55f4ccdab4251b6c,0x5f53bb0d4af4cb2f,0xb07f8e0df6c0dbb6,0x2f6cce0df0d0d1eb,0xb34c0d0d1ebbb2fb,0xd0d45fbb550d254,0xdbb2bbbb20dbbbb,0xd0df37f0d51b41b2,0xb1b509f2af0df0dc,0x54c3e254c2af0df1,0xdf41b4252e27d522,0x4caf0df265f7d5f0,0xf4c2bb228258db0d,0x822cbaacb50f2250,0xdf288286b6b8855,0xd0d0d7dff0dfcddf,0x6ab31e44ccd22cdc,0x201df39399696336,0xab88ab333]) (by decide +kernel)
def n39_d7_3 := decStates xRoots6 wBank 9 48 [0xd109de0006884fb,0x4af008244277804,0x13ac0028109f4091,0x40401884fc000484,0xc427700006213e,0x4109f6161095e01,0x4eb008104277800,0x580400213ac000a1,0x4be16084af0f884b,0x2f80209509fc3dc1,0xa5f0f7085f02542,0x717c0104af8fe1e6,0x2422f858f92f812b,0x2c846f0c4845f0f,0x422f80a07211f405,0x8fa02810847f050,0x23f81e422f80a002,0x40202908de028048,0x3f860762f876fa2f,0x10485cfe008342e,0x44e173f812172f8,0xb9dc013005cfe0,0x4be0082c2e7f0041,0x2f802070b9f40e0b,0x7e008102e7f0582e,0x2060b9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_3 : LevelN true n39_T 7 n39_d7_3 := n39_g7 (decHints n39_P 1126 [0xfcbf3077f4430cf4,0x81df47f4522f347,0xb677664663b61d36,0x1b350063b83b886f,0x468af63b63b1e61b,0x312df4435e14cbcb,0x1131114419111311,0x982df36e133501df,0x32e1003013114413,0x13b7767b2b2b7b,0x2b62b2b613df4461,0x62af2b2b63b224e,0x149940e2b66daf0,0x1300553df4432e10,0x11002e12af441119,0x31e43601033801df,0xaf1e6868e2f833ab,0x8553801df006ab6d,0x68683b8fb6773b68,0x612f1b1b550063b6,0xf2af383df7b8f773,0xb562bdaf7785f312,0x1441377111e085f3,0x1100612f11131e,0xfbc343434430c3df,0xdf434501df33801d,0xf85f8af12f339201,0xcb4bcbc001e30347,0xe3df4462e10014cb,0xf110111442e16008,0xfd61e41e60106622,0x6cbf668683b866,0x51df244b241b1b53,0xe252524242424225,0x81df652244422242,0x3b4b66d2f5d3b665,0xbaacb3b3b681df3b,0x9b3b3b333b33b63c,0xe3b5d3b5d3bfb9b,0x3bfbd2f3b1d95ffb,0x2b2b224faf246b24,0x82252587b7b82424,0x2422522444222428,0x44244228282b246b,0x2225252247b87b82,0xeb63b7b5d381df35,0xb5e6481df666b3b6,0xb467b7b690c0c963,0x663b66fb883b67b7,0xe6fbebeb6eaf63b6,0xf667b67b2e66b3b1,0x47b67b60c90c9697,0x4b24b6bb3b88bb1e,0xb2faf24226b244b2,0x2252587b7b824242,0x54b5224442224288,0x45457b7b5455544b,0x4445528822284585,0x2884b88222828225,0x9ba4440f48844225,0x4494440f8b449944,0xf22b466f4e464d4f,0x99220c92e21e2b74,0x22b40f92b2525292,0xb287b882b9b2b2b2,0x944944a444994947,0x464f449449944949,0x224f9f2e4b7f4446,0xf299b27b27b232ab,0x871f22524c2d4f64,0x81bf44282882b7f3,0xf9f261e288823282,0x25222622888b566f,0xa0c0c8851bf22242,0x7b0c7b0caa6baa0c,0x9afaa4a99afa0c0c,0xb888b4993aaa31ea,0x6b33636630e8b338,0x6f3939667b67b633,0x8839f4eb0e7b2e37,0xf35d34bfeb333e7f,0xb5d381df3608f629,0xb34b34b64beb63b7,0x3963b481df1e66b3,0x3b67b7b437b7b393,0xbf63b6663b66fb88,0x3cb38da6fbebeb65,0x1e44b344434eb439,0x1df39b444344ebeb,0x4b34b321df444c83,0x7b3babab402dfab3,0xb844388393393b7b,0xdfab7bfabbbab88a,0xf44ab38f621df821,0xbabb21dfabbbabb5,0x6338d39333a3366a,0xdf44c21df4433969,0x5d3b6319f4334621,0xbebeb66933963b66,0xbebeb6031dffb883,0xeb37b37b69b78f6f,0xdf39bab131df3b7b,0xbf83b7b93b93bf21,0xbaf7]) (by decide +kernel)
def n39_d7_4 := decStates xRoots6 wBank 9 48 [0xb9f4010005cfe,0x5cbe008e42e7f004,0x73b80a010b9fc0f0,0x41d0085cee010042,0x1fcb7212fc1ebf2f,0x625f80014b13ee42,0x1ff0e3fe187f1ca,0x6703f034702ef1,0x7034bf1b1c0bb03,0x500d3e83f89069f4,0x69f60003834f3000,0x3021381a7e8080e0,0x49c0d3ec004e069f,0x69f60439834fd0f,0x1a5faa41a5f87d52,0x697e0009034fb550,0xd3f4fc0d2f4240,0x1fa3902034fd2981,0x7bb601a5e808080d,0x200069e60100034,0x34fb028001a798,0x27d8e0000d3ec040,0x1f6520697e610003,0x7783c1a5f8083e0d,0x4b0697e0200834]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_4 : LevelN true n39_T 7 n39_d7_4 := n39_g7 (decHints n39_P 722 [0xd33939bb33939a33,0xf8d3a338d3334df8,0x8f131df95bf9031d,0x631df3339731df90,0x44331df4433e21df,0xdf431df4334821df,0x40f9a201df06f321,0xb434dfab38f840f9,0x9397b3b7b3b9b8ca,0x44cbbc21df331df3,0x38c9babab44abbb4,0x44b5f8388ab431df,0xab8c33534dfab26f,0x939abbaf9fb9fb0e,0x88abab1e319f06f3,0x1dfabbb88abab448,0x433ab26f4bbbb4b2,0x1df431e4ebeb34eb,0xb31df3e4521df442,0x27b27b26b2ab2244,0xc2c31dfd31df290c,0x6b6b4b13b0b22524,0xb13005100113b4b,0x761161121b1b210b,0x2645c6e83df5c117,0x1554b6b6b4b10200,0x1b1b2221b451b100,0x24b6b6b4b2244552,0x1b1b51b421b20212,0xb5224442e20b0b22,0x150b0b54b6b6b4,0x521b1b2221b451b1,0x8c2df02224455545,0x225252022292cb2,0x2b2b2824822041df,0x2252520210220022,0x220012203e20204d,0x2114df022292a20,0xb62020dbf1e25252,0x41df2ab202df3c21,0x3b464110c1412e42,0xc1413e41e14143e1,0x143e1712df434110,0x901114341df41e14,0x14e063360005b9aa,0xa52df4100111e060,0x2df0752df3552df4,0xdf03b70a6f44db95,0xdf00641df1004b62,0x62df41b3b1004c62,0xb1962dfa62df604c,0x13b0bbb61605043,0x6043413b0bc62df0,0xdf40541df1d82df3,0x3b0bbb3130504441,0x6003b0003b1e0991,0x1e0641df0003b006,0x997bdb4883df1b1b,0x13b550011613b1e1,0x31e65c5b3300361e,0x41df5c5cac3df5b3,0x8fe41df341dfd,0x8f44441dff2f003f,0x4447f841df241df6,0x1e1007d3df41e014,0xdf14468f11010044,0xd3df42e3df401c41,0x4db1e3df1cd3df3a,0x36c41df841df468f,0xf2ffd3df404dd3df,0x3f0e3df0040403f,0xdf40010b3ba0f004,0xdfde3dfae3df4fe3,0xdf3c4dbce3df1be3,0x3df368f7bdbad6e3,0x841df4df3dfab57e,0x77f28e3df30]) (by decide +kernel)
def n39_d7_5 := decStates xRoots6 wBank 9 48 [0x371d834bf2b034bf,0x7c0405069be3b069,0x7010b01a779fc1a5,0x40d3bc043c069b,0x2f034bf8b034bf47,0x76620693e3e0697e,0x20001a7d008b40d3,0x20d3fb141f069f43,0x13e1b01034fe1680,0x3d2f40e3d2ec163d,0x7a5d8107a5e850,0x6010f49f008f4bf0,0xfe3b6017e401e97,0x3f910fe569117ec0,0x7b047f450fe01451,0x4125fb087f25b08b,0x4024ef30024bf13,0x10092bc10092fc02,0x5838125f82c125f8,0x207049760103824f,0xe8125e80474093f,0x102024fd0b024bd,0x8092f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_5 : LevelN true n39_T 7 n39_d7_5 := n39_g7 (decHints n39_P 837 [0xbdb07c0100b3b113,0xb2e03baa003f13b7,0xb0b0c1d1e055003,0x9e3df8b0006003f,0xdf4c41df1d904df5,0xdf7bdbadae3dfc04,0x4df6c445be3dfd04,0xce3dfe04df0db4b0,0x34db1db04df5421b,0xb5650dffd45de3df,0xdf21bad2ee3df3d,0x3dff04df883df265,0xc21b4c20f3df32fe,0x306113b9cbcb924,0xb112112655622111,0x4f04df4100611223,0x4df0d04df3c04df,0x9974df1db1db4dbe,0xe1e54df33db119aa,0xbd41dfdb141e1db3,0x9cbcb9a1db1db11d,0x3e1b30dfdb1ddb11,0x6674df3db141e1db,0xf2774df9b7be41df,0x1b7b28bb52dba94d,0x25202e21b1b1e21b,0xa4440c441e044242,0x2e0652df4342e044,0x2b20a5f41e041e01,0x2202e24b2b22b22b,0xb27b47b7b4522444,0x741e20b0b220b4b0,0x44a44494443b1e42,0xd3df434110011001,0xf110011142e1001b,0x21b361251df41487,0x2351df2087f4db20,0x2e21b1b022239b22,0x251df2223b541e25,0x2025351df2400a5f,0x26b4b82842824242,0x2242882252586b6b,0xc5224441e2551df4,0x3b0c1d000b7c0a0,0x3b6b4b4b0c0c7f3b,0x103b2e03b4b6b6b,0x21b1b2611400b0b,0x3000c7f000603b1e,0x4b6b6b4b1613b0b1,0x10b0b1110006113b,0x113b1121b1b26004,0xb4bd7f3b50f07c36,0x21122001e24b6b6,0x51df0bf1e2520232,0x1554b6b6b4b528,0x1b1b250b0b230051,0x2275b51df0af1e52,0xb6b4b63b0b5e3df3,0x2113b0006163b4b6,0x621b1b2600430b0b,0xb330666d51df63b6,0xcb90b0315c3b6a40,0xbeb061df6343b613,0xf63b647340b0b34b,0xbbd2feb777bbc71d,0x7e51df77f71df7e7,0xb80b3b6277714f77,0x61df77b71df63b69,0x8cab0b1b62361df2,0xc5f561df673b62ab,0x606107675f61d036,0x3675f4aa1da0c4,0x52df00851df60043,0x66961df1e65c6668,0x1d0b3688f7764cf6,0x63b6e51df63b6,0x3b6663b663b0063b,0x3b6fbe51df6636f6,0xb6636f0e3b4b663b,0xbbb3b75fa8ffb0e3,0x3b3b50f0b378f3bf,0xb3b7b7b3b7e5fbb6,0xb0b0b63b0b4b0b67,0x3b3b773b6636f3b3,0x3bfb77961dfd5ffb]) (by decide +kernel)
def n39_d7_6 := decStates xRoots6 wBank 9 48 [0x103024fd05024bd,0x7d60092fc0c092f4,0x300800127d800125,0x17f8b0497e000497,0x93bc1e092fc7209,0x7e1d00824ef01004,0x12bc04092fc0a092,0x4127f07412578081,0x5197e2d0497c2d00,0xc7fc60fea31fc02,0x67d0384e5fbf47f6,0x803139f8030389,0xb09cbf0080c4e7f,0x1e272fc0204139ee,0x89cef028044e7b8,0x25f8080a2737c040,0x1de0202b64df07b6,0x7f038c05f8041060,0x7e163017e0101980,0x780802603bc1e602,0x4887de387f07e34b,0x2217c192217c0203,0x14442bc74442fc06,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_6 : LevelN true n39_T 7 n39_d7_6 := n39_g7 (decHints n39_P 788 [0xb0b63b0b4b0b63b6,0xf63b666553b663b0,0xf0babab6fbbb662c,0x14fbb3be61df3b50,0x883b671df561dffb,0xb1b3b3b0e1b3b83b,0xf3bf61df36f1e3b1,0xf571df663b3b071d,0x3b261dffb14f3b4c,0x61d0cb93b3b2bffb,0x10011001a998f63b,0x698f65c36f63b61d,0xa8f5bfecf5c3038d,0xa95fa94eaf7e5f5c,0x1031c7f015ca8f4a,0xed3df000bf5c1043,0xc36f3cf781df5c5c,0x571df5c2cf5cd5f5,0x7f775cfa71df665c,0xcb98af3bf361dff,0x2002a83b63b61d61,0xdf63b61d08cab63b,0xd30dfabd7f3ab161,0xfb7fb671dffdfbfb,0x461df3beb1d34c5f,0xb61d20029b8d71df,0xe71df161df6f7f63,0x61d1b2fd220029b8,0xb88fb663bfdfb63b,0x1b3b003500fbfb8f,0xefbd30dffbfb1b3b,0xffb3bfdfbfdfbfd1,0x776688f3bffb3b2b,0x73b3beb66fbe71df,0x1df5e73b2e762e75,0x5dbb36677181df28,0xb5dbb061df6581df,0x6b4b6635d63cbaac,0xf5d33dbbd6b6b3b,0xd50f5d1d71f9b9b5,0x1d5d3b681df1d3b5,0xdf1d1decf5d50f5d,0xb1b361dd30df061,0x4b22fb23b3b50f26,0x21224b6b6b26b4b,0xb220b0b520b0b3b2,0x222523b23b2220b0,0x4b6b6b4b981df58f,0xb1110006110b0b1,0x11121b1b2600410b,0xb0b24b6b6b4b616,0x251b1b2320212022,0x6b6b4b52ebffbf3e,0xb0b2100160b0b64b,0xe621b1b261b1b430,0xabbc21b326660cf1,0x12e04141d62df012,0x12e0313100a32df0,0x10007b147b000404,0xb1c13df16100c8f1,0xf400111001e412b2,0xdf35ca33df61148b,0xbf5c4a5c68bf4091,0xbf034bc4a7dbc708,0x6bf04cf3dfab3bc6,0xb36bf43804df50fc,0x148b704df5002f4c,0x833df6132ab21b32,0xcb09cb0319191df0,0x29cb019bf3dfab09,0xb0b24b6b6b4b02f2,0x11b1b23202120220,0x69ba92df123c11e2,0x44dbed3c3c942df0,0x26b6b20e7b26b1af,0x220f2df220e0b2,0x772e242252721122,0xb22263df424b7257,0x633df220e0b224b4,0x2422524211220022,0xa4254442218f2e24,0xb222103b0b12027b,0x1e271e20b0b220e0,0x7277225725]) (by decide +kernel)
def n39_d7_7 := decStates xRoots6 wBank 9 48 [0x200110fb031109f,0x69fc082bc36442f8,0x263020fb000a0107,0x64083ed8c082fc4,0x3820fa19020bf00,0x107d8280e083ac06,0x6c0012041f606038,0x369020bf11348107,0x466082fc0033041f,0xd020bb03068107d,0x746b0415e240417e,0x1064107d00032083,0x6083f00219041dc2,0x1f82301820fc0200,0xc107f0180608,0x6083f80003041f4,0x41fc2201820fa110,0x60080c107f0e4060,0x6083f80203041d,0x41de5701820fa01,0x105f858105780474,0x41e60002020f70a0,0x769c4105f800080,0x4000a041de0a1182,0x5020eb00028107d,0x107588814083bc00,0x22050]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_7 : LevelN true n39_T 7 n39_d7_7 := n39_g7 (decHints n39_P 834 [0x1e20b0b220e0b222,0x772274e218f24527,0xc014df093df19357,0xd0df44db9d3dfbcb,0x2234df22211f2222,0x2db2574dfcb22aa2,0xedb5e2e84dfdb25,0x1df5e73375dbdb25,0x4eb112e45e73eb4d,0x34eb441148d44433,0x4431e43ebeb4eb44,0xb146022df13114,0x722df130144163b1,0xb049bf391df43346,0x4591df434103b030,0xdf740003e4d92df3,0x4744340043444932,0x70a2df3732e4771e,0x3c42df1e70077000,0x41a2df767773777,0x433a1df07742df0,0x2df1dd31143347c3,0x144211dd21b123a,0x91df437a2df160f3,0xac2df4201021b026,0xdf0791df30220020,0x2d2dbc2df2da91,0x4f553b223b9cbcb9,0x2d2a1df2d20027cb,0x79f5b4f1e860df2d,0x2df674732d071055,0x99a4e76771e577ce,0xb00737773377007a,0xb31e732e733eb44d,0x70377117cb99cb7d,0x7734e744db117377,0xe73eb44db7774b37,0xf0416747b447b731,0xc444113df140223d,0xf4477472e42b2b41,0xb72e462e4abf4fc,0xf033df44533df644,0x77e4333df444133d,0x2400042844864e47,0x45511400041b23df,0xf3e42884818f241c,0x51e4744791dfe91d,0xe23df04d91df4454,0x43fcf4ca1df10013,0x4334f23df740103e,0x4ba1df7440045c44,0xe43447744abf4744,0x4e4310033df14431,0x444034133df74111,0x771e4744114c53df,0x102002233df234e4,0x1df5c53df3333df6,0x72e44b34e43454ea,0x2433e477444da1df,0xf28ab288210433df,0xe4c6f4d91df4fa1d,0x44134533df740003,0x4e4771e474400434,0xc2e70b67e51df0b3,0xdf77767bb77ebbb6,0x8f2d34432b2102b3,0x5c767007737fcf02,0xf74abf7437783df7,0x8f37773744eb8a1d,0xc83df077391df772,0xe76772d3472b83df,0xf7eb3307767376c3,0xe83df15c0143591d,0x7700770117373643,0xa1df77a93df77733,0x79bf776777337eba,0x1771117317bbf737,0x67773776c7773771,0x777]) (by decide +kernel)
def n39_d7_8 := decStates xRoots6 wBank 9 48 [0xa041de3905020ef,0x20af2b8281075814,0x3ec0006041f6640,0x60103020ef110181,0x18107d8080c0837,0x82fc6c06041f657,0x20f302800107be3c,0x780800083ec0a000,0x6300415e011c820e,0x107d0080a0837,0x312ec5a01041dc34,0xc625f064625f01c,0x7020c4bf1d0c4bf0,0x176001897e0a1895,0x312bc1e312bc0031,0x44be010146267804,0x35217c62c813e401,0x500b3e808a42dc0,0x59f6030382cfa00,0x7b0301c166d8280e,0x6d560b2fc5cab059,0x30902cbf00048167,0x480b27c0c1a059b,0xc82cfa00064167d,0x166f004320b3f85c,0x50c8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_8 : LevelN true n39_T 7 n39_d7_8 := n39_g7 (decHints n39_P 885 [0x7bbfeb32060df22,0x776c777377007700,0xe73771e56e767773,0x76a83df0041e731,0x1147428f2d5a1df4,0x2d6a1df4170b83df,0x2102014fb4f3470b,0xf004773d91dffd1b,0x2991df34071c83d,0xde91df02ea3df020,0x72d34071021a1df2,0x4ed4f83df4443430,0x444dbdb40404bc44,0x434a2fbbf428f443,0x14341cf4434691df,0xaf4439d3df1bcbc0,0xf7770b37771b1cf3,0x733e737eb377304d,0xf3ac1b20d4e3df8b,0x333134df11db441c,0xfdb11db3db339aa9,0xa1dfdb8a1df37a1d,0xdbdb333db1e3443a,0xfbbdbdb336b33db3,0x4333db39a1df061d,0x842df002e404dd04,0xb44dd40043c40440,0xb7b6b1e4ed0b1dfd,0x758100150b0b56b7,0x50edb55542882228,0x550e0b554b454b22,0x22284581001c23df,0x254442e545454288,0xf5bb42b451b10012,0x50b0b520e0b52b1d,0xb1df225bb1e52275,0xb10010451b0b1df3,0xd83df002e4dd544d,0x44004bc414401430,0x3b1df42b1df4dbdb,0x51e41b1df44dd43f,0x4b352242443e24b2,0xbb4dbdb444544524,0x882bb425544161df,0xdf24221e1b250022,0x51e24244243e26b1,0x6b6b884585454522,0xb1df452885825228,0xdf25545454441e55,0x2303e292cb2256b1,0x60f13e2525212112,0xb004b444b212211,0x1042e0923df040e,0xf404404288231140,0x1e05500041e08b1d,0x8b1df04aa700b0b,0x41e11e4005500040,0x114412df434118b1,0x9b1df42e14144141,0xf042e01e4101e144,0x10046cf43400832d,0x400ab1df00044404,0x177342df4641000,0x42df700700071e01,0x71e0ab1df041000f,0xf772dfdd028b2000,0x60f1dd020221672d,0x2df3dd043421b2bb,0x2bb1dfbc1df140a8,0x202e21b1bb313020,0x9208c1df0205204e,0xf072004e2cb1df2,0x1b1b2d2df700107,0xa011e0db1df04220,0x2df7372e01001a99,0xf001e1991114174f,0xe2cb29201077eb1d,0x1222422525202002,0x977cd6f2df321220,0x2884b8822eb1df9b,0x88771e2885]) (by decide +kernel)
def n39_d7_9 := decStates xRoots6 wBank 9 48 [0x3059f8040182cfc,0x2cfa0300c166e0fc,0x70b8060b3e800030,0x203059bc010182cf,0x2cdf2c80c167d01,0xb27c2c0b2fc0a3a,0x2cdd000101679850,0x5800140b3ec0c3f0,0x406059b6000302cd,0x2cdb00818166f8b,0x7b8d80c0b36cb206,0x200059e6010002c,0x182cdf1c000167d8,0xb2fcac0b2fc0a5,0x167d188164f8c,0xb3785a01059fc34,0x5c7f181dcbf20014,0x63f95a465fbfc7f3,0x1bc02462bf223fc8,0x1c5d8040e0e3ec8c,0x717c010c838fe038,0x45f004060e3f8320,0x38bf1d038bf0183,0xe27c0206071be04,0x1c5f818]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_9 : LevelN true n39_T 7 n39_d7_9 := n39_g7 (decHints n39_P 1058 [0xdf0410007b2b2b7b,0x42b2b013df140323,0xb7222e2b4713df46,0x10c1df412b2bd8f2,0x3df0220b224e2b44,0x522b2b623df12282,0x2bd8f2b221e2b252,0x6d223e80e2b2442b,0x1df02d8f20b20b0b,0x18f28882c1df124c,0x1df02de8743df525,0x200d8f2cb1df025c,0xc1df10202db1df00,0x1df0101ab1df0101,0xdf14010112e4553c,0x14653df4342e0523,0x1e10c1df41441114,0x446c1df00111c1df,0xdf22212224242010,0x2422525202002623,0x12201222c1df2224,0x44cb53df3723df62,0xc1df3c1df81d1df4,0x2852884b881e2886,0x288442422d8f2282,0x2823df2220222424,0x2224242252520210,0xf0b202201224c1df,0xf89b77e63df6150d,0x522b2b220b227c1d,0x7703e22bd8f22b22,0xf144417483df73e0,0x7c1df01141e10c1d,0x22b2b3e21e101077,0xf464771e21b1b885,0x1747c1df770573d,0x6a3df72e07001701,0x11991e11c1df14,0x2279c1df002e1007,0x2c1df24520204e21,0x3c1df710f60116e2,0x229c1df261df288b,0x4c1df24520204e20,0x95206e20220106e2,0x2022202e25c1df2,0xdf5b3300930ac1df,0x34cc3df5b3c3c983,0xeb1df6c1dfbc5b34,0xd1df49b1dffc1df,0x61df7c1df9321df4,0xcc1df08bbc9c1df3,0x30fbcbc0044bb1df,0xcc1df8b404dc3df3,0x3df31b210113048b,0x22dc1df89b77fb3e,0x2021122303e292cb,0x2008b14e21222525,0x19aa99b19b1e1212,0x45e1dbc54df33db1,0x11dbdbfc1df999b1,0xd1df3dbcd474df31,0x422252886b882280,0x521e8444222ec1df,0xff20df371bcb3df3,0x6b4b6d1df7cf22e7,0x22002220b0b24b6b,0xf3e2520231b1b211,0x27cf260f260f5d1d,0x150b0b54b6b6b4b5,0xb50b2231b1b5100,0xd1df1e521b1b250b,0x1b13227cf57560f7,0xb24b6b6b4b1213c,0x11b1b2122002220b,0x6b4b123c13e25202,0x12005110b0b14b6b,0xe1b12500211b1b11,0x434415513c2e1250,0xd1df9f3dfbd1df43,0x21df421df433343d,0xe37461df7fd1df35,0x1df442e1df3335b1,0x1df77751df4334cd,0xf449d1df3442e30e,0x343347ed1df43e1d,0x1df744773735e434,0x344333445b37441e,0x8cf621df3c3401e4,0x4aa403c10de1df3c,0x3003442df00851df,0x3cbc3c3c8cf3c004,0x3cbe1df3cae1df3c,0xf3783c60f3cee1df,0x6b4f1df8c28c802d,0x120220b0b26b7b7b,0xf222ab2258823882,0x48528c28c23c3f1d,0xab26f1dfab902df3,0xb0b24b2ab4b9f1df,0x2258823882120220,0x7f1df2225f1df2ab,0x2ab2ae1df8f1df22,0xf6202ab2120252ab,0xdf71b69cfab25f1d,0xb20f1df7bf71f6f1,0xb220e0b2561df2b,0xf1df2ab521b1b20b,0x1df21f1df02f4e27,0x2be1dfbf1df522f,0xab26c5ab8c100112,0x2f02f3c]) (by decide +kernel)
def n39_d7_10 := decStates xRoots6 wBank 9 48 [0x71760100038fb,0x641c4f804720e37c,0x500838df078389f1,0x41c77808020e33c0,0x713e050713e1d00,0x8283e85a0e2f804,0x41f400050a0fa000,0x202800507d004002,0x400283e80400141f,0x19e4fc591e4bb0e,0x167d80008793ec08,0x6c000a459f600092,0x4c52fd163f801165,0x3e40e322ed8a3f94,0x79020c8bd0001064,0x6c14322f4000a191,0x5000c8fb00800647,0x403922fc02322fc3,0x5d9300e5de4c0e5d,0x70040181cfc2381c,0x300c0e7c01006073,0x6073c80003039f40,0x1f4010181cfa0000,0x100c0e7d0140607,0x73e4088c039f6,0x22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_10 : LevelN true n39_T 7 n39_d7_10 := n39_g7 (decHints n39_P 1153 [0x821df702df345b30,0xf1dfdf1dfbccf1df,0x1673df000bf4aa4e,0x1df5b104310318b0,0xdf3f1df8f1dfbccf,0x241df9cf9e1df602,0x102df3c3cbcbf1df,0xff1df02f02ffe1df,0x8f3c1b3bc002dfbc,0xab4e202220223c23,0xe24b223c02f523c2,0x4af28cfcf1df02f4,0xf1dfb5f71f431b52,0xb336cd7f33bbab2d,0x4f1df9f1df1e3aba,0xebbb21dfbbabbbab,0x1dfef1df3c3cc5f0,0xd1dfbbbbabbb55de,0x1b2302dfcd1df44b,0x4e25221b1b221b4b,0xab2ee1dfff1df02f,0x1b232202229b5222,0x5ab2e21b1b221b4b,0x502f260f002df1e2,0x50f525bb24af223c,0x39b9b3cbaacb6c66,0xb8c9b9bdbbd6b6b6,0xf8c71f8c502df8cb,0xe8c71f8c3c3c702d,0x14cb4cb48cf20df0,0xe02df4e141911c8f,0x2dfeb1145e1eb33,0x31911cb4cb411ebf,0x137e1644e02df2e1,0x14df8d11ebeb1131,0xd3cb98d433cb4339,0xf02df13cf1e02df8,0x7c7c33a17c1341df,0x9e1df11012df4433,0xdf9b1df112df4334,0xb4441411501df212,0xdf1e148e14449448,0x114112df14434012,0xfcb419111612df41,0x44cb994074dfe64d,0xf4012df5e136e191,0x2dfab0df212df424,0x434eb431e1311161,0x404f43141eb3eb1e,0xdf44431e434d02df,0xee2df1041141912,0x107b00c7b5e0100,0xaa02b2b060601100,0xf00660007000e0c0,0x12df1963df10a12d,0x3df1c12df1162e0a,0x61c12df4aa416156,0x1163e100111a4401,0x1006113b4b6b6b4b,0x1121b1b211045011,0x2df03ba0f00b1161,0x2e03b4b6b6b4b0d1,0xb2155100b0b0103b,0xe0d12df03b0021b1,0x1aa110c410001011,0xdf0016e013165e01,0x1c8f410006000122,0xdf1e171e142e142e,0x122df111422df522,0xb7b111391df622df,0xb01110b4b0b07b17,0x113b3b00117110b0,0xe132e132e1122df1,0xe1322df522df1161,0x54e19bf822df1162,0x110063b1161152e1,0xf1038d11591df661,0x22df9270df5c31c7,0x40f12df34622df15,0x22df1a22df822df1,0xf10105c361b22df2,0xd160b03603b9270d,0x12e040901013b91,0x1aa110c411e0606,0x61e05b3e013167e,0x7044070044aa4767,0x12e03e7a42df0076,0x7542df7375e04aa4,0xc7b071e0e22df040,0x60100010b0b07b00,0xe0c004aa02b2b060,0xfe8f2e0700032df0,0xc3e0606400532d,0x32dfe8f032df0704,0xb4a741e06060c8f5,0xc70df44c70df44a9,0x132df00040046464,0x700332df232df767,0x4464632dfe22df,0xce019e0600732df4,0xdf040f2e06462e4a,0xe0464b32df8e0332,0x92e0c32df0ab1df2,0x1910a1e03032e040,0x2e01e910c14b52df,0x31314e0532dfe8f,0xe10a6e01be01e31e,0x36e01e100fe01e93,0xfc52df641e35c310,0x606636660c64d52d,0x4336b32df6632df0,0xf4334ae1df00acf4,0x444040012e03e32d,0x40404440c44e52df,0x4acf2e042e0332df,0x100042df41e0443,0x62dff52df6409b5e,0x732df604460c640,0x44f4acf00c32df6e,0x3000042df3e32df4,0x32dfeb9b10131e0,0x3df00072e0122df0,0x33000400041e0496]) (by decide +kernel)
def n39_d7_11 := decStates xRoots6 wBank 9 48 [0x16039f6040b01cfb,0x500e7d8580e5d804,0x72ec0a14039f6040,0x4f3000100e7d8500,0x408073ec000403,0x4039f6050201cfb,0xc0e5d8fc0e5d808,0x21301cfb3701cbb1,0x414073ec4c072ec0,0x39f6020501ceb02,0x7b010180e6d8040c,0x141e073ec020f039,0x703976020781cfb0,0x40e7581402073ec1,0x39b62b039760200,0xe5d8bc0e5d8080a,0x101cfb1e01cbb160,0x64e3f005942fc200,0x1f60001938fa0200,0x80090a7d800084e,0x7804541760354174,0x51ed543f81006733,0xa07d80024503ed4,0x280fe00281760200,0x6123e80019091f4,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_11 : LevelN true n39_T 7 n39_d7_11 := n39_g7 (decHints n39_P 1136 [0x6961df3132dfeb9b,0x775f6760600f6377,0x4a00fa4665c61060,0xcf7766675f66a0c6,0x6242df77f22df00b,0x40232dfeb9b0c2f,0xf9b449b0360df70,0x2fa73df007407004,0x40f4a9ba40012e0c,0x400332df04a0c,0xdf7007d22df33bcf,0x8f963df110100642,0x5b0122df3e0eb9be,0xa9a9006015e01100,0x5e05b1100532df09,0x632df5c013e06336,0x961df0770306eb9b,0x32df4072e0eb9b41,0x2df7e0f7bcfeb9b7,0x5f783f00642df324,0x832df04a4a414e01,0xe0737342df2e0400,0x67607000340df042,0x474932df74a4a476,0x742df700604404,0x4a11414e04476447,0x13162e0100a32df0,0x48f69b08b3df42e0,0xf493df0001f06006,0x64a48fa412e09b3d,0xdf44bcf001f00a0c,0x644bcf0c30600c22,0x1000b42df0b1df3,0x42df03306300441e,0x7700023f0065e062,0xdf3ab3df030b42df,0x851df0bcf99bb32,0xe42dfbe1df04cf0,0x32df069b2e01031e,0x642df009968b00c,0x93f000300031e,0xdf3c63006e42df77,0x49b8cf3c4b2f0c21,0xb44ee1df7d3d4f3c,0x52df60f4472f3c69,0xacfbc3c103c034f0,0xa0cc31df4a3ca43c,0x47d34f0981df0bcf,0x3c6349bbc3c8cf4,0x152df44ee1df030,0x4343e32df1e3bc30,0x42df33b1f340f19f,0x3c333ce42df88f2,0x2df4de1df003c400,0x33c152df4d6f5b25,0xcf3c3c5b3c103c03,0x1df0342dfa4a43c6,0x4430033cf42df0b5,0xe3c5b443c003c,0xb042df008b8bfc8b,0xc1f8b9b66f38b9b8,0xdb42dfa5f642df44,0x2df443344333400e,0xd152df4cd0df5b45,0xb4dd4dd0404dd00e,0x42df040742df1e4d,0x444003c2e4040edc,0xda41e610605c64ed,0x366060666a0c64a1,0xebf00552df1e4030,0x4a4445e0106752df,0x4552df48e04040c4,0xb014df0952df0443,0x2df252df4052df4d,0x5024c42003307d45,0xb2bb2217d197d1b2,0x163df7007b00c7,0x13df04000bf2df3b,0xe0c0aa02b2b0102,0x900061e0162df1e0,0x10ef2df000100040,0x90a1e010053df040,0x2e0162df11262df1,0x2df0463df0700015,0x62df4362df4db116,0x1be03307d562df4,0x2df2e03552e40a6e,0x4a41ae04553be066,0x56000400662df04a,0x7b2b2b7b043e075,0x101010102b2b101,0xe2b0012b2b222e2b,0xb0b04b6b6b4b2b60,0xb0b010c62df2e00,0x2df0021b1b215510,0xb12df4aa400600b6,0x1e3111000e62df00,0xaa00d62df48b008b,0x304074004a4a2e4,0x3003400443432e03,0x11292df182df1930,0xf11663df193072df,0x1372df9572dffb3d,0x1011949aaa472df4,0x72df763df1f62df0,0x7e1072df11a44013,0x1272dfa9f172dfdd,0xb224b4b20e6b24b,0x1122022863df220e,0x25bbdd15e2120242,0x1a770131001a99a1,0xdf113133e1910011,0xf010114994113972,0xf44013cf2df1a72d,0xdf1919100111053d,0x3133e1c72df11592,0x11cb0dfe72df11]) (by decide +kernel)
def n39_d7_12 := decStates xRoots6 wBank 9 48 [0x28848fb01848be,0x8123eca2122fc,0x5048fb02048bf0,0x245780014123ac0,0x91f65200048fb05,0x6b00800247d97400,0x1400123ec0200091,0x91d60200048fb0,0x4245f80424578080,0x124bb01048af02,0x3601000ccfb248f6,0x1000666d81400333,0x2332fc3a00199f60,0x8664f814664f80,0x3e0a654be13410be,0x6c0c030d1f016829,0x47d898345d850345,0x404060d1b6010306,0x5d874345d804345d,0x7cbb0517cbb1317c,0x22fc0803591f8022,0xd05d850d05d8596,0xb658bf029a0bb02,0x11217e0312178]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_12 : LevelN true n39_T 7 n39_d7_12 := n39_g7 (decHints n39_P 1199 [0x72df0e0b114b994b,0x501110031df2df1b,0x72df191928821104,0x13f72df113133e1d,0xf11a72df1c12df01,0x1b72df113b0b082d,0x2df70463df770bb1,0x750382df3282dfc7,0xf110113bbd72df10,0x11011133116563d,0x1133e17713082df0,0x2e1872df282df116,0x13bb0b0b110e0b13,0x16bb113113112275,0x582df31333043311,0x40682df111072df0,0x3141313e31393331,0xb3df172df582df44,0xf7c7c972dfe72dfe,0x282df33e21df392d,0xdf1441df382df5cf,0xe1df782df2e31092,0x8b440bb1df882dff,0x3782df931272df40,0xf11011c82df882df,0x43131292df93fb3d,0x1101118b013114,0x919492df1e1682df,0x2df1e1192df132e1,0x3131c82dfdd0df78,0x6cbb3443144b317c,0x3198fbbbb33f72df,0x44216cbb3337c7c1,0x88f82df3bb931b22,0xb110e1b100100311,0x132e1919311bb1b1,0xf82dfed0dfbb1e13,0xdf00f12df4aa4131,0xf10a143400344363,0xc92dfdb3df00992d,0xf3d02df04f433343,0xe3f92df7222df704,0x3335bb92df4404f4,0xe92df77e12df4334,0x44792df1e3134403,0x43347d92df42a2df,0x2df374471e43432e,0xb37441a2df73370a,0x18b1034432e43345,0xa2df98b3172df5b3,0x42e16a2df5a2df14,0x2df2e1272df14111,0x118b11142e1999ca,0xf5a2df1b1df4a2df,0x1131e131e191691d,0x2e1999da2df2e131,0x4a2df1e1ba2df18b,0x2df11c9f6a2dfe6f,0x19a2dfb92df14099,0xdf0299b3bb12127c,0x1b221b4b1b222aa2,0x2028b1215e21221b,0x21221221b1b1e215,0x228b11e2593e2122,0x25aa2dff6f20021,0x4299220c93e26b29,0xb22b692252ea2df2,0x299220c92e21e2b6,0x222b40f92b252529,0xc0c963b666b3b62b,0xdffb883bebeb6690,0xdf9e06fbebeb6fa2,0x92000220021e0243,0xb2df29200029553e,0x2051f200200202,0x2791df553b2df,0x20004b2df2cb1df2,0xcb2a73df0114df20,0xe22b2df2929298b2,0x320022022525202,0xe29298b2cb2393df,0x2df2ab2df2f70df2,0x298b3b2df322021b,0x3205b2df203b2020,0xb2df2920004a3df0,0x2220220222591e24,0x55b2df26b2df5e20,0xf5b3df7c7c07c002,0xb2dfcb9470df470d,0xf23bcb9f21df98bc,0x61dfe61df3b0470d,0x570df22db4f552f,0x2df1f1df20f1df00,0x70df570dfb4f557b,0x5004f57b3df04f5,0x55955bb3df504f05,0x5557b2df252555cb,0x20050bb2df21e52d,0x2df2cb2293df1020,0xb2df259f2e29291c,0x111002202eb2df2f,0x3b1511cb559893df,0xb5251220022253b5,0x11021024b3df122b,0x929292c2df2cb1e2,0xdf3e259f2211e215,0x2125bb22e0df0c2,0x11007b197b222122,0xb1803df1610b100b,0x700070199cb912b2,0x2036f9cb31171116,0x6c2df2cb2a73df00,0x202e24c2df292929,0x2f01100122122525,0x115c2df19cb9cb9c,0x220023b553b2213b,0x22360df0210223b1,0x3e29297c2df2cb2,0xf9cb011e21225252,0xb2e02b8e09006136,0x492e41e00b0b2e00,0x4ec2df9e01092e09,0xdf00db1df3e0486f,0xbb3203037c1e0fc2,0x1df09370dfec2df6,0x2df1d2df2f1df007,0xd]) (by decide +kernel)
def n39_d7_13 := decStates xRoots6 wBank 9 48 [0x3b0e890bf010909f,0x397e023595e00359,0x4372fc14372fc4c3,0x2ec6e3f8086e5f81,0x79981ff2e3f80248,0x78589857810064c3,0xbf00130bb00130b,0x2617e012615e3926,0x187fcc8fec71fc0a,0x323978040191cfc8,0x400472ec284727c0,0x3f8148e4f8048e5f,0x64fa00800327d320,0x500800193e80a000,0x4fe11064ba17064b,0x3f81e192f8020f0c,0x200864ee0280432,0x80a1937856192f8,0x1064fe17864be0,0x118033f020192f82,0xb00cfc3f00cbc02,0x67e01028033f008,0x60a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_13 : LevelN true n39_T 7 n39_d7_13 := n39_g7 (decHints n39_P 1378 [0x9d02231e01b1b09,0xdf00fc2df0900500,0x100f4f0009995d2,0x4f00e9f0d2df7700,0x1d2df01452b3df30,0xa130034aa404d2df,0xf00611634705c610,0x2df667d2df661b3d,0xdf6776872df2e632,0x2e5fb500558866d2,0xd2df4e561e51b51b,0x1455150df5575666,0xdf46fea2dfcd2df0,0x10551b22eb2dfad2,0xb012002bb3b3b050,0xb2dfbd2df8d2df21,0xb25024c40b012221,0x2246fad53fdd2df1,0xb0b3b4b6b6b4b2bb,0xb02df0110b2df3b0,0xd21b1b2055022100,0x22df9d2df3b3bada,0xe10014aa422bbbbc,0xe161100773df4462,0xb20e6b24b1611006,0x2025b220b0b224b4,0x57775e2520b240b1,0x224b4b20e6b24b72,0x240b12025b220b0b,0x77753e20b0b2520b,0xb1001777b7eb7b5,0xb73b2b2b73b70b44,0x63e73b62e767eb7e,0x73b77eb3b3b7774b,0xf10010730b7776,0x3070044aa463b7eb,0x93df0075c7144017,0x422df7eb2e2df771,0x200271e2df777677,0xb776c77447744b37,0x440b7677bb777ebb,0x4b1e2dfeb00f1b22,0x100150b0b54b6b6b,0xf1e521b1b2220450,0x4b225bbd22df3e2d,0xb2e00b0b04b6b6b,0x21b1b261170b00,0x224b4b20e6b24b07,0x240b12025b220b0b,0xe2df242250b0b20b,0x7b2b2b7b72773e24,0xb2b2b0b10012b2b,0x2210014e2b7fb767,0xe2b5e2df2b7755fb,0xb0b212024e2b7770,0x5e2df2b52520b0e2,0x2df0106e2df1ee2b,0x57e2df1e2b0101e2,0xb4b7e2b8e2df2b45,0x2b5e2df22b225222,0x10014aa47703e2,0x17873df737110011,0xe2df005e16e2df14,0xe2df7762fb0b1779,0xb2b9e2dffb22b9b7,0xb5221b1b2b21b4b1,0x2b774e22b8e2df22,0x20b0b24b6b6b4b2b,0x51b1b261b1b21202,0xfb2f22dfde2df3e2,0x9a3654df5c352fb2,0xc05c339a3a9564df,0x2df33301a15c5c05,0x1df001f2df773397,0xeb1df2f2df73373f,0x4a949a111433f2df,0x111e01e10101999a,0x2df17db331f2df00,0x1915f2df7001db2f,0x10111e9a3a999a11,0xf71f2df5e1001e10,0x15f2df33f2df75a,0xb9cb2e1913001130,0x121212002955cb9c,0x10001112e2121212,0x27556f2df20021e,0xcb9cb2e191200220,0x5e1007fe19cb9cb9,0x8cf74df365e17373,0x27b6b2ab28cdb0d8,0x20b20b27b6b26b7b,0x252cd23c1f2df210,0x828822f2df369b92,0x4df9ab37f2dfdb32,0xbfb333984df93948,0x53333f2df00fdfdf,0x4f1df888c78888c5,0xc7f2df707f8f2df7,0xb57b6b7b6b5ab338,0xc4f2df0101550b50,0x8c57528822258833,0xe29522329b228822,0x2288008b5f2df201,0x7f2df22272252223,0xb27b6b7b6b24885,0x8782102dbdb220b2,0xeb52225882275db2,0x58cd28f2df2201db,0xb7777b6b7b6b4482,0x7070101711e70b70,0x585878272722779d,0xb80f197b28783277,0x11009919cb917b17,0x712b2b13b161000,0x32df111660010,0xc90c90c2e06b006b,0xce0bf2df6e039390,0x7b7e01e39e0ef2df,0x9b7b3b7b80f3b80f,0xb776661001663e3b,0x3b76671e6fb2b2b3,0xfb77132dfff2dffb,0xb2b7b80f3b2b7b3b,0xb0423df03b18e2b7,0x3b663b0005c2df13,0xb3b553b2210012b7,0x203df5e2df2b71e2,0x22b82b3b72b232df,0x2001e24e2b82b88b,0x226d2b2525202102,0x22b2df022703df0,0x22b012b202020022,0x2b2]) (by decide +kernel)
def n39_d7_14 := decStates xRoots6 wBank 9 48 [0x1401978050a00cfc,0x10067c00008033f0,0x33f0a604019f8000,0xda0200cfc1c8100,0x10067e00408033f,0x33f10204019f805,0x78db0200cfc01010,0x6810067e18408033,0x23019783f019781,0x3f15c032f0dc032f,0x3c6c00cbc0309806,0x700006019f06c019,0x20300cdc00818067,0x67c0740c033f00,0x3f802b0019fc3603,0x10000cfa0080006,0x67d01400033e8,0x33e80400019f4810,0x4610000cfa1c0000,0xb8065d07400033e,0x3a2900cbe1100cba,0x780239019fc8f019,0x60780cbe0083c067,0x2033f80a01019f,0x19dc020080cee01,0x65f12c065f07402,0x158]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_14 : LevelN true n39_T 7 n39_d7_14 := n39_g7 (decHints n39_P 1869 [0xb224df21e2b8b22b,0xdf2b20020b1e23e2,0x2522b2b4421028e2,0xe2b220e2bd8f2b25,0x6b0e2b6bf14df6b0,0xf12603df0200fe2b,0x2df2b52520004c2d,0x2df010303df12b5e,0x5403df1e2b010133,0x503df2bd8f2e2b45,0xbb24df197baa1e2b,0xb00b199149117b17,0x1e1001a12df710,0x4012b2b1d72df161,0xf03df1532dfe8f01,0xcf903df1e1162df1,0x4df91aeb43d7411f,0x8f44c8f441c8f4a2,0xf714114c8f4c8f4c,0xf1f7ff2df1e1a12d,0xdf711303df203df7,0xdf1ec532dfe8f6e2,0x3df1e1c72df1e03,0xf4abf4b9f4b03dfa,0x3df0c1df411c03d,0x1917b97baa2af11d,0x6142e100167199,0x2b2b01606112b2b1,0x2210012e2b7b2b7b,0x12b0010101011e2b,0x7eb7b07baa00e2b0,0x71e07600010007eb,0x2b006060b100b000,0xfc24df78f7b3302b,0x2e78f7b78f7bd24d,0x403df77660b60b3b,0xdf903df01017e2df,0x632df8bfb03dfa03,0x1df2b2b413df4466,0x2bdaf513df46645f,0x2b7be24df42b7b2b,0x20b20b2b0b5e2b7b,0x1018e2df2b72b2b2,0xdf2b2b41c03df410,0x13df41e2b4464413,0x10047b07b1e42bb,0x60601ec1e040001,0xdf2b7b1e2b02b2b0,0x2b7b2b7b034dff24,0x3bfbfb73b73b222e,0xd03df2b2b503df2b,0xdf62b000101732df,0xd9f513df46af4413,0x761e2b60e2bb13df,0x75576eb7b77beb73,0xb77010177551e76,0x13df023df77640b4,0xb0c0caa72b2b72bf,0xf007003b000c7b07,0x913df1e0600f03d,0x18b1df0400a13df,0x47b47b1e402b2b1e,0xdf4144559c477755,0xe464662df4010313,0xb2b42b123df44461,0x2b6b2b2b6b2b2b42,0xb22b2b0b2b2021de,0x523df13e2b25250,0xf1e2b0101832df01,0x46b745e2b455723d,0x4c60df4464646beb,0x73b1e46464c60df4,0xb7673b0b7440b776,0xdf4e2df744b23df3,0x932df644f23dfe23,0x333df644233df1e6,0xb11644433df2e464,0x19492e410016b116,0x10b0010b11001100,0x1a32df0101e1003e,0x1464a33df2e010,0x1e06b006b0010011,0xb0000b6e03432e4,0x43439e0b33df8e0,0xe202028288b2985e,0x28d2df2421022002,0x20222c33df026220,0x116b110220011e20,0x10019552e910016b,0x1003e1103df11001,0x2e010130101e1001,0x6b54100110013553,0x453552e434346b35,0xe50b5450b7535354,0x143df36555e33df2,0x4553544535533344,0x43e1a101012e5445,0x10019101019492e,0x1011010303df10,0x3df110102e100011,0xdf1010142c0df434,0x8331100443df11c1,0x8ab8154df054dfab,0x23b2dfe43df4eab,0x166ec2df403df02,0x4455b32df343df01,0xf1df26f1df888ab2,0x43df3c1dfab45547,0xfee8abab543dfab6,0xdf027e8354df254d,0x503df24b2df02f43,0xb220b22fc2df020,0xf010443df1002002,0xf20010012102c32d,0x18f235fc43df943d,0xfa4f55543df643df,0xe54485854888d91d,0x5505020e33df5241,0x5455540501015144,0x228858b43df23e54,0x29552e91e0a2000,0x20703df20009200,0xf00020020c33df20,0xe43df20025e0d43d,0xc1df20002e91df55,0xd74df2000f43df25,0x13f72df309454df6,0x3df9554df6e74df,0x30101f72df301019,0x64df8d48d754df33,0x5c2e8d98d4c64df6,0xb03dfa03df5c05c0,0x53df15c343df5c5c,0x3e72df453df33017,0x48f1df00153df443,0x3df6c1df253df433,0xdf4441114801df35,0x3df4141444944d64,0xe1c03df411101030,0x434153df00111e03,0x53df40014253df14,0xdf00044004110418,0x62df011e011e0b33,0xf9411192e030301d,0x1449994174dff64d,0xdf1e101011d03df9,0x4153df5e10011443,0xdf4c0df353df417f,0x1119300113001853,0x10101e1e03df9494,0xf3453df313111311,0x10a1002e1404753d,0x1316e0f03df90041,0xf744e01400753df0,0x143df47774e4854d,0xf4c92df434414040,0x3df44431e434d92d,0x52e42e19141040a5,0x13df12121200295,0x1e12221221211212,0x5b53df20021e1000,0x42e1912002200245,0xfe1113df6e19492e,0xe1434c53df5e1001,0xf00c00c4b0c4b0a5,0xb00b00bbf2dfaf2d,0x10053df000213df0,0x53df288215513e0,0x2e42e191003332e0,0x1fe1313df6e1955,0xc74df5e145535e10,0x4df6584df2802028,0xb2ab2ab445f8ab08,0xb24b24b594df2ab4,0x1e2413df0b20b22a,0x524c2acf153df210,0xdf6884df8094df22,0x4282882253df6403,0x84df8694dfd53df4,0x3df282882643df6b,0x8684df81e3545f06,0x84dfa84df0eab8ab,0xfd513dffbfb1eabc,0xf00abab543dfabfd,0x8ab5533e32df353d,0x3df49f1df88ab488,0x3abd53df48e0dff5,0x7e4772e4784df743,0x1e4ed1df4dd1df55,0xe64b64b3344e53df,0x16ab6613df0b60b1,0x24883223553df010,0xb54b5ab332255288,0x13df0b50b5ab5ab4,0xf010155743df5557,0x8822258836cf653d,0x22ab5452]) (by decide +kernel)
def n39_d7_15 := decStates xRoots6 wBank 9 48 [0x5e1d80cbe2b00cbe,0x7966032f80405019,0x65f370065f0bc065,0xcfe9280cbe2d80,0x32787c032f82002,0x54065f054064f188,0x22b80cba0800cbe0,0x17eda46176590197,0x289767a1fca47a,0x78e8bfcd0fe511fc,0x63a2fc04011d1de0,0xe8bf01014746f8a,0x3f176101d17e2f,0x7c00802ec08802f4,0x47d80008163ed923,0x1f6000b17e000505,0x5f8002c5d8040016,0x7e1d00858ef1c858,0x62bc04162bc0a162,0x61e3f8742c57b6c2,0x7f880fecb1fd943f,0x660]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_15 : LevelN true n39_T 7 n39_d7_15 := n39_g7 (decHints n39_P 1335 [0x3df19994b94b19,0x3df0b10b10b103df,0x3131e1030102e181,0x4b0a552882400311,0xc4b794dff84df0c,0x3df00b00b00e0c4b,0x1753df2e0a13df91,0x300031e0753df1e0,0x28281e0552882411,0xe8194df2888894df,0x2b13df22503df221,0x42df853df2022,0xf222422522232288,0x4b44b4414885d53d,0x10b10ba23df41144,0x110401011142e10b,0xb44b242882400355,0x20bb23df22242424,0x482102441e20b20b,0x7452225882245428,0x23df474444b44b44,0x411e4770b40b40bd,0x3422545422040101,0x4b94b19288248848,0x10b10b11c13df999,0x1440503110101311,0x444b44b041128821,0xb00b00b933df400,0x551434e0141e0400,0xf33df4b94df28821,0x2f53df2201943df2,0x2624b64b2382584c,0xdf220b20b22d13df,0x321023953df22a43,0x22528584c284c822,0x129552e910011912,0x1212e13df1202021,0x3010111222122121,0x1235532102001001,0x2e43434333201221,0x323264e94df42355,0x352656242123df72,0x53df36222d33df22,0xdf3244235533344a,0x4255224424355e53,0x24b24bf94df244b2,0x20be33df2e242442,0x61e2b43df220b20b,0x2848542442210244,0x7422255228582442,0x43df47774444b44b,0xc43df470b40b40b0,0x63df4040101411e4,0x4585848242422440,0x32e42e0a02848324,0xe01ce0223df6e034,0x52e42e0a6e043439,0x323df02020200235,0x1002220220200202,0x22002455320025e0,0xee2df01010011200,0x3b000baf2df013e0,0x9b6b4b6b4b0463df,0x5514e03b00bf2df0,0x463df3b021b1b21,0x1e1cf2df19a4a400,0x44463df01e1c12df,0x541df1e100111010,0xb6b4b1161e1563df,0x113b11df2df196b4,0x1b210b0b10540100,0xb4b1161e163b121b,0x14e00b0b0006b4b6,0x660a0f21b1b2155,0x60093b0b21027ba0,0x230020301010fb6,0xaa0043001010121,0xf0101001100ef2df,0xf013e0101040463d,0xb0b07b7b4e03641d,0x71e00b0b1e00b4,0x1100a0040963df33,0x1001001000100,0x1e0963df014e0303,0x4b6b26b4b0033003,0xd21122003e26b4b2,0xdfbcfa63df2252a,0x7776d5f3ff2df9d4,0x1600f9a6672cf493,0xd36bb63b61001100,0x5c760031dfe14df8,0x2df4ac14dfa47a8f,0x2dfd14df5c5ca9fa,0xf776610a15ca8fe0,0x2df5cde2df00a63d,0x77282dfd63df6652,0xfc63df7c1dfb63df,0xf4321b20028a12,0xffd1df3bbe2df5eb,0x1b1b2600f89bf63d,0x73dfbb6b63df21b2,0xfbbbfbfb8fb8fb80,0xbfb70e1bfb55002e,0x3df3b3bfbfdfb1b1,0x73df7766242dfc6,0xb5573b77eb3b66fb,0x73dffb2e7ae2df73,0x3b5573b77eb3b771,0xdf373df4e7ce2df7,0xb666b4b6b4b77273,0xb271b1b622100163,0x4b6b4b666b8f21b1,0x251b1b610011e56b,0xdf573df5521b1b22,0x26b4b6b4b2275342,0xb1b521b1b620211e,0x73df225220b0b221,0x6b4b6b4b52442df6,0xb622100160b0b666,0x6773df21b1b271b1,0xb5556b4b6b4b6622,0x2251b1b6100150b0,0x2df873df5521b1b2,0x22fb57554]) (by decide +kernel)
def n39_d7_16 := decStates xRoots6 wBank 9 48 [0x2a5fab07f2b2b0bf,0x10287db547f1db,0x142ec0a000a1f60,0x8284f804285f80,0x3d1b050bb56850bb,0x21ef080217e64021,0x300800087d804000,0x400043ec0200021e,0x21f60500010f302,0x7b1c000087d80800,0x6c5c042ecc200021,0x5d948085f888085,0x10ef07810bf4781,0x42fc96042fc0401,0x6c085f958085f8ac,0x202810df1d810b71,0x4b6042fc5e042fc0,0x4f988084f8f8085f,0x109f3e010bf3e010,0x702176150217e150,0x55a042ecb2042eca,0x5f8b87e5d8007e5d,0x2c8fcbb008fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_16 : LevelN true n39_T 7 n39_d7_16 := n39_g7 (decHints n39_P 990 [0xb4b163b110b003df,0x3b11103df196b4b6,0x1b1b270061110011,0xb0c9b0ca613b12,0xb6b9b6b4b0f8f3b0,0x164e03b006b4b0c4,0xdf000f8f21b1b271,0xe70df40203df9d40,0xb9124df448b77100,0xa024dfa474170008,0x141e1303df14a994,0xa63df3e0a1e73df1,0xf110011173e2df33,0x31c73df7128fb73d,0x2027c32b9b403df6,0xf22bb73df3b2bb30,0x3df22b22329bd73d,0x302222b2b2222b50,0xdf3e252223220222,0x73df2700642dfc73,0xb20c29a2a22b2b5d,0x5202102e2603df29,0xa202200e73df2252,0x2e2703df292929a2,0xdf225252028c2df0,0xb50b7b7b02200e73,0xb0b5755755330b54,0x3df6fb776f73df50,0x33903df77050680,0x5c9d40dfa03df003,0x1f3375bd5f177031,0x4df5c61fb03df5c6,0x31df824dff02df72,0x333703131335c5b1,0x2df5c9e2dfb73df7,0xf0583df0e5f5c062,0x83df77382df283d,0x40df485f183df9cf,0x144474417100119d,0x149924df1e1c03df,0xe2dfb63df0011101,0xf110104101170011,0x683df172b1df083d,0x63df9d40dfd03df1,0x73df3c63df7a3f7a,0x83df7083df05f11c,0xd63dfe03df683df1,0x83df283df707f8f3,0x3df700f8ff03df75,0x13df14cb4cb4758,0x5e63df2200111411,0x4cb4012412200275,0xb4e1411113df14cb,0x213df01143e1737b,0x4cb4013b0b0b00b0,0x64e1411313df14cb,0x13df7601143e1755,0x3b0b0b3b0b27b9b4,0x75fb2b513df083df,0xb183dffbabd73df7,0x3b0b0b20b6613df2,0x750506713df383df,0xb1813df483dfab5,0x9b913df103b0b0b1,0xf13b3b0b0b00b07b,0xa13df09baa0583d,0xb00b0003b0c9b0,0x3df0b3b00b00550b,0x200fb13df0006058,0x83df3b5073df271b,0xdf2456c21b42b476,0xdf770506c13df783,0xb9cb93b223b02d13,0x113b11e13df19c,0x23b1221126556221,0x13df7eb377eb0061,0x22737677eb00f77f,0x3b7273575173df67,0x3df1e73b77727722,0x221b72b5fb7b9b02,0x3df74347440b23b7,0x2737644eb00f7412,0x44273575273df672,0xb9b41e7447724422,0x44221b42b5373df7,0x223df04a4a440b2,0x10043e073764e040,0x400323df04a4a400,0x40220027556222e0,0x23df09ba9a900102,0x26556222e03b004,0x4060e70df23b0220,0x1141e1523df14a4a,0x1737573df0011001,0xdf001131f141e100,0x623df24cb2247983,0xe2525202120211e2,0xb723df0122524213,0xdf3b2770b3b262b9,0xe2823df24a224983,0x2e2525202020201,0x12252422]) (by decide +kernel)
def n39_d7_17 := decStates xRoots6 wBank 9 48 [0x7e711fe143fc247f,0x70508cbd858fea61,0x17e0011976001197,0x232fc44232ec4423,0x14465f804465f8e4,0x30108cbf1788cbf0,0x134bd268fe571197,0x363fc307f268fa02,0x7ce8ff9c1fd9a3fe,0x1b8bf868fe015d17,0xa131f6005717601,0x18bb010004c7d800,0x1317e551317e001,0x46c262eda8262ec2,0x28fb00800147d,0x1475808000a3ec0a,0x2c7000051d602000,0x317028bb0e800147,0x19f9e05176220517,0x578bc14578080a0a,0x2a828bf6e028]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_17 : LevelN true n39_T 7 n39_d7_17 := n39_g7 (decHints n39_P 1155 [0x923df046b4b6b4b,0x271160b000b2e040,0xb4b6b4b074021b1b,0x10011411a23df146,0x21b1b270060b110b,0xdf246b4b6b4b7141,0x242b1122003e2b23,0x2dfa83df1e252020,0x546b4b6b4b522774,0x542b10011e5c23df,0x54521b1b250b0b20,0x4b22842dfd83df1e,0x474d23df746b4b6b,0x270060b240b10014,0xb0b744771e421b1b,0x77544570b0b740b4,0x3df6fb776e83df44,0x10010b370eb00fe2,0x4f23df74a4a463b7,0x41037144eb134df7,0x7700a83df7105c04,0x6447e83df44722df,0xb071033df7f83df7,0x74cb4cb43b713710,0x44113714474133df,0xf7711b83df711bb1,0x3df77447bb44022d,0xf333df3b7200223,0xf43b770b0b76eb0,0xdf4421b0b442beb0,0x42426c0b1b424f83,0x2eb00f433df6c4,0xa43bfb3b71b22fb2,0x64474533df74a4,0xc83df700604407,0x4b24b77447644767,0x633df246b26b4b6b,0x2021220f2df2eb22,0xb0b220b0b50b420b,0x2525242723b23b20,0x4234df2db222772e,0x93df6e26c54263f2,0xb0df440df2942df0,0x422340df440df528,0x2522526c25bb27af,0xe2dfeb229f2df422,0x423b552e4db4db4f,0x2525242723b23b24,0x40df5b5b445b5b2e,0x555b2442440df553,0xb4b6b4b255224424,0x10b0b111733df196,0xb270060b110b1001,0x6b4b6b4b717121b1,0x255524e00b0b2b00,0xb6b4b00550121b1b,0x2120220b0b2226b4,0x93df1e251b1b2024,0xb4b522756ca42df1,0x140b0b7776b4b6,0x1b1b71b670b240b1,0x4b6b4b3e721b1b27,0x15006100113b116b,0x3df11776121b1b21,0x4b3b10b016900f83,0x400933df046b4b6b,0x1b215510b000b2e0,0x699ba33df074021b,0x3df04a0043b00b30,0x1010101001100b3,0x9f093004013e0303,0x44df936101d93df4,0x4e4f16001214df94,0x4f1e1a994a344dfa,0xe1314df1793df11e,0x6009d2df44a63df1,0x714df4db1e100111,0xf4db01ad22fb2df,0xa2a22001ad0c2df3,0x2714df2103e20c29,0x20593df2202ad2df,0xe2c33df292929a2a,0xdf2814df23c2df02,0x200693df1e202bd2,0x72cf1660415c9302,0x4b63df644a63df93,0x93993dfbbf3b1df3,0x14431349f1610011,0xdf1113919544df1e,0x1001116d2dfc63,0x100110ea0df10116,0x132e131993df771e,0x103103e16d63df11,0x7773eb3771177313,0x92df7300822df776,0xfc93df7770a2df7f,0xe1511cb55477b93d,0x2200222545e63df2,0xb4cb422751101251,0x35e1644bb2e1311c,0x1cb4cb4117711011,0x1165e16443b2e161,0x51e2323228811770,0xb1b5073df2225002,0xb42df993df201e21,0x56c252e272232202,0xc42dfa93df0b0b20,0x775577377222727,0x43b3e21e70b0b070,0x570151b50]) (by decide +kernel)
def n39_d7_18 := decStates xRoots6 wBank 9 48 [0x100517e1001028ef,0x3c2a0a2bc2a0a23c,0x23f8024c5d840145,0x2ed1a3f8091a5fc4,0x3e5d808c857800c8,0x29c89f0049cbb006,0x47f0121cbf390fe1,0x10018bb001b0bb43,0x636c0200031f6,0x319e1d00018fb010,0x7010040c6f808020,0x4560627c3a01031d,0x5fae00c5f9d00c5f,0x3e1001018df2a818,0x627c2a0627c7c062,0xc7d8d40c5d8400,0x1fc0436031b6011b,0x387f100f7121fdec,0x5de80005da107b8,0xbb2e800bb2900,0xf0017f1e0017713,0x1402003dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_18 : LevelN true n39_T 7 n39_d7_18 := n39_g7 (decHints n39_P 1366 [0x20169f504eb644df,0x5507019d51b50022,0x323774e322633553,0x73df653533352633,0x7272323255265752,0x3323377b93df32e2,0x252333e2060df722,0xb0b2552255373df,0x22723323c93df1e2,0x1e79d77222060df7,0x2727223e70b0b755,0x2e131e1a4a427327,0x1e10010011644b8f,0xb4b6b4b131100113,0x2ad2021122003e26,0x3b50f6e93df22025,0xbad21b050b4ad210,0x11e3b6b4b6b4bfb3,0xad0b0b2113b0003b,0x3b3bad21b1b20550,0xd42dff93df3b3bad,0x12df01336336a4a4,0xe93df04316105c1d,0x36f73df922df6600,0xa3df3773482df2e,0xe5fb0055531e5883,0x3df2e5fb3551b1b1,0xa4a455fb5575330a,0x11044f8f01e131e1,0x4113131e100101,0x40f8f0101001100a,0x2321e03013e01010,0x35e2d33df2426243,0xd2df242db2df6223,0xdf61a3df5e252524,0xb6b26b4b522753a3,0x3e2e33df246b4b24,0x202520242b112200,0x33df522762a3df1e,0xb2500b3b72eb50ff,0xdf746b4b6b4b3b71,0xb240b10014474043,0x4774421b1b205500,0x4eb374143df74a4a,0x37104410f12df714,0x4a22df77002a3df0,0x3df0990097373374,0x1df000a73df1e024,0x1df000a73df00004,0xe0c3f0393df00004,0xa3df8c1df0cc2df7,0xc414df98b343df04,0xb73df00bf0a63df7,0xdfbf1df0571df05b,0x43df19915a3df9c1,0x1011999c44df1e14,0x1101c73df01514df,0x110f3f1011031003,0xc4f5a3df771e100,0x2a3df04f614df40,0xb3308a3df1a2df04,0x4df8fdab543dffda,0xbd0fe44df8baf8d4,0x5b2df333fa3dfaba,0xfd73df0d7fef3df0,0x71df3bfd3b330d2d,0x5a3df0016ffd2bf6,0xf770e1bac55e42df,0xb643df7ce0dfaa3d,0xdf21b3b233320388,0xd2df47b2df345ba3,0x5ab9a3df1e1df3b1,0x2d2df5003e5743df,0x1bf42df6a3df0b0b,0xb2df3843df75221b,0xf34221b012202028,0x21b2010202229b2d,0x20222ab2df814df4,0x44df943df21b2010,0x13b0df702730febf,0xdf262351baa3df20,0x3d2df222332e2a43,0xb220b0b20b20b25,0x2424321e1b67a3df,0x2df622335e2b43df,0xb252524d2df242bb,0xb220b2220b20b20,0x1b2759a3df68a3df,0x3df4474c43df741b,0xb777007776b2df0b,0xb2277ba3df2e70b0,0x3df09a00971b1b71,0xe73df0098b00d4,0xf000e73df000dbf0,0xf1e030693df000db,0xa3dfc02df4e0f41d,0xa3dfac1df01a1dfc,0x2027c99be43df0d,0x2fa3df20ca3df3b2,0x2591e2f43df29200,0x2e202220202022,0xf000da3df3e20022,0xb00025fa3df20b3d,0xb00b0996b4b6b4,0xb1b200ad4521014e,0x2006c0dfbb000121,0xb20b2266b4b6b4b2,0xd1b1b21122001e20,0x22661b3df220252a,0x2f900c2f925150df,0x9b99b99b99b99b9c,0xf0c2f0c2f90099b9,0xe0c2f0c2f0c2f0c2,0x7b0df6b3df3b3df5,0x60df00360df9c2df,0x7c0df7b3df5b3df3,0x60df00360df2a1df,0x9b360df00360df3,0x6b4b6b4b00163df,0xb000b1e0700b00b,0xe98e0721b1b21551,0xb3df9e0c2f03fe05,0x319115e03a1df66a,0x3113010111a4a411,0x11101044a111331,0xa4a0faa053df1110,0x3e0d12df0463dfa4,0x338b008b13410033,0xe10101a4a41e138b,0x1010448b11dd1101,0xc0dfeb3df1072df1,0x42e1fb3dfbc1df18,0x3313111010111a4a,0xf10011101044a111,0x74df191001330c3d,0x5b5e0a00410c149,0x13e06161000100,0xaab8c00662e03060,0xc01012abbb521029,0x1c3df03030393]) (by decide +kernel)
def n39_d7_19 := decStates xRoots6 wBank 9 48 [0x2b0017e0200800ef,0x3c005f8080a0037c,0x3d0800bb16000bf1,0x41e003ec020f001f,0x1760207800fb02,0x7d8ec02003ec1e,0x6c0a01001e605008,0x200800eb01004007,0x2003ac02002ec0,0x15800bb25800bb1c,0x363b001763000176,0x4014007d8080a003,0x62c001762f001763,0x10c04003ec78002e,0x2001d61001000fb,0x40005d8f8005d8e0,0x321800bb4e000bb4,0x17e1500176150013,0x2e2ec022e2ec562e,0x3c445fb405c5d8ac,0x302888bb00888bb1,0x17602111762f1117,0x2c0f97e5d1fc04bb,0xb41f2ec]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_19 : LevelN true n39_T 7 n39_d7_19 := n39_g7 (decHints n39_P 1432 [0xfabbbff3df009ab3,0xc1c3df033300aa2d,0x3c0101bb50101ab8,0xdf52a04df21b388b,0xb1c3df30e8b33f82,0xd0101dd2421b424d,0x1016bb601019a61,0x161010111a4a41e1,0x10111044a11616,0x331df064df8d3111,0xf48bcf1dfbc455f0,0xff1dff0f364f164d,0xdf4482f264df9344,0x153df27f3c3df002,0x4012df954df1f2df,0xfa9d31df4af54dfa,0x8f083df058f0a63d,0xdf2c3df3c3c01a16,0xf0f27f4a2dfbc782,0x3731dfabccf1df44,0xb43331092df3038d,0xff1df1301bc8d348,0x53df4c3df5b5b1e4,0x112dfa54df2f2df2,0xdf39431df4364df4,0xf7fb63df3b7f3464,0x3df3308b87fb73df,0x135a2dfbc882df7c,0x34df1df00bc44301,0x3dfbc6c3df5b5b43,0x401bc8d393bcbc5c,0x3df3355f5b002df1,0xdf3f2df353df336c,0xf4764df4212dfb54,0xf3341f864df33906,0x41df183df3bfc63d,0x3df3308bbc5a3df8,0x336a2dfbc172df9c,0x4ef1df00bc40115b,0xbc4c3df4cafbc3df,0xd335c33bcbc5c3df,0xc05c33a98d4a3a48,0x37c33301a15c5c05,0xbbc4334bc00bc443,0xdf37c33453df3bc5,0xfa71dfd63df33631,0x37c333131f2f283d,0x2df2c3df38d1df33,0xcc1df7c3df433410,0x2df33553df38c3df,0x51df0b8f33a4a431,0x3301a177f383df0d,0xbc401333982df3,0xf653df33bcbc33bc,0xa4412dfc54df4f2d,0x83df00af0573dfa4,0xc018b1bc6a3df5b4,0x13a82dfdc3df3c3,0xc5b5b44bc00bc443,0xa3a4512df335cbcb,0x5c05c05c33a976f4,0xe3b82df33301a15c,0x1df00ec3df470111,0xc1df0d3df733375d,0x7caa753df31d3dfd,0xf8faaa99af4aaa4,0x32e003f583df0c7f,0xb338b008b4113003,0xdf5f2df853df30e8,0xf3964df3612dfd54,0xf4452fa64df993f9,0xdf683df251dfc73d,0xb8b3373f993dfc41,0x2d3df272df6d3df8,0x43344333411c82df,0xf4c3df437f8d3df4,0x11cf25f5c3df6c3d,0xdf4048b32c3df931,0x5d3df2d3df48b7c3,0xf4783df2e4dbdb41,0xdd3fa93df040a83d,0x40417a2df430414d,0xc49d3df44410bc2e,0xfa4712dfe54df5c5,0xcdbdba997f4ab64d,0xd3df1665c5c05c05,0x313d82dfdd3df01f,0xd3df445b7d3df440,0xe1cbfcd3dffbf00a,0x10101414944a4441,0xc3df001e10011001,0xdf14434ad3df414a,0x2df1939274df11e3,0x1011ba2df192df37,0xf43c3dfa92df4db3,0x1331f0f8d3dfbc3d,0x311134e19144932e,0xf08b1f0df2c3df11,0x3df3001131112d3d,0xf33a4a4812df3395,0xf7a3df0b3f0e93d,0xf8b101e82df333f,0xf1f0f0bc338a2dff,0xe11e34031f0f3d3d,0x1010191a994a3a41,0x4f5f4ec3df5e1001,0x2e1331001114d3df,0x1011191a994a3a4,0x38c3df1110113111,0x1101115d3df4048b,0x994a374dfa42e133,0xdf130f1110102e1a,0x9c3df11372df1292,0x116d3df404aac0df,0x347a53df41001101,0x432e43912df43343,0x2df7aaf421f43443,0x337b93df374477b2,0x4aaf4e37441a3df7,0x43433435b3892df4,0x944a1e433434431e,0x402a3df3c93df2e4,0xdf041437448a3df0,0x4349a2df44aaf992,0x4344330412e40414,0x53df0101bb501014,0x8b474dfcb46f2dfb,0xf2e63dfcb9831df4,0x7c7c33018b12b71d,0xbcbc455420024455,0x151552525cb55455,0x5017c672df53c5b0,0x455225b545200222,0x772df5332525cb55,0x2e21507c458b101,0x3df31412421b4220,0xbbcb9bb433cb43c5,0x37c1e31311c71df1,0x3bb43346c11bb443,0xe106e14944344411,0x4e3df41e14434bb1,0xc141b83df1e4db41,0x3a2df431414492f6,0x4bb44411bb2e4141,0x9144cb99433cb411,0x42f0df4bb5e106e1,0x31e131114e3df3bb,0x42924574df2cb222,0x221112112016e215,0x2212125bb23f0df4,0x20b26b4b6b4b2e21,0xb1b202421202220b,0x1d122156cdd12211,0x101bb601019cb6,0xcb00410c14a1a10,0x61312e010005b5e,0x2e060601011e]) (by decide +kernel)
def n39_d7_20 := decStates xRoots6 wBank 9 48 [0x3b0287cbb0087cbb,0x79763c0f9762c0f9,0xd72fd1c1f2ec041,0x120bb08008907d84,0x2c1c97e054797602,0x401e5f874020f3bc,0x70803cb76e83caf0,0xa0137c04050099,0x7e004af17804af01,0x7eaf0097f170097e,0x12fc78012fd4e012,0x4bf080080277a740,0x95e150091f1400,0x25b840040139c2a,0x3378bf028ac9f080,0xbf6f0fe626f13e5,0x5117e052b17e025e,0x40bf670fea21fc60,0x297e021815e051,0x458052fcb6052fe3,0x1014cf080080a6f,0x440527c7c0527dba,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_20 : LevelN true n39_T 7 n39_d7_20 := n39_g7 (decHints n39_P 1024 [0x674dfcb47c7c5c5c,0xc05ccb929f4750df,0x3df446633017c105,0x3df4664202df006e,0x750df4441e122f7e,0x1001101014944,0xdf4001144646e3df,0x43bb30df5c5c19e3,0xbcb93b4750df3bcb,0xb160e5c05c05c3b3,0x40615c962df3b013,0xbe3df3b00ae3df1e,0x944750df4441e13b,0x1001101110101414,0x14464ae3df41001e,0x774dfcb42e1ce3df,0x19144cb994750df,0xf46e3df5e102e101,0x3df96f7e3df44f0d,0x61d666001160019e,0x33060666cb4cb466,0x44c62df101a62df6,0x3df6de3df441605c,0xdb20017d4db600ee,0x3df4f3df42f3df04,0x7f3dfb6f15f0df6f,0xb74dfa74dfcb42e1,0x5e106e19144cb994,0xf3df45f0df41f3df,0x130f1115f3dfb6f3,0x1595435451130f1e,0x551115512e51106e,0xe1df0d44302028a1,0xdf4db8f3df2e1df8,0xf3c1f3df052df3c3,0x42444e2ab6c54e1d,0xb51e252227e1df52,0x5226c362df2f3dfb,0x5bb226e1df5e1df2,0xdf87f2dfd53df6c2,0xf3284df3826f8184,0x73df62f384df31b,0x351dfd73dfe71df,0x3df4c3df1c3df330,0x31b1b3152df6bf5c,0x334abab40e1b5b55,0x388b409faf3df443,0x5b33321b21b6c3df,0x44f71df6c4dbdb45,0xf6c4334e46c43455,0x293c4e434344081d,0x249bbf3df2121b1,0x3fb71fcf3df2021b,0xf634db2fb0b1b626,0xdf3df2021b02ac3d,0x4db4ef3df29994df,0x33f3df252dfbc3df,0xab36caf3df465f54,0x4ab51b4cc3df4ccd,0x3434343347e53df4,0x13f433e43b31df43,0x7273dff63df73734,0xf74477181dfd71df,0x33445b2e37443a3d,0x1df448f3df1e3443,0xf373df4e4332e4ad,0x43447449a3df281d,0x48f3dfbd1df45534,0xdff53df5e4302df4,0x3df779d9d1ebb8f2,0xf4f3df30f30f6caa,0xb5545b30f30f462d,0xc004df9d9d65f0eb,0xdf77bb9d9d063df6,0x445b5b30f9d6cba3,0x9d9dbb9d555b2255,0x5221e1b5b5b3e55b,0x2111b13c934555ab,0x12103e292932cb1e,0x1e212252521211ed,0xb4b24b6b26b4b221,0x123c121020b20b26,0x11093c1221225202,0x1b20ab2002ed3c3c,0xb1b2109356f104df,0xb1b39f71f6321b21,0x4b2227cf24b1df3f,0x20b26b4b24b6b26b,0xfb2edec3df21020b,0x26b4b1e2520e0b22,0x20b20b26b4b24b6b,0x2352dffc3df21022,0xe0b22520e0b223b,0xb1b20d3df6389b22,0x4df4b1df321b221,0x1f33384bf8383fd2,0x3df00fdfd1efb33d,0x7000404df553331d,0x4df76d1df1b1b7cf,0x4df79f0df604df50,0x44020293c337cf20,0x4df44020293704df,0x2027d3df89b61d80,0x3df4db9d904df440,0xc48b5f3df452df8d,0x51b5af3df2af0df6,0x420044241e2883e2,0x2322521b1b225222,0x4c2ed3d3df231e23,0x221b1b24b21b2252,0xe292932cb2220e1b,0x2525202008b12103,0x1b1b2221222122]) (by decide +kernel)
def n39_d7_21 := decStates xRoots6 wBank 9 48 [0x570a8149f480149f,0x18ffa21fc2002029,0x1ee5fe947fd20ffa,0x57e987f010bc9f01,0x7c7f012bc9f0116c,0x578f0585fb3c7f3,0x1fd4e3fe9c7f010b,0x7fa81fc043c27e2a,0x701154bfd50ffa91,0x17e5e0117e02d597,0x22fd3c022fe5002,0x787f08054046f90c,0x6431fd3c3fca07f2,0x2ec785a2ec585a2e,0x6a3d8acb25d8bcae,0x62e800b52e8a83d8,0x42c5f4642c5f000c,0x20050be69850be16,0x2043f86800021f4,0x168]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_21 : LevelN true n39_T 7 n39_d7_21 := n39_g7 (decHints n39_P 1318 [0xd4d3df203e232322,0xb22242231e25202e,0x47e26243242221b1,0x2454225252424424,0xdf22543e21b1b22,0xdf6f3dfb20df52b2,0xaf0df2526c2e2562,0xb26b4b6b4b225b0f,0x21b41b2102440b20,0x6b4b555222520224,0x101440b50b56b4b,0xb1b250b0b251b41b,0x20b26b4b6b4b2e21,0x2121b11b2102410b,0x4b6b4b1112225202,0x1b2101410b10b16b,0xe1b1250025111b1,0x2bf0df4024db1525,0x2229b221b20ab200,0xd520ed9d3df1e254,0xb1b25bb22241b1bd,0x4b225221b1b221b4,0x20b26b4b24b6b26b,0x1224c0221023c10b,0x32e19193881122,0x1b11804df44531e1,0x212213bb1b1b110e,0x121b1b8b11e25422,0x225cf3df241b1b00,0x26b4b22022212221,0x20b226c6b4b24b6b,0x2552dfad3df1e20b,0xb1e2520b4c0b2210,0xb26b4b24b6b26b4,0x2652dfbd3df220b2,0xb0b2520b3b0b2210,0x42021b0261d4db20,0xbb8bb8fdfdb04df4,0x1ddbbb550dfbbdb8,0xfcd3df1e3bfbfb1d,0x4df44536600752d,0x1b1b3b40e1b3b6c9,0xb56b4b6b4b55663b,0x1015b5b550b50b53,0xe21b1b2224505030,0xb6b4b24b6b26b4b2,0xfed3df220b20b22f,0x20bfb0b22102852d,0xb3b6b4b002250b0b,0xf0b00b06b4b0c4b6,0xb0061e013b000e3d,0x21b1b241160b00,0x450df2db22329b22,0x52df1e3df3e25422,0xdf3df241b1b00209,0x4b22022252223225,0x220b20b2246b4b6b,0xb22421b41b210244,0xbb6b4b00522251b1,0xb00b06b4b94b6b,0x1b2004425432e010,0x4b6b26b4b220021b,0x244220b20b26b4b2,0x202522421b41b210,0xc422bb22014db522,0xb22014db1b2500b4,0x94df1b25024c422b,0x1197d21b1b54e1fa,0x1b3bebd94df21b1b,0xf189b9e40df1b25,0x1b1b1130f1b20df3,0xdf2237f3df9d4db2,0xadad1b5b0f0d2004,0xdfb30df6b4b6b4b,0xb3bfbfbad883dfb3,0xdf2e3df3b3b0b3b0,0x1b0b4c0b20101a52,0x6b4b1121b1b251b5,0x1017d10b10b16b4b,0xb1b211b11b04c022,0xb7776b4b6b4b7721,0x40b7701011e70b40,0x7751b51b71b7720b,0xdf6b4b1121b71b32,0xb2e16b4b94b6be40,0x1130f130f1110b10,0xfff3df1130f2101,0x1b11b1a04df20403,0x64a3ba46621b1b21,0x165c66060666a0c,0xc04df1e403036606,0xa444006d04df3b00,0xf49e013e04040c44,0x40e04df04434c04d,0xd6c040c83df1e4db,0xe40404dd0402d44e,0x554554ed444003c2,0xc3c5b0501552525a,0xc545200222500353,0xdf3ea00e70dfa223,0xf0e70dfa007eaa02,0xe70df0e70df0e70d,0x8b008b1e35e03030,0x3300338b008b3e3,0xdf9e0a03fe05e97e,0x1dfdc0df614df414,0x1911e0514df2e05a,0xe19cb9cb9cb9cb4e,0x6eb914df5e10c06f,0xf8e15e94e1a6e1eb,0xf5e1a6e135e1a14d,0x3b5e17a1df33b14d,0x3b66cbaacb4b663b,0x14df3b3bfb9b9b0e,0x5dbb3bfbbb3b00fc,0xfbb7b1e6cbaacb,0x14df3b3b6c9b9bbb,0x2200fbbbb00f00fe,0xdfcb22aa224b2b2b,0xdf9b2225252926c2,0x29b9b024df2b2f14,0x7c2dfcb22aa1e252,0xf9b22252527b9292,0x29b9b124df22f14d,0x4df119aa92e1db52,0x4df94e12e2df33d1,0x4df9b1911db1e1a1,0xb36335d118a1df72,0x824df424df50f5db,0x7b]) (by decide +kernel)
def n39_d7_22 := decStates xRoots6 wBank 9 47 [0x2021fc4002810fe,0x15f65f004c65f06c,0x402878be00914be0,0x17c7d1317c050f17,0x770d0000a3e83626,0x7c025017c1b01028,0x70b402063f8044a2,0x51a001741b01018d,0x468003e854002e,0x34001f4051a000fa,0xfa16804007d008,0x706c04003e880050,0x41e5f46c1e5f0a87,0xd83cbe2003cbe16,0xa013f85a05009fc,0x4004be3c004be200,0x4013b8042d009dc1,0x14bed6014be0d80,0x53780440029bc41,0x70be8e0b0be0d808,0x45f1047e0c0fdad1,0x8fe08808be5e80,0x100d97c111f8201b,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_22 : LevelN true n39_T 7 n39_d7_22 := n39_g7 (decHints n39_P 1587 [0x4df524df44282882,0xbb250fd94df27b92,0x7b624df50f11f825,0xb67b6b367b37b666,0xb481df381df67b67,0xb666334df0c90c97,0xb402df88434dfebe,0x7b2886534dfeb66e,0x27b27b27b6b297b2,0x8840f929927bfaf2,0xd3b338221e825252,0x6b34df64b66bdbd5,0xb5d5d63b33ed2df3,0x24df6681df581df3,0xa3a35d734df335d4,0xdf39a1df333834df,0xf333502df9b9b934,0x74f2243a34df9a1d,0x9b28b28b24b82b88,0xf2274f22f14df222,0x42524df74f22551d,0xf29a222b2b225252,0x2252522b2b8bc34d,0xb9b9b8b5222b2b8b,0xb2b244df4f14df28,0x2df2b4324df74f22,0xb2fd2df55634dfdc,0xa48b20e2df22b8b2,0x9b44d34df8ba28b4,0x2b22b2b29b558b8b,0x1df53235e34df20e,0x5f34df8bec1df25b,0xec1df20e2b8b2b45,0x91e28b2b2b044df2,0x21c2dfcb22aa224b,0x4df1e252cd2df2db,0xdfcb22aa1e248f34,0x9252dd2df2db22c2,0x48f48f444df1e27b,0xdbd14df9aa92e135,0x3191139e17d2dfdb,0xb9b52511aa1df311,0xf6e288553288855b,0x8f22644df233544d,0x97b27b2882322924,0x27b27b282957b6b2,0x926982227b4b0df2,0xf2cf0dfeb2289529,0x9b21e8288825744d,0xb5fb24b898811f22,0x11f1e2624df9b228,0x44df22351e289f22,0x9b529a23944df228,0xdf2df0dfb44df223,0x3222522528b25a44,0xb50f994dfbbcb2df,0x1f9b8734df50f5db,0xf22239b288d44df7,0x29b2252223225d2d,0x2844df8b2e211f22,0xf44df9b58bc44df2,0xfe188b1e85e44df2,0xcbaa9cb7e1a11a08,0xeb33654df1e19cb9,0x119de1a24df03fe1,0x3e1592df2e1b52df,0x854df754df1e15e9,0x4df5e1ba1dfec0df,0xf1781df1d14df3b1,0xa1a138dd41df724d,0x9e31df9a3a97c333,0xdf11954df3db1e3a,0x1dfa54dfdb333602,0xb2e146e13b54dffc,0xf1199a949a4a9119,0xa54df1dbdb33954d,0x99e1d54dfdb111db,0x99a999a3a95e19b1,0xdbef0dfdb954df91,0x13111d54df3b54df,0xecf170dfe14df31e,0xfe41df824df170df,0xdf333acbacb3834d,0xb938d33392df3762,0x702df9b9b064df3d,0xf0d1df364dfdb2e3,0x4df944124df3764d,0x44d34df4c34df492,0xf4862df449ba44cb,0x434164df91e4ca2d,0x4964df2e4464df2e,0x3544df999f9444df,0xb9b8bc44df3944df,0x3572dfcb274dfcb9,0x2df8b692df3492df,0xdbff0dfdb264dfda,0x2e98ba64df3864df,0x16b4e13339939333,0x901fe1b24df116b1,0x262df2e1b52df2e1,0x66e74df1e15e93e1,0xf2cba4e25e1ca1df,0x524bab2cd23cf54d,0x8c934df650f6bb22,0xdbb3c064dfacbacb,0xe28cbbdbdb8ababc,0xf2cba222e34df8c2,0x25268c2cd23c164d,0x4df2cba4e25228c2,0xd1df8c252cd23c26,0xb9b8c364df58c223,0xdfdb3ab371f9b839,0x882464dff34df184,0x84df44628f31df82,0x4df3939667b67b62,0x9f74df3eb6b2e356,0x484dfeb333802df9,0x335dc24df65d65d3,0x1df6454df5d054df,0x1e6c52df664df619,0x84dfea1dfda1df4b,0x4df6bd902dfabab0,0xdf54fbdda1df6678,0x4dfd30dfbbe2f684,0xdf9b9b8cd44df3a3,0xe9b8c83ab2e3764,0xbbbbdbbb9b9b8cdb,0xb1e3ab38c184dfdb,0xc30dfc30dfd30dfb,0xb9b8ce44df3a44df,0x8888c55333864df9,0x888c2d1df3bb33db,0xc384dfdbbbbbdbbb,0x42887b27b22e3ab8,0x2252526b42424424,0xf1e2224df2251e24,0x244288228b422474,0x21e8252524b1e844,0xe2044df8b2e28228,0x9b58b964df28b9b2,0xdf52252e232221e8,0xb225284df22246b1,0xba64df29b5e28858,0x2225222322889b58,0x5384df222db2239b,0x1e3b33b33b88b1e8,0x3b3acbacb1db64df,0xbb3b3b4b66db3b63,0x42e23bbb0e3b9b9b,0x422442441e2144df,0x242252524b422424,0x65d6d24df5d1e652,0x5d2e66b5d66b5d5d,0x554df5d6ab6154df,0x52df6091df6c64df,0x4df2e667f6874dfd,0x66bd66bdbd6ab6c7,0xdfabab094dfea1df,0xb494df57f66bd1d1,0x96ab6694dfa7faba,0x4f242e24df74f292,0xb426b244df6b74f7,0x4df93e8252574f26,0xf449e52df40f44d6,0x884df5e840f55940,0xe8455394df1e8455,0x27b27b21e8894df2,0x2299529923922882,0x925984df2001dfeb,0xf91e2595226b9252,0xf88254df87e2f24d,0xf52962f52dff64d,0xf2101dfb94df2284,0x23e824b2e825a84d,0xd42bb229ba74df28,0x34df11f29298258c,0xf5211f511f211f20,0x826b11f26b11f211,0x4df92e8354df811f,0x696559062df69617,0x5c84dfb84df1e869,0xd84dffa1dffc0df5,0xdf87b1df94fc94df,0xf9d644df00fe8194,0x4df2db250fdbb44d,0xab74dfdbcb0edbf4,0x221edb9ddbadbacb,0x5858db84db2db2db,0x8db832db6b86b8db,2]) (by decide +kernel)
def n39_d7 : List (List Nat) := ((((n39_d7_0 ++ n39_d7_1) ++ (n39_d7_2 ++ (n39_d7_3 ++ n39_d7_4))) ++ ((n39_d7_5 ++ (n39_d7_6 ++ n39_d7_7)) ++ (n39_d7_8 ++ (n39_d7_9 ++ n39_d7_10)))) ++ (((n39_d7_11 ++ (n39_d7_12 ++ n39_d7_13)) ++ (n39_d7_14 ++ (n39_d7_15 ++ n39_d7_16))) ++ ((n39_d7_17 ++ (n39_d7_18 ++ n39_d7_19)) ++ (n39_d7_20 ++ (n39_d7_21 ++ n39_d7_22)))))
theorem n39_l7 : LevelN true n39_T 7 n39_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n39_l7_0 n39_l7_1) (LevelN_append n39_l7_2 (LevelN_append n39_l7_3 n39_l7_4))) (LevelN_append (LevelN_append n39_l7_5 (LevelN_append n39_l7_6 n39_l7_7)) (LevelN_append n39_l7_8 (LevelN_append n39_l7_9 n39_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n39_l7_11 (LevelN_append n39_l7_12 n39_l7_13)) (LevelN_append n39_l7_14 (LevelN_append n39_l7_15 n39_l7_16))) (LevelN_append (LevelN_append n39_l7_17 (LevelN_append n39_l7_18 n39_l7_19)) (LevelN_append n39_l7_20 (LevelN_append n39_l7_21 n39_l7_22)))))
def n39_x7 := toC16 n39_d7
set_option maxHeartbeats 0 in
theorem n39_len7 : 1103 = n39_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1103) (nx := n39_x7) hs n39_cfg n39_l7 n39_len7 rfl
def n39_d8_0 := decStates xRoots6 wBank 9 48 [0x3f02220bf01094be,0x497e081495e063a9,0x2292fc00292ec162,0x8385f808525781,0x4a5f834ca5f8707f,0x2194bf01994be059,0x6023517e053297e0,0x2bc1a132fc0ad62f,0x265f02c265f82026,0x304cbf0204cbf018,0x6050997e00099760,0x1fc040c2fc04132b,0x6212f81a212fc18,0x58284257810425f8,0xbe00884af00084b,0x5897e010b97c0521,0x7e063817eb11fc14,0x706976070697e701,0x4e60d2fc9c0d2fc0,0x5d8001a5f8101a5e,0xf834bf00034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_0 : LevelN true n39_T 8 n39_d8_0 := n39_g8 (decHints n39_P 3777 [0xe86b37e80b4df2e8,0x1f2282f262f29299,0x2e1f57b2c1f27b2d,0xe0f91e8f1f82b1f5,0x593299339252f393,0x1fa3f232e88b358b,0xbb41f2d0f63fc3f5,0xe8f5f8bb53f55b3f,0xb67b9b9b7b34e835,0xc61001093df661c3,0x3636fb2b2b6771c1,0x55633663b6643f66,0x553bfb5a2f673576,0x2986fb77631f53b6,0x220022ccf22cc228,0x2ff3df2004df210,0x3e293f292002cc22,0x22020223f02230,0xdf330220013e2002,0xdf3773e39c3e38d1,0xb70b7737371e3412,0x4f733705f3733770,0xb0dfea0df7b60dff,0x373e3774e3779c38,0x37746f379c79c2e7,0x53257b60df7e4f3e,0x9b85b25355452df5,0xd42df54510015585,0x557b537b21b1b222,0x30513b0df550e0b,0x3525f4f520099f15,0x7560f69f555223e5,0xa3a399220f40df05,0x33e04df311dc3399,0x1824df3335b33311,0xdc9334df31e13311,0x39391f3f93913911,0xdc1dc1e191193939,0x3313331e131e1331,0xdf46f2e31e116f31,0x331189f369f114b0,0x55325100155859b8,0x5a64df25355974df,0x50e1b5222c64df54,0x57b3537b55574df2,0x10152250b50b557b,0x55355500ed4b0df0,0xf40dfe4f55549f5,0x95385257b0df2550,0xf3533511e01cc358,0x1b301b032000d64d,0x393910013922cc92,0x203203022b1f9332,0xb220b222fb2fb20,0x301089f12cc22cc2,0xdf79f23203022102,0x7b0df2f4f259fab0,0x228823322f40df00,0xf2d3f202122839b,0xb35221b1b20b222c,0x3f1e21b1b21b3221,0xdf592c1f29b6f2e,0xa4f222d9f2e9f2b3,0xf1e24c0df52cc222,0x2c9f7c0df226c0d,0x5f2a9f96f2260021,0x22252202f40df252,0x91f3b6b24b4ba1f9,0x211cca4f24b26b6b,0xb3b5b292f3b12000,0xb50b21b0b64df25,0xcc9320b20b2321b2,0x3f9e3f91001cc922,0x202b9f020026559e,0x5cc23b22c0df3bcc,0x22f40df2cc252c4f,0x186f0108c0df1cc2,0xdf55ac0df2002010,0x3b1e120022002cb0,0xb197b5b41e19b1df,0x11961df110e0b117,0x32f01100571df141,0x113b9aa9081df110,0x16556001110a06,0x216001611003b111,0x985b21e1752df511,0xc42df141e122181,0xa5e42df210e1b120,0x1110a051100195,0x10550018b3e12e5,0xb10114b111914b1,0x3e1833df1110b00b,0x553df111853df,0xf53df11180881011,0x19552e910011a1,0x11010ec0df11e01,0x1130101110001001,0x1100135531e031e0,0x3df71e17b197b100,0xb0b1683df3b1e18c,0xb11002a3df171e10,0x9a99a3df112b70f2,0x113b11ec0df19a,0x3b1010016556001,0x1e12218198600161,0x4df21e1b74df5112,0x1b1200864df14166,0x9a5a511474df210e,0x18b101010101595,0x9815500112e50050,0xf1c74df122122181,0x1b110001b000764d,0xcb9113210e1b121b,0x101229199cb99933,0x3001320012132e10,0xdf3af1af321128b,0x1c6f32d0dfa6ffc,0x8228b9b283001130,0xacac2ac221202e28,0x6323222374df2252,0xc2ed4af2ed33e262,0xf225d0df5235224,0x7b667b1c3b651e21,0x6441c6100160b0b6,0x6663b6336f71df00,0x565565527f63b333,0x665b6553b6653b4c,0x952df5b33624f644,0xe3802df377334334,0x3347472e434435b3,0x55f4445b43345b34,0x35e43434334744f4,0x5b374415f7447737,0x8ac551e434433344,0x55b510015225859b,0x333e5653521b1b25,0xb554c5ce0dfa0f55,0x54555b5b4e535555,0x4b335634b1e55b55,0x50315650b50b535,0x58585353351c3313,0x353531e64e3e53df,0x52e0df6535356656,0x7f365555af2e5656,0x3353353353552e30,0x556af554c4c5344f,0xb63657b9b9b7b35,0xb661c3b60b0b50b,0x1c61001093df660e,0x36368a3df2b2b677,0x633663b662e0df66,0xc51e0df675357655,0x776635f53b6553b4,0x5325859b8617f6,0x50b0b5be3df25005,0x50e1b52551c51001,0x55af565635304df2,0x6f55b5e6f655333e,0x515f5568e0df7e5f,0x3a3935545f55510f,0x3ee3df313133393a,0x4df3313a3f04df31,0xf3234df31313e342,0xf6a0fae3d6f5e307,0xf1e365b635f6cd0d,0xd0df5e36f0f68e0d,0x3ed0dfa0ff0fa0fd,0x35bf0f5b7af35b2e,0x225859b81e3be0df,0x1b51b1b532510015,0xe1b5255ac5ac251b,0x56353555374df250,0xc5ed7af5a0f33e56,0x541e534f55535554,0x83538555caf2e55b,0x305035fe3df55535,0x351b535b0f35ac33,0x33357e3556af351b,0x7f5353353335553f,0x10f5545f3e524f51,0x3553351e3be0df35,0x5b510f5b37f53533,0x8335510f4c4ccaf5,0x1ce3df22d3f89b9b,0xb4c5bb0f54f22100,0xb320d1b3510f51b1,0xdfbf0df21b1b10f1,0xf4ca7f57fcd4c9f0,0xf0d0d4c4ccdd0f63,0x1dfada9fadff0d,0x5f501df10f47f59f,0xf0e7dfc0df7ddaf6,0xf54f85f212fb2fb2,0xfbbcbf4f0df23f0d,0xf67f295fbb10fe2,0xd4c4c0e0d4c4c21,0x4b4c6bcd6bcd4b4c,0xdf0bad0bad92f73f,0x7d1dc0dfde3df201,0x85f12f1801df07d0,0xb10f30d30d1b4cac,0x310f1b4c1b4c30d1,0xdfcd4ccdcf0df4c,0x4ccd4ccd4ccd4caf,0xdf1e4ccd4ccd4ccd,0xadef0dfad7daddf0,0xdad101dfad1f0df,0xaf8afad4c4c10fad,0xb2f56f7d2f0df7d2,0x2f7d4c4c7d7d0d0d,0x9f5f0df0d0dd2f2,0xc0e10f4c4c10f10f,0xbb1df3b63420d4c4,0xb67b667b5b46362,0x6002cf446100160b,0x306163b89b9b8cc,0xb5356622321df13b,0x46621b1b2421df63,0x4f00697f666223b4,0x324b2e84b806066d,0x11020012620b20b2,0x353df332a53df332,0x2000fe8388831e8,0x823526562621bf62,0x100130109af13e,0x832e83355e7f31e8,0xf763627b9b9b7b2e,0x6083df3b6372bc3d,0xa3df776100160b0b,0x2b9b89b8cc62b2b0,0x163b2b2b62b1bf6,0x26356576f63b2210,0x639f6623b6221b1b,0x92322b62b664bf00,0x2120220b20b22000,0x589cc323323e3df3,0x9391001392269385,0x6f611e0133520023,0x2021b01b0265657,0x2301008f12e26262,0x399a3a3992002200,0x4df311ae3df31e13,0xdf3335b333113311,0x119af9fc33111624,0x9939391b7f939139,0xf139f1e191193993,0x3332e133108f3197,0x35bf31e1f9f31331,0x31311133fc11fc1e,0xac2e35b33754dfbe,0x8eaf833386e3e7f3,0x664f66f676f6cae3,0x336ab6ac6d4f64bf,0xbab6c8e35bf30330,0x8acababac6c1bab1,0xe86b8b3e88a4df2e,0xf27b2131df229299,0x82525242baf7b219,0x1df90c2940c4921e,0x8b559031df8b4433,0xdf56265431df24e8,0x45506f8f21df8e21,0xe8631df8f21df3e8,0x63367a4df666bd61,0xb66336bd6336b333,0x6241dfbb6336ab6a,0x1df7b6b31df26f7b,0x441df6336629f634,0x39d31df339bb6ab6,0x31df3641df541df3,0xe3ab368f1e3dbf3c,0x1dfbb81fe31dfbb1,0x3041df6c8ab8ab84,0xf2fe31dfbb33303f,0xb377fbbf31dfabab,0x1c63b7b337beaf3a,0x13b03061ab3df63b,0x50051c63b550e3df,0x776656453b6e6464,0x76f41df76676443b,0x4b46b46b44b46fb7,0x5b04a05b6149c5b7,0xb41c5b3b6642c15b,0x9c4984df41b41b45,0x6462e464649ceb47,0xb7676744776761e4,0x1e65b6445b5b7443,0x4bb2e4645b644a5f,0x270f224d22829864,0xd225252021022002,0x3e2551df2420024,0x20022faf022c7f,0x4b20220013e20202,0x126d5b24b46b26b4,0x2c15b102a05b0,0x5b2584df532355b2,0xe410016d9226d44d,0x427202020023b552,0x15b0105b12e25252,0x20024555b2002010,0x405b9aa91012002,0x6336002c05b3e02c,0xb0b07b00c7b1e0,0xc0043e0606011e,0x6400d7f5b1e05b1e,0xdc882dfdc5b2e060,0xec5b70c4a4a40c4,0x2b2df5b34365b400,0xc03b2df41e05b4,0x6060dcd7f5b1e04,0x462e4eceb00ec41e,0xecec1e05b740046,0xdf40044645b2e0ec,0xf0261df000600b51,0xf9aa90005b04db2d,0x6002c0e51df3e00a,0xb007b00c7b1e0633,0xf04000561df000e0,0xf0000af3e010071d,0x1010200061e0d51d,0x3e014f8aa8020101,0xb21b1b2655622101,0x1011e00b0b07b017,0xe0102214f1e01010,0xe0b7b7b447b7b062,0xe0b5b5b45b5b44b0,0xb7b77b1e43b43b40,0xb47b47bdb7bdb7be,0x73b47b47b3b7b3b7,0x43b73b73b0e0b73b,0xbc5f5b5b445b5b74,0x5b14f443cf0af3b3,0xaa93b4475f2e43b4,0x4a05b11100015b9,0x1914df335b00111a,0xb17b42f197b11100,0xb1e10b10b1149117,0x461df16100111005,0xdf1d7f5b01401001,0xb4cf1e1d51df1f61,0xdc5b794a4a494115,0xb4111ec214dfec5b,0x5b4d24df5b3435b5,0xc911dc4e24df41e1,0x2e410bf4281df91d,0x15b71e14114db4db,0x7f5b2e1dc1dcdc1e,0x1361df1e61df1ecd,0xcf45b45b488f5b1e,0xb997f1198f5b4115,0x5b11100015b9cbc,0xf665b005b04444df,0x2f197b111001344d,0xb10b1149117b17b4,0xb0b1e1005b1e10,0xb1411001161df161,0x1e1e51df13b15]) (by decide +kernel)
def n39_d8_1 := decStates xRoots6 wBank 9 48 [0x3f29834bf0f834bb,0x697e5a0697e39069,0xd2fc0a0d2fc020,0x81a5f8f01a5f8b,0x3b30834bf47034bf,0x68fe051e97e5a069,0x4bb048fe010497e3,0x1397c191397c0713,0x14272fc08272fc06,0x78144e5f8044e5f8,0xbf02b64bf0109cb,0x220fe022217e0130,0x7c190417c0704176,0x2fc74082fc06082,0x105f88c105f8101,0x3020bf05020af05,0x7e0004176000417e,0x2fc44082ec44082,0x41057804105f8e41,0x17820bf02820bf00,0x40fe020417e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_1 : LevelN true n39_T 8 n39_d8_1 := n39_g8 (decHints n39_P 3711 [0x5b7945b4750df494,0x4111a444dfec5bdc,0xdf3b5b4a44df3b5b,0x4844df41e15b4744,0xf4381df91dc911dc,0x1143b43b2e41851d,0xb13bdc1e15b71e14,0x13b1ec5b14dc3e13,0x1443b45b1e1061df,0xc5f9aa93b11a8f41,0xa061e13143161e1,0xb111001633600111,0xc5f0b10b117b97,0x60611001006141e1,0x3e012103cf8aa801,0x55a5f221012e0121,0x7b0021b1b2f44df,0x223cf0b00b017b,0x92e0100010101010,0x5b0005b0405b9aa,0xe0633600101444df,0x2e00c7b07b0c0043,0x60405b2e05b0b00b,0xe060600b0b12e060,0x3335b7c1c5b63362,0x335b2e6544df7c5b,0xc1cb54dfabab5b1c,0xf7b42f481dfdb7b1,0x5b0b3b0b3bdb7b29,0x88f5b4cf01011c66,0x1df00e5f44665b5b,0x8448d4fd5f466475,0x644df1408b0414d4,0x1b2074df55422000,0x47b42f447b4d421b,0x142240b40b3b47b,0x64e5f00415cf4101,0x63b3b64f7f4001e4,0x4df3b6794df61e3b,0x5b3b431e6744df34,0x384df3b6c3b5b646,0xb7b42f3b3b7b3b3b,0xb0b3b1c661e3b7b3,0xc01015b5b3b3b0b3,0x3b003bf1e40b60b1,0xf041fb2e43ba71df,0x22844df140894d,0x405b24384df5541b,0x47b42f447bfb45b0,0xb0b40b3b4221e47b,0x440b00b401014443,0xb84b71df444643bf,0x181df1cc75f89b9,0xb2422944df1a8f03,0x394dfe84dfe71df5,0xb184df23bf5bc0f4,0xbba71df535c71dfb,0x1df0e1b32f2484df,0xdb7bcccc884df2b7,0xb7b82f7b42f581df,0x3bcc2275f1d1d44d,0x8f3b3bfbfb0b3b0b,0x5f66000101b51df9,0x7f24fd5f41f0df4e,0x63366006660032ff,0xa44df63b3336663b,0x51c63b63545b6455,0x7b67b1e653b650df,0x65b0b60b1e6553b6,0xf440b60b1c440101,0xaa9600d71df6c71d,0x556002c03b3e03b9,0x784df03b3e05b046,0xb1e03b0c7b07b3e0,0xf1e0600f61df0b00,0x15b04002bf0671d,0xc5b70c4a4a40c44e,0x4000dc444dfdc5be,0x5b4794df3b34365b,0xeb00ec4894df41e0,0x46462e40c004ec,0xc0ecec1e05b71e04,0x606ec040dc5b2e0e,0x81df40044645b2e0,0x12288b4228826001,0x5251b421b0b22202,0x240cf241e21b1b22,0x244d222ecf22219f,0xf22525202442101e,0xb821df451e24681d,0x6b6b521df46b24b4,0x20002114decf24b2,0x7f51b20b40b21b01,0xb26d2284df235328,0x14d9224d44d20b20,0x2020023b552e4100,0x254d242981df3b20,0x58f14d22232f225,0xf20020101781df01,0x81df2032f02455eb,0xd6b5f232f00fbf26,0x7c1cbb633621df3b,0x35b31c630b667c33,0xca54dfabab18f1c3,0x6b1df5b1df1d61c1,0x1cbbf1db31df26f6,0xf1c1c662a1dfbb3b,0xc6a1df1cbb1c3a1d,0xaa1df6b4f68a1df1,0x91df991df66e91df,0x1dffbfbea1dffcfa,0xdf991df660b1dfd9,0x4b4bb21df666ffa1,0x4b66b6b7bf3b6b3b,0x60613b1c2a1df3b,0xc0b3b0b6361ca1df,0x1c3b0b60b69c3b31,0xb1b3b1bfb391df3b,0xe61c6661c6684dff,0xf6fb6fb2e61d61d2,0xb61cf3b1c6661a1d,0xb1c6665a1df61c63,0xa1df1c63b67a1df3,0x28f6791df6ba1df9,0xf61c6fb6da1df1e6,0x1dffcfa91df64b1d,0xdf2b1dfabffbfb1b,0xdfa2ca64f6fb63b1,0xe02c1a4a1a4a1eb2,0x3133310002a2df11,0x40a08b11e08b133,0x1df41e0a0a01111e,0x4004a4a2e4aa00db,0x443432e03030407,0x17b17b16b1300340,0x3d2e10b00b0116b,0x8080113111311100,0x10015ea10011a111,0x112e010101011e0,0x173732e0101a1e,0x14b111914b110011,0x3df1110b00b0b101,0x1311100020f11153,0x111808011b53df11,0x10019492e410011a,0x1011010eb1df11e0,0xb1df1e0111000100,0x1434d8f2e0101d,0xb10007b197b10011,0x3df16100dc1110b0,0xdf14a4a412b2b17a,0x1df0010011411eb1,0x1041010017370c,0x17b197b1171c1df7,0xb1cc3df61e1651e,0x1315100dc1110b,0x1df10011311a4a41,0x103101001006440c,0xdf667c1e31177300,0x7c6e3424df37cfc3,0x3a43d8f954dfabab,0xc1df33a9c31df4a,0x15b1c1df0791df0,0x2c1df442e37c01,0x5b3c1df4334cb1df,0x111221814834c1df,0x1b2f64df1512e0fc,0x1444944a4441121b,0xf004001010111010,0x143c1df144342c1d,0x221819815c1df400,0xf84df112100fc111,0x11e74df21e1494df,0xe1b12f74df31135,0x994a3a411084df21,0x13002e101019144a,0xdf42c1df1100010,0x15c1df34c1df42f,0x2122181483001130,0x4df1511b101b0002,0x48b4441121b1b2e6,0xb200121010122494,0x4ed46c1df0022418,0xc1e317c1df400114,0xe303337cdc3df667,0xc1df854dfabab7c5,0xcb9d31df933cb93a,0xe317c11b4f1bc1df,0xc1df38c1df2e37c1,0x8c1df3339c1df11c,0x2882239b283dc1df,0x30226c3df222cc22,0xac22b0f2144df122,0xdb222d74df22ac52,0xdf54241f247d1df2,0xd1df6d1df6e2f20,0x42260fdd52a6fdd2,0xbb4f0df23f0df5b2,0xb44b1e2522526c25,0x24b4b5b46b26b6b5,0xf5b20b20b0b5b25b,0x5b5b127c3df5c3d,0x55b5b42c15b5b02a,0x2d1df490f5b2ac5b,0x4db4db41d1dfeb22,0x23d1df2442db552e,0xf524d1df524272dd,0xb290f225d1df22f4,0xdd5560f5b5b445b5,0x5b245b555b5b2442,0x2df35b3255225b44,0x4075b434a4a4348d,0xb435b33341a2df70,0x343341b2df404045,0xdf43442e35b33377,0x1e43432e43347ed1,0xdf7337fd1df37447,0x1e41e345b37440e1,0x6b37b77b36b73443,0x33179c70b70b79c7,0x613df1be1df307a0,0xdb1d1df738cf3337,0xe39c33d13dfdb878,0x379c32e7377e3772,0x77ae1df379c79c73,0x7db7db1e378cf8e3,0xb481f481f44b41e3,0xf70b40b0b9c79c44,0xdf314433df9cee1d,0x2f1df04363df08f1,0xdf334943df13f1df,0x2d1df41c6f1df5f1,0x434333953df48484,0x4643481f4481f446,0xc744de1df773761e,0xfe1df9c79c379c69,0x41f1df0f1df9c744,0x44f1df1e3ed1df34,0xf3346f1df5f1df34,0x7b3447f1df1e4344,0x12d0040061147baa,0x112d0003160b0b61,0xf003d1df39f1df33,0x2d7733363434f63d,0x673376442d1e3644,0x9b7b3339f1df32d3,0x7170b0b76777b9b,0x777b93df170ea3df,0x34746a3df2b2b71c,0x7372d4474de1df74,0xf1df733779cfbb1e,0x7cf1df777447744b,0x7eb7eb762e7df1df,0xf6779c7475b740b7,0xeb3dfdb3df774c3d,0xc3df7fb70c3df777,0x4474ee1df7434742,0x79cfbb774477372d,0xb744744ef1df7337,0x7b62e74477ff1dfb,0xb40b0b69c647b33,0x6bb0e0b661c6bb0b,0x3df1bb03031ab3df,0x6343450053bb55fd,0xbb776654645bb8e3,0x2e3102df71e37644,0x7373bb3bb53357bb,0xfbb0b70b0b9c67eb,0xf1df70b70b9c779c,0xdf302df7702df37f,0xc76c4d1df7337402,0x9ceb3eb3eb2e3df6,0x3eb377eb1e39c377,0x679cfbb63361e3eb,0x766bb6bb9e1df667,0xf002df79c79c2e73,0x2dffd1df377202d,0xb876c7602df36c35,0x400f02df5b2489b9,0xb3b7b3df2ef1df00,0xdf000d02df13b0b0,0x271cb02df5511a02,0x43421b1b71b5d1df,0x2d449c4fe1df9c43,0xf2d6e1df333e02df,0x8e1df44bf1df7e1d,0x74479c9c77bb33bb,0x5b02df0e1df902df,0xa990fc02df77515f,0x14333bb3df005b9a,0x35b33115ba04a031,0x430f1df814df005b,0x333434381f2d4333,0xdf7372d7dd1df72d,0x3e3443002df5bcf1,0xd4e34435e1df442d,0x5b012df3335b3442,0x714175b494a4a494,0xf5b5b3341e3cb3df,0x24df414145b4424d,0x4ae1df3471f1df4c,0x34439d1df4612df3,0x1df72d1e43434344,0xdf75b44df1df77cd,0xdf746f37202df102,0x1df332d333744902,0x45b5b4e1df442d1e,0x5b444112df435b33,0x5b9cbcb9344212df,0x333114033db3df11,0xc34df115b35b1e34,0x2d3434343432f1df,0x2df7372d7bd1df7,0xdf442d2e34434433,0xb3442d2e3445b3e1,0x75b4943434943335,0x334a333eb3df7141,0x14145b4d34df5b5b,0xf3473f1df4f34df4,0xe43432e43434be1d,0xbb74477ad1df72d1,0xa02df705f37402df,0xb332d33445b5b744,0x345b5b2e1df442db,0x8aa8344bb1e435b3,0xdd124fb3df22a5f,0x12d00031122d0040,0xf21b1b23312df551,0xf7dd72d343434f1d,0x3e3dd442d443502d,0x3535312df344332d,0x5b2e30c3df665b1e,0xcabab5b333d34df3,0x1fbb4333435f1df6,0xb7a91df7bb343438,0x44bb5e35b1e3737b,0x472e4344bb2e346c,0x44b3335b5b45b347,0xdf4654df4445b433,0xf3434348cf3476f1,0xdf5e43e31df4712d,0x91df79cfbb7379f1,0x44b02df74477fcf9,0x445b5b38c1df3bb7,0x4bb1e344312df5b3,0x3df22484481e46c4,0x4e34df1408b0411c,0x41b5b24ac455b0f4,0x1f443444db421b1b,0xf602df744bf1df48,0x2df4012df3442de4,0x45451e434bb1e411,0xc3df223e4512df1e,0x34df44994dfdd442,0xf6c41b4455f34dfc,0xdb45b4445b24654d,0xdf6c744ef1df1e4,0x45452e43442d44ea,0x9b9b84bb44434bb4,0xb030313c3df22bb8,0xbbb5b2455044df1b,0x3bbac2bb1b1b41b1,0x74df2bb0e1bbb2ac,0x1fbb4333437f1dfd,0xb7cb0df7bb334438,0xe3212df6cc02df3b,0xfbb5f0df5bbb4bb6,0x46c512df535bb409,0x6b46b44b43443334,0x49c70b40b79c44b4,0x3342c15b304a0331,0xf41b41b45b435b3,0x32e4343433479c49,0x9c3744773731e434,0xe3445b37449c7337,0x431e41e345b33444,0x34]) (by decide +kernel)
def n39_d8_2 := decStates xRoots6 wBank 9 48 [0x7f028c4bf2b820bb,0x701c165da907f188,0x4bf0182cbe0c82cb,0x597e040597e3a05,0xc0b27c140b2fc7e,0x7800165d800165f8,0x4bf1702cbb1702cb,0x597e010597e5305,0x200b2fc0a0b27c56,0x78041c5f964165db,0xf25f800505d0387,0xc8bb004a4bb02,0x1cbe0c81cba190fe,0x2039760303974030,0x408072fd00072ec7,0x5d8280e5d8100e5d,0x1cb30001cbb0301c,0x5039760103976000,0x17c071ec04072ec0,0x4e2ec084e2fc064e,0x1503d800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_2 : LevelN true n39_T 8 n39_d8_2 := n39_g8 (decHints n39_P 3663 [0x704075b434a4a434,0xb33342c35b34c3df,0x4994df404045b435,0x2e4343433478f1df,0xf3744773731e4343,0x744d02df7337702d,0x345b33444e3445b3,0x225845834431e41e,0x221b451b35510015,0x455521b1b51b5b25,0x5e5e21df54322df5,0x25022df524544544,0xf21e5454555d0df5,0x56b46b54b425222d,0x3df50b50b587f54b,0x4351b4150405148b,0x55b5ac022df51b53,0x5a12df490f51b51b,0xe4db4db4912dfdb5,0xd5b12df5445db552,0xd12df5545c12df5d,0x2dfe12df2e549f55,0xd55ed812dfdd44f1,0x4f55122dfbb5445d,0x90f55590f5544543,0x5b44b46b46b44b4,0xa0145b3df70b00b,0x33340003d15ba00a,0x8b41b01b08b43314,0x44a004aa00522df4,0x71e04004a4a4a44a,0x2e030305b40622df,0x32e0a0aa004005ba,0x38b4008b443334,0xa4a40c4fc8bfc8b3,0xa2df71e05b40c4,0xa2df5b3435b5b400,0x8b1e0409b08b5b4f,0xdf41e08b08b0fc8b,0xb49b2e48b9b00822,0xf0922df040740049,0x5b08b00a22df0060,0x8b08b0005b445b4,0x6b9b7b27b96b28b0,0xb0126d20b20b26d2,0x13df1232df102a08,0xf532351d1df28885,0x18888be8f2b13d,0x28829559b99b99b1,0x86d2252527272020,0x18b010132df128b8,0x2755332df2882010,0x4b8288288b888e8f,0x20b0b6d26d24b2e8,0x2333df6d632df20b,0x102463df0c32df01,0xf2888843df1932df,0xf8453df532352d1d,0x2020de88b888b32d,0x825256d242532df7,0x32df12e8732df86d,0x1e80101822df0108,0xe8b32df8455a32df,0x20001027baa7b6,0x1013e00b0b0101,0xacfd63df333d1df,0x1010101221e01808,0xf0100200221b1b20,0x7b9b9b7b000ac,0x70fa3df07170b0b7,0x3df7672b2ba93df1,0xdf72b9b89b84d71a,0xdf2210014472b532,0x1b71b6cf27755e32,0x42df7177244221b,0x22b29b2b2b72b771,0xf0226d2225b220b2,0x2b2b2b3df1224b3d,0xdf22b9b828225252,0xb1b720212222b632,0x1b21b6cf22252521,0x7722bcf22524221b,0x5b527b537b2b72b2,0xb5183df55652655,0xed3df150305150b,0x855535254d1df520,0xe32df10011e59b85,0x5255221b1b222545,0xf0575922df242df5,0xb6d2282eb8220cc,0x20b6d226cf20b20b,0xf12642df02bcf20b,0x255d1df20e1b442d,0xdf6d882808ef3df5,0x87818086d9882732,0x2df020e1b8b858eb,0x2006cf2f22df0274,0x720200202032df00,0x10342df12525272,0x55542df0101a22df,0xb11100010019aa97,0xf335b00111a04a08,0x188b1981115b614d,0x7e1212199149118,0x21b1b2e22df1510,0x1e18b18b18b8b014,0xa4940105b5b842df,0x1b3df71e15b494a4,0xb3435b5b41111e8b,0x32df4fc5b4724df5,0xf42df91132df9118,0x8b44944941722df4,0x42df71e141148b4,0x1169f1242df15b41,0xf10e8b1fc11342df,0xf5b1e1d22df1a42d,0x1115b45b45b4942d,0x19cbcb9fc11fc1fc,0x28b08b112000100,0x834df5b60f5b008b,0x121149118981115b,0x101b1b1221121212,0x14121b1b2c22df15,0x105b21128b1518b,0x2125b2948b28b492,0x2111a0e8b2b3df21,0x34df55b2b34df55b,0xf922932df4fc5b2a,0x28b552e41491232d,0x2252524272121211,0xb14fc12fc22442df,0xb2112b22df1518b8,0x1121fc1115b24555,0x160f11210019aa92,0x1110a08b1e13123,0x11b42df60f3360f0,0xf142e1212118981,0x1508b121b1b2006,0x665b6336010b42df,0x7c5b3335b7c3b3df,0xb10fe54df5b934df,0x5bbb33435b5b4aba,0xf9b8332dfa32dfac,0xf9b8f31df88b052d,0xac542df2abf2e32d,0x942df5b842df0101,0x5421b1b244555b5b,0xc5acacab5bab5b45,0x55a94df3c3e5ab58,0xab5355a34df834df,0x364df555b5255b52,0x1015525259b85855,0xb1b22251b1b0e5b0,0x282482255b554521,0xb0e1b5b5b25b8b2e,0x364df5255b20e1b4,0x8b8e8feb82b32df8,0xf21df8152df488b8,0x8b2acf8b85848482,0x4272681df226cf22,0xb445b5b244225252,0xe1b8b55b42df5b8,0x3e565354555b5252,0x24c5b34df60f5533,0x581e5ac5553525b5,0x1015b5b5525259b8,0x255b551b51b5b450,0xc4a2a40c221b1b2e,0x8b4b3df202025b20,0x32355b20002c8bfc,0x32df48b5b2a94df5,0x52e49b0048b9b22c,0x52427202020029b5,0x8b28b22642df2252,0x20020508b8b040fc,0x208b0005b24555b,0x37c6c6618f633620,0xc35bab31babab7c3,0xdf0ebb336c35b5b6,0xdf6c8cabc52dfe52,0x6c8c041df6cabf62,0x6c6c262df2d91df2,0xdf562df3c9c1df3c,0x6c6c556c762dfa52,0xacabbbab962df2bb,0x6ca62df6c55c62df,0x4b26cbbb62df6cbb,0x91df24bab6b26b8c,0xc12283df20b20b23,0x1b21bab3216c0203,0x2ac51b21b55b236c,0x22f52dfabac962df,0xb8cab8cabd52df8c,0xab28c55ab8cab8ca,0x62df23c2062df2ab,0x2df225252751df21,0x62df462df2ac2236,0xfb52df3ccb1df3c6,0xabab862df23c5560,0xbd62df26c556c2ac,0xac55e62df22acaba,0x3d9d94df91120f92,0xf920f920f93d93d,0xbf1072df1e191192,0x2c2e1f3f1172df10,0xdf1e12c12c1dcf2c,0x9d1dfd6f572df272,0x72df722df11372df,0x1107b09b7bb7f114,0x606011000273df00,0x2df09ba9a902b2b0,0x672df072e03b0077,0x72df03b5e0633600,0xa02e1011a011a008,0x1011a011a011a011,0x5ea5e10011101010,0x1010b010b011001,0x11e31002e15e0101,0x1e120f9111001100,0xf111dc111a6e13da,0x5e904fe13111b72d,0x282df2e1082df9e1,0x482df5e1f72df9e1,0x1cd1dfcd0df582df,0x16b6b116b14b4b7e,0xc1110b00b102e14b,0x72df1110b10b000d,0xe11b01b01e13111c,0x10015e9100111001,0x10182df111001010,0x101010382df110,0x101f72df0101110,0x1dd1df66682df2e,0xdaa1e0a0a0100110,0x6eaecaa1e0a0a03,0xe32e03030ec0eca0,0xc04b030038b008b1,0xe00b00b0004b0000,0x8080003000300014,0xc90c2e00c00a000,0xb82dfae039390c9,0xf1e0f82dfe82dfde,0x1e37e0300030db1d,0xe82df1e00c00c6e0,0xa1e0303020ff82df,0x330cdcf0cdcf0caa,0xc82dfec40f000c6,0xd82df0030ecec0ec,0xd1df33092dfec000,0x2df822df00192dfe,0xb00b6e030029,0x5ea3e0a2e0a6e01,0x30002c0002c5e,0xdf06fe01e304fe03,0xea3e0a2e0a6e0373,0x3000ec0002c5e05,0x35e0492df8e0300,0x7b09b7b5e01e32e,0x1100b0b00b0b1e,0x1000273df000e0b,0x9ba9a902b2b0606,0x5b9b009b00b82df,0x2c073e02c0392df,0x92df005b7e063360,0xb3e0606700c92dfb,0x392df00ec7009b09,0x2df492df00ec002c,0x1e06060dcc92dfb9,0xfeba9b0c7a9b0ceb,0xbec00c82dfecc70d,0xeb9beb9b79bebec9,0xec5b79b009b9b,0xf73637792df592df,0xe0a92df892df982d,0x5b7ec00a82df71,0x767d92df2e0ec0ec,0x600f92df700e92df,0x31e0330033003030,0xa3331e0330330dc3,0xe3008e300ec3a333,0x665b666792df61,0xc0ec661e04a2df60,0x1df2e33e0333000e,0xf3922df005a2dffd,0xd04df6e033006a2d,0x2e00c8e015e0a000,0x9b92e0d82df08b0a,0x92df5e09b99b99b9,0x4a2df0005b000a,0xdf667a2df02fe030,0xa2df0a22df2e00e1,0x10a0aaa0aaa2e08,0x3aa03aa0373df01,0xe82dfa8b01010a,0xbea1dcf2c4ea1aa,0xf00f72df1002c1a0,0xd7f5b00c92dfb92d,0x333133312e030300,0x8b8b5e38b11e08b1,0xa0a030038b8b1e0,0xdfa1e0a0a03daa1e,0xea12caaa1aa00f82,0x312e03030101a002,0x33307e3003100131,0x92df8e3424df1e30,0x3dcfdbf33a3a4e30,0x6792df692df9e3a,0x6d92df0628fe91df,0x363c67a2df1e365b,0xcca2df9a2df35b1e,0x3b52dfa52df03c03,0x35b3c3cda2df5b3e,0x3e0409b01e3ea2df,0xb08b0fc1e8b008b4,0x192df48b008b008,0xc4a8ba40c48b9b0,0x49b2e4a4dcf031df,0xa92df992df40049b,0xe92df00781df400,0x2df5e0ed05a2df04,0x2df43ed34ca2dfaa,0x4ed4da2df8b5b481,0xb2df8b5b40008b0,0x31e09b09b08b8b00,0x30033003300fc3,0xb00292df30300303,0x3a3a9b339b39b339,0x339b33a9bdcf52f3,0xf92df39b0309b9b,0x4a2df3a2df0b51df,0x6a2df30086fc9f00,0xf08b008a2df00330,0x5b4b2dfca2dfba2d,0xdf35b0d1df56f65f,0xb000b2df8b1e3ea2,0x33000303330008b8,0xa0a03daa1e0a0a0,0xeca008ea00eca1e,0x8b1e32e03030ec,0xb0000c04b030038b,0xdf0000b00b0b1e04,0xdf000c53df3e0123,0xa000808000100a43,0x39390c90c90c3e0,0x7b2dfce06b2df6e,0x9b7b7e01e31e037e,0xb1e0c04df71e07b0,0x71e00b0b0763df3,0x9a902b2b010c93df,0xe00af006b2df09ba,0xb2df00af3e063364,0xaaa0aaa00061e08,0x2caa173df01010a,0x111f04dfaa05baa,0x7b2dfa8b01010a,0x1a006ea12caaa1aa,0x30d51df08b2df010,0x310013313315e030,0x33008b38b008b1e,0xa0a03da0aa2e0a0a,0x8ea00ab2dfa1e0,0x2e030305b0bb2dfa,0x30038b008b1e3]) (by decide +kernel)
def n39_d8_3 := decStates xRoots6 wBank 9 48 [0x3b021ccbf019ccbe,0x10fe000917600399,0xbb198fe00199761,0x22c8bf0d0f6060d,0x7f5c3f9ac7f120fe,0x64c1fc084c2fe483,0x578fe471fc08472f,0x325f6c47fd80ff,0x600864be00064ba0,0x178020c97c050c97,0x32f80c032f00803,0x4c065f000065d000,0x60080cbe1c80cbe2,0x17c810197c050197,0x32f8c2032f80403,0x4745f811185f874,0x7010e8bf028e8bf0,0x2fd003f9f87fd90f,0x2c5f8282c5f8102c,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_3 : LevelN true n39_T 8 n39_d8_3 := n39_g8 (decHints n39_P 3752 [0xb20b2024b2e84b8,0x21002100288802,0x20de808880810021,0x20200202cb2df020,0x5532e8085e0103e8,0x27b017b1e832e83,0xb0b01100021100,0xa800101010102b2b,0x14f02bcb2df02ba8,0x221b1b26556222e0,0x62b02b001214f0,0xe1010101011a011a,0x1a011a011a011a01,0x15ea5e1001e101,0x15e0101010101011,0x10011e311b01b02e,0xdf99a3a399110031,0x6c2df1e1b72df972,0x1e1df33a1e3863df,0xf111f04dfdc2df5b,0xc2df1e11c2dffb2d,0xf9114c2df9014dfe,0x393912c92c913c2d,0x8c2df1e191193939,0xc2dfac2df1361df1,0x33113332e116f31b,0xd2dffc2df1e1311,0xd2df1e1dfdd0df33,0x2df2d2dfd22df111,0xb36b34b9f9f3113d,0xb10b1c72dfbb4b96,0x3311963df7c2df0,0x11a2e3032c12c103,0x6c1b11b12c2dfbb1,0x139115c2df9244df,0x1911939393939199,0xf31461df19c2df1e,0x33132c3e1331cc2d,0xd2df31e133113311,0xe22df115d2df1e34,0xa1119133116d2df3,0xc2df111fc111abe1,0x6fe15e9ee131111,0xfcd2df9d2df8e18b,0x1ad2df14e1dfed0d,0x6b14b21e1bd2df2e,0x120b20b2124b16b2,0x22c1111b21b1012,0x112c2df2111b21b0,0x100111221e121132,0x21202020029552e9,0x1011212212212121,0xf2110101201018b0,0xd2df25e1df55dd2d,0x2100fd2df22100e,0xe07f3df3e0220a4e,0xf090921e09220021,0x29552e9000223e2d,0xf2004e2df2002200,0x23f2005e2df200fa,0x22020202000200,0x6e1df556e2df0202,0x7e2df2f22df20002,0x2c2c2e090902000,0x1e02c02c0b04df2c,0xb9180df900180df9,0xdf90098b98b98b98,0x180df0180df0180,0x2df8e2df2e0180df,0x280df7e1dfe6f9e,0xdf00280df280df0,0xb0b10007b197b28,0x93df1610b100b111,0xf19cb9cb912b2b11,0x2df0701e1711de2d,0x1001767ee2df0067,0x6b04b01171071011,0xb00b01b04b06b0,0x4d1e0a2e02c0001b,0xb0904df0003000,0xf0900b0b001b01b0,0x105fe05e96e03f2d,0xf6f6f2df4f2df9e0,0xf00032df3e08e1df,0x6b56b64b51e05f2d,0x615350b50b5354b6,0x53650b51c6616050,0x51b51b5650b0b653,0x56558e65566a04df,0x66e5665665656566,0x656656552e67f2df,0x50df569e1df65656,0x5558f2df55150df1,0x1b04b06b06b04b06,0x5b8e01b00b00b0,0x1b00b0cc009c3df0,0x9552e97e00b01b0,0xe0bb55bb9e0105fe,0x2324b96b26b64b27,0x211020012320b20b,0xb2383df6625b66,0x2269cc620b51b21b,0x265596969100169,0x6225252626202020,0x16010ef2df12622,0x6220026556200201,0x73777b9b9b7b2600,0x70b770b100170b0b,0xbeb77eb3b2b2b73b,0xe7673b1e7103df7e,0x3ba2f677203df3b1,0xb6b76beb4b9e73b7,0x79c70b70b79c74be,0x737370b713b07061,0xf2df71c203df3b0b,0xbac3df3b1b71b3bf,0xb6eb6eb9ceb779ce,0xfeb6eb6ebeb77e,0x679c62e767600feb,0xdf303df73b73b79c,0xdf1e6982df677403,0x67603dfbb66c6503,0xb76c7703df71e0df,0xb2b7b9b9b7b6bb6b,0xb0b100170b0b71b2,0x9b2b3b7fb7670b72,0x772bb03df72b9b2b,0xdf27755fb2210017,0x7277270f2b72bd03,0xb2b6b26b9b4b2b3e,0x126d20b20b2b6d24,0x1b21b2b0b2110200,0xdf53235ff2df20b7,0xd2b2b4dd03df2483,0x2b6d92b2b2c03df6,0xb52b9b2b9b2b12b0,0x5272720201e2b9b2,0xdf126d2b2b6d2252,0x20101a82df010e03,0xdf2755f03df22b2b,0x2b2b2270f2b2b013,0x4b06b06b04b02,0xb0a2e00b1e00b00b,0xb000600030001000,0xc90c90c99e01b01,0x6ae02c2c08fe00c9,0x4b06b06b04b6e01e,0x2e00b0000b00b000,0xa63df0005b0000b,0x9399e01b01b00010,0x3be02c05fe039393,0xb06b26b04b27e01e,0xb00b2020b20b2024,0x2100210020b01b21,0x3e0221e021002100,0x20202020029552e9,0xe010202202202020,0x622002655621e025,0x7b17b16b11a12000,0x1a0a0117b16b16b1,0x110b01110015ea1,0x10101101010100b,0x1131110001112e01,0x11a001180801131,0x1010a011a011aa0,0xd9100110011e3101,0xa13da4b4df9120f3,0xdc1e1911a9a9a9a9,0x31aaa2e131dc1dc1,0x33213df1e13c2df1,0x32df11313dfae1df,0x2e31c33311413df1,0x36b37b3c4df7b36b,0xc0b61c1cde37b36b,0xc1e361c61c0b61c1,0xdf30313031361c61,0xf713df38cfde3213,0xfc52df88c88c813d,0xc913df8cf3e3d52d,0xe3a13df3332df8c8,0xdf7b96b210018881,0x7b26b8b6b9b7b7c4,0x28829559b99b99b,0xd0b24d20b24d2202,0x122882252524d24,0x8b010313df102110,0x13df288828820101,0xbe8f2912df532358,0x8888b8db55913df8,0x828b88c13df2e8f2,0x96b299b99b100188,0x6b36b9b7bfc4df7b,0x238832995959b7b2,0xb2cc22cc2cc2020,0xcc22352cc50b2cc2,0x23010413df128b88,0x3820010010211001,0xdfe13df813df2328,0xdf2af0df9f0dff13,0xdf23355a13df31d1,0x3833288828b88c13,0x4f7b6b84f7b32888,0xf7b84f7b84f7b6b8,0xf7b84f84f7b84f84,0x4f7b84f7b84f7b84,0x772dfb23df023df8,0xdf223df0e0bde2df,0x323df103df43f033,0xdfb03df2b2b623df,0x3df823df723dfc03,0x82dfb82dfeb1dfe2,0xec0df133df923dfc,0xdf2b2ba23df6b2df,0xdf233dfc23dfcb2,0x2b2bd23dfde1df2e,0xbf2b2bf23df532df,0xfe86b886b881,0x23df3e2df00e33df,0x2df0551df0623df4,0xe0b093f0733df3f,0x1d82df010a33df1,0xfd33dfb33df1e801,0x8732df2e8fe1df5a,0x914b11a11e8c33df,0x1e14b14b1cb4df1,0xb01110015e911909,0xf1101010100b0110,0x1001011010723d,0xdf11131110001e10,0x3df00118080115c2,0xf82dfe82df001134,0x7b2df011643df011,0xf33043df10101010,0xd3d9100110010f1d,0xf9120f95b4df913,0x11920f920f920f92,0xc1dc1823dfdc1e19,0x111a33df11dc1dcd,0xf1ecf82dfe82dfdc,0x3df1e14c2df1543d,0xf1f1df07f743df14,0x443df832df11243d,0x4b1914b11a19af11,0x110015e911090111,0x3df11e00b0110b01,0x1000100101101092,0x808011000311134e,0x33e01130030101e1,0x4b8088100110011e,0x20b20202fe84b888,0x2a23df020200b20,0x1200126e8202002,0xe010808001200120,0xf1df55c43df03e85,0xbd4b663363335e84,0xd4b6dc4df4c4dfbd,0xdbd6bdbd6bdbd4bb,0x6ab6ab6bd63bd36b,0xb61c1c0b61c1c633,0x361c61c6c23df1c0,0xf1c61c6b33df1c63,0xf031ac1df031f33d,0xdf3d8f3143df043d,0xe3ab3c43df1e3092,0x3df9c6f1df5f1df1,0x2df8ab8abe43dfd4,0x333253df3f52dfe5,0xbf43df6f1df5f1df,0x3df053dfa32dfaba,0x2e88b88e7f3ab315,0xb8ec4df8c4df884b,0xdf4d22020de84b84,0xb24d20b2623df523,0xd242d23df4d0b4d0,0x21100123e825254,0x1192df010243df1,0x53235e43df24e801,0x43df8b32df8a12df,0x3df8b32df3e8455f,0x4b01e42e0a01e875,0xf6e034340c04b000,0xb0633df4e0e23d,0x343df9e00b00b00,0x2e04343016e0ec4e,0x883e08082e030003,0x4df0d4df884b6e83,0xc2020be84b84b82d,0x2cc2cc2cc2f23dfc,0x2cc52cc50b2cc20b,0x3df12e8c33df8cc8,0x110012292df01044,0x3df232e800100102,0xf0df263dfd53dfe4,0x53df2d1df2cf0dfb,0x7f1df6af55153df0,0xa034e835e8753df8,0x4b035590c90c92e0,0x133df6e00c04b000,0x3df4e00b0000b8e0,0xdf035538e033e064,0x12e0522df2e0653,0xe43434333008087e,0x45644b5354b43552,0x6545233df7535354,0xb5933df365535565,0x5d33df50b30b5350,0x5533344743df3655,0x3031505b43df3133,0x3253df35445ab2df,0x5335544539c43435,0x585063df163df32e,0xb17b80f197b35883,0x1023df19cb9cb917,0x11182df110001,0x713b12b2b13b161,0xb663b001110563df,0x2df103b101110013,0xb67ba3a7b361e339,0x7c106017c13633a7,0x67c1e367c67c0601,0xbf60b60b663336ab,0x337c01010b1a1dfb,0xdf00b63df39f1df3,0xc63df9f1df333062,0x97ba8ba7b0018083,0x111e01202200a7b,0x21b1b20101010102,0x11e00b00b02002,0xacfb12df33b63df0,0x18080e63dfacf1e0,0x99a7b97ba3a7b00,0x11e0120010122009,0x1b02000100010201,0xb00b020026200e,0xf6e011e00bb9fe9f,0xdfdf0df073dfb63d,0xe63df3c63df3d1,0x4b26b24b031e030,0x2a552ea3e022006b,0x21b01b20b0002200,0x100210021002100b,0x20020b20b20202,0x2202230020202020,0x2355320025e01002,0x6b04b0200032200,0x6e0123df0a06b04b,0xdf00b2e00b5e05ea,0xb010005b000763,0x1df9e01b01b2e00b,0x9e0173df8e030056,0xb04b06b04b8e01e3,0xa0000b5e05ea7e06,0xb00b0100b1e0,0x8e01b01b2e030003,0x73df3e035e0273df,0x3b9b7b5e01e39e03,0xb63b69b7b3b7b80f,0xb3663b3b223df0e3,0xb7766610011cf3b3,0x2df660e3bfb2b2b3,0xf3b76e73df6766ee,0xb1c6fb3bfb3b203d,0xfb77592df573df63,0xe637b67b33b37b3b,0x15a1df63b9c63b3,0x3e650059c63b5510,0xe63b63b1e653b665,0xb366fbbb66673df2,0xf61c1c3bdbb63b,0xf241dfbb60a4dfbb,0xb667c337c1cbb00,0xabbb603dfbbbb666,0x1dfbb3b1c1c66cab,0x73df6bc1df6bb62a,0xb9cfbbbb66692df8,0xbb66b73df6cfbfbb,0x6cbb]) (by decide +kernel)
def n39_d8_4 := decStates xRoots6 wBank 9 48 [0x285f810285f8587f,0x78507f02850bf030,0xbf00010bb00010b,0x217e390217e5302,0xa042fc02042fdb4,0x7808085fa04085f8,0xbf30810bf6d810b,0x3f88c7f1f8fe1d02,0x7c14262fd5c3f9b8,0x43f8084c5f8184c5,0x145d800145f89,0x3f00828bf1c828bf,0x515e020517e05051,0x7261fc3a0a2bc040,0x3fc9c7f6c0fe641f,0x40c5f8000c5d9b0,0x30e818bf010189f0,0x17e015817e360317,0x2fc02002fc0bb3,0x8005f814]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_4 : LevelN true n39_T 8 n39_d8_4 := n39_g8 (decHints n39_P 4052 [0xb66bf94df6b3b4b6,0x61c66b3b4b2e2df4,0xe600f600f2e61c66,0xb1c2a1df3bfb6fb2,0xb66612f2df060613,0xbfbb8f3b9c203df3,0xb1e6113dffb1b3b1,0x3df63b63b2e63b63,0x92df60c1df6f8f77,0x61c6fb6a73df1e67,0xc73df9cfbb6f73df,0xd73dfbbe32dffbfb,0x80f3b9b7b76f6fb6,0x9b2b9b2b9b7b3b7b,0xb2b3b2b323df3b2b,0x3b1981df3b3b1b2,0xf2df13b00b3df,0x13b3b773b663b0,0xb70f2b73b553b221,0xdf23b4d2d03df272,0x983b3b77892df983,0x22b22b02b28288b2,0x2f226d2222b423df,0x2525202102200223,0x2f83df0222b2b6d2,0x200220024e2df02,0x2200122b2b22202,0x3df22b28288b29b8,0xb2a4df29b2b22b52,0x1228b02e2131df22,0x52520020b221f2df,0xecf224d22013df22,0xb992dfa83df21022,0xb70f6cf2252522b2,0xdf6b9b4b2b5222b2,0x4b1e2df4b2b6b1a4,0xb2623df4d2b2b6b2,0x9b2b12b02b4d92b2,0x21e2b9b2b52b9b2b,0x2a0e83df0124decf,0x8f20002c1fe2df10,0x3df2803df53235b,0x52523b23b20206dd,0x10b83df122b2b22,0xf22b2b20101a92df,0xf2b2bf1df55c83d,0xb2bd83df26cf22b7,0x723df19a9a9270f2,0x117b17b80f197b11,0xb10b1e15b199,0x872dfa071110b00b,0xdf33773df00111a0,0xf110b10b11001303,0x1105b101e10b182d,0x12b2b19c2df16100,0xf1c92dfb92df0170,0x3df1e18b2df1993d,0xb99a79911cf1df29,0xf11823dfdcc8f9ae,0x2df93a4df91dc9c8,0xf9d40df9eb979107,0x711dc5b79119d40d,0x573df2e1a872dfdc,0xf403df7331f37f8f,0x3df71e1b83df983d,0xc111082df1dc11e0,0xdf2e1dc1dc115b7d,0x893df1ecc92dfb92,0xdf393df1e18c2df1,0x3dfdf1df735f7493,0xf042df711693df59,0xf19a9a939f11793d,0x1c5f17b97b11923d,0x1001e13163171e,0x100b10b110016336,0xb2b1006171110c5f,0xf02ba8a801606112,0x3cf17b07b02ba23d,0xf221e01213e01210,0x1b1b2503df55a73d,0xb2b23cf020b00b02,0x2b00100010101012,0xb23df09ba9a902b,0x63df07079b7b07b0,0x4e07376001011e05,0xb00070007000b00b,0x602b2b006060b100,0xc1cc23df1c78f363,0xf7b80f4a4df9b7b1,0x337c1c5b9b7b341d,0x3360b30b1c1c3b7c,0xbb733371c660b60b,0xdfababc83df603df,0x1df3b0b1c0b3bf03,0x10165b1c60b1cf3a,0x493df393df293df0,0xdf7766d92df1c1df,0x7667162df2b2be93,0x2b9b89b84bff93df,0xf9b7b4d2bd23df4d,0x9b7bbaf7b80f5a4d,0xb1b0b4d23b100144,0xdf220b20b1b1b2b0,0xe1b72703df55c73,0x3b0b40b3b013df27,0x10124420b981df4,0x92df1693df593df1,0x12df66e93df2b2be,0xf5a3df72b2b777c,0x7b00e23df04a4a47,0x73761014e049b7b0,0x1e0700b00b0043e0,0xb802b2b0060601ec,0xc2bf23dfcc2b9b89,0xf7b80f6a4df9b7bc,0xf00f2b2b9b7b62,0x8f23b221001cc75f,0x3f3b594df094df7b,0xfbbfbff2df2792fd,0xdf23bbb35fb5d73d,0xfcc221b1b3b1bd83,0xd9f3b0bcc0b3b275,0xf3b3bfbfb0b2c0df,0x6000101f92df793d,0x3df7ef0df7e93df6,0xb2b70f5a3df17ff9,0xeb377eb62b2b6662,0x9b7b9b7b77033df7,0x7e73df6755737677,0x577553b759c77735,0x770101770b70b777,0xdfba3df77670b70b,0xa9a9770f2b72baa3,0xb7b07b00133df09b,0x3df03b65564e03b9,0xb3e0903df073e088,0x600993df0b00b003,0x4a3df03a3df1e0,0x2b2b1e01622df07,0xb7b74233df743474,0xf67557376449b7b9,0x4459c7773575f73d,0x1770b70b77754455,0x7bb2df7010d93df7,0xa3dfda3df7761e76,0xb24b2b770f2b72bc,0xf6d2b2b6b9b4b2b6,0xb02b6d92b2b2333d,0xb2b52b9b2b9b2b12,0x2116d5b21e2b9,0x50b21b2b1b20b712,0x2003df23532183df,0x206d20b2b0b2b4d,0xdf56d2525b76d272,0x16d22b2b70f223b0,0x1010a2df0101b3df,0x27553b3df22b2b20,0x74beb22b2b222b2b,0xc60dfeb6beb4b76b,0xb9ceb9c77433df9c,0xeb6ebeb77eb6eb6e,0x3b9c5b7fbebfbeb6,0xb737370b71706071,0x3b9c70b60b71c3b0,0x3df71b3b1b77b3df,0xf675b79c777676a0,0x3b9c73b9c767ab3d,0xcb3dfbb3df7d60df,0xfb3df1e61a2df677,0xc3df7670c3df6fb6,0xb16fb63c3df7fb71,0x3df1916b14b16b14,0x15e91001e10053,0x110b1110b00b03e1,0x13111cc3df10b000,0x100010111b01b01e,0x112e010105b1101,0x3df2e01012a2df01,0x4b010011001767fc,0x33df0a06b04b06b0,0xb2e00b5e05ea6e06,0x300b010000b00,0xe05b9e01b01b2e03,0x5e073739e00d3df7,0x5655957b57b3537b,0x503051c4f551b005,0x2df54e3df5be2df1,0xb53b10011e5000af,0xf255262506052253,0x88b29822bb561d3d,0xe2733df292002282,0x220022f40df2231,0x202bf2df2104df21,0xdf0227d3df01e262,0xe2002200202025e2,0x2828329b80220013,0xd1f29da4df248f1e,0x2df122302e26c592,0x22cf2df2c84df2ce,0x4f22cc226220020b,0x23a2df2d3df2e2a,0xf0df5d3df2260021,0x1e2522026c25bb2f,0x4b96bca4df6b3b4b,0x922cc96b24b0e2df,0x5948f948f91001cc,0xf012cca4f2200265,0xc1ae2df102a06d3d,0xf5b25b4d3dfb8f22,0x662000df2df9f2d,0x12e252523b23b202,0x1014a2df0103d3df,0x22002bb55bb20020,0x7b3197b11a9a9200,0x66151e13199117b1,0x1a03a033e1c72df1,0x10065b6773df11,0xb382df110b10b11,0x13511001103101e1,0x301301001cc2df31,0x11002df31e131313,0xdc911dc9a399a399,0x391172df9ea4df91,0x6113339119393939,0x1b72dfa72dfa14df,0x41df5b6f8f673df1,0xd3df1117f2df65bf,0x1ef2df61e13d3df1,0x1dc1dc1282df1dc1,0x3df313333e133311,0x1e1bc2dfac2df1cd,0x2df3dd3df38d3df,0x2df119d3df202df1,0xf311bd3dfad3df24,0x517b07b00a85808,0x73df1e01213e0121,0xb021b1b2225a5f5a,0x101010025020b00,0x22502df52e010001,0x37b67b3337b361e3,0xc5b60b60b1c1c64e,0x6655b6651c0b60b9,0xb60b60b66ab6bb36,0x10163330b5a1dfb,0x59c3bb5538d3df,0x559b8583bbbb5535,0x15557b57b3537b,0x2587f55655b8f251,0x1b1b222545c73df6,0xf010125520b50b52,0x53555005a2df9d3d,0xf602df555d12df55,0x58251e3df25500cc,0x57b57b3537b559b8,0xb5bb100155533559,0xb1b00b1b0bcc255b,0x250e1b52220b20b1,0x520bc4f550b50b56,0x1013ad3df552355,0x1df6e3df5530101,0x555006c5bb55bb51,0x2cc9385589325030,0xdf3239391001cc92,0x353203022e1f9fa4,0xfb5d73dffb11e013,0xb00b1b0b528f2df5,0x20621b01b6020b21,0xf2cc0b222fb2fb20,0x12cc22cc20b24c0d,0x1026a2df010bd3df,0x3df5e3df23203022,0xdf24d1df2001df9e,0x35533322ccf001e3,0x3535533774e35563,0x5f73df6535333553,0x75753531e5365657,0x3df31e50b550b555,0x7533533551e377dd,0x3df355060df7539c,0x24b9353557e3df8e,0x13922696b34b26b,0x3220023559393910,0x2083df6120002113,0x21b01b20b5625b66,0x20620b20b2cc20b,0x2ccf223532526262,0x1013010ae3df1622,0x322002355320020,0x36b34b56b54b3230,0x33553353558e3556,0xb60b51c615030513,0xdf50b535350b5650,0x33353651b51b5be3,0x353556565093df65,0x53552e3ee3df32e5,0xfb5802df35353533,0x4b13555fe3df55fb,0x33df1916b14b16b1,0x19552e91001e1008,0xdf1110b00b03e100,0x110b1115b111683,0x10111b01b0110b00,0x10961df11011000,0x1013010112e0311,0xb01001100135532e,0x2ea7e06b04b06b04,0xdf00b2e00b5e0a55,0xb0005b000883,0x3de01b01b0000b01,0x35539e01f3df3e0,0x336b34b56b54b37e,0x533775e355933df6,0x5030513335533535,0x50b50b59c7650b71,0x51b53f3df50b5353,0x555b76575353651b,0x3776f3df32e53535,0xb757553533535533,0xf191a11010912e5f,0x10015e96e100a33d,0x11c94df1001e10,0x105b110b83df12c1,0x11101031103d3df1,0x1100101010101110,0xf110102e10001010,0xdf8e0dfaf3df8f3d,0xdf1342df10101902,0xf1cab363611009f3,0x2b4df9b81c1cb33d,0xc1cab9b8441df88b,0x7c6e2df333704df7,0x54df0b8fbb28e2df,0xf0bb0391df18f20c,0x3bb4f2df5b5bc83d,0xf3b0b1c0b3b66bb3,0xab1c60b7a1df6a1d,0x57a2df8f3df01016,0xf0e1bac29cb02df5,0x5df3df362df2262d,0x3df542dfacb02df5,0x308acacbf3dfaccf,0x9882c33dfcc88328,0xf8b88b88b81808cc,0xb6885882f1f83b4d,0xf03233804df020e1,0x2df020d83df27e2d,0x20b2320b30b225f,0x23b23b2020003230,0x50b26c0df2cc0b22,0x109f3df12cc52cc,0x200100121028a2df,0xdf247f504df204df,0xf55bf3dfcf3df5d1,0x454350e1bc02df45,0x1e59b85855d33df5,0x2df5459e2df65533,0x20503f3df521e56f,0x1e50b50b2e505035,0xdf050101516af3df,0xdf23e5759c555df3,0x1e09221b1b51b404,0x94e022e33df090a2,0x22c2e0220029552e,0xdf200c7f200f83df,0x20200020032007d3,0x20200220202020,0x4df20025e0604df,0x2df20002e02df557,0x33df2000804df274,0xb933cb93bd7c3e3f,0x1bb6782df67ccb9b,0xc33303337c18a1df,0x36cabab7c4d2df37,0xb3bb2e37c317c133,0x8223bbbb3336c11b,0x298b2cb228288b29,0x2525200202217e29,0xb121218b20ed2df2,0x11e2122525202228,0x92e3bd7c3e3043df,0x67c33a9541df9a3a,0x73df5c337c6682df,0x4cf293df09a1df07,0x3030131a3a13137c,0xabab7c4d2df37c4e,0x17c1a3017c1dd2df,0x37c37c4e37c33a30,0x62df00314df35b33,0x842df414df5b3334,0x8188b198113514df,0x99a999a8ba914911,0x1122e10102e12121,0x51000201b1b01b1b,0xdf210e1b125d2df1,0xa8b0111a40111ed2,0xe18b18b18b8b0140,0xbe12df33314df001,0xb001012df414df15,0x8183198111714df5,0x199a999a3a919911,0x3e10102e121219,0xe1694df194df1121,0xdf31135112c2df21,0xfd2df210e1b126d2,0x111a30111330130,0x31118b3018b301a3,0x5b8af5b314df3111,0x13001714df3514df,0x3001]) (by decide +kernel)
def n39_d8_5 := decStates xRoots6 wBank 9 48 [0x3b02800bb00800bb,0x176020017681001,0x2002ecc2002ec700,0x5a0fe2e1ec003d87,0x7c3e3d9487f110f7,0x63d814a65f809ae5,0x2ff6a3f804725fa3,0x1e5f8141e5f8041e,0x7814025f83c7f010,0x47f01004af01004b,0x3f92c7f0e804af00,0x58fe301fcac3f8ac,0x6dd0297e020293e3,0x598ffb61fc3a052f,0x7f6e3fb707f178fe,0x7f578ff251fcb63,0x391fc783f8b07fdc,0x1ba1ff]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_5 : LevelN true n39_T 8 n39_d8_5 := n39_g8 (decHints n39_P 4229 [0x213df35c3143df8d,0x3272df8d6b4df38d,0xf98d3d9b4dfa398d,0x38d338da320f641d,0x82df5c7c38d38d3e,0xdf15cf8f873df5c4,0x393df15cba1dfaa1,0xdf5c88f5b5c493df,0xbc5c8f3df5c338d3,0x3924dff14df17c5c,0xf3524df37c333a31,0xf7cbc7c0d2dffc2d,0xb14df0e5b3339d2d,0x562df1bc1bce14df,0xf5b5b3335b3662df,0xf5bbc5b124df024d,0xc3324df224df942d,0xdf911243df45bf3b,0x372df47b4df91313,0xdf943dab4dfa4941,0xb4494494a420f331,0xa83df1e141148b48,0x3df1158f411b83df,0x3df15cf41693df59,0x11fc44e14b0df19d,0xdf1b24df10e8ba8b,0x11ad2df11fc111d2,0x4af34e14dfc14df1,0x24dffc5b4f12df43,0x112df47af4124df0,0xa24dffc5b4111fc1,0xaa00343df4fcfc11,0x4a0a0a2e412c4aa1,0x40701014004a4a4a,0x30310a0100d3df00,0x3131eb2dfa2ca5e0,0x3a400443431e1001,0x3a010108b0a03aa0,0x13df911443df9300,0x91472df98b4df914,0x993dbb4dfa399393,0x19399399a320fe0f,0x98f1793df1e13913,0xdf113d3df2d3df1,0xdfad3df118c0df7c,0x19f3df1189f31bd3,0xdff24df113331fc1,0x11c2df0c2df11534,0xd2df2d2df1134df3,0x14dfbd2df11fc113,0x1df5b034dfe14dfd,0x24df5b6d1df2af50,0x2dfbe0df33324df2,0x1fcfc11a24dffc21,0x3df9331113133311,0x93912c9391391154,0x119a399a39939393,0x1e61df1893df1e19,0xf3df31331cd3df3,0x3113113333e13311,0xe3524df31e132c33,0x4df5b3a333924df2,0x4df3111a42df11b2,0x31e1434df3331113,0xcaaa1aa00643dfa3,0x1a001ea0a07ea12,0x30f61df0993df01,0xe010a0101f3df003,0x31001a2ca3313314,0xb5baa0a0924dfa1e,0x33008b31118b008,0x47743df4a010108b,0x32e43572df433433,0x4f1e4a494a49434,0xd3df374477582df7,0x734146f3df77337d,0xd2df5e3744af3df1,0xd2df4404f8d2df37,0x1e435b4343335b3c,0x4df734df343441e3,0x120f934fc1341463,0x9a9120f93da13da1,0xc1dc1e1a119a9a9a,0xc131aaa2e131dc1d,0x1fc5b33424df1e12,0x11843df9311fcfc1,0x8b98b91991513df9,0x3df1e191198b98b9,0x199f1ed3df15b1a9,0x2c12c1a8b12c3d3e,0xbce0df5b934df1e1,0x11fc11fcfc11fc5,0x16b14b16b14b1110,0x10b01110015ea100,0xe010101011e00b01,0x111b101b03d1112,0x1b0113111311100,0x101aa001001e11b,0x11100111e3010100,0xdf911943df911003,0x9393939391991613,0xf15b1b93df1e1911,0xa312c3d3e131fd3d,0xb33d34df1e12c131,0x1044df5b11e34df5,0xa4baaa00a43dfa31,0x7ea00a6ba4ba6b,0xdf0b0763df663dfa,0xdf1e00b0e72dfd72,0x2e03030071df0c93,0x1a0a0003d1f04dfa,0x1b08b8b3e313000,0xa00f04dfa8b8b1b,0x8b3e32e03aa0aaa0,0x11dc933008b38b00,0xf95b912c92c91dc9,0x750df9750df9750d,0x1dc1dc1dc1e19119,0x2c1a2c1dc3d3e1dc,0x27f5b544df1e12c1,0x944df5b11644df5b,0x828329822321df11,0xbe2159292932cb22,0x225b2df2d84df21,0x212132031322002,0x5bb2dafb44df2210,0x1898112221220212,0x1012121a999a8ba9,0x41321e1341121110,0x1010121b1b200ed1,0xdfed33ed0001508b,0x91edb42df0011b42,0x93919913911b43df,0x93df1e1911939393,0x3133d3e131315b1d,0xe44df1e31e13131a,0x2e3c43df31135b11,0x63c67ca868f8a3a8,0x23ab2da1df2a73df,0xc03c017c203c017c,0x7c01013e33c7c3c7,0xc23312df553ab333,0x862df2762df0e1b3,0x1001133c312df553,0xb16b16b14b110011,0x10015ea6b14b14,0x110b0110b0111001,0x3d1112e01010110,0xa001001110b0110b,0x1311131115e0101a,0x10011e3111b01b01,0x36713dfd43df1001,0xfbb8cab3bdbb63bb,0xb8c841dfbbabeb4d,0xea1df2bb67b1df6b,0xcc1df3cbb37c37c2,0xabab9a2dfb14df3c,0xdfbbbbd2f22fbb1b,0xcab0ebb556cbb122,0x54df962df2bbaba,0x8b29b8226cbbbb55,0x2abfb4df28c22828,0xdf3c22107e2431df,0x22aa2dfc14df26c1,0x62df225210f10f23,0xdf522254df52ab2d,0x9b82251e2ac22022,0xb0c4df28c2282832,0x10be26c5ab2a3f2a,0xaf3c2ba2dfd14df2,0x5b2210f22ed3c521,0x54dfe62df2290f52,0xb285f212f354df21,0xfab222522526c25b,0xcab813df8c22e43d,0xb4df6b8c4b28cab8,0xb24bc41df4bab6bd,0x28c55ab8cab8cab6,0xf223c2b63df2abab,0xdf0b28b1df20b2b8,0xc13e25252e5f2e93,0xf314df021ec1df03,0x2df3c2c1df3ce14d,0x2f2abab23c55edca,0x90f022df510f85f1,0xb2bb55bbac962df2,0x3dff43df25522aba,0xf2f88b1c4df9b891,0xd06f632c4df369b8,0xdf21b1df2c73df3b,0xc37c01016ebf6c83,0x24df024df414df37,0xac2bbda2df3c1df1,0x553231b1bab1b1b3,0xf2a62df0e1bac244,0xb43334bbababd62d,0x5b45545b5b122dfb,0x4dfac554df5babab,0x39b83053dfacac45,0xe3bdbb2e39b8bb83,0xdf6bb22b1df2bb4,0x6ccf3dffd33bb6ac,0xbb558e3224df0101,0xb1b1bab1b1bbbac2,0xbb0e1bbb23bb5b25,0x64dfbb5bbbe62df2,0x353535bd2fbb22f2,0xab3e3ab6c554dfbb,0xdf3ab3153dfab333,0xb5c4df38ab1e3a13,0x3ab3ab3ab3877f8a,0xb33ab3b3fab6c4df,0xdfbbfd33c63df33a,0xd3b1dffa1dffdd73,0xdbbfdd5ffdf93dff,0xbabbf3dfacfd25ff,0x3dc1df03bbfdaca,0x4c1df3324df514df,0xc32d0df3bbea2df3,0x1bacbbbb2e3ab333,0xacabbb5bbb1bab1b,0xfbbb62df6c1bab1b,0x2fcbf164df5bd54d,0xabab454dfac5bbbe,0xb34b6e31c1e3acac,0xe36b34bbd4b36b36,0xc0b61c1c0b61c1cd,0x1361c61c1e361c61,0xbde3424df3031303,0x6c1bab1babacbb35,0x35bababac5b3e3ac,0x43347253df41e3ac,0x739e4303f4334343,0x1df7f73dfb73df73,0x7447744774b1df0b,0x3445b2e3744df3df,0x52df2e344333441e,0xdf44054df952df38,0x64df32e435b4c62,0x353df334344f54df,0xe36b34b36b34b6e3,0x591df0b6083df6cd,0xcf60a3df0b6691df,0x303136ab6ac1e362,0x1b00fe3624df3031,0xbab1babac6c331b3,0xababacac3e3ac6c1,0x55453dfab3e3acac,0xb8cab8cabb13df8c,0xcab6b8c4b56b54ba,0xabab58c55ab8cab8,0x183df553c5d63df5,0x51a3df0b59bf50b5,0xb5ac55ef3df3e55b,0xdf614df03c15051b,0xffa2df3c5b3c724,0xb53bb5abab53c556,0x5ac55b5b5351bab1,0x5b55b5bbac51b51b,0x55acabab364df55b,0x911553df9ac555ac,0xb34b96b34b919913,0x1e19119393939396,0x1df0b1683df583df,0x12a3df0b1191df09,0x32c4e13131571df,0x31132c2c11a30311,0x3a3334e13313313,0x11b1664df464df33,0xf3e3652df552df1b,0x33113c42df11864d,0x4b36b36b34b6e31c,0xc00fe36b34b831df,0xc1c0b61c1c0b61c1,0x61c61c1e361c1c61,0xe3824df303130313,0x412df30b30b0b01f,0x1b7cfa64df964df3,0x3352df252df1b7cf,0xf7cfc64df412df4e,0x1e3d64df3d42df7c,0xbaa00aaa00653dfa,0xb731df4ba6ba6ba4,0x3df1e0a008ea6ba4,0x6bf8bf0b0883df78,0xdf04a3df3a3df0b0,0xf1a2e030302bf671,0xdfaa001a003d924d,0xa0a03aaa00a00924,0x1b08b8b3312e34e0,0x8b8b3e38b8b1b0,0x53df833008b38b8b,0x8b88b8c13df8b827,0x631df839c4df38b8,0xac4df8b88b88b832,0x63df8b885882f5f8,0xfbf22d83df228b2e,0xdf52e2f7f25a3df2,0xf38b227b0df521e3,0xa24df714df327c1d,0xb20b2df8b5c1df8b,0xb8b8b58b5ed2c6f8,0xb23233674df220e1,0x22df5323274df525,0x5f774df5b174df22,0x54df554df5b267f9,0x50e1b512dfcaf554,0x4e54858565435455,0x2450101445445252,0x590f555352254df5,0x522555441b51b545,0xb674df2525274df2,0x65435455521b1b51,0x454452524e548585,0x458b5010e44df514,0x545455545590f3e5,0x21b1b51b674df25e,0x44344343433479c4,0x4346b44b46b44b43,0x79c449c773731e43,0x73730b79c40b49c7,0x5b1333445b37449c,0x3442e3a30314042c,0xb4332e433343334,0xb41b4874df4340b3,0x11853df434435b41,0xb46b44b2e4149139,0x71e1411434346b44,0x15b40b16b3df7141,0x1331142c4e13130b,0x131a30311042c2c1,0x3341144333434e13,0x11b1a74df434a304,0x2953df431135b41b,0xe4db4db4d13dfdb2,0x5546b24b46b44b21,0xf2dd2f63df2442db,0xb27b3df22426a3d,0x22e3df50b2251df2,0xdf814df2e28b0df5,0x4121b2dfdd44c24,0xb22442dd55ed0214,0x5654df6c321b4341,0xac25b245b42455f5,0x25b5b290f51b21b5,0x53df4290f55d74df,0xb44b2e434343347a,0x731e434346b44b46,0x40b49b3df7744773,0xf73373e3df30b75b,0x5b1333445b374490,0x3442e3a30314042c,0x490f441e345b3334,0xb1b331b435b35b44,0x5b41b41b490f4341,0xe410011100113443,0x4a46b14b16b14b11,0x110110111e01001a,0x112e01010b0110b0,0x110b03d111a00100,0x43435e01010b10b0,0x1b01e13111311001,0x1b53df91001111b0,0xb34b939391991391,0x1911939396b34b96,0x3dfbb15b17a3df1e,0x1e41dfd41df0b1cc,0x1133132c3e13130b,0x31e1311311031103,0x64df5b2e30333a33,0x1e74dfbb1115b11f,0x4df3fc1df6c1b11b,0xaa00c53df43311f7,0x44b46b44b2e4a004,0x4071e04004a4a46b,0xb05b40b0ec3df70,0xaa004005ba2e0303,0xa0aaa0014003d5b1,0x43340043434335e0,0xb41b01b08b414333,0x4100111221130038,0x546b24b16b14b21e,0x1221212020200295,0x112e21210b2120b2,0x11b2111b0128b010,0xb0111b2210012010,0x20102455954df021,0x12113211e74df25b,0x100112100084df21,0xb16b14b11e410011,0x11e01001a4a46b14,0x1010b0110b011010,0x3d111a00100112e0,0xe01011b11b0111b0,0x1113111001143435,0x1001111b01b01e13,0x1d65b2e61c6661c6,0xb66bbc4df6b3b4b6,0xdf666b3b4bc21df4,0x1d61d6550df66550,0xb61c3b63b63b1e6,0xb61c661c60b61c3b,0x6d24df914df63b63,0x13b061bb2b2df65b,0x1c66c6f44df1e606,0x65b61c0b6360b3b3,0xb5b6c5b074df5b5b,0x1b3b184dfbb9c5b3,0x4dfbbab1df3b1bbb,0x224d4421df6bb648,0x6b44b21e410014d9,0x24b38f4b46bcc4df,0xdf2032f02db5546b,0x24d2242fb2020450,0x24d225250b24d20b,0x2df010e24df124d2,0x20101021100123b,0xdf0b21b00b41b220,0xf25b205b02455b54,0xb2351df53235184d,0x232f00884df26d5,0xb04b06b04b01e47e,0xb0000bee00c40c46,0xb00b3e02c7e00,0x4646016e0a0000b0,0x1b01b2e0300062e0,0xe464646eb55643e0,0x65546b44b56b54b2,0x3556456756565445,0x445b65e50b5350b5,0x6a60615052c61666,0x4556669c45445655,0x50b535350b554456,0x1e5651b51b5b84df]) (by decide +kernel)
def n39_d8_6 := decStates xRoots6 wBank 9 17 [0x7c3f840045feec7f,0x7480fe621fcc42f8,0x1ec203f8547f0a8b,0x587b2c8f6571ecb4,0x616804be1a000ba1,0x1b0117c400297]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_6 : LevelN true n39_T 8 n39_d8_6 := n39_g8 (decHints n39_P 1354 [0x4b06b04b01e47e0,0xb00b01bce094946b,0x4e02c4e016e00b01,0x4e045b45b06d6e0a,0xb00b0003000a84df,0xfd53df1e00b01b01,0xd4df1d4dfdb4e13d,0x89b844dbc3f51f43,0x796f75d3df9d9d9b,0xf24f3df79f5e3df,0xf034dfb0f204df2c,0xf3af30fb44df4b2d,0x4df1b20dfb20df30,0x39b2df010d44dfc4,0x54df2154df30f30f,0xfbbd54df5b2454f3,0x174df22bb37f164d,0xf10f442b0f774df2,0x1bb0f1b9d9d10f54,0xdf9d449d337f51b5,0x321b1bb0f1b32294,0x4b23558e322e53df,0x33233326b24b36b3,0x52f71df28a3df232,0x83f20b2be3df2252,0x3210f22304df20b2,0x303123552e3234df,0xac23553323332021,0xdf21b210f10f1b4c,0x351b2210f4c4c374,0xf9332325352321b5,0x393919913911f53d,0x9a3df1e191193939,0x32c3e13131081df1,0xf1e31e1331331331,0x13113422df11564d,0x29552e9100111221,0x10926b24b16b14b,0x2212121212020921,0x21212120b2120b21,0x120010013010111,0x3121010121b2111b,0x25b21e1664df2355,0x2e42df21010474df,0x2101032021b0111b,0x910013922cc91123,0x6b36b34b23559393,0x203026b24b72f4b9,0x225252fb2fb20203,0x22cc20b2cc20b2cc,0x1013010334df12cc,0x3320302021100120,0xffb5bfba64df2355,0xdf00574df25b201,0x20b21b00b51b22f4,0xe3063df333232030,0xb6ca3df2e321f02f,0x2f3df1e37e3df365,0xdfae3634df3694f6,0xb0f5b674df1e3f54,0x43322163df41e35b,0x36b44b23552e4343,0x4326b24b13f4b46b,0x42da3df232332343,0xf3df223528e3df52,0x4df20b233f20b23,0x4734df362b0f2624,0x2021404123553334,0x355064df33234343,0xdf25b21b45b41b24,0x1b25b2b0f45b4674,0x232353532321b535,0x13dfeb47263df433,0x4db4db2e4db4db4f,0xdf1e46b44b46b44b,0xe3df7447730f7073,0x77ab0df9d79e3df6,0xf0b75b40b45f3df,0x5b5b7b0f44504dfb,0x30f9d9d30f5b5b44,0x5b05b14042c5b15b,0xf5b5b30f44b20dfa,0xb5b45b45b9d4264d,0x5b5b45b44b0f5b45,0x5b39d1b4341b5b1b,0x41b4335b49d44b0f,0xaaa00eca341b5b,0x30ec0ec1e0a007ea,0xa0aa0a03da2e030,0xa30038b008b1e32e,0x7ea00aaa00363df,0x305b0ea3df1e0a0,0xe0a0aa0a03da2e03,0xfa30038b008b1e32,0x7ea00aaa00463d,0x30305b0fa3df1e0a,0x2e0a0aa0a03da2e0,0xdfa30038b008b1e3,0xa007ea00aaa00380,0x30380df0380df1e0,0xaa0a0b94dfa2e030,0x338b008b1e32e0a0,0xda1e94df91e13300,0xdf1281df13a4df13,0xaa3d20f92e131ea4,0x9a9a9a91e12c131a,0x12df336b4dfa119a,0x4dff42df117b4df6,0x5d0a4dfbb2e3118b,0x5d5d6b1df5b1df5d,0xf35d481df5d4a4df,0x8c5d2b4df5e39a4d,0x9b4df3a333a3335d,0x712df34b3bd02fe3,0x9b8c9b8ceb4dfbb3,0xf712df7e3f62df6c,0x6e3052df8c8c1c4d,0xf229b28b1e35c4df,0x74f20cf274f22a4d,0xbaa4df8b2425a4df,0x5258b28b42ba4df8,0xba28b4a48b228822,0x449b8b9b44ab4df8,0xb3e828829b558b9b,0x22df53235fb4df24,0x4df88448b152df23,0x52df28888b84552c,0x9c4df228824558b1,0x26a4df29b2328b88,0x11f2da4df22581df,0x52fa4df511f2b6f2,0xdf2239b21b4df323,0x9bbb4df328b883b4,0xb53a233a9b3239b3,0x4df23283823e9b59,0xf57f3d4df1d4df0c,0x556c4df37d1df2a7,0x88ac4df239b9b333,0x1e851e324b3e828b,0x328382328883]) (by decide +kernel)
def n39_d8 : List (List Nat) := ((n39_d8_0 ++ (n39_d8_1 ++ n39_d8_2)) ++ ((n39_d8_3 ++ n39_d8_4) ++ (n39_d8_5 ++ n39_d8_6)))
theorem n39_l8 : LevelN true n39_T 8 n39_d8 := (LevelN_append (LevelN_append n39_l8_0 (LevelN_append n39_l8_1 n39_l8_2)) (LevelN_append (LevelN_append n39_l8_3 n39_l8_4) (LevelN_append n39_l8_5 n39_l8_6)))
def n39_x8 := toC16 n39_d8
set_option maxHeartbeats 0 in
theorem n39_len8 : 305 = n39_d8.length := by decide +kernel
def n39_d9_0 := decStates xRoots6 wBank 9 29 [0x7e131fcca3f8a47f,0x3f89c7f068fe211,0x38ff291fc163f82,0x78e63f9387f038f6,0x7f1d0fe031f8323,0x1fc0c3f8287f02,0x78e47f298fe001ec,0xfe811fc0a3f8047,0x747f308fe02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l9_0 : LevelN true n39_T 9 n39_d9_0 := levelStep_fast (nl := 305) (nx := n39_x8) (decHints n39_P 2446 [0xb4b7b6b36b34b7b,0x3b4f2e3a3a3330b3,0x1b3330e0b391df33,0x37b3e0baa1df31b3,0xb37b37b37b37b37b,0xf36e0b36e0b37b37,0xf40dfa1f94fee391,0x11e372f333ff40df,0xb1314b96b16ba4b,0x1df33133175f10b1,0xb3131aaa18f33199,0x1df9a1df311b11b1,0xa91aa13a11d0f98a,0x82f1e1a119a9a9a9,0xa1a2c3e1313153f1,0x41f1e31e131ea313,0x36b34b3311363f11,0xcf30b30b3334b36b,0x3e38bf1e3a3a3333,0x3e0f37a1df31b31b,0xf1e36d1f6a3f06fe,0x1fee3f5f3610f6b3,0xf3f1f10f10f51f3e,0xb86b36b34b81e3c3,0x333c5f30b30b3334,0x91df333fcf2e3a3a,0x338373f81b31e1b0,0x1b38838838383838,0x2f3631f6d3f1e31e,0xb7e383f31e1b1e39,0xb32e1b1e301f31e1,0x6b5b6b42f4b7b2e1,0xf2c5b0bf3f0b4b7b,0xa5bea1dfab9f8b0d,0xb181df2c89f4b0df,0xf35b386ff4f5b0e0,0xb32f05f5b1a1dfa9,0xb2a1dfcb0df1b5b1,0xb7b42f7b42f7b3e0,0x42f7b42f7b42f7b5,0x3f2e0b42f7b42f7b,0xb5b3b0df16fae0bf,0xfe9f99fea0dfe4f5,0x32f32f7b0df49f53,0xdf5bd1f5b79f69f,0xf32fc9f5b32f5bab,0xb96b16ba4b131f32,0x851df10b10b12c14,0x2c1aaac71df2c2c1,0xb12c1d91df2c3133,0x117c0df928f11b11,0xa9a9a91aa16c0dfa,0xb18c0df1e1a119a9,0xf1ea2c3e13125f15,0x33ac0df1e1a1a1c4,0xf311b6f5b1196f5b,0xb4b81f6b36b34b81,0xf4af0b9c0b9cf4f5,0x1dfa6af32c5b751d,0x2cdd0dfcd0dfa3fa,0xbff6fe6f333f71df,0xf1b5b1b90fa6f5b8,0x3c6f81fa91df2e0d,0xf381f1e32d0df39c,0x3af381f381f2e381,0xf9c5b9c5d0df9c33,0xc15f9c94f3344f24,0x35b3d6f34f9c90f9,0x390f3ed0df1e31af,0xdf3e1f333f6fe6f,0x90f35af5b90f5b1e,0xb4b86b8b6b8b4b83,0xfcaf0b6d0b6d05f5,0xdfaaf0df8b2c5bc7,0x4f0df3f0dfa8b0b1,0xa6f5b0e1bd71df2c,0x91df65f35b39f0df,0x8bbe0df81b56f1b1,0x88b88b88b87af8b8,0xe0df1e1b8b88b88b,0x6d5b6d27f6d8b8bc,0xb37f1b6d33f6d55f,0xb8b2f0df1f0df1e1,0x63f8b5f0df45f8b5,0x5bf1f5b09f1e1b8b,0x6b14b7b6e1b56f1b,0xa01e0ba0b4b7b6b0,0x31a0681df1a0abf1,0xb8b01b01b0a031a0,0xba7ba7b17b07b3e0,0xba0ba7b07ba7ba7,0x101a010ff0df1ee,0x30038b008b1e32e,0xb0a04ba6b06ba4b,0xaa02c1ea0dbf00b0,0x8b01b01b0a03aa03,0x9ea0a01ea0047fa,0xfec0a0a0501df0a0,0xfaa2e03030e4f0da,0xa03ac4faaa022fcb,0xe3a08b0a08b0a03a,0xec2ea30038b008b1,0xac71df22fcbf2afa,0xa8afdcf8ba8ba3a3,0xadcfadcf201dfaec,0xc801dfa8ba8ba3a3,0xfec3312fecea0dfe,0x1af33e2fec8bec85,0x8b395f45f8b8bd2f,0xa04ba6b06ba4b03,0xa0aa0041df00b00b,0xaa081dfaa0e91dfa,0x54fa8b01b01b0a03,0x1e0a007ea00aaa00,0xfa2e0303049f057f,0x1e03aaa0aaa0a0a7,0x33008b38b008b1e3,0xb0a04b86b06b14b8,0xa00e1bf31df00b00,0x31a0e71df1a0bbf1,0xa8097f81ba1b31a0,0xe1ba8a8a8a81808a,0x303069f0d4f1e01,0x101a01066f11e1b,0xb32e1b1e32e1ba1b,0xfde0bde6b0e4b1e1,0xdfa6c0dfab21dfb5,0x1dfa8ba8ba3a3201,0x8b8b19f2d0df33c2,0x4b4b38b3e21df7af,0xbf21df2e0bde4b0b,0x31df1e0b031df6e0,0x7f7c0df731dfbaf1,0xfd0f29f331df8af4,0xf06f97f88431df54,0xf88631dfc6fe0f26,0x7b73f88831dfbe0d,0x3e0b6b14b7b6b04b,0xba7ba7ba7b17b07b,0x11e0ba0ba7b07ba7,0x17bf02c13a1df02c,0x2c0821df031302c,0xba1e0b38f01b01b,0x101501df0102c1be,0x1df3af33c31df2e0,0xe31dfce0df00d3,0xf4b7b6b80f4b7b3,0xbf21df0b84f0b6b8,0xf7b80f7b80f7b2e0,0xf7b80f7b80f7b80,0xf3f0b80f7b80f7b8,0xfae41df2cb31df0b,0xdf0e0b2c76faef0d,0x3f3351df541df241,0x41df421df321df31,0xdf1b70f1b70ff2f6,0xbf3f5e0b621df521,0xc0df87f03f77f7e0,0xafc41df801dfdaf8,0xf70fd41df57f82ff,0xf551dff41dfd4f70,0x70f70fa5f5d0dfa3,0x3f70f70f251df27f,0xb6b34b7b6b34b7bd,0xb37b37b37b37b3e0,0xb30b37b37b37b37,0xf341df2c6a3a32c6,0xf6f4f59f1cf6541d,0xb6d51dfd7f0e0b4b,0xb39e0b5bf61bccf1,0x325f314fe51df3e0,0x3ccf3061df1e312f,0xf24f3561df3161df,0x55fccfccf261df44,0xf3ccf3461df361df,0xb6b94b86b04b892,0x18082e0b031df0b8,0x1e1b8b88b88b88b8,0xaf61df02c00b1b0b,0xe7f2c9af0a01b1df,0xf46f5a1df0f2f68f,0xd51dfb51df39f005,0x1fe0b08f03c0f30,0x85f01088f10b0b1b,0xe61df5cf1e1b0101,0xf1b37f2e1b15fb3f,0xfa11131df91e1b98,0xc4b96b2c6ba4b1b5,0xfa3da20f16b14b2,0xa119a9a9a9a93d12,0x10b1101df10b12c1,0x7fdc1ff0df1dc12c,0x3e131e51df116f17,0x2c31332c1aaa2c2c,0x1bf11b11b12c1b7f,0x22fcbfaa2c12bfaa,0xa7fa2c1a71dfa2c1,0xe5f66f12c1fc12c1,0xf1f0df11d5f34f33,0x20f3dbaf20f3112c,0xb1df3d20fb21df3d,0x3d20f3ddf0df20f2,0xf3d20f3d20f3d20f,0x1dfdc2c3d20f3d20,0xdc3b0dfdc03fdc00,0xcdc88fdc91fdc14f,0xbf2c67f22fcbfdcf,0xff9f2cfc2c64f2c3,0xfd6ff5fb71df571d,0xf7f2f0dffcfc671d,0xa11331df983ffcfc,0xaa16b14b96ba4b13,0x2c1a119a9a9a9a91,0xc41df1e10b1310b1,0x2c1333e1313199f1,0x1b12c1aaa332c133,0x13aa3a1a2c1311b1,0x11381df1e31e1aa3,0x431df831135f0df,0x6b14b86b04b88ba8,0x1e1ba8a8a8a81808,0xf1e00b08b00b02c0,0x61df07b0df0d41d,0x2c18b02c14e1b030,0xa1b8b031302c18b0,0x1b01018b0102c11b,0xbed0df33581dfa3e,0x21df31c306fbd5e1,0x3b1df6b34bbd1e3c,0xbd6b34b93f4bbd6b,0x31df3bd3bd2e3bd3,0xc541df441df1c33c,0xf0b1c4c0dfa4f0b1,0x161df1c79f1cf41d,0x1df1cac1c5cf1c33,0xfa32cec0dfa32c07,0x2f3ac0df3571dfe5,0xf1e3ac3581df1e3e,0x58f781df07ff6fe6,0xdfbf0df1bac1bac,0xff6fe6f3336bf3cf,0x30cffbf09facaceb,0xb88b631df801f3ac,0xb8b4b88b88b819f8,0x4b23f4b86b4b1df6,0x8b88b88b88b86b8b,0xf4d8b8bd31df1e1b,0xdfd9f0b4df2f841d,0xb0df4da5f0b4d2c0,0xb4da1f4d261df4da,0xdc0dfa8b2ca8f1e1,0xf8b671dfd5fa8b2c,0x1f8b381dfd2f8b96,0x1df58fecf4e1b8b4,0xf1b17f35f362f369,0xf51f791dfebf1b56,0x1df1b56f3e1b1e0d,0xaa00731dfa1e1b59,0xba4b06b04b3ea00a,0x5b087f1e0a002ea6,0x3030b0a00b00bf00,0xfaa0a0aa2bfaa2e0,0xb1e3a2ca2e0a0a67,0x8b0a03aa03a8b008,0x1df83003a01b01b0,0x383838e21df38383,0x86b5b1df6b34b838,0x3883886b34b21f4b,0xdfcc33e31df32e1b,0x1df0afccc9fcc251,0xbccc1fb1f0bccd5,0xc72f33461df361df,0xf7f2cf1e1b98f1bc,0x32c281df95f3b6f3,0x8b338b33a32c52fa,0x1df58f981df32e1b,0xdf43fa2fda1df6a,0xc3f330cffbfa6ffc,0xb35e1b591df1b5af,0xa00aaa0029fa34e1,0xa6ba4b06b04b7e,0x3030e9f0faf1e0a,0xe00b0a00b0961df0,0xaa3aaa0a0a71dfa1,0x9bfa1e31e0aa0a0,0xa8b008b8e0dfaa0a,0x1b08b033008b3a3,0x6b34bee326f3a01b,0xb6551df5e36b34b3,0xb34cf2e3561df365,0x6b0f6e61df0b3330,0xa3481df8e3b71df3,0xe36bf2e3eaf3a333,0xbb0f5b791df307f3,0xb3ba1dfca1df6e35,0x331b1b331]) n39_cfg n39_l8 n39_len8 rfl (by decide +kernel)
def n39_d9 : List (List Nat) := n39_d9_0
theorem n39_l9 : LevelN true n39_T 9 n39_d9 := n39_l9_0
def n39_x9 := toC16 n39_d9
set_option maxHeartbeats 0 in
theorem n39_len9 : 29 = n39_d9.length := by decide +kernel
def n39_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l10_0 : LevelN true n39_T 10 n39_d10_0 := levelStep_fast (nl := 29) (nx := n39_x9) (decHints n39_P 64 [0x4b82f6b4b0b41f4b,0x4b6b4b6b4b6b4b6b,0x2f6b4b6b4b6b4b6b,0x33f0b62f0bb1f0b5,0xbe1f0b21f0bd1f0b,0x1fc3fe0ff1f0b1b0,0x13f43fa3f53fc1f9,0xf5fd0f1b1bb3f63f,0x1b1b51fa1fc0f31f,0x94f1b1ba2f72f]) n39_cfg n39_l9 n39_len9 rfl (by decide +kernel)
def n39_d10 : List (List Nat) := n39_d10_0
theorem n39_l10 : LevelN true n39_T 10 n39_d10 := n39_l10_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 11 := lowSearch n39_B n39_l10 (by decide +kernel)

def raw : Nat := 3530818297963018376
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [8, 15]⟩, ⟨.not, [14]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n39_T) (V := 13) (p0 := 3) (p1 := 27) (p2 := 31) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n39_B n39_L h hlt

end PEqualNP.Outside.V_meta_129070__k13

theorem PEqualNP.Outside.V_meta_129070__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3530818297963018376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3530818297963018376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129070__k13.upper, PEqualNP.Outside.V_meta_129070__k13.lower⟩
