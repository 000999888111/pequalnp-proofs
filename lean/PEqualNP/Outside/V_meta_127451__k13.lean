import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127451__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 17506321826814554866
def w2 : Nat := 12153149036796881064
def w3 : Nat := 17361641481138401520
def w4 : Nat := 9838263505978427528
def w5 : Nat := 2459565876494606882
def w6 : Nat := 18229723555195321596
def w7 : Nat := 868082074056920076
def w8 : Nat := 14757395258967641292
def w9 : Nat := 17216961135462248174
def w10 : Nat := 12731870419501494448
def w11 : Nat := 17072280789786094828
def w12 : Nat := 3038287259199220266
def w13 : Nat := 3617008641903833650
def w14 : Nat := 723401728380766730
def w15 : Nat := 5787213827046133840
def w16 : Nat := 11574427654092267680
def w17 : Nat := 18085043209519168250
def w18 : Nat := 3472328296227680304
def w19 : Nat := 5497853135693827148
def w20 : Nat := 4919131752989213764
def w21 : Nat := 10127624197330734220
def w22 : Nat := 18374966859414961920
def w23 : Nat := 18062524867779689130
def w24 : Nat := 16861734294521965056
def w25 : Nat := 14699973487531969536
def w26 : Nat := 12610271374108307200
def w27 : Nat := 13474975696904305408
def w28 : Nat := 17294086455919964160
def w29 : Nat := 16927600444109941482
def w30 : Nat := 4539697694678990592
def w31 : Nat := 17197820544983690922
def w32 : Nat := 6124988953138320640
def w33 : Nat := 13889313184910721216
def w34 : Nat := 6076574518398440532
def w35 : Nat := 12297641735351828480
def w36 : Nat := 14771525306237779968
def w37 : Nat := 18229670572478745804
def w38 : Nat := 18442521884633399280
def w39 : Nat := 18432163454305186560
def w40 : Nat := 18442240478376099840
def w41 : Nat := 6151635617443676160
def w42 : Nat := 18445843354642861260
def w43 : Nat := 14986853663471566848
def w44 : Nat := 18446687779573189836
def w45 : Nat := 14987082344710328316
def w46 : Nat := 18442296759627559728
def w47 : Nat := 18446462603027742720
def w48 : Nat := 3688504376926679856
def w49 : Nat := 3689292520605548544
def w50 : Nat := 17361376567555522560
def w51 : Nat := 18432332555757604044
def w52 : Nat := 6147694899049332720
def w53 : Nat := 14757170082422194176
def w54 : Nat := 18215934597048041472
def w55 : Nat := 17216923606038006988
def w56 : Nat := 4919281870686178508
def w57 : Nat := 6148820867675914240
def w58 : Nat := 71776119077928960
def w59 : Nat := 3692670220326862848
def w60 : Nat := 12295108391841366000
def w61 : Nat := 18432107379212156928
def w62 : Nat := 18432388630850633676
def w63 : Nat := 225176545447116
def w64 : Nat := 3472553472773127420
def w65 : Nat := 18229445395933298688
def w66 : Nat := 3674993371882992384
def w67 : Nat := 12295014589755599520
def w68 : Nat := 12294826985584066560
def w69 : Nat := 3689517697150995660
def w70 : Nat := 6147507294877799760
def w71 : Nat := 18216212550151634124
def w72 : Nat := 3688729501932519408
def w73 : Nat := 14757226363673654064
def w74 : Nat := 18374686483949813760
def w75 : Nat := 6147413492792033280
def w76 : Nat := 3688673272220667084
def w77 : Nat := 12297791853048793224
def w78 : Nat := 6151710710651896908
def w79 : Nat := 18442465603381939392
def w80 : Nat := 1148435428713435120
def w81 : Nat := 12294864506418373152
def w82 : Nat := 1148421409940177712
def w83 : Nat := 12295089682963820268
def w84 : Nat := 18442465654921546956
def w85 : Nat := 12295052162129513676
def w86 : Nat := 6147638669337480396
def w87 : Nat := 14754073788958179312
def w88 : Nat := 3688448095675219968
def w89 : Nat := 18217004198523817164
def w90 : Nat := 14758070788603982640
def w91 : Nat := 14771750482783227084
def w92 : Nat := 6151016369058794700
def w93 : Nat := 3692050971941981388
def w94 : Nat := 287161427578074060
def w95 : Nat := 14761955157027389440
def w96 : Nat := 18374348710541708492
def w97 : Nat := 18084767257870336000
def w98 : Nat := 15914595186925895680
def w99 : Nat := 17365598692207165440
def w100 : Nat := 67555025218437360
def w101 : Nat := 17347865768670265344
def w102 : Nat := 13775712468136176
def w103 : Nat := 71209853409623292
def w104 : Nat := 17577605424812667648
def w105 : Nat := 14770681912099602672
def w106 : Nat := 3473119738441433088
def w107 : Nat := 1152640029898506240
def w108 : Nat := 14758014507352522752
def w109 : Nat := 14770680881307451392
def w110 : Nat := 14973571339666640844
def w111 : Nat := 18445618178097414144
def w112 : Nat := 17362220992485851136
def w113 : Nat := 4222124651642880
def w114 : Nat := 17365863605790044400
def w115 : Nat := 14754017507706719424
def w116 : Nat := 14758239683897969868
def w117 : Nat := 3473172721158008880
def w118 : Nat := 3512861311358742720
def w119 : Nat := 3732415143318664140
def w120 : Nat := 13848780169779658800
def w121 : Nat := 70932776479359228
def w122 : Nat := 18388250265551646768
def w123 : Nat := 18445671160813989936
def w124 : Nat := 3688729553472126972
def w125 : Nat := 14580400361032908
def w126 : Nat := 18445674459348874032
def w127 : Nat := 18445899635894321148
def w128 : Nat := 6148539392699138048
def w129 : Nat := 18388477864458649392
def w130 : Nat := 17577549349719638016
def w131 : Nat := 17577761280585941184
def w132 : Nat := 14770906057852898508
def w133 : Nat := 18442520853841248000
def w134 : Nat := 14767303181586137088
def w135 : Nat := 3472556719768403952
def w136 : Nat := 14974187289516638208
def w137 : Nat := 281406257299440
def w138 : Nat := 14767528512750406896
def w139 : Nat := 3602876266761420
def w140 : Nat := 70932570320928972
def w141 : Nat := 18432387754677305088
def w142 : Nat := 3472540227093983472
def w143 : Nat := 17577830755976937456
def w144 : Nat := 3675217672255110912
def w145 : Nat := 18216198479838769152
def w146 : Nat := 14753792382700879872
def w147 : Nat := 12299049110235709440
def w148 : Nat := 56281251459888
def w149 : Nat := 3688713009258098928
def w150 : Nat := 12294977068921292928
def w151 : Nat := 6147488534460646464
def w152 : Nat := 14770906264011328764
def w153 : Nat := 6147432253209186576
def w154 : Nat := 3472275313511104512
def w155 : Nat := 17577814263302516976
def w156 : Nat := 3674937296789962752
def w157 : Nat := 230528005979701248
def w158 : Nat := 18446518884279202608
def w159 : Nat := 14987923264947342540
def w160 : Nat := 17298044697780879360
def w161 : Nat := 14757451540219101180
def w162 : Nat := 14757170133961801740
def w163 : Nat := 18428954804496682176
def w164 : Nat := 17348077699536568512
def w165 : Nat := 12297228903095240840
def w166 : Nat := 6148614451547620420
def w167 : Nat := 18445896337359437052
def w168 : Nat := 13563781601833008
def w169 : Nat := 1084254856221035532
def w170 : Nat := 71156870693047500
def w171 : Nat := 3688501078391795760
def w172 : Nat := 58490496738118860
def w173 : Nat := 3616953451574067200
def w174 : Nat := 18446517793357509170
def w175 : Nat := 14829509151453675520
def w176 : Nat := 3617229403222899450
def w177 : Nat := 18084988019189401800
def w178 : Nat := 18084822448200102450
def w179 : Nat := 19365474966228172
def w180 : Nat := 18422537230001766400
def w181 : Nat := 15914838024376868060
def w182 : Nat := 17221708680643202252
def w183 : Nat := 12321567108377804800
def w184 : Nat := 18374967735588290508
def w185 : Nat := 2464313421675560960
def w186 : Nat := 18429010879589711808
def w187 : Nat := 3526372316402430192
def w188 : Nat := 1085086035472220160
def w189 : Nat := 14355223815585792
def w190 : Nat := 17365019232399323388
def w191 : Nat := 18229710309516177648
def w192 : Nat := 18226345803934399728
def w193 : Nat := 18226067696211984384
def w194 : Nat := 18428729679490842624
def w195 : Nat := 3529750067663352060
def w196 : Nat := 18226291996584102912
def w197 : Nat := 13907046108447621312
def w198 : Nat := 18229498378649874480
def w199 : Nat := 17361429550272098352
def w200 : Nat := 264913582878960
def w201 : Nat := 17361376773713952816
def w202 : Nat := 18229446478265057532
def w203 : Nat := 18378344610675883788
def w204 : Nat := 17364754267276836864
def w205 : Nat := 17364755143450165452
def w206 : Nat := 17577817561837401072
def w207 : Nat := 13902612052929675264
def w208 : Nat := 58265320192671744
def w209 : Nat := 71776995251257548
def w210 : Nat := 17361654726817545468
def w211 : Nat := 18374742559042843392
def w212 : Nat := 18379188984066604800
def w213 : Nat := 57646071807790284
def w214 : Nat := 18442505391958978800
def w215 : Nat := 14771737443262513392
def w216 : Nat := 14757394382794312704
def w217 : Nat := 3689348595698578176
def w218 : Nat := 71777149870080240
def w219 : Nat := 3472555895134682928
def w220 : Nat := 17361657973812822000
def w221 : Nat := 3530593616420352048
def w222 : Nat := 18445899584354713584
def w223 : Nat := 70932724939751664
def w224 : Nat := 17365810674613076172
def w225 : Nat := 67779377130163452
def w226 : Nat := 17362485906068730096
def w227 : Nat := 844424930328576
def w228 : Nat := 1080880403494997760
def w229 : Nat := 67835400683585520
def w230 : Nat := 225382703877372
def w231 : Nat := 18230514997409074380
def w232 : Nat := 14974412466062085324
def w233 : Nat := 18445899429735890892
def w234 : Nat := 14771750688941657340
def w235 : Nat := 3472331594762564400
def w236 : Nat := 13902823983795978432
def w237 : Nat := 3526371491768709168
def w238 : Nat := 18429010931129319372
def w239 : Nat := 17216698429492559872
def w240 : Nat := 18394107449893519172
def w241 : Nat := 13527405908887011328
def w242 : Nat := 14468034567615334600
def w243 : Nat := 9857404096456984780
def w244 : Nat := 57421771435671756
def w245 : Nat := 14757320200119158920
def w246 : Nat := 3689330050029789730
def w247 : Nat := 15987159432502824140
def w248 : Nat := 9838338564826909900
def w249 : Nat := 3746713415867891712
def w250 : Nat := 278159262022908
def w251 : Nat := 3377751260921868
def w252 : Nat := 57420895262343168
def w253 : Nat := 17578393774649966592
def w254 : Nat := 18446742978492890880
def w255 : Nat := 6148895926524396612
def w256 : Nat := 12297904441321516782
def w257 : Nat := 1229764173535182848
def w258 : Nat := 17578658688232845552
def w259 : Nat := 922126094231669964
def w260 : Nat := 13892690936171643084
def w261 : Nat := 6148909172203540560
def w262 : Nat := 14757382013288497344
def w263 : Nat := 3689345503322124336
def w264 : Nat := 12297917687000660730
def w265 : Nat := 14757448241684217084
def w266 : Nat := 14757170958595522764
def w267 : Nat := 18374967890207113200
def w268 : Nat := 17361377598347673840
def w269 : Nat := 14699974363705298124
def w270 : Nat := 13889326430589865164
def w271 : Nat := 18446650250148948650
def w272 : Nat := 18446727516610621680
def w273 : Nat := 18446744069414584320

def s0_T : Nat := 6365935209750747224
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,64]
def s0_QM : List Nat := [1,2,4,32,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s1_d_2 : List (List Nat) := [[w4,w9,w3],[w0,w8,w1],[w0,w10,w8],[w0,w11,w3],[w12,w8,w3],[w2,w8,w3],[w13,w0,w3],[w14,w15,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 8 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w0,w8,w3],[w0,w8,w9,w3],[w5,w0,w8,w3],[w16,w0,w8,w3],[w0,w8,w3,w17],[w14,w0,w8,w3],[w18,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 8) (nx := s1_x_2) (decHints s1_P 10 [581519483136]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 12 [451118976617130256]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,128]
def s2_QM : List Nat := [1,2,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_1 : List (List Nat) := [[w19,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w8,w3],[w20,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8970181431921507452
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,64]
def s3_QM : List Nat := [1,2,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_1 : List (List Nat) := [[w21,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w4,w8,w3],[w20,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 6034915586180404160
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[6,7,9,12,14],[1,2,4,11,13,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [64,128,512,4096,16384]
def s4_QM : List Nat := [2,4,16,2048,8192,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 5 6 64 17043521 1073741823 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w0,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [45024]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 15625477333024561368
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [2,4,32]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 17795682518166861558
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16,128]
def s6_QM : List Nat := [1,8]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 4 2 4 85 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3]]
def s6_d_1 : List (List Nat) := [[w14,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w3,w6],[w14,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 13714796036429758036
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,4,[3,2,0],true) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (18374966859414961920,4,[1,2,0],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,4,[3,2,0],true),(6148914691236517205,4,[3,1,2],false),(3689348814741910323,3,[0,3,2],false),(1085102592571150095,3,[0,3,1],false),(18374966859414961920,4,[1,2,0],false),(17361641481138401520,4,[3,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(1,[]),(2,[]),(3,[]),(0,[(1,1,2)]),(4,[]),(0,[(2,0,1)]),(0,[]),(5,[]),(4,[(1,1,2)]),(5,[(2,1,2)]),(4,[(2,0,2)]),(1,[(0,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[2,4,6,9,10,11,12,13,15],[0,1,3,5,8,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,16,64,512,1024,2048,4096,8192,32768]
def s7_QM : List Nat := [1,2,8,32,256,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 13 13 63 9 6 64 285942833483841 18014398509481983 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,7,8,2,5,3,13,15,10,4,14,9,11,16,17,18],[19,20,0,6,22,25,12,21,24]]
def s7_d_3 : List (List Nat) := [[w20,w3,w23,w22],[w0,w8,w24,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [123]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w25,w8,w17,w22],[w0,w26,w8,w3,w22],[w20,w0,w10,w3,w22],[w20,w0,w27,w3,w22],[w20,w0,w28,w3,w22],[w0,w8,w29,w3,w22],[w30,w0,w8,w3,w22],[w0,w8,w31,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 15 [1185444277023748192]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 8 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w8,w17,w22],[w20,w0,w8,w3,w22],[w20,w0,w3,w22],[w32,w0,w8,w3,w22],[w0,w33,w8,w3,w22],[w0,w25,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 8) (nx := s7_x_4) (decHints s7_P 116 [10426033377896310240,11188125795245626338,85903955256676608,13249637596188082945,369949452687383427,1320171724259460174,481905024716522257,1522833795280757523,21041937]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 6 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w0,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 6) (nx := s7_x_5) (decHints s7_P 28 [916113509297707792,15786265344839723780,578]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 8391460049216894068
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16,32,64]
def s8_QM : List Nat := [1,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 4 2 4 85 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 1446803456761533460
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16]
def s9_QM : List Nat := [1,8,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 2 4 16 17 255 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w9,w17],[w20,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w8,w17],[w20,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12306]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6274735925705856788
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,4,8,9,14],[0,1,3,5,6,11,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,16,256,512,16384]
def s10_QM : List Nat := [1,2,8,32,64,2048,8192,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 255 5 8 256 4311810305 1099511627775 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,2,4]]
def s10_d_3 : List (List Nat) := [[w34,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w8,w3,w6,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 3 [320]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 1) (nx := s10_x_4) (decHints s10_P 14 [158243990122273248]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 1231753293149507864
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,4,8,12],[0,1,2,7,11,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,256,4096]
def s11_QM : List Nat := [1,2,4,128,2048,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 4 7 128 2113665 268435455 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w0,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [49120]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 6300632018706257776
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,11,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,256,512,1024,4096]
def s12_QM : List Nat := [1,4,128,2048,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 7 5 32 1108378657 34359738367 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 4997925968889525040
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (5787213827046133840,4,[4,3,1],true) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (723401728380766730,5,[1,4,3],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17294086455919964160,4,[0,1,4],true) := mkSlice (w := 12) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (47851476196393130,5,[1,4,2],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (6124988953138320640,4,[4,2,1],true) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (18446462603027742720,6,[0,2,3,1],false) := mkSlice (w := 16) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (12297829382473034410,6,[1,4,2,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (6148820867675914240,4,[2,3,1],false) := mkSlice (w := 16) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (3689348814741910323,5,[4,0,2,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_17 : SliceProp true s13_R s13_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_18 : SliceProp true s13_R s13_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_19 : SliceProp true s13_R s13_T (67555025218437360,3,[4,0,1],true) := mkSlice (w := 4) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(5787213827046133840,4,[4,3,1],true),(723401728380766730,5,[1,4,3],false),(17294086455919964160,4,[0,1,4],true),(1229782938247303441,4,[4,2,3],false),(1085102592571150095,6,[0,1,4,3],false),(47851476196393130,5,[1,4,2],false),(6148914691236517205,7,[1,2,3,4],false),(6124988953138320640,4,[4,2,1],true),(71777214294589695,6,[0,1,4,2],false),(18446462603027742720,6,[0,2,3,1],false),(12297829382473034410,6,[1,4,2,3],false),(71776119077928960,3,[0,2,1],false),(6148820867675914240,4,[2,3,1],false),(3689292520605548544,4,[0,2,3],false),(3689348814741910323,5,[4,0,2,3],false),(1085086035472220160,3,[0,3,1],false),(1080880403494997760,3,[4,0,1],true),(361700864190383365,3,[1,4,3],false),(23925738098196565,3,[1,4,2],false),(67555025218437360,3,[4,0,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_19
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(1,[]),(2,[(0,0,2)]),(3,[]),(1,[(0,1,2),(3,3,0)]),(4,[(3,0,2)]),(2,[(3,0,2)]),(5,[(0,1,2),(3,3,0)]),(3,[(0,0,2)]),(6,[]),(1,[(0,0,1),(1,0,1)]),(0,[]),(7,[]),(8,[(0,0,2),(0,1,2)]),(7,[(2,1,2)]),(7,[(0,0,1)]),(9,[]),(5,[]),(4,[(0,0,2),(0,1,2)]),(0,[(1,1,2)]),(10,[]),(11,[]),(9,[(1,1,2),(2,4,0)]),(10,[(2,0,1)]),(1,[(2,0,2)]),(1,[(1,0,2)]),(12,[(1,1,2)]),(1,[(1,0,2),(0,3,1)]),(13,[]),(12,[]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(0,0,2),(3,3,1)]),(12,[(2,1,2)]),(5,[(3,0,2)]),(14,[(0,0,1)]),(8,[(3,0,2)]),(15,[]),(5,[(1,0,2),(0,3,1)]),(12,[(2,0,2)]),(2,[]),(1,[(2,1,2)]),(4,[(0,2,3),(1,4,1)]),(8,[(0,1,3)]),(16,[]),(1,[(0,0,1)]),(5,[(2,0,1),(3,3,2)]),(8,[(0,2,3),(1,4,1)]),(1,[(3,0,1)]),(1,[(3,0,1),(3,3,2)]),(5,[(1,0,2)]),(17,[]),(6,[(0,1,3),(1,4,0)]),(10,[(3,0,1)]),(3,[(0,0,1)]),(5,[(3,0,1)]),(6,[(3,0,2),(3,4,3)]),(18,[]),(5,[(0,0,1)]),(6,[(0,0,3),(0,1,3)]),(5,[(1,0,1)]),(1,[(1,0,1)]),(5,[(2,0,1)]),(1,[(2,0,1)]),(10,[(1,0,1)]),(13,[(1,0,1)]),(6,[(0,0,3)]),(6,[(0,1,2),(1,4,0)]),(9,[(1,1,2)]),(6,[(3,0,3)]),(1,[(0,0,2)]),(5,[(0,1,2)]),(5,[(2,1,2)]),(19,[]),(1,[(2,0,1),(3,3,2)]),(5,[(0,0,2)]),(1,[(0,1,2),(1,3,0)]),(6,[(1,0,2)]),(6,[(3,0,1)]),(6,[(1,0,3)]),(6,[(0,1,3)]),(13,[(3,0,1)]),(6,[(0,1,2)]),(6,[(3,0,2)]),(6,[(1,0,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[2]],[4,5,8,9,12,13,18,19,20,22,24,26,30],[0,1,2,3,6,7,10,11,14,15,16,17,21,23,25,27,28,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,256,512,4096,8192,262144,524288,1048576,4194304,16777216,67108864,1073741824]
def s13_QM : List Nat := [1,2,4,8,64,128,1024,2048,16384,32768,65536,131072,2097152,8388608,33554432,134217728,268435456,536870912,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 85 85 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[11,1,16,3,17,28,12,5,20,36,9,35,21,2,37,40],[45,68,66,48,30,31,29,34,15,53,14,25,22,50,41,54],[55,71,58,69,187,27,6,42,44,70,64,73,23,172,79,89],[51,85,87,90,18,24,116,60,61,188,38,113,141,178,59,306],[86,95,108,111,112,126,127,142,144,145,160,94,103,107,110,114],[115,117,119,121,128,129,130,140,143,149,152,198,254,91,88,93],[96,97,98,101,102,173,105,120,123,124,125,138,148,151,52,63],[228,230,249,78,0,92,4,104,106,118,133,136,153,154,62,192],[218,253,256,299,302,353,381,423,166,99,170,109,122,46,139,146],[150,226,72,162,163,164,183,185,186,189,190,193,201,214,209,255],[261,268,269,271,275,300,301,323,328,332,352,361,362,384,80,13],[159,32,100,175,43,176,132,134,135,47,147,180,165,182,184,191],[194,205,206,204,210,211,216,231,257,258,259,265,267,272,274,279],[281,298,303,304,309,310,311,313,314,322,324,337,342,347,348,349],[351,355,360,363,367,370,372,380,383,393,394,396,410,420,156,157],[19,174,137,181,67,158,161,195,196,200,202,197,208,212,213,225],[227,235,236,238,241,217,246,260,262,264,273]]
def s13_d_3 : List (List Nat) := [[w35,w36,w37,w38],[w18,w0,w39,w40],[w18,w41,w22,w42],[w0,w43,w38,w44],[w0,w45,w46,w47],[w48,w49,w41,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 6 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w35,w8,w36,w50,w38],[w35,w36,w3,w37,w22],[w18,w35,w51,w38,w47],[w52,w53,w8,w50,w22],[w48,w35,w53,w50,w22],[w35,w8,w54,w38,w47],[w35,w8,w54,w38],[w35,w55,w3,w54,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 10 [12761300923786947949,9695714]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w56,w35,w3,w54,w22],[w57,w53,w3,w22,w42],[w58,w48,w49,w57,w3],[w59,w60,w8,w3,w22],[w0,w36,w6,w38,w44],[w18,w0,w61,w38,w44],[w18,w0,w39,w38,w47],[w18,w0,w62,w46,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 3 [84883775]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w63,w18,w0,w62,w40],[w64,w0,w8,w22,w40],[w0,w8,w3,w39,w40],[w0,w8,w65,w51,w38],[w0,w36,w37,w38,w47],[w18,w66,w0,w53,w40],[w18,w41,w8,w22,w40],[w18,w67,w51,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 6 [9029992403201750287]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w18,w67,w22,w42,w47],[w18,w68,w22,w42,w47],[w69,w0,w8,w28,w38],[w69,w70,w8,w3,w22],[w0,w53,w71,w38,w44],[w72,w67,w8,w28,w47],[w48,w67,w53,w28,w47],[w48,w0,w53,w28,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 4 [11674533757]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_4 : List (List Nat) := [[w48,w0,w73,w3,w22],[w48,w0,w53,w50,w74],[w75,w53,w3,w22,w42],[w76,w0,w8,w3,w22],[w0,w8,w54,w38,w44],[w77,w8,w3,w54,w22],[w41,w8,w28,w38,w44],[w78,w8,w28,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_4 : LevelN true s13_T 4 s13_d_4_4 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 2 [9697599]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_5 : List (List Nat) := [[w0,w45,w38,w47,w44],[w41,w8,w3,w22,w79],[w0,w8,w71,w46,w47],[w67,w8,w28,w46,w47],[w80,w0,w8,w46,w47],[w81,w8,w28,w46,w47],[w82,w0,w8,w46,w47],[w83,w8,w28,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_5 : LevelN true s13_T 4 s13_d_4_5 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 4 [20750447407]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_6 : List (List Nat) := [[w63,w0,w45,w38,w47],[w83,w8,w3,w22,w40],[w75,w8,w3,w22,w84],[w85,w8,w3,w22,w40],[w86,w8,w3,w22,w40],[w49,w0,w8,w54,w38],[w80,w0,w87,w8,w47],[w49,w41,w8,w28,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_6 : LevelN true s13_T 4 s13_d_4_6 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 3 [579405]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_7 : List (List Nat) := [[w48,w49,w67,w28,w47],[w88,w41,w8,w3,w22],[w41,w87,w8,w3,w22],[w48,w49,w41,w3,w22],[w48,w41,w8,w28,w47],[w0,w8,w43,w38,w47],[w0,w8,w89,w38,w47],[w41,w8,w50,w74,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_7 : LevelN true s13_T 4 s13_d_4_7 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 8 [3671191868572273963]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_8 : List (List Nat) := [[w41,w8,w3,w22,w42],[w48,w67,w3,w51,w47],[w0,w8,w90,w3,w22],[w0,w91,w37,w38,w47],[w92,w8,w3,w22,w47],[w93,w0,w3,w22,w47],[w94,w0,w8,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_8 : LevelN true s13_T 4 s13_d_4_8 := levelStep_fast (nl := 6) (nx := s13_x_3) (decHints s13_P 4 [1971285633806205]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := (((s13_d_4_0 ++ s13_d_4_1) ++ (s13_d_4_2 ++ s13_d_4_3)) ++ ((s13_d_4_4 ++ s13_d_4_5) ++ (s13_d_4_6 ++ (s13_d_4_7 ++ s13_d_4_8))))
set_option maxRecDepth 16384 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append (LevelN_append s13_l_4_0 s13_l_4_1) (LevelN_append s13_l_4_2 s13_l_4_3)) (LevelN_append (LevelN_append s13_l_4_4 s13_l_4_5) (LevelN_append s13_l_4_6 (LevelN_append s13_l_4_7 s13_l_4_8))))
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 71 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w0,w8,w95,w3,w22,w44],[w49,w0,w8,w95,w3,w22],[w0,w53,w3,w96,w22,w47],[w0,w53,w3,w97,w96,w22],[w49,w0,w3,w96,w22,w47],[w0,w8,w98,w3,w22,w44],[w49,w0,w8,w98,w3,w22],[w18,w35,w8,w3,w22,w61]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 9 [17771391050333028575,64327]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w35,w8,w3,w99,w62,w47],[w100,w35,w8,w65,w22,w47],[w100,w35,w8,w65,w22],[w35,w8,w50,w3,w22,w61],[w35,w8,w3,w65,w37,w22],[w35,w8,w101,w3,w22,w61],[w102,w35,w8,w3,w22,w61],[w103,w35,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 15 [5185572833327124960,575141595]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w35,w8,w36,w3,w38,w47],[w35,w8,w36,w50,w3,w22],[w18,w66,w35,w8,w38,w47],[w18,w35,w8,w74,w38,w47],[w18,w35,w8,w22,w40,w47],[w35,w8,w3,w104,w22,w47],[w18,w35,w3,w22,w51,w47],[w35,w53,w8,w28,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 17 [15257935051326813905,2763259506324535]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w52,w53,w8,w3,w22,w47],[w72,w35,w8,w3,w22,w47],[w48,w35,w53,w3,w22,w47],[w35,w53,w8,w50,w22,w38],[w35,w53,w8,w3,w22,w40],[w35,w8,w105,w3,w22,w47],[w35,w53,w8,w3,w99,w22],[w49,w35,w8,w28,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 12 [15002333749911745327,722733524]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w88,w35,w8,w3,w22,w47],[w49,w52,w8,w3,w22,w47],[w48,w49,w35,w3,w22,w47],[w106,w35,w8,w3,w22,w47],[w35,w8,w71,w38,w47],[w35,w8,w3,w54,w22,w47],[w35,w8,w3,w54,w22],[w107,w35,w8,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 41 [12877408902483132194,3108320277469140754,9195655835408108843,1020939503002264308,47465582242577]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w52,w8,w50,w22,w47],[w35,w8,w108,w3,w22,w47],[w48,w35,w8,w50,w22,w47],[w35,w8,w3,w51,w38,w47],[w35,w8,w3,w22,w42,w47],[w35,w8,w109,w3,w22,w47],[w58,w35,w8,w110,w3,w47],[w60,w8,w3,w62,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 28 [1717241113435292463,14682643902097268134,1865931290625088]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w57,w8,w3,w61,w38,w47],[w57,w8,w3,w62,w40,w47],[w57,w8,w3,w22,w111,w47],[w57,w8,w3,w22,w111],[w57,w8,w3,w112,w22,w47],[w72,w57,w8,w3,w22,w47],[w48,w57,w53,w3,w22,w47],[w57,w53,w8,w3,w22,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 15 [12249975956854935775,127008]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w88,w57,w8,w3,w22,w47],[w48,w49,w57,w3,w22,w47],[w58,w49,w57,w8,w3,w38],[w113,w49,w57,w8,w3,w22],[w49,w57,w8,w3,w114,w22],[w60,w115,w8,w3,w22,w47],[w48,w60,w8,w3,w22,w47],[w60,w8,w3,w22,w40,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 28 [1243897361580676338,9987682432529398708,104864432]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w59,w57,w8,w3,w22,w38],[w57,w8,w108,w3,w22,w47],[w58,w48,w57,w8,w3,w47],[w57,w8,w91,w3,w38,w47],[w57,w8,w3,w22,w42,w47],[w57,w8,w116,w3,w22,w47],[w117,w57,w8,w3,w22,w47],[w118,w119,w0,w8,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 12 [1006008224783201919,8380726290]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w119,w0,w120,w8,w3,w47],[w0,w36,w3,w6,w22,w44],[w0,w8,w36,w6,w38,w47],[w18,w0,w62,w38,w47,w44],[w18,w0,w3,w22,w61,w44],[w18,w0,w3,w22,w39,w47],[w63,w18,w0,w62,w38,w47],[w18,w0,w8,w61,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 20 [13303878607969629743,16500713440016805682,3444123058224183167,7]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_10 : List (List Nat) := [[w18,w0,w8,w62,w40,w47],[w121,w66,w0,w8,w50,w47],[w0,w8,w3,w122,w62,w47],[w0,w8,w3,w22,w123,w47],[w64,w0,w8,w22,w38,w47],[w0,w53,w8,w3,w62,w40],[w124,w0,w8,w3,w22,w47],[w48,w0,w53,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_10 : LevelN true s13_T 5 s13_d_5_10 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 12 [17955632922426011827,674]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_11 : List (List Nat) := [[w0,w53,w8,w3,w22,w111],[w0,w8,w3,w61,w38,w44],[w0,w8,w3,w62,w79,w47],[w100,w0,w8,w65,w22,w44],[w0,w8,w3,w22,w111,w44],[w0,w8,w3,w22,w42,w47],[w125,w0,w8,w3,w22,w61],[w0,w8,w3,w39,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_11 : LevelN true s13_T 5 s13_d_5_11 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 15 [17512434892702249718,300988388]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_12 : List (List Nat) := [[w0,w8,w3,w62,w46,w47],[w63,w0,w8,w3,w62,w40],[w0,w8,w3,w22,w126,w47],[w63,w0,w8,w3,w22,w111],[w49,w0,w8,w3,w61,w38],[w100,w49,w0,w8,w65,w22],[w88,w0,w8,w3,w22,w47],[w48,w49,w0,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_12 : LevelN true s13_T 5 s13_d_5_12 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 21 [9435356964050401267,12465236716678029962,37]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_13 : List (List Nat) := [[w49,w0,w8,w3,w22,w111],[w49,w0,w3,w65,w37,w22],[w0,w8,w37,w62,w38,w47],[w0,w8,w50,w61,w38,w47],[w0,w8,w50,w61,w38],[w0,w8,w101,w61,w38,w47],[w75,w8,w3,w62,w40,w47],[w0,w8,w50,w74,w127,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_13 : LevelN true s13_T 5 s13_d_5_13 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 20 [15842391138188097978,13672289436580890751,9778]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_14 : List (List Nat) := [[w103,w0,w8,w50,w22,w47],[w0,w8,w108,w3,w22,w47],[w128,w8,w3,w22,w111,w47],[w128,w8,w3,w22,w111],[w0,w8,w3,w22,w111,w42],[w88,w0,w8,w3,w22,w111],[w0,w8,w3,w65,w22,w51],[w0,w8,w36,w3,w129,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_14 : LevelN true s13_T 5 s13_d_5_14 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 5 [52607852042]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_15 : List (List Nat) := [[w18,w0,w8,w130,w22,w47],[w0,w53,w8,w3,w130,w22],[w0,w8,w3,w131,w22,w47],[w63,w0,w8,w3,w130,w22],[w0,w8,w3,w129,w51,w47],[w18,w0,w8,w36,w38,w47],[w0,w8,w36,w3,w38,w44],[w49,w0,w8,w36,w3,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_15 : LevelN true s13_T 5 s13_d_5_15 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 5 [103773952]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_16 : List (List Nat) := [[w0,w132,w36,w3,w22,w47],[w0,w8,w36,w3,w133,w47],[w67,w8,w36,w3,w38,w47],[w0,w8,w134,w3,w38,w47],[w135,w0,w8,w22,w38,w47],[w0,w8,w36,w50,w38,w47],[w58,w0,w8,w136,w38,w47],[w0,w8,w36,w3,w40,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_16 : LevelN true s13_T 5 s13_d_5_16 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 11 [15501635758940282647,7844598]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_17 : List (List Nat) := [[w137,w0,w8,w36,w3,w38],[w0,w36,w3,w37,w22,w47],[w18,w66,w0,w53,w38,w47],[w18,w66,w49,w0,w38,w47],[w18,w66,w67,w8,w38,w47],[w18,w66,w0,w8,w40,w47],[w113,w18,w66,w0,w8,w47],[w18,w0,w53,w8,w22,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_17 : LevelN true s13_T 5 s13_d_5_17 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 14 [15272802546548405519,954600341003041555]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_18 : List (List Nat) := [[w18,w0,w8,w22,w79,w47],[w18,w0,w8,w22,w46,w47],[w63,w18,w0,w8,w22,w40],[w48,w0,w8,w138,w3,w47],[w18,w41,w8,w22,w38,w47],[w18,w48,w67,w8,w22,w47],[w18,w67,w8,w74,w38,w47],[w18,w67,w8,w22,w40,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_18 : LevelN true s13_T 5 s13_d_5_18 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 21 [13272103235520246195,4156947860285232068,104599422824955]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_19 : List (List Nat) := [[w18,w0,w8,w51,w38,w47],[w18,w0,w51,w38,w47],[w18,w0,w8,w91,w38,w47],[w18,w0,w22,w38,w42,w47],[w139,w18,w0,w22,w38,w47],[w18,w68,w8,w22,w40,w47],[w18,w0,w22,w40,w42,w47],[w139,w18,w0,w22,w40,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_19 : LevelN true s13_T 5 s13_d_5_19 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 24 [18050370784677434439,6889600520881556336,3599254758008796144,2879]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_20 : List (List Nat) := [[w58,w0,w8,w3,w104,w47],[w58,w66,w0,w3,w37,w47],[w140,w66,w0,w3,w37,w47],[w0,w53,w8,w3,w141,w40],[w72,w0,w8,w3,w22,w47],[w142,w0,w8,w143,w22,w47],[w142,w144,w0,w8,w38,w47],[w142,w0,w53,w8,w22,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_20 : LevelN true s13_T 5 s13_d_5_20 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 2 [55]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_21 : List (List Nat) := [[w49,w0,w53,w8,w28,w38],[w88,w0,w53,w8,w3,w22],[w49,w70,w53,w8,w3,w22],[w48,w49,w0,w53,w3,w22],[w69,w0,w8,w28,w3,w22],[w69,w0,w8,w3,w22,w38],[w100,w69,w0,w8,w3,w22],[w0,w53,w3,w71,w22,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_21 : LevelN true s13_T 5 s13_d_5_21 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 8 [69822909459265543]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_22 : List (List Nat) := [[w0,w53,w8,w28,w38,w44],[w70,w53,w8,w3,w22,w44],[w48,w0,w53,w3,w22,w44],[w0,w53,w8,w3,w22,w79],[w0,w53,w8,w145,w38,w47],[w0,w53,w8,w71,w38,w47],[w107,w0,w53,w8,w38,w47],[w67,w53,w8,w28,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_22 : LevelN true s13_T 5 s13_d_5_22 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 15 [8074702863655303183,5905379101268187947]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_23 : List (List Nat) := [[w0,w146,w8,w28,w38,w47],[w72,w0,w8,w28,w38,w47],[w0,w115,w53,w28,w38,w47],[w48,w0,w53,w28,w38,w47],[w80,w0,w53,w8,w38,w47],[w0,w53,w8,w28,w40,w38],[w137,w0,w53,w8,w28,w38],[w72,w67,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_23 : LevelN true s13_T 5 s13_d_5_23 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 19 [13051197541845792555,4696054855750241234,1055]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_24 : List (List Nat) := [[w48,w67,w53,w3,w22,w47],[w67,w53,w8,w3,w22,w40],[w70,w146,w8,w3,w22,w47],[w72,w70,w8,w3,w22,w47],[w70,w115,w53,w3,w22,w47],[w48,w70,w53,w3,w22,w47],[w70,w53,w8,w3,w22,w40],[w137,w70,w53,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_24 : LevelN true s13_T 5 s13_d_5_24 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 8 [335880032]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_25 : List (List Nat) := [[w147,w53,w8,w3,w22,w47],[w72,w0,w8,w50,w22,w47],[w58,w72,w0,w8,w3,w47],[w0,w115,w53,w3,w22,w40],[w48,w0,w53,w3,w22,w40],[w137,w48,w0,w53,w3,w22],[w48,w0,w3,w22,w126,w47],[w0,w53,w3,w22,w126,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_25 : LevelN true s13_T 5 s13_d_5_25 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 7 [198182400]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_26 : List (List Nat) := [[w88,w48,w0,w53,w3,w22],[w148,w48,w0,w53,w3,w22],[w48,w0,w53,w50,w22,w47],[w58,w48,w0,w53,w3,w47],[w0,w53,w3,w51,w38,w47],[w0,w53,w8,w50,w74,w38],[w0,w53,w91,w3,w38,w47],[w0,w53,w3,w22,w42,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_26 : LevelN true s13_T 5 s13_d_5_26 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 10 [18284575790530912752,2042851]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_27 : List (List Nat) := [[w68,w53,w8,w3,w22,w40],[w75,w53,w8,w3,w22,w40],[w0,w53,w8,w3,w22,w42],[w0,w53,w3,w22,w40,w42],[w139,w0,w53,w3,w22,w40],[w0,w53,w8,w3,w22,w40],[w0,w53,w116,w3,w22,w47],[w149,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_27 : LevelN true s13_T 5 s13_d_5_27 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 6 [7832996355840]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_28 : List (List Nat) := [[w0,w8,w71,w38,w47,w44],[w0,w8,w3,w54,w22,w44],[w67,w8,w28,w38,w47,w44],[w80,w0,w8,w38,w47,w44],[w0,w8,w28,w79,w38,w47],[w41,w8,w3,w22,w38,w44],[w78,w8,w3,w22,w38,w47],[w67,w8,w3,w22,w79,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_28 : LevelN true s13_T 5 s13_d_5_28 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 31 [1581528187866650047,17506250289803622431,1140240523740634155,2831838954490810]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_29 : List (List Nat) := [[w70,w8,w3,w22,w79,w47],[w0,w8,w108,w3,w22,w44],[w150,w8,w3,w22,w79,w47],[w151,w8,w3,w22,w79,w47],[w0,w8,w109,w3,w22,w44],[w0,w109,w152,w3,w22,w44],[w63,w49,w0,w8,w28,w38],[w63,w88,w0,w8,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_29 : LevelN true s13_T 5 s13_d_5_29 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 8 [14048996260661964712]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_30 : List (List Nat) := [[w63,w49,w70,w8,w3,w22],[w63,w0,w8,w71,w38,w47],[w0,w8,w28,w46,w38,w47],[w0,w8,w28,w46,w47],[w63,w67,w8,w28,w38,w47],[w63,w80,w0,w8,w38,w47],[w63,w0,w8,w28,w40,w38],[w67,w8,w3,w22,w46,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_30 : LevelN true s13_T 5 s13_d_5_30 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 47 [1202727962760124687,12853169925365561631,1995360380429251057,17415898600099752734,84403537392611511,1810317319629414896,4]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_31 : List (List Nat) := [[w70,w8,w3,w22,w46,w47],[w81,w8,w3,w22,w46,w47],[w153,w8,w3,w22,w46,w47],[w83,w8,w3,w22,w38,w47],[w63,w67,w8,w3,w22,w40],[w63,w70,w8,w3,w22,w40],[w0,w8,w3,w22,w40,w84],[w63,w68,w8,w3,w22,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_31 : LevelN true s13_T 5 s13_d_5_31 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 28 [6891416861352812456,14410318689435390994,1689192785903712]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_32 : List (List Nat) := [[w63,w75,w8,w3,w22,w40],[w63,w0,w8,w3,w22,w42],[w49,w0,w3,w51,w38,w47],[w154,w0,w8,w155,w22,w47],[w154,w156,w0,w8,w38,w47],[w49,w0,w91,w3,w22,w61],[w49,w0,w91,w3,w38,w47],[w49,w0,w116,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_32 : LevelN true s13_T 5 s13_d_5_32 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 11 [14879748861554198463,41660]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_33 : List (List Nat) := [[w49,w0,w8,w3,w54,w22],[w157,w49,w0,w8,w38,w47],[w49,w0,w8,w71,w38,w47],[w107,w49,w0,w8,w38,w47],[w88,w0,w8,w28,w38,w47],[w0,w87,w8,w28,w38,w47],[w49,w67,w8,w28,w38,w47],[w49,w0,w115,w28,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_33 : LevelN true s13_T 5 s13_d_5_33 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 23 [284490954045850618,12767950321396856619,3103257354055147378]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_34 : List (List Nat) := [[w48,w49,w0,w28,w38,w47],[w80,w49,w0,w8,w38,w47],[w49,w0,w3,w22,w42,w47],[w49,w0,w8,w108,w3,w22],[w88,w67,w8,w3,w22,w47],[w88,w70,w8,w3,w22,w47],[w88,w0,w3,w22,w42,w47],[w88,w0,w8,w108,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_34 : LevelN true s13_T 5 s13_d_5_34 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 12 [12264973988619416240,699407]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_35 : List (List Nat) := [[w67,w87,w8,w3,w22,w47],[w70,w87,w8,w3,w22,w47],[w49,w41,w8,w3,w22,w38],[w48,w49,w67,w3,w22,w47],[w49,w70,w115,w3,w22,w47],[w48,w49,w70,w3,w22,w47],[w49,w147,w8,w3,w22,w47],[w48,w49,w0,w3,w22,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_35 : LevelN true s13_T 5 s13_d_5_35 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 19 [18162756772811590943,18234899021436089297,1643233296]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_36 : List (List Nat) := [[w48,w49,w0,w108,w3,w22],[w48,w49,w0,w50,w22,w47],[w58,w48,w49,w0,w3,w47],[w49,w0,w8,w109,w3,w22],[w0,w8,w54,w38,w47],[w0,w8,w159,w38,w47],[w41,w8,w28,w38,w47],[w48,w67,w8,w28,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_36 : LevelN true s13_T 5 s13_d_5_36 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 80 [15654331207739903778,17632920157309313784,13020665961876832129,1953237649186689460,4356981173895503403,3450021458208625084,76574129045422589,13695215581013391792,12758506402250797748,1209]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_37 : List (List Nat) := [[w48,w0,w115,w8,w28,w47],[w59,w0,w8,w28,w38,w47],[w0,w8,w108,w28,w38,w47],[w48,w0,w8,w28,w40,w47],[w0,w8,w45,w38,w47],[w0,w8,w160,w38,w47],[w0,w8,w28,w38,w42,w47],[w139,w0,w8,w28,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_37 : LevelN true s13_T 5 s13_d_5_37 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 56 [1977843843675239607,18091734995021059248,18388192859756637198,13901962366169348083,15842303579900409843,17417437367219244048,179]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_38 : List (List Nat) := [[w0,w8,w161,w28,w38,w47],[w0,w162,w8,w28,w38,w47],[w48,w41,w8,w3,w22,w47],[w41,w8,w50,w22,w38,w47],[w41,w8,w3,w22,w40,w47],[w41,w8,w3,w22,w40],[w67,w8,w108,w3,w22,w47],[w48,w67,w8,w50,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_38 : LevelN true s13_T 5 s13_d_5_38 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 32 [6970376999121127211,12158333556667514127,13906586925795504298,10710538051393]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_39 : List (List Nat) := [[w67,w8,w3,w51,w38,w47],[w67,w8,w50,w74,w38,w47],[w67,w8,w3,w22,w42,w47],[w59,w70,w8,w3,w22,w47],[w70,w8,w108,w3,w22,w47],[w70,w8,w3,w22,w42,w47],[w139,w70,w8,w3,w22,w47],[w70,w8,w161,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_39 : LevelN true s13_T 5 s13_d_5_39 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 22 [2282657693172102927,9224364341813249534,481270906689]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_40 : List (List Nat) := [[w70,w162,w8,w3,w22,w47],[w59,w0,w8,w3,w22,w40],[w0,w8,w3,w163,w38,w47],[w0,w115,w3,w51,w38,w47],[w0,w115,w3,w22,w42,w47],[w0,w8,w108,w3,w22,w40],[w137,w0,w8,w108,w3,w22],[w48,w0,w3,w51,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_40 : LevelN true s13_T 5 s13_d_5_40 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 8 [24203249027868666]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_41 : List (List Nat) := [[w48,w0,w3,w22,w42,w47],[w139,w48,w0,w3,w22,w47],[w48,w0,w161,w3,w22,w47],[w48,w0,w162,w3,w22,w47],[w88,w0,w8,w3,w22,w158],[w148,w0,w8,w108,w3,w22],[w48,w0,w8,w50,w74,w47],[w58,w48,w0,w8,w50,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_41 : LevelN true s13_T 5 s13_d_5_41 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 6 [250629580913162]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_42 : List (List Nat) := [[w0,w8,w164,w51,w38,w47],[w140,w0,w8,w37,w38,w47],[w0,w8,w50,w51,w38,w47],[w58,w0,w8,w37,w38,w47],[w0,w8,w91,w50,w38,w47],[w68,w8,w3,w22,w42,w47],[w88,w68,w8,w3,w22,w47],[w75,w146,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_42 : LevelN true s13_T 5 s13_d_5_42 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 19 [17433925776075180409,1083325931820356855,6811980]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_43 : List (List Nat) := [[w75,w8,w3,w22,w42,w47],[w139,w75,w8,w3,w22,w47],[w88,w75,w8,w3,w22,w47],[w0,w146,w3,w22,w42,w47],[w165,w8,w3,w22,w42,w47],[w166,w8,w3,w22,w42,w47],[w139,w88,w0,w3,w22,w47],[w0,w8,w164,w22,w167,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_43 : LevelN true s13_T 5 s13_d_5_43 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 15 [1007468490404164083,7346021545040564080]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_44 : List (List Nat) := [[w0,w8,w3,w37,w22,w111],[w168,w169,w0,w8,w22,w47],[w0,w8,w3,w51,w133,w47],[w170,w0,w8,w3,w22,w47],[w0,w91,w3,w37,w22,w47],[w171,w0,w8,w50,w22,w47],[w172,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_44 : LevelN true s13_T 5 s13_d_5_44 := levelStep_fast (nl := 71) (nx := s13_x_4) (decHints s13_P 7 [51812111271519]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := (((((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ (s13_d_5_3 ++ s13_d_5_4))) ++ ((s13_d_5_5 ++ (s13_d_5_6 ++ s13_d_5_7)) ++ (s13_d_5_8 ++ (s13_d_5_9 ++ s13_d_5_10)))) ++ (((s13_d_5_11 ++ s13_d_5_12) ++ (s13_d_5_13 ++ (s13_d_5_14 ++ s13_d_5_15))) ++ ((s13_d_5_16 ++ (s13_d_5_17 ++ s13_d_5_18)) ++ (s13_d_5_19 ++ (s13_d_5_20 ++ s13_d_5_21))))) ++ ((((s13_d_5_22 ++ s13_d_5_23) ++ (s13_d_5_24 ++ (s13_d_5_25 ++ s13_d_5_26))) ++ ((s13_d_5_27 ++ (s13_d_5_28 ++ s13_d_5_29)) ++ (s13_d_5_30 ++ (s13_d_5_31 ++ s13_d_5_32)))) ++ (((s13_d_5_33 ++ (s13_d_5_34 ++ s13_d_5_35)) ++ (s13_d_5_36 ++ (s13_d_5_37 ++ s13_d_5_38))) ++ ((s13_d_5_39 ++ (s13_d_5_40 ++ s13_d_5_41)) ++ (s13_d_5_42 ++ (s13_d_5_43 ++ s13_d_5_44))))))
set_option maxRecDepth 16384 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 s13_l_5_1) (LevelN_append s13_l_5_2 (LevelN_append s13_l_5_3 s13_l_5_4))) (LevelN_append (LevelN_append s13_l_5_5 (LevelN_append s13_l_5_6 s13_l_5_7)) (LevelN_append s13_l_5_8 (LevelN_append s13_l_5_9 s13_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_11 s13_l_5_12) (LevelN_append s13_l_5_13 (LevelN_append s13_l_5_14 s13_l_5_15))) (LevelN_append (LevelN_append s13_l_5_16 (LevelN_append s13_l_5_17 s13_l_5_18)) (LevelN_append s13_l_5_19 (LevelN_append s13_l_5_20 s13_l_5_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_22 s13_l_5_23) (LevelN_append s13_l_5_24 (LevelN_append s13_l_5_25 s13_l_5_26))) (LevelN_append (LevelN_append s13_l_5_27 (LevelN_append s13_l_5_28 s13_l_5_29)) (LevelN_append s13_l_5_30 (LevelN_append s13_l_5_31 s13_l_5_32)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_33 (LevelN_append s13_l_5_34 s13_l_5_35)) (LevelN_append s13_l_5_36 (LevelN_append s13_l_5_37 s13_l_5_38))) (LevelN_append (LevelN_append s13_l_5_39 (LevelN_append s13_l_5_40 s13_l_5_41)) (LevelN_append s13_l_5_42 (LevelN_append s13_l_5_43 s13_l_5_44))))))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 359 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w173,w0,w8,w3,w22,w47],[w13,w0,w8,w3,w22,w47,w174],[w13,w0,w8,w175,w3,w22,w47],[w0,w8,w95,w3,w22,w47],[w13,w0,w8,w3,w22,w47,w44],[w13,w49,w0,w8,w3,w22,w47],[w176,w0,w8,w3,w22,w47],[w0,w53,w8,w3,w97,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 111 [13450665986661132426,5542626413403072888,2312657448844614732,2717976111778258269,10838317154969245736,12817004527038836959,16080140864445361852,12282028850055024049,6571655320668038807,16971827682036833148,4983677]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w0,w53,w8,w3,w97,w22],[w0,w8,w3,w177,w22,w47],[w0,w8,w3,w178,w22,w47],[w63,w0,w8,w3,w97,w22],[w173,w49,w0,w8,w3,w22,w47],[w49,w0,w8,w3,w97,w22,w47],[w0,w8,w3,w97,w96,w22,w47],[w0,w8,w3,w96,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 169 [5497942078787882888,5490720021733198848,12154012782951103564,5542668075360039864,2924641409382392396,3726914112428651394,17555772635235224349,9567935381875474228,5476382382704315528,5493067987035159628,12817021167977320268,9865997329622109693,9237994776649993995,18035932114794143228,16050762276559030835,15912100549525755077,36675484067128989]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w179,w0,w8,w3,w22,w180,w47],[w0,w8,w181,w3,w22,w47,w44],[w49,w0,w8,w181,w3,w22,w47],[w0,w8,w98,w3,w22,w47],[w0,w8,w182,w3,w22,w47],[w0,w183,w53,w8,w3,w22,w47],[w49,w0,w183,w8,w3,w22,w47],[w15,w0,w8,w3,w184,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 130 [2092798955155966824,10197134778800594699,2463248002966364802,17931126058738813578,6557251393676850978,15985071362172160618,9881626560567555693,1983414203768858658,12906167720109180427,12818989512550724273,7184194902005363235,6]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w185,w49,w0,w8,w3,w22,w47],[w35,w8,w3,w186,w47],[w187,w35,w8,w22,w47],[w18,w35,w8,w3,w22,w62,w47],[w100,w35,w8,w6,w22,w47],[w35,w8,w50,w6,w22,w47],[w35,w8,w3,w65,w22,w47],[w35,w8,w3,w65,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 175 [3678135099907322296,1256805437954789643,3509160838441931027,4662123631342413281,16442839099863666974,1559353914955928673,16162326083667036947,16168186678266107665,5497787984441770769,153158512301648641,5500233393025624224,7368416764281692965,11385862006316593156,11334543165616062472,1107326689589603148,12402335798282804998]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w35,w8,w50,w3,w22,w62,w47],[w35,w8,w36,w3,w22,w47],[w18,w66,w35,w8,w3,w22,w47],[w18,w35,w8,w22,w38,w47],[w58,w66,w35,w8,w3,w47],[w18,w35,w8,w3,w74,w22,w47],[w58,w18,w35,w8,w3,w22,w47],[w35,w53,w8,w28,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 127 [3391452120412676422,96091142596758053,6426434561126835216,1225294728380088644,3462355377332690448,1202655851428512560,811850846697145329,2468735950608800523,2157864416939209108,1592897950385840092,17482147688198391297,112]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w35,w53,w8,w3,w22,w38,w47],[w100,w35,w53,w8,w3,w22,w47],[w35,w53,w8,w50,w3,w22],[w49,w35,w8,w28,w3,w22,w47],[w49,w35,w8,w3,w22,w38,w47],[w100,w49,w35,w8,w3,w22,w47],[w35,w8,w3,w71,w22,w47],[w107,w35,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 130 [2236882414641110907,15122965464524845235,2157799352512413943,13989274521402413229,11334517926348455940,11353843489535303244,441181247135462065,17388887933374952272,11725856076766248221,2252610446317525439,12885626874908000536,12876267124831728162,17588545647890473488,71426530]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w35,w8,w28,w38,w47],[w52,w8,w3,w22,w47],[w48,w35,w8,w3,w22,w47],[w35,w8,w50,w22,w38,w47],[w35,w8,w3,w22,w40,w47],[w35,w8,w152,w3,w22,w47],[w35,w8,w3,w99,w22,w47],[w100,w188,w35,w8,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 227 [1662177911777595872,12805720686992654833,10295478280953863121,13961263428944297984,16096393877260395505,1459448441609282785,698234904124539156,2157418796942423648,2159228834111637102,1130668472095584638,13164320847023707833,624745298800804397,2236896062263717995,298406012927471802,1632174846322483488,18543518002060823,16073663531314229748,12803937442468506337,2315330829337740016,1153236244676740160,4628311879798415839,463124]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w35,w8,w3,w37,w22,w47],[w35,w8,w91,w3,w22,w47],[w57,w8,w3,w62,w38,w47],[w58,w57,w8,w3,w62,w47],[w57,w8,w3,w22,w127,w47],[w121,w57,w8,w3,w22,w47],[w57,w8,w3,w65,w6,w22,w47],[w57,w8,w3,w65,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 219 [16244822480608973631,2388399104319414097,27853267740270065,12877591676069094594,2469136158275491426,5440177118397078372,7455276208424537030,17794838370258259097,7071614326879307463,2791217304510417298,11169132734885398566,18266325399787061248,10914903311775826436,4255050507514631,9067723041538758,6280023392593140571,7566148314806296613,100466838]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := [[w189,w57,w8,w3,w22,w47],[w57,w8,w3,w190,w22,w47],[w57,w8,w3,w191,w22,w47],[w57,w53,w8,w3,w22,w38,w47],[w49,w57,w8,w3,w22,w38,w47],[w58,w49,w57,w8,w3,w22],[w60,w8,w3,w22,w38,w47],[w60,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelN true s13_T 6 s13_d_6_8 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 202 [17750487612672871080,13260897531877302541,387366010157080123,13510945873108235783,413208793441575395,10840370302633219593,2259517517510996739,13541004670103258924,17497037546009116917,17532991880805571024,13354740963590606816,16232605966392867675,17865784529022615682,89900541768974817,722512459829326011,4688737722877787067,13505752036570085364,766692]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := [[w57,w115,w8,w3,w22,w38,w47],[w48,w57,w8,w3,w22,w38,w47],[w48,w57,w8,w3,w22,w47],[w58,w57,w8,w3,w38,w47],[w57,w8,w3,w22,w40,w38,w47],[w57,w8,w3,w22,w40,w47],[w113,w57,w8,w3,w22,w47],[w57,w8,w91,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelN true s13_T 6 s13_d_6_9 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 193 [16282405709030907884,17868510331390406752,10880848130486239328,16165092661325691257,17230202335493748321,8603694919641612235,14288714552682115623,7753459090977678283,12327472239168857707,12153152160743788695,7838509369906888864,2965264246284424435,12294967747710230537,7711851424842201216,13317415365574377472,6611818731898008449,10532109910253458790,114463]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := [[w57,w8,w3,w114,w22,w47],[w18,w0,w8,w192,w22,w47],[w0,w8,w50,w192,w22,w47],[w0,w8,w3,w193,w22,w47],[w0,w8,w192,w62,w47],[w0,w8,w3,w194,w186,w47],[w119,w0,w8,w3,w62,w47],[w119,w0,w8,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelN true s13_T 6 s13_d_6_10 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 219 [14668469384403204104,8078155913509319099,12732524163057751842,816052162922228624,3483381699548754096,6149512507656832052,12151318106742664080,659028627126813960,682172541954987305,11038519547018849856,13054617978971828409,13066456757817387858,12349634525484354384,10570715311645208165,5433113122097218905,5425496119212008805,3508836509104886975,33342018859787]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_11 : List (List Nat) := [[w195,w0,w8,w3,w22,w47],[w0,w8,w3,w196,w22,w47],[w0,w33,w3,w22,w51,w47],[w0,w197,w8,w3,w22,w47],[w0,w8,w36,w3,w6,w22,w47],[w18,w0,w3,w22,w62,w47,w44],[w63,w18,w0,w3,w22,w62,w47],[w18,w0,w8,w62,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_11 : LevelN true s13_T 6 s13_d_6_11 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 179 [795790728763123850,12733139824762355831,6388537902081725232,5950823378300898078,4621266576846800585,6128653165912610132,6968573479688437708,2987947198647398582,3122431862592187282,1970309100309871295,13599674541360349919,12876997907391577266,206898380264667506,11172581831926821142,10808375201624689659,18093492678891190131]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_12 : List (List Nat) := [[w121,w66,w0,w8,w3,w47],[w18,w0,w8,w3,w74,w62,w47],[w18,w0,w8,w3,w22,w61,w47],[w64,w0,w8,w3,w6,w22,w47],[w64,w0,w8,w3,w22,w47],[w0,w53,w8,w3,w62,w38,w47],[w100,w0,w53,w8,w6,w22,w47],[w0,w53,w8,w3,w22,w127,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_12 : LevelN true s13_T 6 s13_d_6_12 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 98 [459602505690723014,7600402665940397152,1006409849382062905,13545906560492357514,9845064994482322015,7392389554603456298,17523700442393420409,3310359801602218509,828467766650145537,11741688662496869179,2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_13 : List (List Nat) := [[w121,w0,w53,w8,w3,w22,w47],[w0,w8,w3,w62,w38,w47,w44],[w100,w0,w8,w6,w22,w47,w44],[w0,w8,w3,w22,w127,w47,w44],[w121,w0,w8,w3,w22,w47,w44],[w0,w8,w3,w65,w6,w22,w44],[w0,w8,w3,w65,w22,w44],[w0,w8,w3,w198,w6,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_13 : LevelN true s13_T 6 s13_d_6_13 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 81 [13767299769788935179,3929379983619961027,3174970699969265879,2454217365485961228,48743553008286466,2666219326895226912,9174164447697231698,826234427782590474,523]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_14 : List (List Nat) := [[w0,w8,w3,w198,w22,w47],[w0,w8,w199,w22,w62,w47],[w63,w0,w8,w3,w62,w38,w47],[w63,w100,w0,w8,w6,w22,w47],[w63,w0,w8,w3,w22,w127,w47],[w63,w121,w0,w8,w3,w22,w47],[w49,w0,w8,w3,w62,w38,w47],[w100,w49,w0,w8,w6,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_14 : LevelN true s13_T 6 s13_d_6_14 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 122 [8246666010942933555,12732294287724654067,2348180071051767280,12732533022936740610,796135234340657969,10307661357019125003,2950055364675551072,198354932945917709,2562298853834121408,4263900388845298370,6656101117176916748,14020727]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_15 : List (List Nat) := [[w49,w0,w8,w3,w22,w127,w47],[w121,w49,w0,w8,w3,w22,w47],[w49,w0,w8,w3,w65,w6,w22],[w49,w0,w8,w3,w65,w22],[w0,w8,w50,w62,w38,w47],[w0,w8,w3,w61,w38,w47],[w0,w8,w3,w62,w40,w47],[w0,w8,w3,w99,w62,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_15 : LevelN true s13_T 6 s13_d_6_15 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 135 [6282064005686231708,5766108356943481014,16092194839886694914,868872645344882722,8636620876737987727,5754323976199015643,17574753729332840180,6875860188190952435,5741077719579725692,17525252064163923700,821556803237574347,16585397968064958219,13144196076070433859,1324609063662258]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_16 : List (List Nat) := [[w100,w0,w8,w65,w22,w47],[w0,w8,w50,w22,w127,w47],[w121,w0,w8,w50,w22,w47],[w0,w8,w50,w65,w6,w22,w47],[w0,w8,w50,w3,w74,w62,w47],[w48,w0,w8,w3,w22,w47],[w0,w8,w3,w22,w111,w47],[w0,w8,w3,w22,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_16 : LevelN true s13_T 6 s13_d_6_16 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 145 [139630672514931547,11085041483212588559,867418741942385920,2450536255848296448,5754384105575830903,7593637466503568829,759035602799436511,212278077711423856,14630434677238794672,4469959029613437094,11743630950100434303,16149959250262733023,1062570227564684834,13779028521717458462,31874575]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_17 : List (List Nat) := [[w0,w8,w3,w112,w22,w47],[w0,w8,w3,w65,w37,w22,w47],[w0,w8,w101,w3,w22,w61,w47],[w102,w0,w8,w3,w22,w61,w47],[w0,w8,w50,w3,w22,w61,w47],[w0,w8,w50,w3,w22,w61],[w200,w0,w8,w3,w22,w61],[w0,w8,w3,w65,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_17 : LevelN true s13_T 6 s13_d_6_17 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 137 [14347199303585401482,33327300623736869,14299756005959357999,17681227196318821127,8630775208296626148,2534953080815153264,6966055613993077676,12730791069742710880,7326324523380640452,12150723660611761510,802526214851206664,26968861581510064]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_18 : List (List Nat) := [[w0,w8,w201,w22,w62,w47],[w0,w8,w91,w3,w22,w47],[w0,w8,w3,w37,w22,w62,w47],[w103,w0,w8,w3,w22,w47],[w0,w8,w3,w202,w22,w47],[w18,w0,w8,w22,w203,w47],[w0,w8,w50,w190,w22,w47],[w0,w8,w3,w204,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_18 : LevelN true s13_T 6 s13_d_6_18 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 187 [1968551209253015259,5918544702129769691,6153653406248897162,12805583297718087687,5923042301313632505,5415309410328750218,12882405318639889408,3191658997743796452,2677151530033515052,648682529028901667,3328388482932604962,3683470265157726389,28716312252058448,824357780602367408,7381414839012500823,6279175]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_19 : List (List Nat) := [[w0,w8,w3,w205,w22,w47],[w18,w0,w8,w206,w22,w47],[w0,w53,w8,w3,w206,w22,w47],[w0,w8,w3,w206,w22,w47,w44],[w63,w0,w8,w3,w206,w22,w47],[w49,w0,w8,w3,w206,w22,w47],[w0,w8,w50,w206,w22,w47],[w0,w8,w3,w130,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_19 : LevelN true s13_T 6 s13_d_6_19 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 132 [2645114336365087370,153252575772871459,3687878245276647492,5461466184878239795,178159202067315120,4807876481317276084,2436327249683847936,17991956297385885851,43067568480289581,486541086331511415,2087294854400800399,650570142354]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_20 : List (List Nat) := [[w189,w0,w8,w36,w3,w22,w47],[w18,w0,w8,w36,w3,w22,w47],[w0,w8,w36,w3,w22,w44],[w49,w0,w8,w36,w3,w22],[w0,w207,w8,w36,w3,w22,w47],[w208,w0,w8,w136,w3,w22,w47],[w0,w8,w36,w3,w38,w47],[w0,w8,w36,w50,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_20 : LevelN true s13_T 6 s13_d_6_20 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 95 [10993008475775597650,13066538950382423815,3001971693246386001,14941867095052424537,12364381495474188371,9436304618133984182,8273016830308120164,16790595869211040539,16126561174838793457,8113057504928398800,22809833328]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_21 : List (List Nat) := [[w58,w0,w8,w136,w3,w22,w47],[w18,w66,w0,w53,w3,w22,w47],[w18,w66,w49,w0,w3,w22,w47],[w18,w66,w0,w8,w38,w47],[w58,w18,w66,w0,w8,w3,w47],[w18,w0,w53,w8,w22,w38,w47],[w18,w0,w8,w22,w38,w47,w44],[w209,w66,w0,w8,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_21 : LevelN true s13_T 6 s13_d_6_21 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 97 [3310950366221604726,16093030514595225488,11181482693755498720,18157125646503491967,12913173877710646475,16139506862471713273,1971721624999559120,3871709054910225654,17347813946036046843,1085420811593915219,10607490454419127487,6206570701874880953]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_22 : List (List Nat) := [[w18,w0,w8,w210,w22,w47],[w18,w0,w8,w3,w184,w47],[w18,w0,w8,w3,w211,w47],[w63,w18,w0,w8,w22,w38,w47],[w18,w49,w0,w8,w22,w38,w47],[w0,w8,w138,w3,w38,w47],[w18,w67,w8,w22,w38,w47],[w18,w0,w115,w8,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_22 : LevelN true s13_T 6 s13_d_6_22 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 176 [12876549657042551267,12901406335781118545,12910445980300628786,3689893204047540400,4851850123601424565,6429956715301780276,14641399960117130530,115420087774393651,10346443017919974395,5835481712619466876,8386938636726046195,8616644894283187383,1244329169989111705,2170228004068007440,16082412337224355312,16071042474066385632,18130224104853800736,176]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_23 : List (List Nat) := [[w18,w48,w0,w8,w22,w38,w47],[w18,w0,w8,w74,w38,w47],[w58,w18,w0,w8,w38,w47],[w18,w0,w8,w22,w40,w38,w47],[w18,w0,w8,w22,w40,w47],[w137,w18,w0,w8,w22,w38,w47],[w113,w18,w0,w8,w22,w47],[w18,w0,w8,w22,w212,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_23 : LevelN true s13_T 6 s13_d_6_23 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 152 [16072073557569411849,10914881386843192032,14920729228167708587,18211959719420230326,13257466159920040844,8645783245500674481,4394172017537231867,13816959823033127135,14920482937638150010,18121000349640555191,12912647923030470656,16072051783373665018,14480549785648542704,13186956213410855799,13195792392117140154,4251592331888901135,12683772603509246640,12948046513077310387,8193517290416]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_24 : List (List Nat) := [[w58,w66,w0,w8,w50,w3,w47],[w0,w8,w3,w104,w22,w47],[w18,w0,w8,w3,w22,w51,w47],[w18,w0,w3,w22,w51,w47],[w213,w18,w0,w3,w22,w47],[w18,w0,w8,w22,w214,w47],[w0,w8,w215,w3,w22,w47],[w18,w0,w216,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_24 : LevelN true s13_T 6 s13_d_6_24 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 172 [6615589484993911657,11232028021307181706,153288935736502119,6444784343728578412,13603497900127423989,14651386051479734684,14667375974257139659,3313750281161854155,12989281872615887829,6682415178653995184,3665836684254118981,53116009531519037,7085721914227257355,5445460607181522786,3613682063047873819,383861168961271091]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_25 : List (List Nat) := [[w18,w217,w0,w3,w22,w47],[w218,w66,w0,w8,w3,w47],[w219,w0,w8,w3,w22,w47],[w18,w0,w8,w220,w22,w47],[w221,w0,w8,w3,w22,w47],[w18,w0,w8,w91,w3,w22,w47],[w0,w53,w8,w3,w141,w38,w47],[w100,w0,w53,w8,w191,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_25 : LevelN true s13_T 6 s13_d_6_25 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 154 [13042514845726941728,3699177488978894771,2307647952493699254,2698219309429511522,14644424127695910178,1196398904914405,5779053068174932229,52504589293259531,8225666505806819504,1966713126415733289,1004427743519517486,818263200352089086,484001247455]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_26 : List (List Nat) := [[w0,w53,w8,w3,w22,w222,w47],[w223,w0,w53,w8,w3,w22,w47],[w0,w8,w50,w191,w22,w47],[w0,w53,w8,w3,w143,w22,w47],[w142,w144,w0,w8,w3,w22,w47],[w142,w0,w53,w8,w22,w38,w47],[w49,w0,w53,w8,w28,w3,w22],[w49,w0,w53,w8,w3,w22,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_26 : LevelN true s13_T 6 s13_d_6_26 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 68 [804507354417552251,8120189153457903451,17303633511402614871,17496686033730252557,17948583914402443896,15867783196729388813,17856506375761031391,8426433292535002980,1615]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_27 : List (List Nat) := [[w100,w49,w0,w53,w8,w3,w22],[w49,w0,w8,w3,w22,w38,w47],[w69,w0,w8,w3,w22],[w0,w53,w8,w28,w3,w22,w44],[w0,w53,w8,w3,w22,w38,w44],[w100,w0,w53,w8,w3,w22,w44],[w0,w53,w8,w3,w145,w22,w47],[w0,w53,w8,w3,w71,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_27 : LevelN true s13_T 6 s13_d_6_27 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 56 [17095298391887745143,12912020127328887691,3509160838441950768,10351011369211985295,16788802814310337789,10317411768770617099,721103486677196671]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_28 : List (List Nat) := [[w107,w0,w53,w8,w3,w22,w47],[w0,w53,w8,w28,w38,w47],[w67,w53,w8,w3,w22,w38,w47],[w70,w53,w8,w3,w22,w38,w47],[w70,w53,w8,w3,w22,w47],[w0,w146,w8,w3,w22,w38,w47],[w72,w0,w53,w8,w3,w22,w47],[w72,w0,w8,w3,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_28 : LevelN true s13_T 6 s13_d_6_28 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 119 [116841849854015243,13190862331358589185,12877113706218107317,7277256105174431605,17482840668421349259,6628442914942557014,3774304256706343327,7418855611511725872,5328990944928076255,13407743143165681408,12718319356089540085,7210264223674342901,8006305973049519942,535774395970658100,2157426091182191314,246419320594241]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_29 : List (List Nat) := [[w72,w0,w8,w3,w22,w47],[w0,w115,w53,w3,w22,w38,w47],[w48,w0,w53,w8,w3,w22,w47],[w48,w0,w53,w3,w22,w38,w47],[w48,w0,w53,w3,w22,w47],[w0,w53,w8,w50,w22,w38,w47],[w58,w0,w53,w8,w3,w38,w47],[w0,w53,w8,w3,w22,w40,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_29 : LevelN true s13_T 6 s13_d_6_29 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 103 [10914888861893175434,2157293705226035868,1287844972883795937,9723465522611593023,2157808042309067231,1287837207485697904,2157542938852197898,2440742219458666274,15190917713616677,9430381617892249446,8111255753268407807,17335164073665391835,13280943943183987229,2440934634045582117,1701021250297336,10026524345377247]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_30 : List (List Nat) := [[w0,w53,w8,w3,w22,w40,w47],[w0,w53,w8,w3,w22,w40],[w137,w0,w53,w8,w3,w22,w38],[w113,w0,w53,w8,w3,w22,w47],[w0,w53,w8,w105,w3,w22,w47],[w0,w8,w105,w3,w22,w47],[w0,w53,w8,w152,w3,w22,w47],[w0,w53,w8,w3,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_30 : LevelN true s13_T 6 s13_d_6_30 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 110 [7812250850630261627,7740293196348960779,1104190511118613359,3311949959733906928,1237910656763178806,11491492188856317247,16121550695723900408,10876793293057166353,3593603123082132315,8338238117131645107,12949862296416389770,10025676394671944563,8096200249452596827,6569920023990635414,9231]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_31 : List (List Nat) := [[w0,w53,w8,w3,w99,w22,w47],[w100,w188,w0,w53,w8,w22,w47],[w0,w53,w3,w37,w22,w47],[w0,w53,w8,w3,w22,w214,w47],[w0,w53,w8,w50,w3,w74,w22],[w0,w53,w91,w3,w22,w47],[w0,w53,w8,w3,w114,w22,w47],[w0,w8,w3,w71,w22,w47,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_31 : LevelN true s13_T 6 s13_d_6_31 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 75 [800396867280090399,4276015362294707981,12836860457748129781,16071940490503325111,7634744503957517361,17448447313221629269,11236963603691805572,3108172767202102513]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_32 : List (List Nat) := [[w0,w8,w28,w38,w47,w44],[w67,w8,w3,w22,w38,w47,w44],[w70,w8,w3,w22,w38,w47,w44],[w70,w8,w3,w22,w47,w44],[w48,w0,w8,w3,w22,w47,w44],[w0,w8,w3,w22,w79,w38,w47],[w0,w8,w3,w22,w79,w47],[w0,w8,w152,w3,w22,w47,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_32 : LevelN true s13_T 6 s13_d_6_32 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 157 [1946031942992337885,13073698591268868112,1982461184879145185,17632070515909834523,981534146532847817,3593700986242937311,16096993016848366348,584484720803056945,2083774769717582856,2157818079732826369,15492910049946410211,16123764011954801086,3593769670786284849,17777598906913826991,4818719616419193133,16626955143407005884,12781253156594592032,339893276948831731]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_33 : List (List Nat) := [[w0,w152,w3,w22,w47,w44],[w0,w8,w3,w224,w22,w47],[w63,w49,w0,w8,w28,w3,w22],[w63,w49,w0,w8,w3,w22,w38],[w63,w100,w49,w0,w8,w3,w22],[w63,w0,w8,w3,w71,w22,w47],[w63,w0,w8,w28,w38,w47],[w0,w8,w3,w22,w46,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_33 : LevelN true s13_T 6 s13_d_6_33 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 119 [8591584837597339195,4268117477394165307,15878726610411293322,2986492500270776859,3889419646683418514,13384451319947149791,1274628774443047794,12876274411551857425,1945556901822575284,12988129656744395231,2157701084206079473,2157701119362341732,17366367529707707300,1988185432659189734,146297]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_34 : List (List Nat) := [[w0,w8,w3,w22,w46,w47],[w63,w67,w8,w3,w22,w38,w47],[w63,w70,w8,w3,w22,w38,w47],[w63,w70,w8,w3,w22,w47],[w63,w48,w0,w8,w3,w22,w47],[w63,w0,w8,w3,w22,w40,w38],[w63,w0,w8,w3,w22,w40],[w225,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_34 : LevelN true s13_T 6 s13_d_6_34 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 187 [11821379753446077023,10322777607038574074,17924154976257403755,4281633521443525677,10561621868630863643,12949862300682775323,6989592247819962038,12651770177578283060,2157226164463143856,2054136561951568852,7905152665239552,14141802446783058368,13520051394129556449,6930934047546813705,3117017767626190592,7740280413357018731,5899492439688132198,10360809200263962100,12144794161591365106,2817883528640558859,4255182735338569787,4259062997654899982,59]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_35 : List (List Nat) := [[w63,w0,w8,w152,w3,w22,w47],[w63,w0,w152,w3,w22,w47],[w49,w0,w3,w37,w22,w47],[w49,w0,w8,w3,w155,w22,w47],[w154,w156,w0,w8,w3,w22,w47],[w154,w49,w0,w8,w22,w38,w47],[w189,w49,w0,w91,w3,w22,w47],[w49,w0,w91,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_35 : LevelN true s13_T 6 s13_d_6_35 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 90 [6565750368650353505,10248897955477304247,16566485122500876049,16079310132012068338,9193989199225423953,17835694870828363262,3665802463907190045,5899524565605096955,7373152053539264106,477940288697061]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_36 : List (List Nat) := [[w49,w0,w8,w3,w226,w22,w47],[w227,w49,w0,w8,w3,w22,w47],[w189,w49,w0,w8,w3,w22,w61],[w189,w49,w0,w8,w3,w38,w47],[w189,w228,w49,w0,w8,w3,w47],[w157,w49,w0,w8,w3,w22,w47],[w49,w0,w8,w3,w71,w22,w47],[w107,w49,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_36 : LevelN true s13_T 6 s13_d_6_36 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 50 [4247997930818355420,12652394922827972191,1987603377871083698,16089938387742565087,12847351019577966161,4344768275876722]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_37 : List (List Nat) := [[w49,w0,w8,w28,w38,w47],[w88,w49,w0,w8,w3,w22,w47],[w88,w0,w8,w3,w22,w38,w47],[w88,w0,w8,w3,w22,w47],[w0,w87,w8,w3,w22,w38,w47],[w49,w67,w8,w3,w22,w38,w47],[w49,w70,w8,w3,w22,w38,w47],[w49,w70,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_37 : LevelN true s13_T 6 s13_d_6_37 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 125 [16081078333795402000,2157235557887032913,10046115391009607462,16088579672864951229,17920311577670907233,17825774057498043933,1725018671496114042,11056917124731152975,7057193144042485655,16129112099196694799,82786601817054817,12676461000233353060,9179463499300069177,12616585814476713985,4683763136447154362,17542048225526477926,1946725325894]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_38 : List (List Nat) := [[w49,w0,w115,w3,w22,w38,w47],[w48,w49,w0,w8,w3,w22,w47],[w48,w49,w0,w3,w22,w38,w47],[w48,w49,w0,w3,w22,w47],[w49,w0,w8,w50,w22,w38,w47],[w58,w49,w0,w8,w3,w38,w47],[w49,w0,w8,w3,w22,w40,w47],[w113,w49,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_38 : LevelN true s13_T 6 s13_d_6_38 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 83 [7052616225027981408,218230496415590852,6205391491232034822,392339982816125472,16123158379265062496,2161115255406458481,18352976969859860343,4334911108558841629,260213849165092395,3474353251891285771,58814229681773579]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_39 : List (List Nat) := [[w106,w49,w0,w8,w3,w22,w47],[w106,w0,w8,w3,w22,w47],[w49,w0,w8,w152,w3,w22,w47],[w49,w0,w8,w3,w99,w22,w47],[w100,w188,w49,w0,w8,w22,w47],[w49,w0,w8,w3,w22,w214,w47],[w49,w0,w8,w3,w114,w22,w47],[w0,w8,w71,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_39 : LevelN true s13_T 6 s13_d_6_39 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 95 [1992994687927841209,3421852217994381083,12858821222035731916,6632563497327779624,11244002501693231899,16276279053699986688,13220068320120542392,11537646877322425524,13020669237585115551,5416589131758481634,47601848896299]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_40 : List (List Nat) := [[w0,w8,w3,w54,w22,w47],[w0,w8,w159,w3,w22,w47],[w107,w0,w8,w38,w47],[w67,w8,w28,w38,w47],[w0,w115,w8,w28,w38,w47],[w48,w0,w8,w28,w38,w47],[w80,w0,w8,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_40 : LevelN true s13_T 6 s13_d_6_40 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 244 [6583087214460897930,12733707266585227890,808778057025189829,13266349453123695289,10890391856976409009,12042046732832504098,12042046728482921243,5408307804364294955,16276839052713269111,1953183402156012721,194976064977813359,13194969528193257758,7420998898121001745,16213265076870577055,66478676353352882,13040030620794926263,13023972375448483568,9726454681902953650,76644670897414623,17819383952473299712,2165579526797848756,3119634770607213743,6205382626300874651,3115945755982540955,8607703467387117387,1333592478620273451,18226595586670202926,459894532938936799,30]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_41 : List (List Nat) := [[w0,w8,w28,w40,w38,w47],[w137,w0,w8,w28,w38,w47],[w41,w8,w3,w22,w38,w47],[w48,w67,w8,w3,w22,w47],[w67,w8,w50,w22,w38,w47],[w67,w8,w3,w22,w40,w47],[w70,w115,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_41 : LevelN true s13_T 6 s13_d_6_41 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 268 [5452451781027042016,17618608649364008875,13237238136933183652,12324862018438245242,122406547724380971,6349496787879924144,3119634563836534555,17416741053655643931,12804493166801263510,1424892334465614260,7629342959877206024,15706165021064057567,2157752773573478831,18351894695320248456,17296656700911845626,4707069837616197133,9358404962665895444,16203703001894833675,16091675865886170730,16069053480583954545,16107156984693023730,1206685780124833010,15845948210096903198,624621672462158768,3311971950422568704,1287756762872410933,7355526082730199798,4616190631667566592,5422579215834934340,13835068079496873119,8205375981752378990,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_42 : List (List Nat) := [[w48,w70,w8,w3,w22,w47],[w70,w8,w3,w22,w40,w47],[w137,w70,w8,w3,w22,w47],[w147,w8,w3,w22,w47],[w48,w0,w115,w8,w3,w22,w47],[w59,w0,w8,w3,w22,w38,w47],[w0,w115,w8,w50,w22,w38,w47],[w0,w115,w8,w3,w22,w40,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_42 : LevelN true s13_T 6 s13_d_6_42 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 171 [9169632393525493768,43628729266717121,14630430127974905440,12889490837352262534,10511165263940906090,4694191150777440243,2163980059375042625,2157721827279669276,13912010751394185561,2071970228251394113,2166759316835655708,1287781286756778468,2181397221372707277,555339159704374023,16280673040797441129,17234701180840341983,4525484250431724407,13385378739306279148,2157428257680072182,2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_43 : List (List Nat) := [[w0,w8,w108,w3,w22,w38,w47],[w48,w0,w8,w50,w22,w38,w47],[w48,w0,w8,w3,w22,w40,w47],[w137,w48,w0,w8,w3,w22,w47],[w88,w48,w0,w8,w3,w22,w47],[w48,w0,w8,w3,w22,w47,w158],[w148,w48,w0,w8,w3,w22,w47],[w48,w0,w8,w108,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_43 : LevelN true s13_T 6 s13_d_6_43 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 93 [834978034103321055,13339083477655961346,3476209024921874871,12856541551808676059,15644931202024732336,698760607985209823,2157395316486121163,16081429146279993337,16129956466195823505,2158668841379295649,12695008506189902362,1121923015056476937,7070073767089452699,16069638013097221618,1393]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_44 : List (List Nat) := [[w0,w8,w108,w3,w22,w47],[w48,w0,w8,w50,w22,w47],[w58,w48,w0,w8,w3,w47],[w0,w8,w3,w51,w38,w47],[w229,w0,w8,w3,w38,w47],[w0,w8,w50,w74,w38,w47],[w58,w0,w8,w50,w38,w47],[w0,w8,w50,w22,w40,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_44 : LevelN true s13_T 6 s13_d_6_44 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 191 [16069408988702149258,16111180646847282737,17449040323606596705,17807760536965651376,16585617929278613277,12876423975437495474,5416695045296365042,14164371512109371876,10159221225145118204,2440890653619642265,16102438077438696953,2161450605778410755,8739018529248263033,10643330162655459735,13727498404456620985,14722174686498043578,10910931017348930550,12948894266581694839,15823993162142195949,4930275178215602503,18281175909990600411,3292935256014527275,12868044170308368]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_45 : List (List Nat) := [[w0,w8,w91,w3,w38,w47],[w75,w8,w3,w22,w40,w38,w47],[w0,w8,w3,w22,w38,w42,w47],[w139,w0,w8,w3,w22,w38,w47],[w68,w8,w3,w22,w40,w47],[w75,w8,w3,w22,w40,w47],[w0,w146,w8,w3,w22,w40,w47],[w0,w8,w3,w22,w40,w42,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_45 : LevelN true s13_T 6 s13_d_6_45 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 150 [5416505882361128465,8263970035221978923,2158943395558923035,1442307124216482714,185175316446052806,11033246597429267953,7739725372215628255,12731721668935813920,13281924116263329590,12343808584522997232,17739412785889980168,13411143177351697709,16158462327935335279,14753699617332789409,16869918650885873142,1447152875988820447,11664094363872477188,16098431301631519500,982312115483226289,12817144681304481707,117650841635568]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_46 : List (List Nat) := [[w0,w8,w3,w22,w42,w47],[w139,w0,w8,w3,w22,w40,w47],[w88,w0,w8,w3,w22,w40,w47],[w0,w8,w161,w3,w22,w38,w47],[w0,w162,w8,w3,w22,w38,w47],[w0,w8,w3,w22,w40,w47],[w0,w8,w116,w3,w22,w47],[w0,w8,w109,w152,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_46 : LevelN true s13_T 6 s13_d_6_46 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 150 [1953993533303832799,1511555271126649482,17919713962551659724,2316928144163630969,151699619669485088,3940685917943693483,13498096563812999647,2013303861191319024,2159669510103867871,1121923336509569851,3855607988986337639,4542725445430645215,11576082687149863095,13170402205511628968,2965255383805534448,623924497751678985,4247793709101220431,8773610412830191623,56055734075]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_47 : List (List Nat) := [[w0,w8,w109,w3,w22,w47],[w230,w0,w8,w152,w3,w22,w47],[w58,w0,w8,w110,w3,w47],[w0,w8,w3,w231,w22,w47],[w100,w0,w8,w232,w22,w47],[w0,w8,w164,w3,w22,w51,w47],[w0,w8,w3,w37,w22,w233,w47],[w140,w0,w8,w3,w37,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_47 : LevelN true s13_T 6 s13_d_6_47 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 126 [12859385683707398794,9736205922543460211,13094410364355283767,7443143361694785493,1006996390214253356,2765687027242996792,2369374722488576162,13340393419977109536,266751485284561843,14508198399879328432,17819369291441441116,12817128752512872755,7395437799907350357,857055]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_48 : List (List Nat) := [[w168,w0,w8,w3,w22,w51,w47],[w189,w0,w8,w3,w22,w51,w47],[w0,w8,w50,w3,w22,w51,w47],[w58,w0,w8,w3,w37,w22,w47],[w171,w0,w8,w3,w22,w47],[w0,w8,w50,w22,w214,w47],[w0,w8,w91,w50,w3,w22,w47],[w0,w8,w50,w114,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_48 : LevelN true s13_T 6 s13_d_6_48 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 105 [5888089136058036012,1115057751476454754,16117381157847555954,2160548161154079153,8753193379854718602,16069066672109165719,16230399867892271793,1988808855536815019,8409798432103297024,2157706290554724123,6947676862776717466,1974278]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_49 : List (List Nat) := [[w0,w8,w234,w3,w22,w47],[w235,w0,w8,w3,w22,w47],[w235,w0,w8,w220,w22,w47],[w0,w236,w8,w91,w3,w22,w47],[w58,w237,w0,w8,w22,w47],[w0,w8,w3,w238,w47],[w117,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_49 : LevelN true s13_T 6 s13_d_6_49 := levelStep_fast (nl := 359) (nx := s13_x_5) (decHints s13_P 188 [2492461407968594570,47439894224118425,514106862020469255,4252896350531769600,12878330107072107781,3098482384791807378,6929743847315494187,3536310533679592629,18109736180605736203,807001219300189467,12901461680726956771,13054617993964882736,7453465082707189346,52088197217410166,59319000603]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := (((((s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2)) ++ (s13_d_6_3 ++ (s13_d_6_4 ++ s13_d_6_5))) ++ ((s13_d_6_6 ++ (s13_d_6_7 ++ s13_d_6_8)) ++ (s13_d_6_9 ++ (s13_d_6_10 ++ s13_d_6_11)))) ++ (((s13_d_6_12 ++ (s13_d_6_13 ++ s13_d_6_14)) ++ (s13_d_6_15 ++ (s13_d_6_16 ++ s13_d_6_17))) ++ ((s13_d_6_18 ++ (s13_d_6_19 ++ s13_d_6_20)) ++ ((s13_d_6_21 ++ s13_d_6_22) ++ (s13_d_6_23 ++ s13_d_6_24))))) ++ ((((s13_d_6_25 ++ (s13_d_6_26 ++ s13_d_6_27)) ++ (s13_d_6_28 ++ (s13_d_6_29 ++ s13_d_6_30))) ++ ((s13_d_6_31 ++ (s13_d_6_32 ++ s13_d_6_33)) ++ (s13_d_6_34 ++ (s13_d_6_35 ++ s13_d_6_36)))) ++ (((s13_d_6_37 ++ (s13_d_6_38 ++ s13_d_6_39)) ++ (s13_d_6_40 ++ (s13_d_6_41 ++ s13_d_6_42))) ++ ((s13_d_6_43 ++ (s13_d_6_44 ++ s13_d_6_45)) ++ ((s13_d_6_46 ++ s13_d_6_47) ++ (s13_d_6_48 ++ s13_d_6_49))))))
set_option maxRecDepth 16384 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2)) (LevelN_append s13_l_6_3 (LevelN_append s13_l_6_4 s13_l_6_5))) (LevelN_append (LevelN_append s13_l_6_6 (LevelN_append s13_l_6_7 s13_l_6_8)) (LevelN_append s13_l_6_9 (LevelN_append s13_l_6_10 s13_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_12 (LevelN_append s13_l_6_13 s13_l_6_14)) (LevelN_append s13_l_6_15 (LevelN_append s13_l_6_16 s13_l_6_17))) (LevelN_append (LevelN_append s13_l_6_18 (LevelN_append s13_l_6_19 s13_l_6_20)) (LevelN_append (LevelN_append s13_l_6_21 s13_l_6_22) (LevelN_append s13_l_6_23 s13_l_6_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_25 (LevelN_append s13_l_6_26 s13_l_6_27)) (LevelN_append s13_l_6_28 (LevelN_append s13_l_6_29 s13_l_6_30))) (LevelN_append (LevelN_append s13_l_6_31 (LevelN_append s13_l_6_32 s13_l_6_33)) (LevelN_append s13_l_6_34 (LevelN_append s13_l_6_35 s13_l_6_36)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_37 (LevelN_append s13_l_6_38 s13_l_6_39)) (LevelN_append s13_l_6_40 (LevelN_append s13_l_6_41 s13_l_6_42))) (LevelN_append (LevelN_append s13_l_6_43 (LevelN_append s13_l_6_44 s13_l_6_45)) (LevelN_append (LevelN_append s13_l_6_46 s13_l_6_47) (LevelN_append s13_l_6_48 s13_l_6_49))))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 397 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w0,w8,w9,w3,w22,w47,w44],[w49,w0,w8,w9,w3,w22,w47],[w0,w8,w239,w3,w22,w47],[w0,w8,w3,w240,w47],[w0,w10,w8,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 206 [15939230336265376995,3725598622221221075,11791868798342116348,5062063677916750376,12264245868676621110,7368170579750834818,12912756036533975860,2531924500974660414,12144140813290944594,2569218355106396648,8155517212390464123,9086162412701512417,16221558217605284836,16725882900168515137,8174439530710467578,532521504620913]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w0,w241,w8,w3,w22,w47],[w0,w242,w8,w3,w22,w47],[w13,w0,w8,w3,w22,w47],[w0,w53,w8,w3,w17,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 203 [6334406234133276072,3321152053641360616,2180271671157344583,9847153870727492915,1880841172943825064,3606014618812434759,6778774167893589525,11633229439542395364,1111647568511922593,18368034563035389221,15225880771573180547,8902079476060471576,518858967451654926,6573145186110737267,3509161231451046447,13242192347761163187,6567426537861527493,23330]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w0,w8,w3,w17,w22,w47,w44],[w63,w0,w8,w3,w17,w22,w47],[w49,w0,w8,w3,w17,w22,w47],[w0,w8,w3,w97,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 247 [11806955244011336627,4301867005327947944,506617356508433595,18211187705223445531,10067835154119794619,12946222236573066340,2919215610039632759,4842695835411141416,12813650458035043636,4554532560891480880,3439374743117091252,4448334368106224933,7129612382415097335,5038217978148384235,16973199724682884198,13491574527942192012,3452955705249324083,4033587548630463015,16235058289787439242,3670960877744371153,13525487962084896093,1878592659567629051,16467562869371101505,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w0,w8,w181,w3,w22,w47],[w243,w0,w8,w3,w22,w47],[w0,w183,w8,w3,w22,w47],[w15,w0,w53,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 223 [8423995097372730600,1293539090868171031,4542212591496323495,8174340368473653772,1664230295582809665,12840619783548999470,11033275826256237344,10706711288421783876,6809828060650171012,7380044518317910148,9985116211965204243,1953387930945970568,8888779192124969503,806341710672068792,8960892615939263283,13238516543926510171,3491193199285823413,13241484175643784775,5]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w15,w0,w8,w3,w22,w47,w44],[w63,w15,w0,w8,w3,w22,w47],[w49,w15,w0,w8,w3,w22,w47],[w57,w8,w3,w22,w47],[w35,w33,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 273 [15110477505719647547,593212577055617980,15254601441168468002,4290393583777988547,8339773400494062392,2306731565843366000,8879589422034092835,3706733198524481591,3678089643883213636,3725079087919877915,17560435701379707707,12618505637524618036,16101410706517689600,12918123045754765648,16947958753179258551,4103306076581849948,4269052694796747755,1259506643678643123,1576848207590802583,3535522729196917530,7269145248693891345,2382913405412315935,12901459102373335329,2084637444912]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := [[w35,w8,w3,w6,w22,w47],[w244,w35,w8,w3,w22,w47],[w18,w35,w8,w3,w22,w47],[w35,w53,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 267 [45901518905487411,1382941403067383971,3834038766816899886,1171482360648040755,15356993530845216768,3107534251736695307,4920801666059514549,3510049117096128779,16360226355644861219,3509160922465907522,7368745719117919044,4546971264806628180,4688638505106673944,1288926892235235601,1662254819390460702,6004268019137844014,1582455477447175953,9780145465046413141,12695941048677088891,3621792084451332912,4477434758326595762,3099285376153412339,8492640147221263]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := [[w49,w35,w8,w3,w22,w47],[w35,w8,w28,w3,w22,w47],[w35,w8,w3,w22,w38,w47],[w100,w35,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 265 [5787497304873588131,3684828873353351504,14090699746657514380,2532488868107815976,17306765056334700334,1319799891859277282,1289223675032166170,4891244787122901361,4819293543518318366,17578694727256056081,4616189694829282785,2814792884568064,7371318435866614911,9152158880715956038,4557953020124197629,1224996712057028895,558171907079462721,1232316234663461378,1301839557361209407,1252306386546777874,1229499265858143809,16263047682657830500,110383913427267]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := [[w35,w8,w50,w3,w22,w47],[w58,w35,w8,w3,w22,w47],[w0,w245,w8,w3,w22,w47],[w246,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 207 [9340808613076154352,4030783170714763025,2242250628465234450,17469513486503842068,2388052488886739632,7053221828085436177,7380290809012700778,16583412856584692067,17488239469898655301,7368419513133851858,12118663427976781638,8278022308114245768,16222707624990401684,9981632767947054657,16470916049792018990,4479929489805157010,423934385673093601]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := [[w0,w8,w247,w3,w22,w47],[w248,w0,w8,w3,w22,w47],[w57,w0,w53,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 178 [9404231265095575640,13488813176802262382,3335275262326322485,2181397685316461529,8180940696914659496,12842590012928455393,1290343863179322144,6779378360250393630,9478524329311478244,3509214177782376378,13500590310632962907,4082436661361484411,13094134242197845944,8278314475543049655,55947203876656]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := [[w49,w57,w0,w8,w3,w22,w47],[w57,w8,w247,w3,w22,w47],[w57,w248,w8,w3,w22,w47],[w57,w8,w3,w6,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 232 [6531776620006103173,7597580416842237320,6004911680690201494,13541123325764025323,13316784346183623971,2171617003775637710,15557782242054226571,6150708857663490179,13516116757925949883,9808353873877946970,16244915430052169861,11899396024917333106,5035399545893044705,1231753675407483166,13570162964202282520,13920047508372738757,11226650195478540567,4609426540818391280,14218640428588225025,11]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := [[w244,w57,w8,w3,w22,w47],[w57,w53,w8,w3,w22,w47],[w49,w57,w8,w3,w22,w47],[w57,w8,w3,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 266 [3845888511697937540,16453095456885786453,6095995187447284885,5268746765166000457,6608252330433676105,6609977738352352083,5990901804108853947,5950754026343994229,17705143431790409010,6510613337212738545,8440359183369708072,13065596272649786773,13541123325763999067,3325105566044568555,2512777856911757195,1665794330097298983,13334579157382207566,1665226711593194431,16208548239451692873,17777606720432553808,1259056887292327700,17623792019356966679,6846152170987569136,9]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := [[w58,w57,w8,w3,w22,w47],[w244,w0,w8,w3,w22,w47],[w0,w8,w3,w192,w22,w47],[w0,w8,w3,w186,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 243 [7664875149298279556,10805851782365142559,10683829023204583195,5552737389157622820,5282457694755807817,11117215163950994146,12985130278568004505,10685175242198557488,10613175673146172468,5959832723965283220,10973662927898888491,17308178012465809732,10685715287108498388,16071537154468427060,10899073456121317280,10705058522017619721,16227017982471511572,16084097482265325937,17397811567620600626,415476]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := [[w187,w0,w8,w22,w47],[w249,w0,w8,w3,w22,w47],[w0,w33,w8,w6,w22,w47],[w0,w33,w8,w3,w22,w62,w47],[w18,w0,w25,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 260 [1663823975275763479,6004305769973419902,2680667092283574601,2637267721228989221,16452938381526231332,3698357530680177972,1678035721532294293,3310448358433101598,3665731160122777475,826257798583095670,337852644587155635,3545234730450748677,5274671983784834353,3653355341412693171,13890038804775645363,3765922229694525552,10838206121169433580,248600898420421093,816087883599527247,14684922491889191916,85]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_13 : List (List Nat) := [[w0,w33,w8,w3,w74,w22,w47],[w58,w0,w33,w8,w3,w22,w47],[w244,w0,w8,w3,w62,w47],[w18,w0,w8,w3,w22,w62,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_13 : LevelN true s13_T 7 s13_d_7_13 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 259 [8753505522685265478,11066880831327803381,6134564140598091621,5816539209376945579,5428433676910679379,17661841631037665765,507592890744460967,12877291499708700016,5919217920681524306,6146072346304361141,5418028556737589429,5983932654985425675,4842552898148905995,12901480612274156867,4836411580097881648,893507993342782260,14141522075240077129,1086232705104737616,13597435118576414921,18424441239997840569,17631716170833656584,17632312941574104109,4937141]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_14 : List (List Nat) := [[w0,w53,w8,w3,w6,w22,w47],[w0,w8,w3,w6,w22,w47,w44],[w63,w0,w8,w3,w6,w22,w47],[w49,w0,w8,w3,w6,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_14 : LevelN true s13_T 7 s13_d_7_14 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 254 [3698360963006927635,6861501708362585867,6560390836994124604,8371611924063139251,2474673431664940444,6004983028956487125,17670809592576414480,4818626567872967469,1946970116249176315,3224389931342689359,360893947147538981,229983877370030892,14977832266716165939,3831985778178831152,4265947555085869907,16071952147167849971,18154413736103507026,24581992239736091,2386913438165440336,6824056444089477932,17524972042662393141,10333779572944766253,2473070988201162183,5]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_15 : List (List Nat) := [[w0,w8,w3,w62,w38,w47],[w100,w0,w8,w6,w22,w47],[w0,w8,w50,w6,w22,w47],[w58,w0,w8,w3,w62,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_15 : LevelN true s13_T 7 s13_d_7_15 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 261 [1468532213053539910,5072816130612917814,17348627394147983174,15417619665754801160,7452262074506149727,3113940918125098593,7449910433517611788,8149015493767752079,8075318144068032273,1157370203326060305,17997161133685307166,10388407048046821192,14029492050664345419,2264773080618242738,6103818349527375380,8408630695661093599,15050831110307774945,6224782836038864647,7146758937218606261,4910654647705691318,5072289462669829220,6072060846385467206,7362068951946421790,6448678]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_16 : List (List Nat) := [[w0,w8,w3,w22,w127,w47],[w121,w0,w8,w3,w22,w47],[w0,w8,w3,w65,w6,w22,w47],[w0,w8,w3,w65,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_16 : LevelN true s13_T 7 s13_d_7_16 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 266 [16177071288355957472,15011887471214518514,2807396684067194110,8553525606900448,2449994262364541151,8509066201228812288,7376896697244350102,3316344817283195490,14991027815760397830,18154133131441942122,9011134200799061903,85902652613528272,411851973162139486,3963652522287953295,2328889567311036464,337852436165897004,361889182500521246,12707759963184151086,1438249194712330245,12849311856020795397,14696745605184927093,6570792538896191317,25618412016578032,17747389505640198149,3314195085709137453,5155887994358]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_17 : List (List Nat) := [[w250,w0,w8,w3,w6,w22,w47],[w189,w0,w8,w3,w22,w47],[w0,w8,w50,w3,w22,w62,w47],[w200,w0,w8,w3,w22,w62,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_17 : LevelN true s13_T 7 s13_d_7_17 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 247 [2030879631282515,13020668850415671123,24099106374757458,1954005108006408272,11985398022956975280,6946633372733441670,2300883605631428448,16581780927570193246,3761040237576631474,17513480738668855492,13170051779467985864,8399431446646052553,16089967796642957068,15796091678671156594,3100688153017255692,5545255755635305301,6072069779765274207,10765403631734051683,3311470801481704740,16505710278242675559,13044402594026049970,2473141353977893554,5]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_18 : List (List Nat) := [[w0,w8,w3,w190,w22,w47],[w251,w0,w8,w3,w22,w47],[w0,w8,w3,w6,w22,w47],[w252,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_18 : LevelN true s13_T 7 s13_d_7_18 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 255 [4038101632300549091,3675840403052965936,3185371183951447088,7052693320081306335,73746474735161088,821171083871913935,16360357209533088570,13056510515469497089,3509202091521389360,219322553031930035,1880004454088042078,1663831642178329112,1248432971006029427,648543710020567411,13835623226791233024,11781619184636220082,3707360451651908363,818215919561691958,12901461680726945971,8552779556709936]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_19 : List (List Nat) := [[w0,w8,w3,w253,w22,w47],[w244,w18,w0,w8,w3,w22,w47],[w244,w66,w0,w8,w3,w47],[w244,w0,w8,w50,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_19 : LevelN true s13_T 7 s13_d_7_19 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 239 [12935925299052479203,6139817331491310392,3833499324391826803,626153180941526355,3716988554430140421,3688751160506916435,3832778182397818635,10838206120966964277,2175435092043968997,4815531445470311883,3510400737479334206,3766298556876665011,801151993393006921,1225512570946531507,13682181603540907344,8597491468165665616,5815647077025337541,12878437401034482955,2977800502706]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_20 : List (List Nat) := [[w0,w8,w3,w206,w22,w47],[w0,w8,w36,w3,w22,w47],[w18,w66,w0,w8,w3,w22,w47],[w18,w0,w53,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_20 : LevelN true s13_T 7 s13_d_7_20 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 271 [329969506749556964,72065328454959588,17356870824879232335,11044003394860588272,10899073464094625264,4940450998921518857,16466467027148884809,1956002934580397201,12745000436737660479,9155243381266042705,16069326654160297813,4508739060786464642,6183176157521710580,11203113749774500575,12917512923830898635,13166042572836254409,3536231902456953241,8618491997268151499,13195298675449252659,1368166072241593145,16072955046890419311,6591919086601289346,3311747373970689267,3680306564028980167,12930732489580426067,3401074629254826804,93853238637873]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_21 : List (List Nat) := [[w18,w0,w8,w3,w22,w47,w44],[w63,w18,w0,w8,w3,w22,w47],[w18,w49,w0,w8,w3,w22,w47],[w18,w0,w8,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_21 : LevelN true s13_T 7 s13_d_7_21 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 268 [3310624242301910979,16092401754051394519,17670755436484457602,1375919313305941805,6139872082658571029,17656088935802861813,17560435770702633261,3977667976421782469,4453861240907978480,3725008314314914995,5887258538482010891,16082551840875689250,6293001943230854064,4521247910018884183,6668695450070234507,1240041168187826773,5430416963925275987,3778332314402364981,16244790987074434357,3310454789565937409,18005822516109580153,14636166828231507737,3922482429359591419,18361167978025120512,14698588228252301065,260944685847572475,2415]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_22 : List (List Nat) := [[w58,w66,w0,w8,w3,w47],[w18,w0,w8,w3,w74,w22,w47],[w18,w0,w8,w3,w22,w47,w254],[w200,w66,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_22 : LevelN true s13_T 7 s13_d_7_22 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 266 [17417167302639805524,4749357012573624877,10541031808312951881,10328078987131059778,4928263269226847837,16126171428877945526,17774469244133274530,3310755652723673133,6535109069830335384,9303870257913050539,12717235778449177779,18211062084339310076,13065684547862781981,12877555418202420172,2699192342067713362,18103215057138295410,5959692853650084693,2158723251295965995,17656088935802862545,10544426209570961965,4149263505333099346,6004762100603634757,6168056659734583707,2473979229786276112,1989277236298625461,89496405]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_23 : List (List Nat) := [[w58,w18,w0,w8,w3,w22,w47],[w0,w53,w8,w3,w191,w22,w47],[w0,w8,w3,w191,w22,w47],[w142,w0,w53,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_23 : LevelN true s13_T 7 s13_d_7_23 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 253 [7189453774996486006,5413922632390375195,13067078805586673587,4365486341321157308,18114869836626773606,17632354688803090427,12953425344307346648,4013687200037952692,12923979678863799123,3605988377971831669,17344170353482748722,2158668840141406749,3473124012503432290,216225765770541066,157909867972211263,16155314790941797175,41342127332918449,5404354876063912032,2320963163340846379,6582905813586719283,3698355876022855036,16086228068038571787,7634504276562491681,21851]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_24 : List (List Nat) := [[w49,w0,w53,w8,w3,w22],[w49,w0,w8,w3,w22,w47],[w0,w53,w8,w3,w22,w44],[w0,w53,w8,w28,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_24 : LevelN true s13_T 7 s13_d_7_24 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 199 [3509963419503698403,12835925451217088691,806341193942371120,13184973475884511411,2461842098433471199,10765122176886834549,14090699746657055282,16299181618752601640,3509960371711834290,7937281030530052275,17452065051559113483,3616587361421560697,12889092063225678322,6591963063695466031,2159318454840442415,8607983260243012403,16072093098437940992,5700180032713962545,6600572972698756536,24523743100]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_25 : List (List Nat) := [[w0,w53,w8,w3,w22,w38,w47],[w100,w0,w53,w8,w3,w22,w47],[w0,w53,w8,w50,w3,w22,w47],[w58,w0,w53,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_25 : LevelN true s13_T 7 s13_d_7_25 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 281 [11491879322654609424,11494063615165970363,12889151185820316412,7143236299839700992,17571340079592562534,18100493774814728733,17964761044997882653,13799838318408463405,17518422827930426864,12768231696066691551,14247875727602415286,17705251929823244519,17672652677553585197,13650166877697238045,2158832856274941367,3509913088126214036,17358474633346670347,12754487520492936166,2159259672473826741,8040730146065657922,8015065112022468795,1217130740483941819,1090732420339825424,816266117219294763,8432746069027681584,16094546420228770647,2473076895245188929,11467774086089989979,6591898417107183038,13359194182421740379,816599718034082704,13989796102826489267,4335606696962836007,5918386478950803033,600869098617967]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_26 : List (List Nat) := [[w255,w8,w3,w22,w47],[w0,w8,w28,w3,w22,w47,w44],[w0,w8,w3,w22,w38,w47,w44],[w100,w0,w8,w3,w22,w47,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_26 : LevelN true s13_T 7 s13_d_7_26 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 225 [2442109995532823016,1016476249232630046,17514975044295324080,10019976500225459485,13194176977293744923,13020384475935288177,506403287308562867,15987160533041899881,8439182493977746163,1157542780813726175,16138085832420356459,2159847515398025362,17416465090983389971,13216775239779439901,7740345509267664918,7719850800160589497,2788326488195879391,3691821631483702018,1968982587937632059,8338198253311572763,13703877194271892027,1418916885265529821,4290538717656102031,8338198360145738523,266757560801144944]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_27 : List (List Nat) := [[w209,w0,w8,w3,w22,w47],[w256,w8,w3,w22,w47],[w0,w53,w8,w3,w22,w47],[w0,w8,w3,w210,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_27 : LevelN true s13_T 7 s13_d_7_27 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 174 [7378011397864982182,11414622252105627286,14768119338622473186,11717952686458298850,2166761515324121634,13293403135904560610,8300327863705283047,3508922667433867531,17704562880356070155,3675005697088314342,16285864528535659264,3531725283699721011,337855891584530179,432355485098724096,40489]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_28 : List (List Nat) := [[w0,w8,w3,w184,w47],[w0,w8,w199,w22,w47],[w63,w49,w0,w8,w3,w22],[w63,w0,w8,w28,w3,w22,w47],[w63,w0,w8,w3,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_28 : LevelN true s13_T 7 s13_d_7_28 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 235 [4478326489572750051,2491298967947523251,1665792973845449502,212637952057139569,9088670256952061427,2458466090320296437,3509961121845698130,18406030201997800203,121897472827252644,3106119410850615519,5404802750005555787,11032522445483897264,16071955205164571419,1953254854020346465,12617743768730082107,12684020088903414198,13337246469337900790,30160369685849702,13069973085849301506,3764802525790009014,8511224759830602207,18360970269527816111,799090646548708365,1962280771095277695,12949738649367590575,7721614435625121459,27426]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_29 : List (List Nat) := [[w63,w100,w0,w8,w3,w22,w47],[w257,w49,w0,w8,w3,w22,w47],[w154,w49,w0,w8,w3,w22,w47],[w0,w8,w3,w258,w22,w47],[w189,w49,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_29 : LevelN true s13_T 7 s13_d_7_29 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 240 [2572336169126965874,4278484590532785979,4294027970731030363,4259617669484099174,13718492050665746611,4281580858352120755,4317809528537037602,12804775741350366990,13743778504051471283,2176873275156119224,14213795080398133381,3483733551846077253,17921328901833092075,6354004628191567661,8205408268951294347,12168879759558040657,8093778144076537984,16153939840920981536,2328519749351432277,12940350445459943456,17923111914978623166,2158729137011775261,14219654401482421623,16108907910491452093,2535323761]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_30 : List (List Nat) := [[w49,w0,w8,w28,w3,w22,w47],[w49,w0,w8,w3,w22,w38,w47],[w100,w49,w0,w8,w3,w22,w47],[w49,w0,w8,w50,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_30 : LevelN true s13_T 7 s13_d_7_30 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 255 [5959801121233633552,8072552062744424927,18353271522422920809,9581605806293617553,2933462837948165915,628458097547660018,4463093253775208465,2158994431707381840,2881652743762175623,1737814413313699845,4087216523015333621,9358457205319434719,5971514695415766515,17539600783066991096,16098149799311005725,17795615965788895105,17358501045585349483,7007030067487563754,10047740924502343599,18019992324103559351,17878713546543706429,16078567091479294859,538377739805199635,13184682184088617951,10054559650676443995,6633392389450087279,8597969896016568203,8597460025242288613,2516173755962930540,10028992887622962003,13740245749352829919,9118248]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_31 : List (List Nat) := [[w58,w49,w0,w8,w3,w22,w47],[w0,w8,w3,w71,w22,w47],[w259,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_31 : LevelN true s13_T 7 s13_d_7_31 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 210 [13741491347540756054,17921288960090420030,5054659636813052189,7378467577157919332,6148063464903562389,2460599356185309730,1736727106639983073,16650220268425371438,5899507832898996626,8149117779755539956,1231533416106782999,2158554157673944855,5280834686739950425,8583318725871108513,3606014618818962585,8205895939892125205,806348379840278807,1289252301271411]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_32 : List (List Nat) := [[w107,w0,w8,w3,w22,w47],[w0,w8,w28,w38,w47],[w67,w8,w3,w22,w38,w47],[w70,w8,w3,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_32 : LevelN true s13_T 7 s13_d_7_32 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 243 [2157702696461762977,8219658053051165545,8205971360074320279,8149015154196879121,1714448353793643593,8581451934812200769,1662135155438471569,8206108220537249265,43098594261671409,5722656008521249215,2157630043191111963,3318468887616544633,3316969364070154241,7368345356425138655,16069687908416806726,16097586841954942865,3332972214025785985,16087158035910893041,459454233734435,1165897941104263355,11664046251699147009,16105749624637042178,5625983156275246929,445364954474823956,6192789193407]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_33 : List (List Nat) := [[w70,w8,w3,w22,w47],[w0,w115,w8,w3,w22,w38,w47],[w0,w115,w8,w3,w22,w47],[w48,w0,w8,w3,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_33 : LevelN true s13_T 7 s13_d_7_33 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 231 [11465674137735659240,16233257806495817212,3472330151114579525,4643216434248408832,10583301991087632276,13167856072666707097,17430732596824382966,16124279750171597101,689577822852611633,7364475032705294110,13418538908754026975,3678133451870112640,10427860158792283915,12840619689474986291,807042291558208288,5983932653088323123,1226762851449856236,3312284293806878720,12623806331248265641,2158315736411846333,16189297417914540281,887113666412312305,13790154128988692286,3737712867065929217,4118629052440425]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_34 : List (List Nat) := [[w48,w0,w8,w3,w22,w47],[w0,w8,w50,w22,w38,w47],[w58,w0,w8,w3,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_34 : LevelN true s13_T 7 s13_d_7_34 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 227 [8768509163995700128,14660930499302363200,17441066909288766969,266239229270563613,13654639218822590619,14671353238138100489,17384422271899972070,9358313028497413405,11170248549722360248,14655069290905222640,16244784511711911414,8205845437249887733,3962524189100097009,17337202681854258395,16858294879881392166,10481865450335464299,17782312500214357777,17992408119822224157,7007959471366384413,1670385892154531686,5063809881591916150,7234580233792545862,8015329038660595956,7740499143119810152,12878520181789577135,1731053926789814]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_35 : List (List Nat) := [[w0,w8,w3,w22,w40,w38,w47],[w0,w8,w3,w22,w40,w47],[w137,w0,w8,w3,w22,w38,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_35 : LevelN true s13_T 7 s13_d_7_35 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 222 [16068875020735091936,11460463695291613601,18280638489828712290,16069030516244867869,14492009662250614177,40698704945870592,1473871118217163231,7718720352561821305,770303681730109472,9996578429069559342,13240310277628013472,27829784853588742,16099359932080443307,16081261299419184786,9177243071465518017,17777596973127572978,192254052258668426,7782337806718740148,7380105030401438050,2159106585703920096,7751891741709396844,16070730879727659287,6493612185256593601,26901610934240944,16095983214685757919,7399521804267425169,35679006]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_36 : List (List Nat) := [[w113,w0,w8,w3,w22,w47],[w0,w8,w152,w3,w22,w47],[w0,w260,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_36 : LevelN true s13_T 7 s13_d_7_36 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 195 [17307520287117934752,16068952185475472413,7597341714196334785,13793236854656655150,1880281629598309888,16653766335604920696,4746561041289670930,7052590965633006331,10576547463097228798,13970073813861033478,1431877692409454811,6043574588633715067,5209055402849493706,835859615174642014,10683721912257916983,3509766508021592340,3510917937858031792,10705144658592477365,4]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_37 : List (List Nat) := [[w0,w8,w3,w22,w38,w47],[w0,w8,w3,w99,w22,w47],[w100,w188,w0,w8,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_37 : LevelN true s13_T 7 s13_d_7_37 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 206 [9340648014849602017,8142914812469412257,5693394366888174737,8149115432761812725,10914193807194003735,144687766792718660,5279512107992903232,12960299799371727711,16725803605552799217,12807465342574186313,9482197875105265,5156623428828601929,5409185528233955906,135523964441532183,18166944410432074263,8608959453389370544,3110709649364612833,10511185183722305375,185676297713]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_38 : List (List Nat) := [[w0,w8,w3,w37,w22,w47],[w213,w0,w8,w3,w22,w47],[w0,w8,w3,w22,w214,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_38 : LevelN true s13_T 7 s13_d_7_38 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 225 [1736727106639983585,5973762634033467182,16089723152396727007,8768320867129054626,1672029468854743314,2098107695687102833,1006842854886940150,17300083129563037677,5209053786216408637,8300327863708129864,2535722460385653801,16443931182808510987,4848570984790438065,6432430204189194569,11575539985889708318,3315181508775683204,13591358318711263,13164111731122630704,16069662901248007670,5292900628633094353,35324161814601]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_39 : List (List Nat) := [[w58,w0,w8,w3,w22,w47],[w0,w8,w50,w3,w74,w22,w47],[w58,w0,w8,w50,w3,w22,w47],[w261,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_39 : LevelN true s13_T 7 s13_d_7_39 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 223 [7378011329111819428,4796864074661393974,4335606705557883230,2635842259648071241,2454479690928105774,12350609582914420213,12640668429995286005,10096497290158481952,7305928669998417767,10168554840090450347,12361006548048181943,7790707020779365035,8603365801345745168,16069326669579961284,7233462846793386705,4344632609114903076,14296180665519038283,13380722100594193555,11421729452940469197,2171267669748228770,98703127]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_40 : List (List Nat) := [[w0,w262,w8,w3,w22,w47],[w263,w0,w8,w3,w22,w47],[w218,w0,w8,w3,w22,w47],[w264,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_40 : LevelN true s13_T 7 s13_d_7_40 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 180 [807001405737417227,8300327863705282019,3509960606410488075,11736152700125130928,6486839352358551081,6292056948102269016,16163507427983382105,4490616954352765106,16287462164475323103,15122915380792158727,640203968385082987,13836533763199075846,6919251060718513763,1702961690939351552,423926702983472241]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_41 : List (List Nat) := [[w0,w8,w265,w3,w22,w47],[w0,w266,w8,w3,w22,w47],[w0,w8,w3,w220,w22,w47],[w0,w8,w3,w267,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_41 : LevelN true s13_T 7 s13_d_7_41 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 177 [16244791176429937377,4477111804139892257,2978663145271320951,5352609829726132062,247899063772077640,13106206220964279051,5277701530191072048,10973662927630230164,152545007633312068,10685297119380635696,5302393283564639458,1662234951848400705,7196583253702337054,8667631394346]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_42 : List (List Nat) := [[w0,w8,w268,w22,w47],[w58,w0,w8,w91,w3,w22,w47],[w0,w8,w91,w3,w22,w47],[w58,w0,w269,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_42 : LevelN true s13_T 7 s13_d_7_42 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 217 [1257597339830415841,7341455730625037463,13143222669010101630,16585397770268206177,2779198925653991857,7377378403399834402,10149539178196946277,14800447899909842102,16090047228825463391,5931767726193660449,5404803256859471701,4735846333826822576,7760229243746460965,5428417677977968411,13142617944862643739,7306634880222127408,5959584698826318948,10706501238428655420,1974077600665089058,22118]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_43 : List (List Nat) := [[w0,w270,w8,w3,w22,w47],[w0,w8,w3,w114,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_43 : LevelN true s13_T 7 s13_d_7_43 := levelStep_fast (nl := 397) (nx := s13_x_6) (decHints s13_P 137 [807001405737417227,12836163884176595683,1017239792187290400,3606014893613069067,5418027383536169137,12698834881867363083,579396456486864131,895009166329866,17417191491870252803,2157701080218016301,3317694831226314809,13331220063190123015,400225]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_7 : List (List Nat) := (((((s13_d_7_0 ++ s13_d_7_1) ++ (s13_d_7_2 ++ (s13_d_7_3 ++ s13_d_7_4))) ++ ((s13_d_7_5 ++ (s13_d_7_6 ++ s13_d_7_7)) ++ (s13_d_7_8 ++ (s13_d_7_9 ++ s13_d_7_10)))) ++ (((s13_d_7_11 ++ s13_d_7_12) ++ (s13_d_7_13 ++ (s13_d_7_14 ++ s13_d_7_15))) ++ ((s13_d_7_16 ++ (s13_d_7_17 ++ s13_d_7_18)) ++ (s13_d_7_19 ++ (s13_d_7_20 ++ s13_d_7_21))))) ++ ((((s13_d_7_22 ++ s13_d_7_23) ++ (s13_d_7_24 ++ (s13_d_7_25 ++ s13_d_7_26))) ++ ((s13_d_7_27 ++ (s13_d_7_28 ++ s13_d_7_29)) ++ (s13_d_7_30 ++ (s13_d_7_31 ++ s13_d_7_32)))) ++ (((s13_d_7_33 ++ s13_d_7_34) ++ (s13_d_7_35 ++ (s13_d_7_36 ++ s13_d_7_37))) ++ ((s13_d_7_38 ++ (s13_d_7_39 ++ s13_d_7_40)) ++ (s13_d_7_41 ++ (s13_d_7_42 ++ s13_d_7_43))))))
set_option maxRecDepth 16384 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) (LevelN_append s13_l_7_2 (LevelN_append s13_l_7_3 s13_l_7_4))) (LevelN_append (LevelN_append s13_l_7_5 (LevelN_append s13_l_7_6 s13_l_7_7)) (LevelN_append s13_l_7_8 (LevelN_append s13_l_7_9 s13_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_11 s13_l_7_12) (LevelN_append s13_l_7_13 (LevelN_append s13_l_7_14 s13_l_7_15))) (LevelN_append (LevelN_append s13_l_7_16 (LevelN_append s13_l_7_17 s13_l_7_18)) (LevelN_append s13_l_7_19 (LevelN_append s13_l_7_20 s13_l_7_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_22 s13_l_7_23) (LevelN_append s13_l_7_24 (LevelN_append s13_l_7_25 s13_l_7_26))) (LevelN_append (LevelN_append s13_l_7_27 (LevelN_append s13_l_7_28 s13_l_7_29)) (LevelN_append s13_l_7_30 (LevelN_append s13_l_7_31 s13_l_7_32)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_33 s13_l_7_34) (LevelN_append s13_l_7_35 (LevelN_append s13_l_7_36 s13_l_7_37))) (LevelN_append (LevelN_append s13_l_7_38 (LevelN_append s13_l_7_39 s13_l_7_40)) (LevelN_append s13_l_7_41 (LevelN_append s13_l_7_42 s13_l_7_43))))))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 172 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := [[w0,w8,w9,w3,w22,w47],[w20,w0,w8,w3,w22,w47],[w0,w8,w3,w17,w22,w47],[w15,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 172) (nx := s13_x_7) (decHints s13_P 204 [16260994872682120170,9836289361544683073,2917638236413397121,9361446638069057576,4749130546377715998,2893712667629749039,16437603034540452056,12141319647640499505,3351293307598072458,17730392406255094335,9837133589078780498,2182137516569626756,12137069634986216074,2893712605691021482,9433499611779705336,1295118607296262423,2180148425159441471]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := [[w35,w8,w3,w22,w47],[w0,w8,w3,w22,w47,w271],[w57,w0,w8,w3,w22,w47],[w57,w8,w3,w22,w47],[w0,w33,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 172) (nx := s13_x_7) (decHints s13_P 241 [1287785390030388202,17802529173229471224,70104315693571929,2157827990314939423,71683563305688834,3324188817932364450,1360683152677152287,2443839287354069730,9839291549326739594,4513882829339330689,12297266423929547432,4747263095769442984,1306854326264143646,1736387214670578212,4713579062795847752,2243550129103118815,2470592878374166297,1665795824843127583,1691651286303433073,4688668597943341425,1383131830895604751,12246268095744774223,6007545815874622291,49653]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := [[w0,w8,w3,w6,w22,w47],[w244,w0,w8,w3,w22,w47],[w18,w0,w8,w3,w22,w47],[w0,w53,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelN true s13_T 8 s13_d_8_2 := levelStep_fast (nl := 172) (nx := s13_x_7) (decHints s13_P 295 [5827395431125028880,17298344317659750420,11457444364216762657,2295134542167485980,11491480107618390269,2238310944690008092,5414435355076002062,1004868205534252831,16090116950238102201,4920807425989458497,17732007704907434771,5922893626018488080,3667113395405930975,11957984148335052559,4986949444161304132,12061875976730375270,1662245798041192321,2819560410040311281,16245013210129047025,17368960863488247282,17652317096878280451,8556583805653852383,1007257289086801681,4214026807622623003,3421389585928923064,18228232215823841204,2462078672075693947,10368445173975781139,16106547532346114834,4404295652917723745,6854952776609251151,18363934766538236460,17447084697257402234,245]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_3 : List (List Nat) := [[w0,w8,w3,w22,w47,w44],[w63,w0,w8,w3,w22,w47],[w49,w0,w8,w3,w22,w47],[w0,w8,w28,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_3 : LevelN true s13_T 8 s13_d_8_3 := levelStep_fast (nl := 172) (nx := s13_x_7) (decHints s13_P 259 [10589035981469636309,11881122486454181693,15057021135594070690,2158846129838099957,4968095959075910261,2390899450074165359,3224346591148748590,2497842125165701662,16300530293710659791,8939076465432903441,6985895707906359778,3738716611527512563,2158300772027940367,13898103992274313861,6524693487955183867,17660741840658786552,8205301059198909453,4988846886675674442,10113049632831419893,17926138017168803119,2239962643560153373,6787451691858157401,2409181895345131999,2508464287154500463,16230113387111521778,3321142459351177841,1004627008797153551,18257474457534142333,1257663280999022404,1259546924345660018,19672428913]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_4 : List (List Nat) := [[w0,w8,w3,w22,w38,w47],[w100,w0,w8,w3,w22,w47],[w0,w8,w50,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_4 : LevelN true s13_T 8 s13_d_8_4 := levelStep_fast (nl := 172) (nx := s13_x_7) (decHints s13_P 231 [1243297241873059856,15050891006065332128,11669109213045263867,9179580623574130433,1008191550567347311,18433479500741472493,10357168569361108493,5544263473427333401,9358270095863705616,17439414800565101677,1763188349281132045,8399740046219874682,17376894072552026593,17573451540715366685,7368294795823931713,3321309035719360212,2167997540561523060,17501393972812153255,2157643071403139665,18131236042954971033,3238702068579258187,17371528842909413922,2455043940258658589,2761019978805522]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_5 : List (List Nat) := [[w0,w8,w3,w22,w47,w272],[w200,w0,w8,w3,w22,w47],[w58,w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_5 : LevelN true s13_T 8 s13_d_8_5 := levelStep_fast (nl := 172) (nx := s13_x_7) (decHints s13_P 189 [11719740688943681552,1153254716533285410,2589815175014995125,4476894758025879342,17356642222105924063,12258283405991091749,2462327851262538274,16334289722129980961,1662234949231333185,1106407039148745246,7125278322712845858,14919854229239121994,7755725305800517199,2459329764229706929,13646720940718187588,1005627336889070626,3413596526312645691,8727400373438135538,10170638328277455]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := ((s13_d_8_0 ++ (s13_d_8_1 ++ s13_d_8_2)) ++ (s13_d_8_3 ++ (s13_d_8_4 ++ s13_d_8_5)))
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append (LevelN_append s13_l_8_0 (LevelN_append s13_l_8_1 s13_l_8_2)) (LevelN_append s13_l_8_3 (LevelN_append s13_l_8_4 s13_l_8_5)))
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 23 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w0,w8,w3,w22,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 23) (nx := s13_x_8) (decHints s13_P 42 [18028747675864639194,17451352713236380209,13642245767827828643,17811563864796493343,1085922967629037540,12752821765142463482,9120643359]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def stop_T : Nat := 5835070238730372300
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,16,20),(3,3,11),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,10,[3,4,1,5,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,10,[3,4,1,5,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[2,7,14,19,22,25,28,32,37,49,52],[0,9,12,15,18,24,27,39,48,57])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,128,16384,524288,4194304,33554432,268435456,4294967296,137438953472,562949953421312,4503599627370496]
def stop_QM : List Nat := [1,512,4096,32768,262144,16777216,134217728,549755813888,281474976710656,144115188075855872]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1023 11 10 1024 (ofL [1127000493261825,1100586419201]) (ofL [1152921504606846975,1125899906842623]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w22,w47,w273]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [200672]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5835070238730372300
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 18) (p2 := 19) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127451__k13

theorem PEqualNP.Outside.V_meta_127451__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835070238730372300 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835070238730372300 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127451__k13.upper, PEqualNP.Outside.V_meta_127451__k13.lower⟩
