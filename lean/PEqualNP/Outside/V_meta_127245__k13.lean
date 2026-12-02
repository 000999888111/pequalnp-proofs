import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127245__k13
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
def w0 : Nat := 11574427654092267680
def w1 : Nat := 13889313184910721216
def w2 : Nat := 3472328296227680304
def w3 : Nat := 5787213827046133840
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17361641481138401520
def w6 : Nat := 12297829382473034410
def w7 : Nat := 10127624197330734220
def w8 : Nat := 9838263505978427528
def w9 : Nat := 4919131752989213764
def w10 : Nat := 17940362863843014904
def w11 : Nat := 14178673876263027908
def w12 : Nat := 18085043209519168250
def w13 : Nat := 723401728380766730
def w14 : Nat := 15914838024376868060
def w15 : Nat := 2459565876494606882
def w16 : Nat := 8102099357864587376
def w17 : Nat := 17654379923751630080
def w18 : Nat := 16071903458009734922
def w19 : Nat := 17506321826814554866
def w20 : Nat := 12150897202622933152
def w21 : Nat := 15924971278159633664
def w22 : Nat := 2495595223277773474
def w23 : Nat := 17721934948970067440
def w24 : Nat := 15046755950319947984
def w25 : Nat := 18374966859414961920
def w26 : Nat := 14916149568230969088
def w27 : Nat := 13902824189954408688
def w28 : Nat := 14481545572659022072
def w29 : Nat := 18384537154654240546
def w30 : Nat := 18377781652132396810
def w31 : Nat := 17908837185407744136
def w32 : Nat := 8606510212828919664
def w33 : Nat := 3396328892856938274
def w34 : Nat := 11574990612635754658
def w35 : Nat := 10304393179985645312
def w36 : Nat := 9291067801709084912
def w37 : Nat := 11577242446809702570
def w38 : Nat := 18406492537850232688
def w39 : Nat := 17364456273855836410
def w40 : Nat := 9869789184413698296
def w41 : Nat := 15634484669720353016
def w42 : Nat := 1148435428713435120
def w43 : Nat := 3526372316402430192
def w44 : Nat := 3671052662078583538
def w45 : Nat := 17663387260447421728
def w46 : Nat := 11719107999768421026
def w47 : Nat := 759431075163933322
def w48 : Nat := 2373433219341099248
def w49 : Nat := 18298404497500732912
def w50 : Nat := 2518113565017252594
def w51 : Nat := 1081443362038484738
def w52 : Nat := 768438411859724970
def w53 : Nat := 12295014589755599520
def w54 : Nat := 12249977906276641280
def w55 : Nat := 18442521884633399280
def w56 : Nat := 15927223112333581576
def w57 : Nat := 17808067606123575074
def w58 : Nat := 17316604797659443280
def w59 : Nat := 8282809050323907314
def w60 : Nat := 1080880403494997760
def w61 : Nat := 6868094230541131600
def w62 : Nat := 6510615555426900570
def w63 : Nat := 18400299993871875930
def w64 : Nat := 11889684438444975360
def w65 : Nat := 12153149036796881064
def w66 : Nat := 14468034567615334600
def w67 : Nat := 3617008641903833650
def w68 : Nat := 14323354221939181254
def w69 : Nat := 17799060269427783426
def w70 : Nat := 18233101306456243464
def w71 : Nat := 17657194716469064970
def w72 : Nat := 14702225321705917448
def w73 : Nat := 3675556330426479362
def w74 : Nat := 14918964360948403978
def w75 : Nat := 17667890928795317552
def w76 : Nat := 2497847057451721386
def w77 : Nat := 6192543978356758000
def w78 : Nat := 15995904054638992892
def w79 : Nat := 9803360076282234892
def w80 : Nat := 14699973487531969536
def w81 : Nat := 18422818335611355050
def w82 : Nat := 17307597460963651632
def w83 : Nat := 14703351238792891404
def w84 : Nat := 6124988953138320640
def w85 : Nat := 2893606913523066920
def w86 : Nat := 3038287259199220266
def w87 : Nat := 9404222468949967490
def w88 : Nat := 4340410370284600380
def w89 : Nat := 9982943851654580874
def w90 : Nat := 9847833801217706154
def w91 : Nat := 3674993371882992384
def w92 : Nat := 17294086455919964160
def w93 : Nat := 47851476196393130
def w94 : Nat := 67555025218437360
def w95 : Nat := 18388477864458649392
def w96 : Nat := 12288259087233755784
def w97 : Nat := 17348130476094714048
def w98 : Nat := 1084258154755919628
def w99 : Nat := 17577817561837401072
def w100 : Nat := 10342674360942759816
def w101 : Nat := 8574984534393648896
def w102 : Nat := 18413248040372076424
def w103 : Nat := 17330115802703130752
def w104 : Nat := 1083132237668945672
def w105 : Nat := 17866052336102733808
def w106 : Nat := 18082228416801733360
def w107 : Nat := 5832250510525092080
def w108 : Nat := 12252792698994076170
def w109 : Nat := 16204198715729174752
def w110 : Nat := 1012762419733073422
def w111 : Nat := 17216961135462248174
def w112 : Nat := 1075813776603614958
def w113 : Nat := 17213020425657839328
def w114 : Nat := 17153909778591706638
def w115 : Nat := 16208139425533583598
def w116 : Nat := 868082074056920076
def w117 : Nat := 18226345803934399728
def w118 : Nat := 12259548201515919906
def w119 : Nat := 17365019232399323388
def w120 : Nat := 57421771435671756
def w121 : Nat := 17447774138291909154
def w122 : Nat := 15983518966682279376
def w123 : Nat := 17303093792615755808
def w124 : Nat := 17651002172490708212
def w125 : Nat := 12731870419501494448
def w126 : Nat := 17601461820663854148
def w127 : Nat := 13524516048731159472
def w128 : Nat := 4968672104816067828
def w129 : Nat := 5711777382218878788
def w130 : Nat := 6655295901103053916
def w131 : Nat := 12442509728149187756
def w132 : Nat := 17050888365133589664
def w133 : Nat := 6866968313454157644
def w134 : Nat := 11595820078744772844
def w135 : Nat := 12943542831852598176
def w136 : Nat := 12655308057587265440
def w137 : Nat := 4195730024608447034
def w138 : Nat := 18229723555195321596
def w139 : Nat := 14612714913291487946
def w140 : Nat := 3673304496252531450
def w141 : Nat := 18070969245931993800
def w142 : Nat := 18028747355170470450
def w143 : Nat := 14482108531202509050
def w144 : Nat := 790956753599204090
def w145 : Nat := 14770906264011328764
def w146 : Nat := 18017488184300730890
def w147 : Nat := 18377218693588909832
def w148 : Nat := 17798497310884296448
def w149 : Nat := 578721382704613384
def w150 : Nat := 14902075604643794638
def w151 : Nat := 18375529817958448898
def w152 : Nat := 18230849472282295552
def w153 : Nat := 144680345676153346
def w154 : Nat := 720586935663331840
def w155 : Nat := 2814792717434890
def w156 : Nat := 14846905667382070794
def w157 : Nat := 146932179850101258
def w158 : Nat := 722838769837279752
def w159 : Nat := 17709549861013353924
def w160 : Nat := 778571665642490574
def w161 : Nat := 721149894206818818
def w162 : Nat := 4254277713131092746
def w163 : Nat := 579284341248100362
def w164 : Nat := 18397485201154441040
def w165 : Nat := 12610271374108307200
def w166 : Nat := 15875430926332779600
def w167 : Nat := 12649678472152395660
def w168 : Nat := 5826620925090222300
def w169 : Nat := 8309268101867795280
def w170 : Nat := 16915778314696714944
def w171 : Nat := 6123863036051346684
def w172 : Nat := 12541590431802895884
def w173 : Nat := 13416428008381659696
def w174 : Nat := 4551519824092217130
def w175 : Nat := 18206079296368868520
def w176 : Nat := 17555862178641408930
def w177 : Nat := 14954993707731570570
def w178 : Nat := 1083695196212432650
def w179 : Nat := 1128731879691390890
def w180 : Nat := 13901135314323947754
def w181 : Nat := 18182435037542415444
def w182 : Nat := 913681716079365294
def w183 : Nat := 3511172435728281786
def w184 : Nat := 14177547959176053952
def w185 : Nat := 18301782248761654780
def w186 : Nat := 579847299791587340
def w187 : Nat := 3544386989794013488
def w188 : Nat := 11596945995831746800
def w189 : Nat := 17076784458133990652
def w190 : Nat := 5479838462302243852
def w191 : Nat := 15402545749803718080
def w192 : Nat := 12176793295623334140
def w193 : Nat := 6704836252929907980
def w194 : Nat := 8444378152304670000
def w195 : Nat := 18386788988828188458
def w196 : Nat := 15348501729628968192
def w197 : Nat := 4553208699722678064
def w198 : Nat := 14970193588405718976
def w199 : Nat := 935637099275357436
def w200 : Nat := 18162168529976884236
def w201 : Nat := 17508573660988502778
def w202 : Nat := 9946914504871414282
def w203 : Nat := 18084480250975681272
def w204 : Nat := 732409065076558378
def w205 : Nat := 18082791375345220338
def w206 : Nat := 11576679488266215592
def w207 : Nat := 17940925822386501882
def w208 : Nat := 11718545041224934048
def w209 : Nat := 3029279922503428618
def w210 : Nat := 9802234159195260936
def w211 : Nat := 2450558539798815234
def w212 : Nat := 9847270842674219176
def w213 : Nat := 18432388630850633676
def w214 : Nat := 17072280789786094828
def w215 : Nat := 5497853135693827148
def w216 : Nat := 18420003542893920160
def w217 : Nat := 6845575888801652480
def w218 : Nat := 14738254668489084040
def w219 : Nat := 3684563667122271010
def w220 : Nat := 17339123139398922400
def w221 : Nat := 15982393049595305420
def w222 : Nat := 9857404096456984780
def w223 : Nat := 18446462603027742720
def w224 : Nat := 18062524867779689130
def w225 : Nat := 1081144286285725440
def w226 : Nat := 6872222596056680970
def w227 : Nat := 6148820867675914240
def w228 : Nat := 8598835140628919040
def w229 : Nat := 17361377598347673840
def w230 : Nat := 6148914326164296960
def w231 : Nat := 17293822573129236480
def w232 : Nat := 12680641192044179450
def w233 : Nat := 14987082344710328316
def w234 : Nat := 17361376567555522560
def w235 : Nat := 18374686483949813760
def w236 : Nat := 14973571339666640844
def w237 : Nat := 17365598692207165440
def w238 : Nat := 17294102948594384640
def w239 : Nat := 11601167819835678890
def w240 : Nat := 71776849222369450
def w241 : Nat := 6848390681519087370
def w242 : Nat := 18446650250148948650
def w243 : Nat := 12250071364765024000
def w244 : Nat := 12252886157482458890
def w245 : Nat := 17723071912712929280
def w246 : Nat := 18374873400926579200
def w247 : Nat := 3603497636860146178
def w248 : Nat := 723671108729634570
def w249 : Nat := 18446742978492890880
def w250 : Nat := 792363097690933770
def w251 : Nat := 6172840429334713770
def w252 : Nat := 6196671613727866880
def w253 : Nat := 6172746240701890560
def w254 : Nat := 12273716362325852160
def w255 : Nat := 6196672343872307370
def w256 : Nat := 18398892232440938240
def w257 : Nat := 18378908608601456640
def w258 : Nat := 1128995762482118570
def w259 : Nat := 18086362279875422890
def w260 : Nat := 17338858569413427200
def w261 : Nat := 17362783942439403520
def w262 : Nat := 17341674049325629610
def w263 : Nat := 1083959766197927850
def w264 : Nat := 17339139675023015850
def w265 : Nat := 18446463333172183210
def w266 : Nat := 14757170666537746568
def w267 : Nat := 14766740961777025194
def w268 : Nat := 17316340571271331840
def w269 : Nat := 17361377254750290080
def w270 : Nat := 18398611856975790080
def w271 : Nat := 14766965554206919918
def w272 : Nat := 723577650241251850
def w273 : Nat := 6917341012763301120
def w274 : Nat := 1152640029898506240
def w275 : Nat := 1085086035472220160
def w276 : Nat := 71776119077928960
def w277 : Nat := 18379095568527895050
def w278 : Nat := 17361553176610775200
def w279 : Nat := 17365775344212091050
def w280 : Nat := 14973588931852689356
def w281 : Nat := 18374702976624234240
def w282 : Nat := 280375465148160
def w283 : Nat := 6869413300897386240
def w284 : Nat := 6869677183688113920
def w285 : Nat := 14973624116224786380
def w286 : Nat := 768707792208592810
def w287 : Nat := 1148699311504162800
def w288 : Nat := 1152920405363654400
def w289 : Nat := 13838646915996893196
def w290 : Nat := 3688504376926679856
def w291 : Nat := 12297922840961417130
def w292 : Nat := 6151729075932058880
def w293 : Nat := 14973624322383216636
def w294 : Nat := 12321754755499010730
def w295 : Nat := 18442240478376099840
def w296 : Nat := 12320347724212513530
def w297 : Nat := 6193950322448487680
def w298 : Nat := 11577346900414365610
def w299 : Nat := 18422724877122972330
def w300 : Nat := 12658210811234942890
def w301 : Nat := 17341849971186114730
def w302 : Nat := 11577330407739945130
def w303 : Nat := 11577066524949217450
def w304 : Nat := 13892479829939060940
def w305 : Nat := 67818908009165040
def w306 : Nat := 72056494543077120
def w307 : Nat := 12249791719444316330
def w308 : Nat := 14771806557876256716
def w309 : Nat := 12249978636421081770
def w310 : Nat := 14766402595663432940
def w311 : Nat := 18401426606743552000
def w312 : Nat := 18446567056632405760
def w313 : Nat := 18420002855699152640
def w314 : Nat := 6845751810662137600
def w315 : Nat := 18401706982208700160
def w316 : Nat := 11529495424217972480
def w317 : Nat := 6872211557990727680
def w318 : Nat := 18014673391583296000
def w319 : Nat := 17699416607230588320
def w320 : Nat := 6872316011595390720
def w321 : Nat := 11574532107696930720
def w322 : Nat := 70644695842880250
def w323 : Nat := 18014674465325120250
def w324 : Nat := 18443928228725128960
def w325 : Nat := 720856316012199680
def w326 : Nat := 18377512271783528970
def w327 : Nat := 17723341293061797120
def w328 : Nat := 17361640450346250240
def w329 : Nat := 17294087486712115440
def w330 : Nat := 14761898927315537116
def w331 : Nat := 18397484857557057280
def w332 : Nat := 12610359335038549760
def w333 : Nat := 18398798773952555520
def w334 : Nat := 12317532931495078640
def w335 : Nat := 18082139425079339520
def w336 : Nat := 12250066897999035120
def w337 : Nat := 12297917687000660730
def w338 : Nat := 6196765072216249600
def w339 : Nat := 17341937932116357290
def w340 : Nat := 723578337436019370
def w341 : Nat := 48131851661541290
def w342 : Nat := 14762180333572836556
def w343 : Nat := 17339123482996306160
def w344 : Nat := 17364192047467724970
def w345 : Nat := 18084954904991541930
def w346 : Nat := 48115702584504570
def w347 : Nat := 17721757996317431040
def w348 : Nat := 6849787018337015040
def w349 : Nat := 18379188984066604800
def w350 : Nat := 48038393173158570
def w351 : Nat := 6149008514797120170
def w352 : Nat := 3689330050029789730
def w353 : Nat := 1152651755159227050
def w354 : Nat := 18442428082547632800
def w355 : Nat := 18442521541036015520
def w356 : Nat := 1080968364425240320
def w357 : Nat := 71963766199134890
def w358 : Nat := 18374779942438196480
def w359 : Nat := 17294098181180684970
def w360 : Nat := 67741985144875770
def w361 : Nat := 18420003886491303920
def w362 : Nat := 6845487927871409920
def w363 : Nat := 11574515958619894000
def w364 : Nat := 264913582878960
def w365 : Nat := 12295108391841366000
def w366 : Nat := 14757448241684217084
def w367 : Nat := 14757451334060670924
def w368 : Nat := 3612504973555937826
def w369 : Nat := 18446474328288463530
def w370 : Nat := 17678035916428738560
def w371 : Nat := 18062436906849446570
def w372 : Nat := 768614333720210090
def w373 : Nat := 1152656522572926720
def w374 : Nat := 1081145317077876720
def w375 : Nat := 67835400683585520
def w376 : Nat := 14770906057852898508
def w377 : Nat := 3616990980998308386
def w378 : Nat := 70369474338488490
def w379 : Nat := 18014585430653053440
def w380 : Nat := 18377782339327164330
def w381 : Nat := 17654204001891144960
def w382 : Nat := 1085366410937368320
def w383 : Nat := 12250065867206883840
def w384 : Nat := 47851819793776890
def w385 : Nat := 18420003585843593130
def w386 : Nat := 6845564893685372160
def w387 : Nat := 6126396328022201600
def w388 : Nat := 3684544975424594466
def w389 : Nat := 1083689698654292490
def w390 : Nat := 17339035178468679840
def w391 : Nat := 14770959040569474300
def w392 : Nat := 11529390970613309440
def w393 : Nat := 45036683478958240
def w394 : Nat := 11574251045037015040
def w395 : Nat := 70369817935872250
def w396 : Nat := 18084767257870336000
def w397 : Nat := 18446473641093696010
def w398 : Nat := 5764695485306654720
def w399 : Nat := 22518341739479120
def w400 : Nat := 5787125522518507520
def w401 : Nat := 12659337080509235200
def w402 : Nat := 12249790989299875840
def w403 : Nat := 18446649520004508160
def w404 : Nat := 18422537230001766400
def w405 : Nat := 23925373025976320
def w406 : Nat := 47850746051952640
def w407 : Nat := 6124895494649937920
def w408 : Nat := 12321567108377804800
def w409 : Nat := 5787390436101386480
def w410 : Nat := 18422817605466914560
def w411 : Nat := 6125175870115086080
def w412 : Nat := 12297641735351828480
def w413 : Nat := 1085097073538173450
def w414 : Nat := 17361464872083148880
def w415 : Nat := 18374967589559402410
def w416 : Nat := 187647121205930
def w417 : Nat := 6147507294877799760
def w418 : Nat := 67553994426286080
def w419 : Nat := 12658122850304700330
def w420 : Nat := 18446479095702163200
def w421 : Nat := 18442520853841248000
def w422 : Nat := 12297818344407081120
def w423 : Nat := 6148909172203540560
def w424 : Nat := 18374950366740541440
def w425 : Nat := 71777149870080240
def w426 : Nat := 12297652773417781770
def w427 : Nat := 18374967890207113200
def w428 : Nat := 12659524727630441130
def w429 : Nat := 11574438692158220970
def w430 : Nat := 12297828652328593920
def w431 : Nat := 12297642465496268970
def w432 : Nat := 17361657973812822000
def w433 : Nat := 18446727516610621680
def w434 : Nat := 18446744069414584320

def s0_T : Nat := 6944656592455360608
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [32,64]
def s0_QM : List Nat := [2,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w5],[w2,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [4896]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8970181431921507452
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,64]
def s1_QM : List Nat := [1,2,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w4,w5],[w9,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w10],[w11,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w4,w5],[w9,w4,w5],[w4,w5,w12],[w13,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8536140394893047414
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16,32,64]
def s3_QM : List Nat := [1,8,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w6,w4,w12],[w2,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 15336116641672254676
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16,128]
def s4_QM : List Nat := [1,8,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 4 2 4 85 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 15515700417044600658
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (1085102592571150095,3,[1,0,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(18374966859414961920,4,[1,2,0],true),(12297829382473034410,4,[3,1,2],true),(71777214294589695,4,[1,0,2],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[1,0,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2),(3,0,2)]),(1,[(3,0,1),(3,3,2)]),(0,[(0,0,2),(0,1,2)]),(2,[(0,0,1),(1,3,2)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(1,[(3,0,2),(3,3,1)]),(1,[]),(1,[(0,0,2)]),(2,[(2,0,2),(3,3,1)]),(2,[(3,0,1)]),(1,[(0,0,1)]),(3,[(3,0,2),(1,3,1)]),(3,[(1,0,2)]),(0,[(0,0,2)]),(4,[]),(3,[]),(0,[(3,1,2)]),(1,[(3,0,1)]),(2,[(0,0,1)]),(3,[(3,0,2)]),(3,[(3,1,2)]),(3,[(1,1,2)]),(2,[(2,0,2)]),(2,[(1,0,2)]),(0,[(0,1,2)]),(5,[]),(0,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,4,6,8,9,10,12,14,15],[0,2,3,5,7,11,13])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,16,64,256,512,1024,4096,16384,32768]
def s6_QM : List Nat := [1,4,8,32,128,2048,8192]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 29 29 127 9 7 128 72624976668147841 9223372036854775807 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[16,7,15,10,4,28,26,27,14,19,5,17,8,18,11,21],[6,20,22,31,25,32,53,24,0,29,39,40,43,44,45,54],[60,50,90,33,34,35,37,38,41,42,46,47,48,49,68,71],[92,102,30,13,36,57,23,79,80,99,101,110,51,52,63,72],[89,91,98,103,105,108,112,113,116,118,127,128,129,183,225,55],[56,58,67,69,70,73,93,95,97,100,107,114,117,119,120,121],[123,124,130,131,133,139,140,141,145,155,162,226,227,3,59,61],[62,64,65,76,78,81,86,87,88,94,96,104,106,111,126,132],[148,184,185,186,191,196,199,210,221,222,224,229,1,2,9,12],[66,74,75,77,82,83,109,115,122,125,134,135,144,150,152,156],[157,158,159,160,161,163,164,169,173,176,179,180,187,188,192,193],[197,198,203,209,212,214,215,220,223,228,231,233,234,237,248,250],[255,294,84,85,136,137,138,142,143,146,147,149,151,153,154,165],[168,170,171,172,174,175,177,181,182,189,190,194,195,200,201,202],[205,206,207,208,211,213,216,218,219,230,232,236,238,240,242,243],[244,245,246,247,249,251,252,253,254,256,275,283,291,292,304,305],[308,316,317,319,324,328,329,332,334,337,365]]
def s6_d_2 : List (List Nat) := [[w15,w16,w17],[w6,w18,w19],[w20,w21,w19],[w22,w5,w23],[w22,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [219]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3_0 : List (List Nat) := [[w6,w24,w10,w25],[w6,w21,w5,w10],[w6,w4,w17,w10],[w6,w26,w5,w10],[w6,w27,w10,w25],[w6,w28,w5,w25],[w13,w15,w16,w25],[w16,w6,w4,w17],[w8,w0,w19,w25],[w8,w0,w5,w29],[w15,w8,w5,w30],[w15,w8,w5,w17],[w15,w5,w31,w25],[w15,w32,w5,w25],[w33,w8,w5,w25],[w8,w34,w5,w25],[w35,w6,w5,w10],[w36,w6,w10,w25],[w8,w6,w17,w10],[w8,w37,w10,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_0 : LevelN true s6_T 3 s6_d_3_0 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [16212182424555]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_1 : List (List Nat) := [[w8,w0,w6,w38],[w13,w8,w6,w38],[w16,w8,w6,w17],[w16,w8,w37,w25],[w8,w0,w5,w30],[w8,w0,w39,w25],[w40,w0,w6,w25],[w13,w40,w6,w25],[w6,w41,w5,w25],[w42,w8,w6,w5],[w43,w6,w19,w25],[w44,w6,w5,w25],[w6,w4,w5,w45],[w6,w4,w18,w5],[w46,w6,w21,w5],[w15,w20,w5,w25],[w47,w15,w5,w25],[w48,w6,w19,w25],[w0,w6,w21,w19],[w13,w6,w21,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_1 : LevelN true s6_T 3 s6_d_3_1 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 8 [2590238198982357343,32219]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_2 : List (List Nat) := [[w6,w21,w19,w49],[w48,w6,w21,w19],[w50,w6,w21,w5],[w51,w6,w21,w5],[w52,w15,w5,w29],[w15,w6,w5,w45],[w47,w15,w5,w29],[w15,w53,w21,w5],[w15,w6,w18,w5],[w15,w20,w21,w5],[w15,w0,w5,w17],[w15,w0,w54,w55],[w50,w0,w6,w25],[w13,w6,w56,w5],[w15,w6,w56,w5],[w6,w56,w5],[w15,w6,w5,w57],[w13,w15,w58,w25],[w13,w50,w6,w25],[w59,w6,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_2 : LevelN true s6_T 3 s6_d_3_2 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 13 [13441916489979486091,14357941]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_3 : List (List Nat) := [[w52,w15,w5,w55],[w42,w15,w6,w5],[w60,w50,w6,w5],[w13,w61,w4,w25],[w62,w4,w5,w63],[w62,w64,w4,w5],[w65,w1,w12,w25],[w37,w66,w5,w25],[w67,w53,w5,w25],[w22,w5,w12,w25],[w46,w4,w5,w17],[w6,w68,w5,w25],[w6,w4,w5,w69],[w6,w4,w5,w70],[w65,w4,w5,w30],[w6,w4,w5,w71],[w6,w72,w5,w17],[w73,w6,w5,w17],[w13,w22,w5,w25],[w62,w4,w5,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_3 : LevelN true s6_T 3 s6_d_3_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 6 [61702349292264219]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_4 : List (List Nat) := [[w13,w22,w5,w30],[w6,w4,w74,w5],[w62,w4,w5,w17],[w6,w4,w5,w75],[w13,w76,w4,w55],[w77,w6,w78,w5],[w77,w79,w6,w5],[w65,w80,w5,w81],[w65,w4,w39,w25],[w46,w4,w23,w25],[w6,w4,w82,w23],[w6,w83,w5,w23],[w6,w83,w23],[w6,w4,w75,w23],[w22,w84,w5],[w85,w6,w5,w25],[w86,w65,w5,w25],[w87,w6,w5,w25],[w88,w6,w25,w55],[w76,w65,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_4 : LevelN true s6_T 3 s6_d_3_4 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 19 [12337035426924442463,12347613267955224155,5987212]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_5 : List (List Nat) := [[w89,w46,w5,w25],[w46,w6,w26,w5],[w90,w46,w5,w25],[w22,w6,w21,w5],[w60,w22,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_5 : LevelN true s6_T 3 s6_d_3_5 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 2 [1460]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3 : List (List Nat) := ((s6_d_3_0 ++ (s6_d_3_1 ++ s6_d_3_2)) ++ (s6_d_3_3 ++ (s6_d_3_4 ++ s6_d_3_5)))
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := (LevelN_append (LevelN_append s6_l_3_0 (LevelN_append s6_l_3_1 s6_l_3_2)) (LevelN_append s6_l_3_3 (LevelN_append s6_l_3_4 s6_l_3_5)))
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 105 = s6_d_3.length := by decide +kernel
def s6_d_4_0 : List (List Nat) := [[w15,w6,w5,w10,w25],[w0,w6,w4,w10,w25],[w13,w6,w4,w10,w25],[w2,w6,w5,w10,w25],[w91,w6,w5,w10,w25],[w6,w4,w92,w10,w25],[w60,w6,w4,w10,w25],[w15,w16,w6,w5,w25],[w13,w16,w6,w4,w25],[w60,w16,w6,w4,w25],[w8,w6,w5,w19,w25],[w8,w6,w24,w5,w25],[w8,w6,w5,w29],[w8,w6,w21,w5],[w15,w8,w0,w5,w25],[w13,w15,w8,w5,w25],[w15,w8,w54,w5,w25],[w93,w15,w8,w5,w25],[w15,w8,w92,w5,w25],[w15,w8,w5,w25,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 66 [14605183143572394475,15763515766860679624,2454093511009157305,7745427346809408643,12397559989853208729,16218027401248]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w94,w15,w8,w5,w25],[w60,w15,w8,w5,w25],[w8,w6,w4,w5,w30],[w8,w6,w4,w5,w17],[w8,w65,w6,w5,w25],[w8,w89,w6,w5,w25],[w8,w6,w5,w95],[w8,w6,w26,w5],[w8,w96,w6,w5,w25],[w8,w6,w97,w5,w25],[w98,w8,w6,w5,w25],[w8,w90,w6,w5,w25],[w8,w6,w5,w99,w25],[w8,w6,w27,w5,w25],[w6,w4,w5,w31,w25],[w32,w6,w4,w5,w25],[w40,w6,w4,w5,w25],[w100,w6,w4,w5,w25],[w8,w37,w4,w5,w25],[w16,w6,w5,w10,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 31 [12339336080338694684,62079097102309707,1055540339936964]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[w101,w6,w5,w10,w25],[w8,w0,w6,w10,w25],[w13,w8,w6,w10,w25],[w8,w6,w92,w10,w25],[w60,w8,w6,w10,w25],[w16,w8,w6,w5,w38],[w8,w6,w5,w38],[w16,w8,w35,w6,w5],[w8,w35,w6,w5],[w16,w8,w0,w6,w25],[w13,w16,w8,w6,w25],[w16,w8,w6,w92,w25],[w60,w16,w8,w6,w25],[w8,w54,w6,w5,w102],[w8,w6,w92,w5,w102],[w8,w6,w103,w5,w25],[w104,w8,w6,w5,w25],[w8,w6,w5,w105,w25],[w36,w8,w6,w5,w25],[w93,w101,w8,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 49 [2589584079659989244,9710557373763879376,15062733928513897416,3135084786170466546,910380595593547]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[w94,w101,w8,w6,w5],[w13,w8,w0,w5,w25],[w93,w8,w0,w5,w25],[w8,w0,w6,w25,w55],[w94,w8,w0,w6,w25],[w13,w8,w6,w5,w30],[w8,w6,w5,w30],[w13,w8,w6,w5,w17],[w8,w6,w5,w17],[w13,w8,w6,w25,w55],[w94,w13,w8,w6,w25],[w8,w6,w5,w106,w25],[w107,w8,w6,w5,w25],[w8,w54,w6,w5,w55],[w8,w6,w5,w39,w25],[w8,w6,w58,w5,w25],[w93,w60,w8,w6,w5],[w8,w6,w5,w31,w25],[w52,w8,w6,w5,w25],[w8,w6,w92,w5,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 46 [2734352706401534075,9582423822562312689,1842270271898692536,1952676167997280753,1643355585]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := [[w32,w8,w6,w5,w25],[w8,w53,w6,w5,w25],[w8,w40,w6,w5,w25],[w40,w6,w5,w25],[w8,w108,w6,w5,w25],[w94,w60,w8,w6,w5],[w8,w100,w6,w5,w25],[w8,w37,w6,w5,w25],[w8,w37,w5,w25],[w6,w4,w109,w25,w55],[w110,w6,w4,w25,w55],[w94,w110,w6,w4,w25],[w52,w4,w111,w5,w25],[w112,w6,w4,w5,w25],[w53,w4,w111,w5,w25],[w6,w4,w113,w5,w25],[w6,w4,w114,w5,w25],[w6,w4,w115,w5,w25],[w0,w6,w4,w19,w25],[w13,w6,w4,w19,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 33 [2344213714982555336,1089064695795245560,206846751218066]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_5 : List (List Nat) := [[w6,w1,w5,w19,w25],[w6,w80,w5,w19,w25],[w13,w6,w4,w24,w25],[w0,w6,w4,w5,w29],[w13,w6,w4,w5,w29],[w0,w6,w4,w21,w5],[w13,w6,w4,w21,w5],[w116,w6,w21,w5],[w15,w6,w4,w5,w30],[w15,w6,w4,w5,w17],[w15,w86,w6,w5,w25],[w15,w46,w6,w5,w25],[w15,w76,w6,w5,w25],[w15,w6,w5,w117,w25],[w15,w43,w6,w5,w25],[w15,w6,w80,w5,w55],[w15,w118,w6,w5,w25],[w15,w6,w5,w119,w25],[w15,w6,w82,w5,w25],[w120,w60,w15,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_5 : LevelN true s6_T 4 s6_d_4_5 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 51 [12845379719811314673,15208492368694027958,4098195073324098123,7202139824650928140,4596806343475806044,1063]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_6 : List (List Nat) := [[w6,w4,w5,w121,w25],[w52,w15,w4,w5,w25],[w6,w4,w122,w5,w25],[w15,w53,w4,w5,w25],[w50,w6,w4,w5,w25],[w33,w6,w4,w5,w25],[w6,w24,w5,w19,w25],[w6,w21,w5,w19,w25],[w6,w21,w5,w19],[w15,w0,w6,w19,w25],[w13,w15,w6,w19,w25],[w15,w0,w6,w24,w25],[w13,w15,w6,w24,w25],[w6,w21,w5,w29],[w15,w54,w6,w5,w29],[w15,w6,w92,w5,w29],[w60,w15,w6,w5,w29],[w15,w6,w123,w5,w25],[w51,w15,w6,w5,w25],[w15,w0,w6,w5,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_6 : LevelN true s6_T 4 s6_d_4_6 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 59 [13984240909668122657,1098159178098090033,13556482804795176627,2608764098220721951,2828007812183101250,214175524]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_7 : List (List Nat) := [[w13,w15,w6,w5,w29],[w15,w118,w6,w5,w29],[w15,w6,w123,w5,w29],[w51,w15,w6,w5,w29],[w93,w15,w6,w21,w5],[w15,w6,w5,w49,w25],[w48,w15,w6,w5,w25],[w15,w6,w21,w5,w55],[w94,w15,w6,w21,w5],[w15,w76,w6,w21,w5],[w15,w0,w6,w21,w5],[w13,w15,w6,w21,w5],[w15,w6,w21,w5,w49],[w48,w15,w6,w21,w5],[w13,w15,w0,w5,w25],[w15,w0,w54,w5,w25],[w15,w0,w6,w25,w55],[w94,w15,w0,w6,w25],[w13,w15,w6,w5,w30],[w15,w6,w5,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_7 : LevelN true s6_T 4 s6_d_4_7 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 66 [17615252370343290356,4998753844520227904,2526295726855796799,2250459751130015519,657284560275632712,17555493081671614925,544735852967738005]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_8 : List (List Nat) := [[w13,w15,w6,w5,w17],[w15,w6,w5,w17],[w93,w13,w15,w5,w25],[w13,w15,w6,w25,w55],[w94,w13,w15,w6,w25],[w15,w6,w5,w106,w25],[w15,w107,w6,w5,w25],[w15,w54,w6,w5,w55],[w15,w6,w5,w39,w25],[w15,w6,w58,w5,w25],[w93,w60,w15,w6,w5],[w15,w6,w5,w121,w25],[w52,w15,w6,w5,w25],[w52,w15,w5,w25],[w15,w6,w92,w5,w55],[w15,w6,w122,w5,w25],[w15,w53,w6,w5,w25],[w15,w53,w5,w25],[w15,w50,w6,w5,w25],[w50,w6,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_8 : LevelN true s6_T 4 s6_d_4_8 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 75 [2003319598509831373,14119307227398664931,17518397899941403441,3581241394962963379,17524439582353070848,9508224855095122768,5494290342339421396,6354011]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_9 : List (List Nat) := [[w15,w108,w6,w5,w25],[w94,w60,w15,w6,w5],[w15,w33,w6,w5,w25],[w15,w37,w6,w5,w25],[w6,w4,w124,w25,w55],[w94,w6,w4,w124,w25],[w6,w125,w4,w25,w55],[w6,w4,w5,w126,w25],[w6,w127,w4,w5,w25],[w128,w6,w4,w5,w25],[w129,w6,w4,w5,w25],[w9,w37,w4,w5,w25],[w0,w6,w4,w5,w30],[w0,w6,w4,w5,w17],[w13,w0,w4,w5,w30],[w13,w0,w4,w5,w17],[w13,w0,w4,w25,w55],[w13,w6,w4,w5,w30],[w13,w6,w4,w5,w17],[w62,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_9 : LevelN true s6_T 4 s6_d_4_9 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 23 [2308414888796996610,18095255895394859920,227]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_10 : List (List Nat) := [[w116,w0,w4,w12,w25],[w0,w6,w4,w106,w25],[w0,w54,w6,w4,w55],[w0,w6,w4,w39,w25],[w130,w6,w4,w5,w25],[w6,w131,w4,w5,w25],[w6,w4,w132,w5,w25],[w0,w6,w4,w117,w25],[w0,w6,w80,w4,w55],[w133,w6,w4,w5,w25],[w134,w6,w4,w5,w25],[w0,w118,w4,w5,w25],[w6,w135,w4,w5,w25],[w90,w0,w4,w5,w25],[w0,w6,w4,w99,w25],[w61,w6,w4,w5,w25],[w61,w0,w6,w4,w25],[w6,w136,w4,w5,w25],[w137,w6,w4,w5,w25],[w6,w1,w12,w138,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_10 : LevelN true s6_T 4 s6_d_4_10 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 18 [15086234783691623898,3253944597]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_11 : List (List Nat) := [[w65,w4,w5,w12,w25],[w46,w4,w5,w12,w25],[w6,w139,w4,w5,w25],[w6,w4,w5,w12,w95],[w6,w4,w26,w5,w12],[w6,w66,w92,w5,w25],[w6,w66,w5,w25,w55],[w94,w6,w66,w5,w25],[w60,w6,w66,w5,w25],[w67,w6,w92,w5,w25],[w67,w6,w5,w25,w55],[w94,w67,w6,w5,w25],[w60,w67,w6,w5,w25],[w76,w4,w5,w12,w25],[w140,w6,w4,w5,w25],[w6,w4,w5,w141,w25],[w6,w4,w119,w12,w25],[w6,w4,w82,w12,w25],[w6,w4,w5,w142,w25],[w6,w143,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_11 : LevelN true s6_T 4 s6_d_4_11 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 27 [1196871949960096799,9341612955139903,8512]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_12 : List (List Nat) := [[w144,w6,w4,w5,w25],[w53,w4,w5,w12,w25],[w6,w145,w5,w12,w25],[w6,w83,w5,w12,w25],[w6,w4,w5,w146,w25],[w37,w4,w5,w12,w25],[w13,w46,w4,w5,w25],[w13,w6,w4,w5,w147],[w13,w6,w4,w5,w148],[w149,w6,w150,w5,w25],[w149,w6,w4,w5,w30],[w149,w6,w4,w5,w17],[w6,w4,w150,w5,w30],[w6,w4,w150,w5,w17],[w13,w65,w4,w5,w25],[w13,w6,w4,w5,w151],[w13,w6,w4,w5,w152],[w153,w6,w11,w5,w25],[w153,w6,w4,w5,w30],[w153,w6,w4,w5,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_12 : LevelN true s6_T 4 s6_d_4_12 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 34 [6576874422183711219,16281431083666633760,3761773358879600125,1088463896095]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_13 : List (List Nat) := [[w6,w11,w4,w5,w30],[w6,w11,w4,w5,w17],[w13,w37,w4,w5,w25],[w13,w6,w4,w106,w25],[w154,w6,w4,w5,w30],[w6,w4,w5,w17,w30],[w13,w6,w72,w5,w25],[w13,w73,w6,w5,w25],[w13,w3,w4,w5,w30],[w13,w6,w72,w5,w30],[w13,w73,w6,w5,w30],[w6,w1,w4,w5,w30],[w6,w4,w5,w138,w30],[w116,w6,w4,w5,w30],[w2,w6,w4,w5,w30],[w13,w53,w4,w5,w25],[w13,w6,w4,w39,w25],[w155,w6,w4,w5,w17],[w13,w6,w4,w17,w55],[w94,w13,w6,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_13 : LevelN true s6_T 4 s6_d_4_13 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 27 [1099900097114689280,10446678868307472889,68864677047024479,456150784]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_14 : List (List Nat) := [[w13,w3,w4,w5,w17],[w13,w6,w4,w17,w23],[w6,w1,w4,w5,w17],[w6,w4,w5,w17,w138],[w116,w6,w4,w5,w17],[w2,w6,w4,w5,w17],[w13,w62,w4,w5,w25],[w13,w3,w4,w138,w25],[w13,w60,w3,w4,w25],[w13,w107,w6,w4,w25],[w13,w54,w6,w4,w55],[w13,w6,w4,w58,w25],[w13,w6,w4,w5,w95],[w13,w6,w4,w26,w5],[w6,w4,w156,w5,w25],[w157,w6,w4,w5,w25],[w13,w76,w4,w5,w25],[w13,w6,w4,w117,w25],[w13,w43,w6,w4,w25],[w13,w6,w80,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_14 : LevelN true s6_T 4 s6_d_4_14 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 39 [1097488445231309391,4734396026127721722,163262289974442767,269106789504257840]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_15 : List (List Nat) := [[w158,w6,w4,w5,w25],[w6,w4,w5,w159,w25],[w160,w6,w4,w5,w25],[w161,w6,w4,w5,w25],[w162,w6,w4,w5,w25],[w163,w6,w4,w5,w25],[w13,w6,w4,w99,w25],[w13,w6,w27,w4,w25],[w13,w6,w4,w92,w55],[w13,w6,w145,w5,w25],[w13,w6,w83,w5,w25],[w13,w144,w6,w4,w25],[w6,w14,w5,w25,w55],[w60,w6,w14,w5,w25],[w7,w6,w5,w25,w55],[w60,w7,w6,w5,w25],[w6,w4,w5,w138,w164],[w116,w6,w4,w5,w164],[w6,w165,w4,w5,w138],[w116,w6,w165,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_15 : LevelN true s6_T 4 s6_d_4_15 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 25 [3607669458854425392,795995823070200243,6]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_16 : List (List Nat) := [[w6,w4,w166,w5,w25],[w6,w167,w4,w5,w25],[w168,w6,w4,w5,w25],[w3,w118,w4,w5,w25],[w3,w6,w4,w119,w25],[w169,w6,w4,w5,w25],[w3,w90,w4,w5,w25],[w6,w4,w170,w5,w25],[w171,w6,w4,w5,w25],[w6,w172,w4,w5,w25],[w46,w54,w4,w5,w25],[w6,w173,w4,w5,w25],[w77,w6,w4,w5],[w86,w4,w5,w25,w81],[w174,w6,w4,w5,w25],[w65,w4,w5,w25,w81],[w6,w80,w5,w138,w81],[w6,w4,w5,w175,w25],[w6,w4,w5,w176,w25],[w6,w4,w177,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_16 : LevelN true s6_T 4 s6_d_4_16 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 38 [158206805050200081,224796992138834432,2345548766644080449]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_17 : List (List Nat) := [[w43,w6,w4,w5,w81],[w178,w6,w80,w4,w5],[w179,w6,w4,w5],[w178,w6,w4,w92,w5],[w6,w4,w39,w138,w25],[w2,w6,w4,w39,w25],[w6,w4,w58,w138,w25],[w6,w180,w4,w5,w25],[w93,w86,w4,w5,w25],[w6,w4,w5,w181,w25],[w93,w65,w4,w5,w25],[w182,w6,w4,w5,w25],[w183,w6,w4,w5,w25],[w6,w1,w4,w23,w25],[w6,w4,w23,w138,w25],[w116,w6,w4,w23,w25],[w2,w6,w4,w23,w25],[w120,w6,w4,w5,w23],[w94,w6,w4,w5,w23],[w94,w6,w4,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_17 : LevelN true s6_T 4 s6_d_4_17 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 45 [17589682594139406580,914427679462146066,812322536884736179,12264202264132120755,47907108701539851]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_18 : List (List Nat) := [[w6,w184,w4,w23,w25],[w6,w4,w23,w185,w25],[w186,w6,w4,w23,w25],[w187,w6,w4,w23,w25],[w120,w6,w4,w23],[w188,w6,w4,w138,w25],[w116,w188,w6,w4,w25],[w188,w6,w4,w189,w25],[w190,w188,w6,w4,w25],[w6,w4,w191,w5,w25],[w192,w6,w4,w5,w25],[w193,w6,w4,w5,w25],[w84,w46,w4,w5,w25],[w194,w6,w4,w5,w25],[w84,w6,w4,w82,w5],[w84,w6,w83,w5],[w86,w6,w4,w5,w195],[w86,w6,w4,w196,w5],[w86,w6,w5,w138,w25],[w65,w6,w1,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_18 : LevelN true s6_T 4 s6_d_4_18 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 65 [17513338901840572595,15416018554817022789,13695166164434496299,7735851701970608390,7740380832089714523,12985769793107749723,17321686802619576102,794597]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_19 : List (List Nat) := [[w88,w6,w5,w25],[w6,w1,w138,w25,w55],[w197,w6,w4,w5,w25],[w6,w4,w198,w5,w25],[w65,w6,w80,w5,w25],[w76,w6,w5,w138,w25],[w6,w80,w5,w138,w55],[w199,w6,w4,w5,w25],[w6,w4,w92,w138,w55],[w6,w4,w5,w200,w25],[w2,w46,w6,w5,w25],[w91,w46,w6,w5,w25],[w116,w89,w6,w5,w25],[w116,w6,w26,w5],[w116,w2,w6,w25,w55],[w116,w90,w6,w5,w25],[w6,w4,w5,w201,w25],[w76,w6,w4,w5,w55],[w20,w6,w4,w5,w25],[w202,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_19 : LevelN true s6_T 4 s6_d_4_19 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 41 [2864024857701840431,8920225627660812786,9437063298321156018,13533922914278175567,1115550307770560756,1080292284]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_20 : List (List Nat) := [[w6,w4,w5,w203,w25],[w204,w6,w4,w5,w25],[w34,w6,w4,w5,w25],[w6,w4,w5,w205,w25],[w60,w118,w6,w4,w5],[w206,w6,w4,w5,w25],[w47,w6,w4,w5,w25],[w6,w4,w5,w207,w25],[w208,w6,w4,w5,w25],[w209,w6,w4,w5,w25],[w52,w6,w4,w5,w55],[w42,w6,w4,w5],[w210,w108,w6,w5,w25],[w211,w108,w6,w5,w25],[w60,w108,w6,w4,w5],[w212,w6,w5,w25],[w22,w6,w5,w25],[w60,w6,w83,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_20 : LevelN true s6_T 4 s6_d_4_20 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 55 [4553144388792009536,1974000621184884919,13449015586502198815,5701399847878263332,5023124572076983732,9630900]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4 : List (List Nat) := ((((s6_d_4_0 ++ s6_d_4_1) ++ (s6_d_4_2 ++ (s6_d_4_3 ++ s6_d_4_4))) ++ ((s6_d_4_5 ++ s6_d_4_6) ++ (s6_d_4_7 ++ (s6_d_4_8 ++ s6_d_4_9)))) ++ (((s6_d_4_10 ++ s6_d_4_11) ++ (s6_d_4_12 ++ (s6_d_4_13 ++ s6_d_4_14))) ++ ((s6_d_4_15 ++ (s6_d_4_16 ++ s6_d_4_17)) ++ (s6_d_4_18 ++ (s6_d_4_19 ++ s6_d_4_20)))))
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) (LevelN_append s6_l_4_2 (LevelN_append s6_l_4_3 s6_l_4_4))) (LevelN_append (LevelN_append s6_l_4_5 s6_l_4_6) (LevelN_append s6_l_4_7 (LevelN_append s6_l_4_8 s6_l_4_9)))) (LevelN_append (LevelN_append (LevelN_append s6_l_4_10 s6_l_4_11) (LevelN_append s6_l_4_12 (LevelN_append s6_l_4_13 s6_l_4_14))) (LevelN_append (LevelN_append s6_l_4_15 (LevelN_append s6_l_4_16 s6_l_4_17)) (LevelN_append s6_l_4_18 (LevelN_append s6_l_4_19 s6_l_4_20)))))
def s6_x_4 := toC16 s6_d_4
set_option maxHeartbeats 0 in
theorem s6_n_4 : 418 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := [[w6,w4,w5,w10,w25],[w16,w6,w4,w5,w25],[w15,w8,w6,w5,w25],[w15,w8,w5,w25],[w8,w0,w6,w4,w5,w25],[w13,w8,w6,w4,w5,w25],[w8,w54,w6,w4,w5,w25],[w93,w8,w6,w4,w5,w25],[w8,w6,w5,w138,w25],[w2,w8,w6,w5,w25],[w8,w6,w5,w25,w213],[w91,w8,w6,w5,w25],[w8,w6,w4,w92,w5,w25],[w8,w6,w4,w5,w25,w55],[w94,w8,w6,w4,w5,w25],[w60,w8,w6,w4,w5,w25],[w15,w6,w5,w25],[w8,w6,w5,w10,w25],[w16,w8,w6,w5,w25],[w8,w6,w5,w25,w102]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 344 [12330294071715684016,4876444022698849248,5135850563352728116,14726777429148108086,17046737877138681778,1351392356755902128,15411456601036407100,2335065837960090064,1220512882983246850,248263140490916367,14213397807947300898,81552748856082959,2450041833726837392,48167757461733880,17448667968913408770,2611847820059213875,3526322943892129087,5166193925118401584,144687462896365632,6846268854981642047,4380524839952126005,6780136253736709195,274786776574342211,17294141132423428127,13912186431735471936,10970636061643870212,14813447498527213663,10806396102036307933,17908440267725347544,136]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[w101,w8,w6,w5,w25],[w8,w0,w6,w5,w25],[w13,w8,w6,w5,w25],[w8,w54,w6,w5,w25],[w93,w8,w6,w5,w25],[w8,w6,w92,w5,w25],[w8,w6,w5,w25,w55],[w94,w8,w6,w5,w25],[w60,w8,w6,w5,w25],[w6,w4,w109,w5,w25],[w110,w6,w4,w5,w25],[w6,w4,w111,w92,w5,w25],[w6,w4,w111,w5,w25,w55],[w94,w6,w4,w111,w5,w25],[w60,w6,w4,w111,w5,w25],[w6,w4,w5,w19,w25],[w6,w4,w24,w5,w25],[w6,w4,w5,w29],[w6,w4,w21,w5],[w15,w0,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 409 [882594749385609736,11330933551530111744,4580707399123010831,1711668680209799113,8935788221311049969,11475044442721718545,17370802458947931423,11051573734716534128,7861066271723485464,358177973419006985,1261396011448925201,1121419329059491713,10498438226344541652,9778473231916702088,1118818018444832896,9261803853212227600,13902919915241796175,17127740304857598104,11027562799326791848,7825435442669392145,9912696882948186611,2314868904478998575,1153323991163932962,17447474045989749280,2116431464736436002,7130414475625370927,3672208716385493313,18378961068206911763,1292570618705743873,14070426259350954241,6922613731881914400,3297255340129002017,12990399560310607646,3369383320023936546,12713446200625574686,6004188423146249763,2375073000510652930,7170]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[w13,w15,w6,w4,w5,w25],[w15,w54,w6,w4,w5,w25],[w93,w15,w6,w4,w5,w25],[w15,w6,w1,w5,w25],[w116,w15,w6,w5,w25],[w15,w6,w80,w5,w25],[w120,w15,w6,w5,w25],[w15,w6,w4,w92,w5,w25],[w15,w6,w4,w5,w25,w55],[w94,w15,w6,w4,w5,w25],[w60,w15,w6,w4,w5,w25],[w8,w6,w5,w25],[w15,w6,w5,w19,w25],[w15,w6,w24,w5,w25],[w15,w6,w5,w25,w29],[w15,w6,w5,w29],[w15,w6,w21,w5,w25],[w15,w6,w21,w5],[w15,w0,w6,w5,w25],[w13,w15,w6,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 384 [2285852303013453826,2315180091907212016,2450521300790281072,2459280964973479232,1161981755835166480,2477542952241509104,3613908911634578386,14479129636273979943,17298361565419985136,2449994450855325906,3605679423374443826,4779480427011312951,2324261011959126514,3266237966819389984,17540455130969881074,2992806747564998740,17447757439204205307,122432197733216070,17501817235860369953,8036376267219722978,17506369334258446889,17366393577966038834,16088100377045451958,11525542552075642784,17488680902434681525,2469928803760030841,4265404662476123954,17519752364149652847,3399974641269972966,3652664743134648050,17566839256397365103,8027368488441148121,4913727506155002360,5725466442139300115,9165125554168016680,1355477104170532673,1305771197746050927,4944446443310]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := [[w15,w54,w6,w5,w25],[w93,w15,w6,w5,w25],[w15,w6,w92,w5,w25],[w15,w6,w5,w25,w55],[w94,w15,w6,w5,w25],[w60,w15,w6,w5,w25],[w6,w4,w5,w124,w25],[w6,w125,w4,w5,w25],[w9,w6,w4,w92,w5,w25],[w9,w6,w4,w5,w25,w55],[w94,w9,w6,w4,w5,w25],[w60,w9,w6,w4,w5,w25],[w13,w0,w6,w4,w5,w25],[w13,w0,w4,w5,w25],[w13,w6,w4,w5,w25],[w0,w6,w4,w214,w5,w25],[w215,w0,w6,w4,w5,w25],[w0,w6,w4,w5,w25,w216],[w217,w0,w6,w4,w5,w25],[w0,w4,w5,w12,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 280 [3545360886694859506,3535718169009139887,9169665344214902001,17426384225377353541,12621634501523411860,17526586093489025826,3690558277800800586,18212802239577147421,7706884869123702644,2612988573673144641,9156172241026644724,17892724304384377656,2565629278582711367,5330410601402855699,351566390340833075,135446928983502686,7745910108566978833,6104623451648798473,145464222758596672,11276749849074509816,1305898886590951735,3598692005031514142,5134173055158976870,6967263311743496511,1852133617109959170,1226657949575878243,22]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_4 : List (List Nat) := [[w0,w54,w6,w4,w5,w25],[w93,w0,w6,w4,w5,w25],[w0,w6,w4,w5,w138,w25],[w116,w0,w6,w4,w5,w25],[w0,w6,w80,w4,w5,w25],[w0,w6,w4,w5,w25,w213],[w120,w0,w6,w4,w5,w25],[w91,w0,w6,w4,w5,w25],[w0,w6,w4,w5,w25,w55],[w0,w6,w4,w25,w55],[w94,w0,w6,w4,w25],[w60,w0,w6,w4,w5,w25],[w6,w1,w4,w5,w12,w25],[w6,w4,w5,w12,w138,w25],[w116,w6,w4,w5,w12,w25],[w2,w6,w4,w5,w12,w25],[w6,w66,w5,w25],[w67,w6,w5,w25],[w6,w80,w4,w5,w12,w25],[w6,w4,w5,w12,w25,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_4 : LevelN true s6_T 5 s6_d_5_4 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 177 [17867555908443649139,699763647428113492,1004309253869996274,7102001511764461246,13769210369220394786,13769230229151790402,7142528638907730931,15687936591547544054,11180451167836534005,7616121407211115878,13810997421380363019,13772070301513234871,328499031775088409,13815911980672086529,13789465572999561740,207464778849802493,3467193378001524706,6925957128367899103,17438847192614694928,18972701]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_5 : List (List Nat) := [[w120,w6,w4,w5,w12,w25],[w91,w6,w4,w5,w12,w25],[w6,w4,w92,w5,w12,w25],[w6,w4,w5,w12,w25,w55],[w94,w6,w4,w5,w12,w25],[w60,w6,w4,w5,w12,w25],[w0,w6,w4,w5,w25],[w149,w13,w6,w4,w5,w25],[w13,w6,w4,w150,w5,w25],[w153,w13,w6,w4,w5,w25],[w13,w6,w11,w4,w5,w25],[w154,w13,w6,w4,w5,w25],[w13,w6,w4,w5,w25,w30],[w13,w6,w4,w5,w30],[w6,w4,w5,w30],[w155,w13,w6,w4,w5,w25],[w13,w6,w4,w5,w17,w25],[w13,w6,w4,w5,w17],[w6,w4,w5,w17],[w13,w3,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_5 : LevelN true s6_T 5 s6_d_5_5 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 237 [2157242501394137567,865217868121514160,2004134759430609906,12898836380873924083,1288012029843559504,810680912891158000,134950840818332068,1225577329394195953,18154689258456167491,1287837207541964683,1287889984150429446,14918756367528226854,17496798995779879408,144711119383027997,4765335149640290783,17533109221290996175,16100964549078045213,15347562790649903137,18379717368641688031,16426150601268269597,2159794740828565887,13974967661497540514,11547138527141538042,16127986184304436295,5149659980875300385,2158354471401091956,17343682251578094627,2161252784699028253,2440671850830880641,18392549759822967218,16092238817431343081,10312066609364923953,1951168863254870523,17884321280781668787,16515637966930940701,2157539227753111345,7850079888109330322,511846]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_6 : List (List Nat) := [[w13,w54,w6,w4,w5,w25],[w93,w13,w6,w4,w5,w25],[w13,w6,w1,w4,w5,w25],[w13,w6,w4,w5,w138,w25],[w13,w116,w6,w4,w5,w25],[w13,w2,w6,w4,w5,w25],[w13,w6,w80,w4,w5,w25],[w13,w6,w4,w5,w25,w213],[w120,w13,w6,w4,w5,w25],[w13,w91,w6,w4,w5,w25],[w13,w6,w4,w92,w5,w25],[w13,w6,w4,w5,w25,w55],[w13,w6,w4,w25,w55],[w94,w13,w6,w4,w5,w25],[w94,w13,w6,w4,w25],[w13,w60,w6,w4,w5,w25],[w6,w14,w5,w25],[w7,w6,w5,w25],[w6,w4,w5,w164],[w6,w165,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_6 : LevelN true s6_T 5 s6_d_5_6 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 213 [17429807911549744243,6053996736378328204,18168047703205919055,18240105165778744093,2315132838637175581,18428475902223588848,16114756873283903627,17528536442171420993,2158704022753771676,3156834965669404516,14767501218832195058,2318737893108091732,1287753644845948727,17384234649224176497,11182984052046286641,1086793796678447283,1202760926685509623,5899662863892527823,2157418518653771250,6697049897072005445,1400972679212690771,6785201710117728719,1360198266827120118,2159041842918594016,11897939920618905989,6004351735357195382,7805265598194537299]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_7 : List (List Nat) := [[w3,w6,w4,w5,w138,w25],[w116,w3,w6,w4,w5,w25],[w3,w6,w80,w4,w5,w25],[w3,w6,w4,w5,w25,w213],[w120,w3,w6,w4,w5,w25],[w91,w3,w6,w4,w5,w25],[w3,w6,w4,w5,w25,w55],[w60,w3,w6,w4,w5,w25],[w6,w4,w5,w106,w25],[w107,w6,w4,w5,w25],[w54,w6,w1,w4,w5,w25],[w54,w6,w4,w5,w138,w25],[w116,w54,w6,w4,w5,w25],[w2,w54,w6,w4,w5,w25],[w54,w6,w4,w5,w55],[w6,w1,w4,w5,w25,w81],[w6,w4,w5,w138,w25,w81],[w116,w6,w4,w5,w25,w81],[w2,w6,w4,w5,w25,w81],[w6,w80,w4,w5,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_7 : LevelN true s6_T 5 s6_d_5_7 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 213 [18109501408178966274,2160128989531272812,159598518688673989,17662538180457472340,171525871325016336,3899537912623919444,11201892587631752962,2159003091133251412,16929224384345749381,4692242845959025359,3675045195720758292,2158942757397546081,235908948008610531,2157318908126896183,2157822863144464486,7157200002177512070,18410615181829857141,1172525925530800524,14923910876153388528,378884998695244303,1235466278657974017,6071751576639271391,2574053268188656095,2688099754930]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_8 : List (List Nat) := [[w6,w218,w5,w25],[w219,w6,w5,w25],[w6,w4,w92,w5,w81],[w6,w4,w220,w5,w25],[w178,w6,w4,w5,w25],[w6,w4,w5,w39,w25],[w6,w4,w58,w5,w25],[w93,w6,w1,w4,w5,w25],[w93,w6,w4,w5,w138,w25],[w93,w116,w6,w4,w5,w25],[w93,w2,w6,w4,w5,w25],[w93,w60,w6,w4,w5],[w6,w221,w5,w25],[w222,w6,w5,w25],[w6,w4,w5,w23,w25],[w6,w4,w23,w25],[w188,w6,w4,w5,w25],[w188,w6,w4,w25],[w84,w6,w1,w4,w5,w25],[w84,w6,w4,w5,w138,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_8 : LevelN true s6_T 5 s6_d_5_8 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 298 [1820744940247847392,16263417677572087854,17416902017142313777,2332324136331458333,2450487355317096736,16227720561110233360,17614782236579012083,17379765689244811136,2180307396304262941,17732100444975477011,8205312368358130717,451612723385680999,2686803855568040415,16078492174069997040,5508429017710983793,7430361374668038176,5425486487916737862,16213439115306471783,1576280623738486313,16133897149140730718,144539457966440305,2158723204061978450,2158441738574624056,9358295436535870520,17678098042763877878,1389393424577435677,7197091142167568414,1393079824145875423,6041611845874087454,2198283298541134133,16069524303961255968,17878711222587490161,29643]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_9 : List (List Nat) := [[w116,w84,w6,w4,w5,w25],[w2,w84,w6,w4,w5,w25],[w120,w84,w6,w4,w5],[w94,w84,w6,w4,w5],[w86,w6,w4,w5,w25],[w6,w1,w5,w138,w25],[w6,w1,w4,w5,w25,w55],[w60,w6,w1,w4,w5,w25],[w65,w6,w4,w5,w25],[w6,w80,w5,w138,w25],[w6,w4,w92,w5,w138,w25],[w6,w4,w5,w138,w25,w55],[w94,w6,w4,w5,w138,w25],[w60,w6,w4,w5,w138,w25],[w46,w6,w4,w5,w25],[w116,w2,w6,w5,w25],[w116,w91,w6,w5,w25],[w116,w6,w4,w92,w5,w25],[w116,w6,w4,w5,w25,w55],[w94,w116,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_9 : LevelN true s6_T 5 s6_d_5_9 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 268 [3970237467697159664,17396200424377278210,7026142094281550109,4868918323675278187,17474493405674480308,12205282374009460765,4914352011433440954,4513875522251258538,16082936048709202656,1467375027701137,10889134772318505519,7174085900912529887,689577547035873759,2158485819061371083,2644678536791711673,4913708737729924018,7052369808278301619,10511164662294715900,14928748730677850157,17950767581183216831,2157402201199485643,16078124576865902362,3034845752770974113,3399662725945753638,17293880031774310667,16102090501972881586,333793054095770001,17447008856698330610,7646544622277122589,2326705074663301599,11664041983136887300,8897456939077026306,412864339744]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_10 : List (List Nat) := [[w116,w60,w6,w4,w5,w25],[w89,w6,w4,w5,w25],[w6,w4,w5,w95],[w6,w4,w26,w5],[w2,w6,w4,w5,w25,w55],[w60,w2,w6,w4,w5,w25],[w76,w6,w4,w5,w25],[w6,w4,w5,w117,w25],[w43,w6,w4,w5,w25],[w6,w80,w4,w5,w55],[w96,w6,w4,w5,w25],[w6,w4,w97,w5,w25],[w98,w6,w4,w5,w25],[w118,w6,w4,w5,w25],[w6,w4,w5,w119,w25],[w6,w4,w82,w5,w25],[w120,w60,w6,w4,w5],[w90,w6,w4,w5,w25],[w6,w4,w5,w99,w25],[w6,w27,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_10 : LevelN true s6_T 5 s6_d_5_10 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 411 [21429803785068576,16306465813187002914,2171895166789428833,16317745832912731126,3842448051862455413,2158880508033879030,16125452880042078826,3399658597974501281,12856034872140366092,2157438557560656147,16092271019007532896,14479172453273964177,14923699771051733183,16073736589850042393,154604951220653217,366794842453273999,13448275682574663686,4916589032194905847,4911104551911143035,16095902589237994290,2173779568471375265,2207290578610104644,2003895332205633568,3459646331289214449,3399659450881942335,8173135070424858893,3166262466276667938,16101216066015879647,7052513999984722353,526360186180017649,2157628356510757952,257232354322280763,5432595089432146782,12877562867382875317,25933446135431714,1183830198600466978,3702485817229466625,5472511230321221411,2440090471775551967,17392976541434118658,23045086521682717,2747794199114965474,51]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_11 : List (List Nat) := [[w52,w6,w4,w5,w25],[w6,w4,w92,w5,w55],[w53,w6,w4,w5,w25],[w108,w6,w4,w5,w25],[w6,w145,w5,w25],[w6,w83,w5,w25],[w94,w60,w6,w4,w5],[w37,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_11 : LevelN true s6_T 5 s6_d_5_11 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 186 [5841647489924603955,12621042939821236051,6159549845328311908,14945109461256085749,5051382881825436094,153197375498614612,12633423852282647377,4886370540017628917,3076485349165358878,13903074344693732098,3148543330739447935,16136430407773893087,523673072155714129,16069157888063561502,16161481685685723985,2158770898817283189,16090085260856784779,4345695413683306161,15056396882573009411,1287967892843984671,1429413106]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5 : List (List Nat) := (((s6_d_5_0 ++ (s6_d_5_1 ++ s6_d_5_2)) ++ (s6_d_5_3 ++ (s6_d_5_4 ++ s6_d_5_5))) ++ ((s6_d_5_6 ++ (s6_d_5_7 ++ s6_d_5_8)) ++ (s6_d_5_9 ++ (s6_d_5_10 ++ s6_d_5_11))))
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append (LevelN_append s6_l_5_0 (LevelN_append s6_l_5_1 s6_l_5_2)) (LevelN_append s6_l_5_3 (LevelN_append s6_l_5_4 s6_l_5_5))) (LevelN_append (LevelN_append s6_l_5_6 (LevelN_append s6_l_5_7 s6_l_5_8)) (LevelN_append s6_l_5_9 (LevelN_append s6_l_5_10 s6_l_5_11))))
def s6_x_5 := toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5 : 228 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := [[w8,w6,w4,w5,w25],[w8,w6,w5,w25],[w6,w4,w111,w5,w25],[w15,w6,w4,w5,w25],[w15,w6,w5,w25],[w9,w6,w4,w5,w25],[w0,w6,w4,w5,w25],[w6,w4,w5,w12,w25],[w13,w6,w4,w5,w25],[w3,w6,w4,w5,w25],[w54,w6,w4,w5,w25],[w6,w4,w5,w25,w81],[w93,w6,w4,w5,w25],[w84,w6,w4,w5,w25],[w6,w1,w4,w5,w25],[w6,w4,w5,w138,w25],[w116,w6,w4,w5,w25],[w2,w6,w4,w5,w25],[w6,w80,w4,w5,w25],[w6,w4,w5,w25,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 879 [2199027202261504,48141773041893383,13835086443608392076,864708377057165323,13852135168113700060,1220875914553855247,5905379423132131569,13918059286137671853,1231205710335967747,17708460571932824383,2454760864901054275,6877527093582914546,1273120873581452837,5555505803799285776,6846080696224845569,17897168520259502630,17484085212262157715,12968272527089857173,17400806214912121919,282454147423584,68662305385087197,16167377385565454448,7925739403888022005,1193720404056762383,10114837881665050129,18275872346473746796,2663333886705996141,15059015720443538191,16227298692893184758,5980040621465903349,1301559114451654191,1670573709803451215,17724249781761415183,17325187225204363601,1198787326993035416,15634185616891784977,11311060845169963375,1648266696971981071,1869318137031511838,17613546203644556143,3429201323910131542,11466463847757358847,1184184374219775508,1558054024950707998,7394847873534611358,12247145550457730975,3481900782017963766,1230240121479733077,13110349021150580652,18405949260216470001,2257206472498519815,5720966675380130642,1545933686690514167,6890245815116144400,9164283728287254863,4643847215739377428,11317846783876444023,1328298072106914235,17762012187956732245,16225050294010267060,1490412068551135489,6553267199324684062,10013665114228594351,5997017159833024639,16189015762050580309,17795439514158645491,613560499893839,9179990427355643911,17460176628545728363,1341243600397365205,10013049486755959330,201237214268129024,5752500250123173922,281484223194414,360295666807606655,17482783516718145310,16179171213904224105,1436717764891964659,16929613818328645247,2175097272142922274,17739503157131672309,887126600940385849,645738922494657056,16194396634782636278,11521051239893722611,53829912639305015,3318219440537112320,3436338126251040261,6385900793761034274,81664232765990212,2685362408440988162,2134048121535]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := [[w120,w6,w4,w5,w25],[w91,w6,w4,w5,w25],[w6,w4,w92,w5,w25],[w6,w4,w5,w25,w55],[w94,w6,w4,w5,w25],[w60,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 307 [5472964520219512832,531176274997800960,5135747299704699999,7779202294505052917,10084653012582797858,17303428735373472290,240161511924248528,6003300639783907362,2261079963955158069,17883619545962337597,5931299213495580278,6004765068937355824,17029048437688324981,3418502426834236447,12247943287025950961,8364499486743208437,17656627595346411287,17665092616172553243,4717317699013133640,8236167994662436721,5904719888921771783,17451288968490644799,9175086256378294162,4995974501687447401,17002516950520532823,3194520348987172099,3674409410040631213,3095474045537681247,6138845022986943219,1505170839268341]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ s6_d_6_1)
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append s6_l_6_0 s6_l_6_1)
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 26 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 26) (nx := s6_x_6) (decHints s6_P 26 [11361628087936318955,3178675866871516348,17370221228808076348,5028640]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 15552990010311922178
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,8,[0,1,2,4],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(18374966859414961920,8,[0,1,2,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,9,12,14,16,18,20,23,24],[0,3,4,5,6,7,8,11,19,21])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,512,4096,16384,65536,262144,1048576,8388608,16777216]
def s7_QM : List Nat := [1,8,16,32,64,128,256,2048,524288,2097152]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_8 : List (List Nat) := [[w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [126944]) s7_cfg (LevelN_nil true s7_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 15625477333024561368
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,16,128]
def s8_QM : List Nat := [2,4,32]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 3 3 8 73 511 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 2 4 16 17 255 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w111,w12],[w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w6,w4,w12],[w9,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12306]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3841629100755137872
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[3,1,0],true),(18374966859414961920,3,[2,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,6,8,10,12,13],[0,5,7,9,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,64,256,1024,4096,8192]
def s10_QM : List Nat := [1,32,128,512,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 5 5 63 6 6 64 1090785345 68719476735 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,2,3,5,4]]
def s10_d_3 : List (List Nat) := [[w4,w5,w224,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w6,w4,w92,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 5 [204820]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 1) (nx := s10_x_4) (decHints s10_P 14 [3756811479578186208,53]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 6292187640553953106
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,16,64,256,512,1024]
def s11_QM : List Nat := [1,4,8,32,2048,8192]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 6 6 64 1090785345 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 17795682518166861558
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16,128]
def s12_QM : List Nat := [1,8]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 3 4 2 4 85 255 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,3]]
def s12_d_1 : List (List Nat) := [[w13,w138]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w6,w5,w138],[w13,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 2 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12321]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 17762467964101129856
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[7,9,10,12,13,14],[1,3,5,6,8])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,512,1024,4096,8192,16384]
def s13_QM : List Nat := [2,8,32,64,256]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 31 6 5 32 34636833 1073741823 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,1,0,2,4]]
def s13_d_3 : List (List Nat) := [[w101,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w8,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 3 [322]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 22 [3472295181490852628,31470130]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 18409870289111154556
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s12_B s12_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,4,5,6,8,15],[0,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,256,32768]
def s14_QM : List Nat := [1,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 3 7 2 4 5461 16383 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2016]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 1535750906632475984
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[4,6,8,10,12],[0,2,5,7,9,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,64,256,1024,4096]
def s15_QM : List Nat := [1,4,32,128,512,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 5 6 64 17043521 1073741823 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2016]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 2238323168904224528
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,256,512,4096]
def s16_QM : List Nat := [1,32,64,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 4 5 32 33825 1048575 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 3843634274957219074
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (4222189076152335,3,[1,0,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (2459565876494606882,4,[4,2,3],true) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (12297641735351828480,4,[2,3,1],true) := mkSlice (w := 17) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (18446462603027742720,6,[2,3,1,0],true) := mkSlice (w := 16) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (12297829382473034410,5,[4,2,3,1],true) := mkSlice (w := 1) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (3689348814741910323,8,[0,2,3,4],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SliceProp true s17_R s17_T (14355442858917939,3,[2,0,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_20 : SliceProp true s17_R s17_T (3689292520605548544,4,[2,3,0],true) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_21 : SliceProp true s17_R s17_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(17294086455919964160,3,[4,1,0],true),(5787213827046133840,4,[1,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(4222189076152335,3,[1,0,4],false),(16557098929935,4,[1,0,3],false),(1085102592571150095,5,[0,1,3,4],false),(2459565876494606882,4,[4,2,3],true),(4919131752989213764,4,[2,3,4],false),(12297641735351828480,4,[2,3,1],true),(18374686483949813760,3,[2,1,0],true),(13889313184910721216,4,[0,3,4],false),(17361376567555522560,3,[3,1,0],true),(18446462603027742720,6,[2,3,1,0],true),(12297829382473034410,5,[4,2,3,1],true),(3689348814741910323,8,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(3472328296227680304,4,[0,3,4],false),(56294136361779,4,[2,0,3],false),(71777214294589695,4,[1,2,0,4],false),(14355442858917939,3,[2,0,4],false),(3689292520605548544,4,[2,3,0],true),(217020518514230019,4,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_21
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(0,0,2)]),(8,[]),(9,[]),(10,[]),(11,[]),(2,[(2,2,3)]),(5,[(2,0,1)]),(6,[(0,0,1)]),(12,[]),(13,[]),(7,[(0,0,1)]),(14,[(1,0,2),(0,4,1)]),(15,[]),(2,[(1,0,2),(2,4,1)]),(16,[]),(17,[(3,0,1)]),(14,[]),(6,[(0,0,2)]),(6,[(3,0,2),(3,3,1)]),(10,[(3,0,2)]),(4,[(1,0,2)]),(17,[]),(12,[(0,0,1),(3,4,3)]),(18,[]),(1,[(0,0,1)]),(19,[]),(2,[(0,2,3),(1,4,0)]),(6,[(3,0,2)]),(2,[(1,0,2)]),(7,[(3,0,2)]),(7,[]),(14,[(0,1,2),(0,0,1)]),(20,[(0,0,2)]),(21,[]),(21,[(1,1,2)]),(2,[(3,1,2)]),(14,[(0,1,2),(2,0,1)]),(2,[(0,2,3)]),(20,[(3,0,2)]),(14,[(1,2,3),(0,0,2)]),(14,[(3,2,3),(3,1,2)]),(14,[(0,1,2)]),(12,[(3,0,1)]),(10,[(1,0,1)]),(1,[(0,0,2)]),(12,[(0,0,1)]),(20,[]),(14,[(2,0,2)]),(14,[(2,1,2)]),(10,[(3,0,1)]),(10,[(1,0,2)]),(17,[(1,0,2)]),(14,[(0,1,2),(1,4,0)]),(14,[(0,1,2),(3,4,0)]),(1,[(3,0,1)]),(14,[(2,2,3),(3,2,3)]),(14,[(3,1,2),(3,4,0)]),(14,[(0,0,1),(3,4,2)]),(14,[(0,0,1),(1,4,2)]),(14,[(1,2,3),(0,0,1)]),(14,[(2,2,3),(0,0,1)]),(14,[(1,0,1),(0,4,2)]),(14,[(0,2,3),(1,0,1)]),(14,[(3,2,3),(1,0,1)]),(14,[(2,0,1),(1,4,2)]),(14,[(0,1,3),(2,0,1)]),(14,[(0,2,3),(2,0,1)]),(14,[(1,2,3),(2,0,1)]),(14,[(2,2,3),(2,0,1)]),(14,[(3,2,3),(2,0,1)]),(14,[(3,0,1),(3,4,2)]),(14,[(1,0,2),(0,0,2)]),(14,[(3,0,2),(2,0,2)]),(14,[(3,2,3),(0,0,2)]),(14,[(3,0,3),(3,4,2)]),(14,[(0,1,2),(1,0,2)]),(14,[(0,1,2),(1,1,2)]),(14,[(2,1,2),(1,0,2)]),(14,[(3,1,2),(1,0,2)]),(14,[(1,0,2),(2,4,1)]),(14,[(0,1,3),(1,0,2)]),(14,[(3,1,3),(1,0,2)]),(14,[(0,2,3),(1,0,2)]),(14,[(3,2,3),(1,0,2)]),(14,[(3,0,3),(1,4,2)]),(14,[(2,0,2),(3,4,3)]),(14,[(0,2,3),(2,0,2)]),(14,[(1,2,3),(2,0,2)]),(14,[(2,2,3),(2,0,2)]),(14,[(3,2,3),(2,0,2)]),(14,[(2,1,2),(3,0,2)]),(14,[(3,0,2),(0,1,3)]),(14,[(3,1,3),(3,0,2)]),(14,[(3,2,3),(3,0,2)]),(14,[(0,1,2),(1,0,3)]),(14,[(3,1,2),(1,0,3)]),(14,[(0,1,3),(1,0,3)]),(14,[(1,0,3),(0,4,1)]),(14,[(0,2,3),(1,0,3)]),(14,[(1,0,3),(0,4,2)]),(14,[(1,0,3),(2,4,2)]),(14,[(2,1,3),(3,0,3)]),(14,[(2,2,3),(3,0,3)]),(14,[(0,1,2),(2,1,2)]),(14,[(0,1,3),(3,4,2)]),(14,[(0,1,2),(1,2,3)]),(14,[(0,1,3),(1,1,2)]),(14,[(1,2,3),(1,1,2)]),(14,[(0,1,3),(1,4,2)]),(14,[(3,2,3),(1,1,2)]),(14,[(2,1,2),(3,4,0)]),(14,[(3,1,2),(2,1,2)]),(14,[(1,2,3),(2,1,2)]),(14,[(2,2,3),(2,1,2)]),(14,[(3,1,2)]),(14,[(3,1,2),(3,4,3)]),(14,[(1,2,3),(3,1,2)]),(14,[(0,1,3),(1,2,3)]),(14,[(2,1,3),(1,4,2)]),(14,[(2,1,3),(3,4,2)]),(14,[(2,1,3),(3,2,3)]),(14,[(3,1,3),(3,4,2)]),(14,[(0,2,3),(1,2,3)]),(14,[(2,2,3)]),(14,[(2,2,3),(1,4,1)]),(14,[(2,2,3),(3,4,1)]),(14,[(3,2,3),(3,4,1)]),(14,[(0,0,1)]),(14,[(3,0,1)]),(14,[(1,0,1)]),(14,[(2,0,1)]),(14,[(0,0,2)]),(14,[(3,0,2)]),(14,[(1,0,2)]),(14,[(0,0,3)]),(14,[(3,0,3)]),(14,[(1,0,3)]),(14,[(2,0,3)]),(14,[(1,1,2)]),(14,[(0,1,3)]),(14,[(1,1,3)]),(14,[(2,1,3)]),(14,[(3,1,3)]),(14,[(0,2,3)]),(14,[(3,2,3)]),(14,[(1,2,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,8,10,12,14,16,17,18,20,22,24,26,28,29],[0,2,3,4,5,6,7,9,11,13,15,19,21,23,25,27,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,256,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,536870912]
def s17_QM : List Nat := [1,4,8,16,32,64,128,512,2048,8192,32768,524288,2097152,8388608,33554432,134217728,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 153 153 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[4,5,8,1,2,16,15,0,30,37,3,19,17,9,23,6],[10,28,35,18,22,32,11,40,54,48,55,12,59,49,13,27],[20,52,42,80,53,83,44,38,43,153,14,140,154,156,157,160],[47,139,21,155,158,161,62,111,146,159,168,203,221,222,281,142],[150,151,7,26,162,163,164,169,176,186,200,208,209,210,211,214],[216,223,242,252,112,135,24,171,174,184,185,189,190,194,202,207],[220,231,249,255,258,263,268,272,278,288,91,115,130,165,166,167],[170,173,175,179,183,193,196,197,212,213,218,226,230,232,235,240],[244,245,246,247,248,251,254,256,257,259,261,262,265,266,269,270],[271,273,274,275,276,277,279,285,286,287,289,290,81,316,325,143],[152,29,172,177,178,180,181,46,187,188,191,198,201,204,206,217],[219,224,228,233,234,237,238,250,253,260,267,282,283,284,294,64],[65,78,92,304,320,321,324,326,336,341,342,350,360,362,382,383],[390,110,25,34,39,182,192,50,195,205,215,58,225,227,229,236],[239,243,264,280,292,293,79,87,300,306,309,310,311,312,314,317],[323,327,333,338,339,340,345,349,369,374,103,393,395,397,398,416],[417,134,138,141,148,33,199,56,241,291,295]]
def s17_d_4 : List (List Nat) := [[w225,w226,w6,w4,w25],[w225,w227,w6,w4,w30],[w228,w6,w4,w229,w25],[w230,w6,w4,w231,w55],[w6,w232,w233,w25,w223],[w230,w108,w4,w234,w25],[w230,w6,w145,w234,w25],[w230,w37,w4,w5,w235],[w230,w6,w236,w5,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [7]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 9 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w6,w4,w237,w25,w216],[w6,w4,w238,w216,w223],[w239,w6,w4,w5,w25,w223],[w240,w217,w6,w4,w5,w223],[w241,w6,w4,w92,w25,w223],[w226,w6,w4,w234,w25],[w225,w0,w6,w4,w25,w242],[w240,w0,w6,w4,w234,w25],[w243,w6,w4,w5,w30,w223],[w244,w6,w4,w5,w25,w223],[w227,w6,w4,w234,w25,w30],[w73,w6,w92,w25,w223],[w73,w6,w234,w25,w223],[w225,w6,w4,w30,w223],[w6,w4,w5,w245,w246,w25],[w13,w6,w4,w231,w25,w242],[w13,w225,w227,w6,w4,w25],[w247,w6,w92,w25,w223],[w248,w6,w4,w92,w25,w223],[w225,w6,w4,w150,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 74 [753299470818952243,17023254749740548368,8584378824294446903,3110704155362244395,2101787337832509927,8341192909679700779,72054588]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w6,w4,w150,w234,w25,w249],[w13,w230,w4,w234,w25],[w250,w6,w4,w234,w25],[w251,w252,w4,w5,w25,w223],[w251,w218,w5,w25,w223],[w219,w251,w5,w25,w223],[w251,w4,w220,w25,w223],[w178,w251,w4,w25,w223],[w253,w251,w4,w5,w25,w223],[w251,w254,w4,w5,w25,w223],[w255,w6,w4,w5,w235,w25],[w54,w6,w4,w5,w235,w256],[w54,w6,w4,w5,w257,w249],[w219,w6,w231,w5,w25,w223],[w225,w219,w6,w5,w25,w223],[w258,w6,w4,w5,w25,w223],[w6,w236,w220,w25,w223],[w6,w236,w5,w235,w81,w223],[w4,w5,w237,w259,w25,w81],[w2,w6,w4,w237,w25,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 34 [7369048365930915836,1567828312365347328,100723288180484]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w178,w6,w4,w260,w261,w25],[w6,w4,w262,w5,w25,w223],[w263,w2,w6,w4,w25,w223],[w2,w6,w4,w264,w25,w223],[w251,w4,w5,w25,w265],[w6,w266,w267,w5,w25,w265],[w6,w4,w268,w269,w25,w265],[w84,w251,w4,w5,w25,w270],[w251,w4,w5,w25,w270],[w6,w4,w271,w5,w235,w249],[w93,w230,w4,w5,w235],[w6,w4,w271,w229,w25,w223],[w93,w272,w4,w229,w25,w223],[w273,w6,w4,w5,w25,w223],[w274,w84,w6,w4,w55,w223],[w275,w84,w6,w145,w25,w223],[w276,w84,w37,w4,w5,w223],[w276,w84,w6,w236,w5,w223],[w6,w145,w234,w25,w242],[w6,w4,w234,w25,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 47 [4478621339010929186,8871853436186073883,12694287253698454135,306772725655350018]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w6,w236,w278,w25,w223],[w6,w236,w5,w235,w25,w242],[w2,w6,w4,w279,w25,w223],[w6,w4,w5,w279,w235,w25],[w225,w2,w6,w4,w25,w242],[w240,w2,w6,w4,w234,w25],[w6,w280,w278,w25,w223],[w6,w4,w5,w281,w256],[w6,w4,w229,w25,w256],[w225,w227,w6,w4,w25,w55],[w282,w283,w6,w4,w5,w25],[w282,w227,w6,w236,w5,w25],[w225,w284,w6,w4,w5,w25],[w225,w227,w6,w285,w5,w25],[w227,w6,w4,w229,w25,w213],[w91,w227,w6,w4,w229,w25],[w286,w6,w4,w5,w25,w223],[w287,w6,w4,w25,w223],[w6,w4,w231,w55,w249],[w230,w6,w4,w231,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 57 [2467416670049354679,13956797025857544038,7998684123113719476,8619890237272930982,799827876161325]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w288,w6,w4,w5,w25],[w274,w53,w6,w4,w25,w223],[w53,w6,w4,w92,w223,w249],[w6,w233,w92,w25,w223],[w42,w6,w232,w4,w25,w223],[w42,w6,w233,w25,w223],[w42,w6,w289,w25,w223],[w230,w6,w4,w92,w55,w223],[w290,w6,w4,w92,w223,w249],[w6,w291,w4,w92,w55,w223],[w292,w6,w4,w5,w25,w223],[w6,w293,w234,w25,w223],[w230,w6,w4,w234,w25,w55],[w6,w294,w4,w234,w25,w55],[w230,w6,w4,w5,w235,w55],[w230,w6,w4,w5,w25,w295],[w60,w6,w296,w145,w25,w223],[w42,w6,w296,w4,w25,w223],[w225,w108,w6,w4,w25,w223],[w108,w6,w4,w234,w25,w249]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 53 [8494274967402645360,1978689319402633127,11733947955439170759,15511197193299348400,42245206018]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w297,w6,w4,w5,w25,w223],[w230,w108,w4,w5,w25,w223],[w108,w291,w4,w5,w25,w223],[w42,w6,w145,w25,w223],[w6,w145,w237,w25],[w225,w6,w145,w25,w223],[w6,w145,w234,w25,w249],[w6,w145,w238,w25,w223],[w230,w6,w145,w5,w25,w223],[w6,w291,w145,w5,w25,w223],[w230,w6,w4,w5,w25,w257],[w42,w6,w83,w25,w223],[w94,w230,w6,w4,w234,w25],[w37,w6,w4,w5,w235,w249],[w230,w37,w4,w5,w25,w223],[w298,w6,w4,w5,w25,w223],[w37,w6,w4,w229,w25,w223],[w37,w294,w4,w5,w25,w223],[w6,w236,w5,w25,w299,w223],[w6,w236,w5,w235,w249]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 85 [11664356411081586589,1919061926149491319,196472532352632577,12067958634423611399,17121972685228740864,5335546227105531654,126323415]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w230,w6,w236,w5,w25,w223],[w6,w291,w236,w5,w25,w223],[w6,w236,w229,w25,w223],[w6,w294,w236,w5,w25,w223],[w230,w6,w4,w5,w237,w25],[w6,w291,w4,w5,w237,w25],[w6,w300,w4,w5,w237,w25],[w6,w4,w301,w5,w25,w223],[w60,w230,w6,w4,w5,w235],[w302,w6,w4,w5,w25,w223],[w6,w300,w285,w5,w25,w223],[w303,w6,w304,w5,w25,w223],[w303,w6,w4,w229,w25,w223],[w6,w285,w229,w25,w223],[w225,w230,w6,w4,w5,w25],[w225,w6,w294,w4,w5,w25],[w305,w230,w6,w4,w5,w25],[w306,w307,w6,w4,w5,w25],[w306,w6,w4,w308,w5,w25],[w306,w15,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 38 [1442285496713395117,13216610046570642127,7531368435400287429,460295]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w276,w15,w6,w4,w229,w25],[w306,w309,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 2 [1951]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ s17_d_5_3)) ++ ((s17_d_5_4 ++ s17_d_5_5) ++ (s17_d_5_6 ++ s17_d_5_7)))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 s17_l_5_3)) (LevelN_append (LevelN_append s17_l_5_4 s17_l_5_5) (LevelN_append s17_l_5_6 s17_l_5_7)))
def s17_x_5 := toC16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5 : 142 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w6,w4,w92,w25,w216,w223],[w6,w4,w92,w216,w223],[w60,w6,w4,w25,w216,w223],[w6,w4,w220,w25,w216,w223],[w6,w4,w234,w25,w216,w223],[w275,w6,w4,w25,w216,w223],[w6,w310,w5,w25,w223],[w6,w4,w5,w25,w311],[w217,w6,w4,w5,w25,w81,w223],[w217,w6,w4,w5,w25,w223,w312],[w217,w6,w4,w5,w25,w223,w242],[w217,w6,w4,w5,w25,w223,w249],[w6,w4,w5,w25,w313,w223],[w314,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w315,w223],[w316,w6,w4,w5,w25,w223],[w282,w317,w6,w4,w5,w25],[w62,w6,w4,w25,w223],[w0,w6,w4,w318,w25,w223],[w241,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 398 [12758164969657508723,12905963995588014871,11664637540235943441,16153869877663348507,17007764485371836338,5995135604787463219,1276965901172847995,1242431715829447454,2169094148272636979,504410859412001050,4914290477592860478,801078976499027447,801097437995458846,3665980756591763486,13339118800594919710,9534648580751498129,7495679730930358699,3458814542431828182,12948046504462202163,12732717751372635664,9345025859699741616,809252907741544465,1184465395640189249,4936291585193883240,2459000585212395780,506092081174948123,5791154277902913860,153124724255340805,4733764043156953924,12731873720794226692,459389431737303379,9627124930679269]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w0,w6,w4,w92,w25,w81,w223],[w6,w4,w5,w319,w25,w223],[w226,w6,w4,w5,w25,w223],[w0,w6,w4,w234,w25,w242],[w240,w0,w6,w4,w5,w25,w223],[w0,w6,w4,w237,w25],[w60,w0,w6,w4,w25,w223,w249],[w225,w0,w6,w4,w25,w223],[w0,w6,w4,w234,w25,w249],[w0,w6,w4,w238,w25,w223],[w320,w6,w4,w5,w25,w223],[w321,w6,w4,w5,w25,w223],[w67,w6,w5,w235,w25,w223],[w276,w67,w6,w5,w25,w223],[w322,w6,w4,w5,w25,w223],[w6,w4,w5,w323,w25,w223],[w84,w6,w4,w5,w25,w30,w223],[w227,w6,w4,w5,w25,w30,w223],[w73,w6,w5,w25,w30,w223],[w73,w6,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 446 [6130829914427637109,1953167211614665621,4689411025643061585,4254506621281044064,4918520644590916624,11313095049913304336,2306599477443567616,1500297828182909085,307455532150822797,16149398094321943984,2164680403416260145,12270995141640063391,14631091557282958155,16077851357156020641,153650565346232608,686119754662410,11940367193852608983,795794932672500036,16145405832372437307,1418828168493940771,148619891779322946,12732996324507556336,8224765081203057956,14003134587988570594,153811173150803011,7008748569695072273,1162456607423202884,4702051834170902288,5427702866703828580,6434246452776195929,16263544515744631311,8943721215407233936,16192458756841387819,10500454318880821693,4574668174109145371,2018096546524018]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w6,w4,w92,w25,w30,w223],[w6,w4,w234,w25,w30,w223],[w6,w4,w5,w17,w25,w223,w242],[w227,w6,w4,w5,w17,w25,w223],[w6,w4,w5,w245,w25,w242],[w6,w4,w5,w25,w324,w223],[w325,w6,w4,w5,w25,w223],[w6,w4,w5,w245,w25,w249],[w282,w6,w4,w5,w245,w25],[w6,w4,w5,w245,w25,w81],[w84,w6,w4,w5,w245,w25],[w6,w4,w5,w245,w25,w324],[w325,w6,w4,w5,w245,w25],[w13,w6,w4,w220,w25,w223],[w13,w84,w6,w4,w92,w25,w223],[w13,w6,w4,w92,w25,w223,w242],[w13,w6,w4,w234,w25,w242],[w13,w6,w4,w278,w25,w223],[w13,w6,w4,w5,w235,w25,w242],[w13,w6,w4,w5,w246,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 414 [1112865982929113395,17487779943309585995,4551832089357134752,2462118738912260786,12323931499888788011,8648889857437205673,10383893580616697352,2595249902027155122,7161693332452719364,16159268406426274619,4266712322950824052,1172203894424527032,9358685926408601601,288232240867041792,12837822166435235844,6917564213158348473,2961990996178706544,4773886113647108715,4902486717257986080,1953209985844558592,301180111034196771,13381076507519557124,4665847529216905659,512860258116304964,8624772307375141136,5985654569076655995,3837405326279291136,2592947975036329040,2466776130164634290,11757545492035875095,1153855080473059360,359496333429289291,71486499465988]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w13,w243,w6,w4,w5,w25,w223],[w13,w227,w6,w4,w234,w25],[w6,w4,w92,w146,w25,w223],[w13,w6,w4,w231,w25,w223],[w13,w274,w6,w4,w25,w223],[w282,w13,w6,w4,w92,w25,w223],[w13,w225,w6,w4,w25,w223],[w13,w6,w4,w234,w25,w249],[w276,w13,w6,w4,w234,w25],[w6,w4,w5,w25,w326,w223],[w13,w4,w5,w25,w299,w223],[w6,w4,w5,w327,w25,w223],[w13,w230,w4,w5,w25,w223],[w13,w6,w4,w328,w25,w223],[w248,w6,w4,w5,w25,w223],[w13,w6,w4,w229,w25,w223],[w250,w6,w4,w5,w25,w223],[w13,w6,w4,w329,w25,w223],[w6,w330,w5,w25,w223],[w6,w4,w5,w25,w331,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 468 [216524800544510196,4756822584683331741,12759573020057534580,1446804742527366929,3110610520847225920,13928244951676702908,5773185573727531024,1966981703440550656,1234745764738700508,876851669894219631,1246172991571318030,33508783934409844,16318342619428512752,8356147642408358385,8768510674658656768,12694241080359548674,50296831664698035,5063735117513752875,38286095536009223,1160467475804053536,809252907707859025,7089870053661163841,7377590348500267636,2509052680042795351,27064964716630311,4257697430624080209,4900217953380403979,2368645070074569280,869601693627707597,2342631259843005643,1207328707762577504,1418828168436912164,17429005629730996548,536341544688418931,1289438248893218823,135303569250313502,4284246942168768798,68194971368203]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w6,w332,w4,w5,w25,w223],[w252,w54,w4,w5,w25,w81,w223],[w282,w252,w6,w4,w5,w25],[w251,w6,w4,w5,w25,w223],[w54,w6,w4,w220,w25,w223],[w251,w6,w4,w5,w223],[w251,w54,w4,w5,w25,w81,w223],[w251,w54,w4,w5,w25,w223],[w251,w4,w5,w25,w81,w223],[w251,w4,w5,w25,w223],[w219,w54,w5,w25,w81,w223],[w54,w4,w220,w25,w81,w223],[w178,w54,w4,w25,w81,w223],[w255,w6,w4,w5,w25,w223],[w54,w6,w4,w278,w25,w223],[w54,w6,w4,w5,w235,w25,w242],[w240,w54,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w333,w223],[w54,w6,w4,w5,w25,w256,w223],[w227,w54,w6,w4,w5,w235,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 369 [1418828168509592037,17294126824933154878,16149946272904774352,12732720145302052962,5982575113214890928,5932706725555819347,5989261813753166162,2329794457394944907,10512846509003060482,16401636924541442843,2185154680346467873,17449290456203040899,10761473719214925264,12030580632726247157,11761796498597237331,3696234776763532117,3064480271781362057,6444467814898214962,3843891939171783093,6171889948734862645,4254506622355067475,5779919459508556865,5419293337615184414,3841682655170663603,3843021846682531333,809252907500504405,2499603768087417266,12961914252148498435,906895154]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w54,w4,w5,w224,w25,w223],[w274,w54,w6,w4,w5,w25,w223],[w54,w6,w4,w92,w5,w223,w249],[w6,w334,w4,w5,w25,w223],[w54,w6,w4,w5,w25,w257,w223],[w94,w54,w6,w4,w5,w223,w249],[w6,w4,w5,w335,w25,w223],[w336,w6,w4,w5,w25,w223],[w54,w337,w4,w5,w25,w223],[w54,w4,w5,w25,w299,w223],[w54,w6,w4,w5,w235,w249],[w338,w54,w6,w4,w5,w25,w223],[w338,w6,w4,w5,w25,w223],[w54,w291,w4,w5,w25,w223],[w54,w6,w4,w229,w25,w223],[w6,w4,w5,w25,w270,w81],[w93,w6,w4,w220,w25,w223],[w219,w6,w220,w5,w25,w223],[w219,w6,w220,w25,w223],[w178,w219,w6,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 334 [5201184449476515857,12930187784565000194,365162397623693491,3470874719633834086,3545241374461198111,1445853051896869793,12948430726675894612,4901342810194817200,9976993065058115104,8695088048221739093,8431453744014722664,4905458692112016904,9404262729495412817,1925477417822348629,9376503660009365898,12867260987936506338,2522580954147566118,1984771504969232931,224652581257287859,13098922591441474864,13959320346702870712,13308670291437100581,16509678027629179320,13097793477812533113,6175247034562125396,16311564932753083166,1]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w219,w6,w92,w5,w25,w223],[w94,w219,w6,w5,w25,w223],[w219,w6,w234,w5,w25,w223],[w219,w6,w5,w235,w25,w223],[w276,w219,w6,w5,w25,w223],[w6,w4,w231,w5,w25,w81,w223],[w6,w4,w92,w81,w55,w223],[w53,w4,w5,w25,w81,w223],[w6,w4,w220,w25,w55,w223],[w108,w4,w5,w25,w81,w223],[w6,w145,w5,w25,w81,w223],[w6,w236,w5,w25,w81,w223],[w6,w4,w339,w5,w25,w223],[w6,w4,w5,w237,w25,w81,w223],[w6,w4,w5,w237,w25,w81],[w60,w6,w4,w220,w25,w223],[w60,w6,w4,w5,w235,w81,w223],[w178,w6,w4,w220,w25,w223],[w6,w4,w5,w261,w25,w81],[w178,w6,w4,w261,w25,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 510 [5887627599316486923,8227530458615192347,13219389504501872476,8486408364036829360,12733694256242699042,5931903876720799924,3109116996405490658,12734122247049060907,6692615287623851816,8408421844434181163,2819945808997470731,16644758432093710119,8578929822791352619,12760794202555751291,5150844151730976535,10040693125828724660,76587243734272891,12903218890971239710,1979738551041930034,16648559571946404123,12805751879025235729,1953304961815328513,1043440454874127737,1365492816111993591,9834508367739712711,8866304208474978107,96241440258070299,6935644148325658726,3744452488422949568,11225775924294748216,506509115849668279,6319460331114968068,13238243346049895221,2162299223873665208,17294130095859381057,12806180519444394514,8871563602194421943,5437897904412185600,16299148147806651575,12837144170892085169,2595201516426124069,2484856842983506436,14347944096619280311,11814545301966761935,2341666]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w178,w6,w4,w235,w25,w223],[w276,w178,w6,w4,w25,w223],[w340,w4,w234,w5,w25,w81,w223],[w340,w4,w5,w25,w81,w223],[w225,w6,w4,w5,w25,w81,w223],[w263,w6,w4,w5,w25,w223],[w6,w4,w264,w5,w25,w223],[w341,w6,w4,w5,w25,w223],[w309,w4,w5,w25,w81,w223],[w6,w342,w5,w25,w223],[w6,w4,w343,w25,w223],[w6,w4,w5,w25,w270,w265],[w93,w6,w4,w269,w25,w223],[w93,w84,w4,w5,w25,w265],[w93,w6,w266,w5,w25,w265],[w93,w6,w4,w269,w25,w265],[w6,w4,w92,w5,w25,w265],[w94,w6,w4,w5,w25,w265],[w93,w84,w4,w5,w25,w270],[w6,w4,w5,w25,w270,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 447 [12836707182770406068,8390736560654693044,2819899285643285063,2465861606842705778,9887985682198963,15490895844217502040,12732715550412685611,2599475373003580336,3159833355001052006,12948379255488782891,1353885515328304048,8869383458611348033,1418828168426816039,9224135518836818244,16501227715753767394,16149357812183801345,2166759316569267805,3593975933512152907,1986572328928174562,144646879712537385,3618363034879337218,153469497111940914,8229169653344331362,2971851433888726819,3521704654813071353,2459442733147918883,14932726463272645411,8224503257578484267,12906034194919138083,3708264331754260161,1986570615770016823,16336358168007051767,10484363384860128112,157628371522429747,1955243012098359328,2337969321690914962]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w6,w4,w5,w25,w270,w249],[w282,w6,w4,w5,w25,w270],[w84,w6,w4,w5,w25,w270],[w6,w4,w5,w25,w270,w256],[w93,w84,w251,w4,w5,w25,w223],[w93,w251,w4,w5,w25,w223],[w84,w251,w4,w5,w25,w223],[w93,w84,w4,w5,w235,w223],[w93,w276,w84,w4,w5,w223],[w93,w6,w4,w278,w25,w223],[w93,w243,w6,w4,w5,w25,w223],[w93,w227,w6,w4,w5,w235,w25],[w93,w6,w4,w231,w5,w25,w223],[w282,w93,w6,w4,w92,w5,w223],[w93,w296,w4,w5,w25,w223],[w6,w4,w5,w344,w25,w223],[w93,w4,w234,w5,w345,w25,w223],[w93,w4,w5,w345,w25,w223],[w93,w225,w6,w4,w5,w25,w223],[w346,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 321 [1774619051274722,3467890027119359202,767117165077472,3603496055928397826,12908198491282481840,13230206964067414449,2675666119797993913,6133402660338220815,3841991780635767347,6508639025349620408,12817854914987446872,2893406798866816546,5853467077262922535,7301798789598568965,1310309114772291621,1248344491468811307,3567188684728115285,12948046547445550899,3112903518010260400,1690035572759154995,3459644489588617233,198916939077248331,809276920089484120,4908947031810194187,490496733187]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w93,w6,w4,w5,w235,w249],[w93,w230,w4,w5,w25,w223],[w93,w6,w4,w229,w5,w25,w223],[w93,w6,w4,w229,w25,w223],[w93,w294,w4,w5,w25,w223],[w60,w188,w6,w4,w25,w223],[w52,w84,w4,w5,w25,w223],[w274,w84,w6,w4,w5,w25,w223],[w84,w6,w4,w92,w55,w223],[w276,w84,w6,w4,w5,w55,w223],[w84,w6,w145,w5,w25,w223],[w84,w6,w4,w5,w25,w257,w223],[w94,w275,w84,w6,w4,w25,w223],[w84,w37,w4,w5,w25,w223],[w84,w6,w236,w5,w25,w223],[w84,w6,w4,w5,w237,w25,w223],[w84,w6,w4,w5,w237,w25],[w276,w60,w84,w6,w4,w5,w223],[w6,w4,w5,w347,w25,w223],[w348,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 326 [2307848666455682856,8596060120384802590,16666561448119772503,13912758420841113377,12862046512481702576,7377461481077152434,6158459360897007659,6131693942598562309,4683752413200693384,17906614713235620187,13277440136313784422,9345870313125282887,796006387848327043,12727929127367569915,8776996284341105,9531789454864461923,10426035977949513048,9477909578781307976,412941667017132059,9267147685637423808,9455448755105989700,2238834959013525560,4254559292919730466,6072651653176181003,5193847992109185861,2579714653136773508]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w84,w6,w4,w5,w25,w349,w223],[w350,w84,w4,w5,w25,w223],[w276,w338,w6,w4,w5,w25,w223],[w351,w6,w4,w5,w25],[w352,w6,w92,w5,w25,w223],[w94,w352,w6,w5,w25,w223],[w52,w4,w5,w25,w223,w242],[w6,w4,w231,w5,w25,w242],[w353,w6,w4,w5,w25,w223],[w6,w4,w234,w25,w55,w242],[w6,w4,w278,w25,w55,w223],[w6,w4,w5,w25,w295,w242],[w6,w4,w5,w25,w354,w223],[w6,w145,w5,w25,w223,w242],[w6,w4,w5,w25,w257,w242],[w6,w4,w5,w25,w277,w223],[w94,w6,w4,w234,w25,w242],[w6,w236,w5,w25,w223,w242],[w6,w4,w5,w237,w25,w242],[w6,w4,w5,w279,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 502 [9583803094724322099,2170772411874567792,13331552228701700581,5407498289013595025,3110609771778346523,3110680484467399515,795777099551673179,7353862912107828507,12889354970949422635,7999256059142631169,12686587580708489350,13847442983360686849,12948130504443429558,5072201376592015536,8205682177489264753,3687355366836994099,13057400093692882947,3665949068380709684,4846999110545316608,4254559161417758560,7017632145042651659,10383893373080856129,193667500184685355,8947246188525007344,1945607931674731184,8503553728975123120,4263566343439198983,4616946130021464843,5063735741289605953,2162606815994449921,12685865179288895494,14065717109971747506,10428045050269879348,4849883921974868235,217078262347865923,6587477193451909123,296677925517548443,302718057563554868,809446424314065668,1815196030098672443,1612626402211873068,48730504127555]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w60,w6,w4,w278,w25,w223],[w60,w6,w4,w5,w235,w25,w242],[w225,w6,w4,w5,w25,w242],[w240,w6,w4,w234,w5,w25],[w6,w4,w5,w25,w355,w223],[w356,w6,w4,w5,w25,w223],[w6,w4,w278,w25,w355,w223],[w356,w6,w4,w278,w25,w223],[w305,w6,w4,w5,w25,w242],[w357,w6,w4,w5,w235,w25],[w240,w6,w4,w5,w235,w25],[w227,w6,w4,w5,w358,w25],[w6,w4,w359,w5,w25,w223],[w360,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w361,w223],[w362,w6,w4,w5,w25,w223],[w60,w363,w6,w4,w25,w223],[w243,w6,w4,w5,w25,w256,w223],[w6,w4,w234,w5,w25,w256],[w364,w6,w4,w5,w25,w256]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 432 [13020819391371228499,6575569942106673460,3121546524174184817,14028918566342603575,846346033422140930,3099233197352287152,8589269388211195436,8016251374870611060,809333279801718646,1225387985736895291,16192757629162882048,2327535140158336,5980799551344980292,1880848892659714899,18210950735627944208,6962583828544858711,310138711511520,3098523849173048067,7351563953551618091,2463011625104486402,2169365029409908343,809293403595879168,91870880560515899,795794634910478352,3463269643632001339,1203499811324903904,4630827485464762129,9240845135010575445,5418733399488595012,1663433618198892875,8768638638427603456,522418039690392544,7071618986596068868,1140881078]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w6,w4,w5,w235,w25,w256],[w6,w4,w5,w235,w256],[w282,w6,w4,w5,w25,w256],[w365,w6,w4,w5,w25,w223],[w227,w6,w4,w234,w25,w55],[w282,w227,w6,w4,w5,w25,w55],[w283,w6,w4,w5,w25,w223],[w227,w6,w236,w5,w25,w223],[w282,w60,w227,w6,w4,w5,w25],[w225,w227,w6,w4,w5,w25],[w227,w6,w366,w5,w25],[w227,w6,w4,w5,w281,w25],[w227,w6,w367,w5,w25],[w227,w6,w4,w229,w25],[w368,w6,w92,w5,w25,w223],[w368,w6,w5,w25,w223],[w6,w4,w92,w5,w25,w369],[w6,w4,w5,w370,w25],[w282,w52,w6,w4,w5,w25,w223],[w108,w6,w4,w92,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 384 [16171150396321377823,6774094616309407780,483989307022323231,2585084809659425438,12949087261721802338,4899935091713880240,306252764105683424,13547014230061824,795794932672497679,307423519863750971,10613966121876910848,3690831300299131659,468176668651631436,12640311061278392560,7717922572858490881,1080987067747410160,3017519365591402172,13338415113152094238,5978247043964349953,2766967198062862848,1986572438707177214,9080946252501749580,135739116582076687,16174668849717157662,14105753152644039105,4349366991450821041,14203258369857537826,2171263558091129793,2332343179791157733,488288923914612739,208010020791911168,16148661114199204734,14055155786873810761,4904756105838528019,5117064977]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w6,w145,w92,w25,w223],[w4,w5,w371,w25,w223],[w372,w4,w5,w25,w223],[w6,w4,w231,w25,w55,w223],[w6,w4,w231,w5,w25,w249],[w274,w6,w4,w25,w55,w223],[w282,w274,w6,w4,w5,w25],[w53,w6,w4,w92,w25,w223],[w42,w6,w4,w92,w25,w223],[w42,w6,w4,w25,w223],[w6,w4,w92,w55,w223,w249],[w282,w6,w4,w92,w55,w223],[w230,w6,w4,w92,w5,w25,w223],[w373,w6,w4,w5,w25,w223],[w6,w291,w4,w92,w5,w25,w223],[w6,w367,w92,w5,w25,w223],[w53,w6,w4,w234,w25,w223],[w53,w6,w4,w5,w25,w223,w249],[w276,w53,w6,w4,w5,w25,w223],[w225,w6,w4,w25,w55,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 441 [2164572746034519579,8939959728022987233,4490389317573542625,6779375468392264888,9455340479842222565,16179493380944823040,12878749781440093713,1225283638000233218,8236933665960374024,3422885211862468720,3418538899172236806,36029968193918964,2306142632717840519,3581558558412963936,11836364939773154103,13019655229463132543,1258501495410529393,6589745366457913364,3098780308140161919,3652563852089209607,17331821876364212096,17295808078600435508,9736641731787489378,194422277453136926,5770260598147910187,4266407777655912311,2211268603544275723,1737834234737869895,1955040006666195253,12803933511225207835,4938349052154120833,3720997376443523931,3816430218481257123,16251415882140591274,3107750592328796226,8913178]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w374,w6,w4,w234,w25,w223],[w6,w4,w234,w25,w55,w249],[w276,w6,w4,w234,w25,w55],[w375,w6,w4,w5,w25,w223],[w6,w4,w5,w235,w55,w249],[w230,w6,w4,w5,w25,w55,w223],[w6,w4,w328,w25,w55,w223],[w6,w4,w5,w25,w295,w249],[w6,w291,w4,w5,w25,w55,w223],[w6,w4,w229,w25,w55,w223],[w6,w294,w4,w5,w25,w55,w223],[w6,w4,w329,w25,w55,w223],[w6,w296,w145,w5,w25,w223],[w94,w60,w6,w296,w4,w25,w223],[w108,w6,w4,w234,w25,w223],[w108,w6,w4,w5,w25,w223,w249],[w282,w108,w6,w4,w5,w25,w223],[w94,w60,w6,w145,w25,w223],[w60,w6,w145,w25,w223],[w6,w145,w234,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 407 [16433939237054036531,11575396326963331857,8827164087113109367,4900044986004922490,47141178860138500,16193320510375882880,1225265266430786464,8792997347265168400,576467551247631607,4969539963273545479,4730884526300264015,4900080183158063473,12042348603053703264,1232344914410021554,6073735247266322456,1445966056625669967,1282341793295306775,12817802039337353335,17300348243927930737,4904760503784633287,1152974498883962371,4431337732508228175,3402065955591945039,14192830368969333560,1663431157413409521,8630867240961929232,76979542669379452,16554474699996250800,754247569873991585,13093578958551657259,224899205175057948,16221414088367005952,251719444435698]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w275,w6,w145,w25,w223],[w6,w145,w5,w25,w223,w249],[w282,w6,w145,w5,w25,w223],[w6,w376,w5,w25,w223],[w6,w4,w5,w25,w257,w249],[w94,w42,w6,w4,w25,w223],[w94,w6,w4,w237,w25],[w94,w225,w6,w4,w25,w223],[w94,w6,w4,w234,w25,w249],[w94,w6,w4,w238,w25,w223],[w94,w230,w6,w4,w5,w25,w223],[w94,w6,w291,w4,w5,w25,w223],[w94,w6,w367,w5,w25,w223],[w37,w6,w4,w5,w235,w25,w223],[w37,w6,w4,w5,w25,w223,w249],[w282,w37,w6,w4,w5,w25,w223],[w276,w37,w6,w4,w5,w25,w223],[w6,w236,w5,w235,w25,w223],[w6,w236,w5,w25,w223,w249],[w282,w6,w236,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 414 [1004836740552719072,8968737367340840770,8123578174353290720,1157442757875232779,428324779171282032,2287751705215873466,12111120865197066,1954018945048969226,16149357537574031801,8804387677561445905,4715796987773050987,12762162696610236401,135520309997566714,4926389676870206286,16177906356868832052,5697422419573634945,4690648618924747546,577226024076133384,16205351278762008320,1582868211025576033,17703702913638989991,77766754543337703,17747548116788515600,1086801476587581602,13448225820066383353,13144505966703386848,153451865722634930,18410487016398487648,5706306035752562981,17308563930020340575,14132156196778801169,8685273554677861252,12350545230674719944,3408244652542834443,13295619369310058380,18051628559120433376,9838824219108477061,76]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w276,w6,w236,w5,w25,w223],[w6,w4,w5,w237,w25,w249],[w282,w6,w4,w5,w237,w25],[w6,w4,w5,w237,w259,w25],[w225,w6,w4,w5,w237,w25],[w60,w6,w4,w5,w25,w299,w223],[w305,w60,w6,w4,w25,w223],[w60,w6,w4,w5,w235,w249],[w60,w230,w6,w4,w5,w25,w223],[w60,w6,w291,w4,w5,w25,w223],[w60,w6,w4,w229,w25,w223],[w60,w6,w294,w4,w5,w25,w223],[w377,w6,w234,w5,w25,w223],[w378,w6,w4,w234,w5,w25,w223],[w377,w6,w5,w25,w223],[w6,w4,w5,w379,w25,w223],[w378,w6,w4,w5,w25,w223],[w6,w4,w234,w5,w25,w380,w223],[w6,w4,w5,w25,w380,w223],[w6,w4,w5,w381,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 480 [4934450614772405747,5514525192962475895,6590907036831282032,9259401109825417216,9825547652665899008,2163979639280659355,3459609353215803916,7753798537304272896,4818952461540350827,9833481900222792512,13382593308262632287,12736708061545383942,17690148132538551307,13460980607061609301,13092299557873915322,3098485344430014741,14049744460750258872,8290976478565763208,13141494869396845536,10323731454421000036,17449269130578064880,10140620406838233141,12694575454670553361,17930048675909211157,4326634589180283797,4340947932308200252,2460027190788177083,13506405307518464572,2164890064012451410,16310696838009082338,5429182913726993749,6143262883201104715,795794978593965664,5797933859338469691,1378472826527920677,8336639776540274788,5121490772565887803,1736226744176952129,12732714857358964869,1794989294174593]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w6,w285,w234,w5,w25,w223],[w225,w6,w300,w4,w5,w25,w223],[w225,w303,w6,w4,w5,w25,w223],[w225,w6,w285,w5,w25,w223],[w6,w285,w5,w25,w223],[w225,w6,w4,w229,w25,w223],[w225,w6,w4,w5,w25,w249],[w276,w225,w6,w4,w5,w25],[w230,w6,w4,w234,w5,w25],[w382,w6,w4,w234,w5,w25],[w6,w294,w4,w234,w5,w25],[w383,w6,w4,w5,w25,w223],[w384,w6,w4,w5,w25,w223],[w276,w6,w4,w5,w281,w25],[w6,w4,w5,w25,w385,w223],[w386,w6,w4,w5,w25,w223],[w387,w6,w4,w5,w25,w349,w223],[w388,w6,w5,w235,w25,w223],[w389,w6,w4,w235,w25,w223],[w388,w6,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 434 [13424310591654968091,13441741488718394800,12794503898481797797,17417817824169778980,1799191086354947880,6892911547411825080,13527224879454822029,13024947407910798587,1982069309543920096,13441741434593549209,14263507279062522789,1264590897192872840,12322635492012460033,6955818970456856593,9259585440015073760,614742323967787008,13141512545006730760,2502646528206979627,2663439167826763634,4927045887817219679,11560740295201006656,13142702455226769888,13047298058879966726,7351371319582175411,12731873738443791952,6269140844667814931,3738025512272921173,12948046504462206275,4640400003831174928,9314591578908767317,3833465439489385992,2676588100746693387,2171493845327591090,9047881726211115,2184245956747217707,3110680703166209547,385627]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w6,w4,w390,w25,w223],[w6,w391,w5,w25,w223],[w305,w6,w4,w5,w25,w249],[w6,w294,w4,w5,w235,w25],[w230,w6,w4,w5,w235,w25],[w306,w6,w4,w5,w235,w25],[w306,w6,w4,w5,w25],[w272,w6,w4,w229,w25,w223],[w276,w6,w4,w229,w25],[w276,w306,w6,w4,w5,w25],[w282,w276,w309,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 142) (nx := s17_x_5) (decHints s17_P 238 [12817559007962993125,2164857056482165220,1153079873398485473,16238623535723842334,12102851678871920130,459375012662509568,2243355573556240896,12821765121997743915,7138070166753311519,12694380897447731750,17447708352647463602,6951036312691354374,2884309449758650374,1261131622800388135,9417792161116310443,1053597199321030688,564853105295362,9358526957500149250,2333674429371777650,16168732637369743600,2111731]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := ((((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3)) ++ ((s17_d_6_4 ++ s17_d_6_5) ++ (s17_d_6_6 ++ (s17_d_6_7 ++ s17_d_6_8)))) ++ (((s17_d_6_9 ++ s17_d_6_10) ++ (s17_d_6_11 ++ (s17_d_6_12 ++ s17_d_6_13))) ++ ((s17_d_6_14 ++ s17_d_6_15) ++ (s17_d_6_16 ++ (s17_d_6_17 ++ s17_d_6_18)))))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3)) (LevelN_append (LevelN_append s17_l_6_4 s17_l_6_5) (LevelN_append s17_l_6_6 (LevelN_append s17_l_6_7 s17_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_9 s17_l_6_10) (LevelN_append s17_l_6_11 (LevelN_append s17_l_6_12 s17_l_6_13))) (LevelN_append (LevelN_append s17_l_6_14 s17_l_6_15) (LevelN_append s17_l_6_16 (LevelN_append s17_l_6_17 s17_l_6_18)))))
def s17_x_6 := toC16 s17_d_6
set_option maxHeartbeats 0 in
theorem s17_n_6 : 371 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w3,w0,w6,w4,w25,w223],[w392,w6,w4,w5,w25,w223],[w0,w6,w4,w5,w25,w216,w223],[w6,w4,w5,w25,w216,w223],[w393,w6,w4,w5,w25,w223],[w217,w0,w6,w4,w5,w25,w223],[w217,w6,w4,w5,w25,w223],[w394,w6,w4,w5,w25,w223],[w317,w6,w4,w5,w25,w223],[w0,w6,w4,w12,w25,w223],[w0,w6,w4,w5,w25,w81,w223],[w84,w0,w6,w4,w5,w25,w223],[w0,w6,w4,w5,w25,w223,w242],[w0,w6,w4,w92,w25,w223],[w60,w0,w6,w4,w25,w223],[w0,w6,w4,w234,w25,w223],[w275,w0,w6,w4,w25,w223],[w0,w6,w4,w5,w25,w223,w249],[w282,w0,w6,w4,w5,w25,w223],[w67,w6,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1118 [3666267514697134353,6798431650738930401,1373982722818281952,5256511358900416827,4043689182098424081,2164139840916021379,6780478303529469409,3679743265575860762,1986572436718572628,4467869984284029409,11760925128860472211,12755085872877754179,834215524326578103,16051128326211474359,13308929753461364657,14992550336369725767,479195620049948953,2170401529397326096,1585796315959343931,16149400156741357598,3319680809362333201,4995715681503686163,76914351135633849,135568553491378462,16220588381029077761,9526667566055948593,4832709480963684667,3460601320740938056,17330760471131920697,687565955935568800,283128859003577,1202807528560298767,3742791611434744593,9890236246142993,2162212824177246211,4252523973984519649,1243063939902734512,2526835844149669888,1166960219982397731,1153079875546493184,4665996258127712272,3554453035958219076,136534132258832689,13338416232765407317,2179793124124008961,3844019750421856800,8887042594405854519,14724830260400902997,4702128779388328789,6710140253859160645,3824758129381677909,9486926707376194848,1953217749856899554,193655404873392698,8355585095975832079,6684907702403280389,72287323299598773,5802594937350734145,14186773468799898641,1518024449677201886,5412783458657497902,1445969948173253825,5439861559147028526,1460458138024088012,1158324011649930675,12730750057191595568,12759842381108350133,16214050736614821404,158244880220566065,14673091653439377648,293199012844931787,6792910398002607856,91269436575769675,1153203090448449883,13596895191526220544,162374788114136245,1157953629763666027,2305888360311297632,4540105770168943909,4774168552552198152,7935063340523323904,2490967929439457376,144133898096462923,720587692283129888,2305891452150218760,12682699543632994048,13020105193719870800,5931895275655574048,15458173580772]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w6,w4,w5,w318,w25,w223],[w395,w6,w4,w5,w25,w223],[w6,w4,w5,w396,w25,w223],[w6,w4,w5,w12,w235,w25,w223],[w276,w6,w4,w5,w12,w25,w223],[w6,w4,w5,w25,w30,w223],[w6,w4,w5,w17,w25,w223],[w6,w4,w5,w25,w397],[w6,w4,w5,w245,w25,w223],[w6,w4,w5,w245,w25],[w13,w3,w6,w4,w25,w223],[w13,w6,w4,w5,w25,w81,w223],[w13,w84,w6,w4,w5,w25,w223],[w13,w6,w4,w5,w25,w223,w242],[w13,w227,w6,w4,w5,w25,w223],[w13,w6,w4,w92,w25,w223],[w13,w6,w4,w234,w25,w223],[w13,w6,w4,w5,w235,w25,w223],[w13,w6,w4,w5,w25,w223,w249],[w282,w13,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1205 [2041117875635508051,4982429602602376627,4283124711879139118,16953152243089506488,9256628005351199812,4283821913273496034,3333019642568837979,5981543529970943211,4982429602597168211,16454783370580675358,2179818245519712951,360378482605182976,16609238487065600,4918284699925437259,307405859477036609,216824044650160160,4674492781890157570,4702074690608242469,2900403299201073152,2328888910407402027,4630859307629719696,8070487778756325892,1091631286783257008,432941510039699982,3707361776054239744,3113397952403681327,9050398619146130163,10643988973376036667,17623352241496747787,16434836411325408419,195672880475022066,1737907016186604391,15705040598762795863,4283126910862799859,5308506707420872888,8540637493778990315,2531900685171525504,4892767136371327462,2180360359496271406,17293861202336702480,49604475207299267,12722669607565590587,17294031756629983238,1080868603843051527,17302347328371392271,136234933259797443,9152973153707427513,4904724830924742402,3825052746953907785,1986180919477669969,10040687554323415481,6320656356111595449,16535866473851006239,14236355299738051889,4863695713341650269,8021757905292379457,2895866810173306167,1555179299555713838,4490938889306129733,154040418096616739,2367190446064089392,3820549884695557734,6756967010585806085,2455009572784001461,4549514430882389841,4120801626264073565,432920880217010265,1459242216707523886,23362766679306352,1159985572753413,4970270728541966610,3850889056656181823,12755040701070406481,12689861434852209076,9151601548835687873,4674529778323420932,5072148444127309384,2531956704143418142,13381515289584279328,153223110145545401,307467413098287601,1007029510287282930,1084175656815410324,13549126944775225410,243740081245053024,1174061856281796355,2306049734648025584,2789878874067830528,2661891771086151282,153236678363080228,9016451760823358242,1307503113369494091,2305878692407280882,4910654409563849826,2145035212153824594,13835656221804348482,12878081252513811952,2450379313571569794,2364177653185770016,29186]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w276,w13,w6,w4,w5,w25,w223],[w398,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w164,w223],[w399,w6,w4,w5,w25,w223],[w6,w165,w4,w5,w25,w223],[w400,w6,w4,w5,w25,w223],[w6,w401,w4,w5,w25,w223],[w93,w54,w4,w5,w25,w223],[w107,w6,w4,w5,w25,w223],[w84,w54,w6,w4,w5,w25,w223],[w84,w54,w6,w4,w5,w223],[w402,w6,w4,w5,w25,w223],[w54,w6,w4,w5,w25,w223,w403],[w252,w54,w6,w4,w5,w25,w223],[w252,w6,w4,w5,w25,w223],[w54,w6,w4,w5,w25,w81,w223],[w54,w6,w4,w5,w81,w223],[w54,w4,w5,w25,w81,w223],[w54,w6,w4,w5,w25,w223,w242],[w227,w54,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1067 [361486301414229056,5697128570639358723,3006086840552653313,8070488879333908080,2022405533114237040,1382063786865398705,5859712110494289937,13022177103109546014,1528182488282816644,15795341281591636277,4212918522227085381,1162492423607202619,1158604966933500209,27692299892822288,2167971995205702929,76896650761681723,2162261213426549009,423652845556117985,1528185225606412318,9233792466468025171,9525416346578367291,3688729992344120852,153268324830285297,1225577237290488593,17573392165456919317,16221490944060494116,1230803288511631697,6936916020688854603,5931823450431836736,1418634021052482816,1297038891724047361,483211947199705118,12911258350234173726,9476668080892623677,3330474300041036675,4049723121968124344,12768005389735720990,1230676852474972947,3594187169411895571,13375991270718053937,5971823765805457564,5932176777265113333,16300841079316084098,2896809144771681873,9887745196244030750,2441969497489815603,4251398805142044766,2522017990623379472,9574705593785114659,2177834782759618843,2531588356020840482,3616867865374041374,6008332470196536098,9854528972483836213,586034408680797064,12804633388071987232,4252242498938241841,1171006341569839280,3616390599294345216,12889356972266298882,3473681453052173209,3842550676239653045,6139872169575992053,10500454333578143027,12102630397346928837,6004746558291268437,5900480725597960499,16302557733277787086,17678097728042180177,9161033162945744730,6237287054683878585,17836287049556471701,2890803168482121044,229845841963274866,6291338491345437525,6396679039948576053,6004851866812895669,17533963808488461555,5716003995151324615,5778972888156756058,3842506511853420597,705827169247717]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w54,w6,w4,w92,w5,w25,w223],[w94,w54,w6,w4,w5,w25,w223],[w54,w6,w4,w234,w5,w25,w223],[w364,w54,w6,w4,w5,w25,w223],[w54,w6,w4,w5,w235,w25,w223],[w54,w6,w4,w5,w25,w223,w249],[w282,w54,w6,w4,w5,w25,w223],[w276,w54,w6,w4,w5,w25,w223],[w93,w6,w4,w5,w25,w81,w223],[w93,w6,w4,w5,w81,w223],[w84,w4,w5,w25,w81,w223],[w219,w6,w5,w25,w81,w223],[w219,w6,w5,w25,w223],[w6,w4,w92,w5,w25,w81,w223],[w6,w4,w5,w25,w81,w55,w223],[w94,w6,w4,w5,w25,w81,w223],[w60,w6,w4,w5,w25,w81,w223],[w6,w4,w220,w5,w25,w81,w223],[w6,w4,w220,w5,w25,w223],[w6,w4,w220,w25,w81,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1103 [9531887916005714744,612797705845019972,3698444682609035372,9815625316446183043,4217673314404201000,11653375904995163215,3734876254064118859,3101345462057393147,12191027051573244675,16499554166578197299,2454800739379262264,11687777073907525168,2495868627887797027,2425806477935741608,17663742403454432033,14173436173802939892,12923978746673373992,2306800005272388630,9995787245228057138,6224650335056076955,17895053696601956864,9365603935497454341,9856165761549382072,14338457819655873266,2859511298361094251,8054394523439210847,11720951744655664316,7071368445315679010,5917871083279581794,5414049896332415583,2486822597949596300,2315422644587640872,13268211579569079910,13020844620400175754,13220459823912759729,7350473237458372809,7563006685491656480,3666554308763793803,1989376273913590514,16399043673706049977,5932052377356164946,2573203919753917749,5900346983243993902,4275418596631503422,13291450180918620645,16302564971431214676,13364817074981678929,16301720812952058260,6868525505242414673,16339892170021756756,13065599281004697937,12732996336588731728,10778684775955214516,13213380325191001493,11957665450149709301,10054430768752448339,2670061892620753081,8603554637326235627,8626401900670188411,3694993768613378911,12644761088994339952,14388096973707508568,13369915757244561274,1454934360879488887,13201030359438542772,5166830920916234935,4013308357978886484,1799602225823569239,4697671656540965753,3977437302690500933,13257330340522850215,1663934357550626239,12694363340943946772,8897750540785235287,13573699430023662475,12963045688985397175,17822166457992624183,8888827720362339273,3695120021080971022,2186337434733674335,6079675557874077323,2193783281558435701,3594443103996810581,2022421395898639621,6004161660184617281,12889648585749762528,2166759317528742680,1225279544783073771,1288857499519226113,16525105496420585729,10029050956950792376,4973932349585774069,6147503523863941602,82]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w6,w4,w220,w25,w223],[w178,w6,w4,w5,w25,w81,w223],[w178,w6,w4,w25,w81,w223],[w178,w6,w4,w25,w223],[w6,w4,w234,w5,w25,w81,w223],[w275,w6,w4,w5,w25,w81,w223],[w6,w4,w5,w235,w25,w81,w223],[w276,w6,w4,w5,w25,w81,w223],[w6,w4,w5,w25,w404,w223],[w405,w6,w4,w5,w25,w223],[w6,w4,w58,w5,w25,w223],[w406,w6,w4,w5,w25,w223],[w93,w6,w4,w5,w25,w223,w265],[w93,w6,w4,w5,w25,w265],[w6,w4,w5,w25,w265],[w93,w6,w4,w5,w25,w270,w223],[w93,w6,w4,w5,w25,w270],[w6,w4,w5,w25,w270,w223],[w6,w4,w5,w25,w270],[w93,w84,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1023 [6520952223002310027,10022964041100579679,1161417511770660894,6392782203235869184,8876068576218019765,13237400802708286706,6103881443573462199,6054796659747436379,12890750350098847060,8023017015247090871,7274410276796140368,5428162150226245861,3183856588903747061,6135403685270074654,2676604056183508964,17704253447986328757,18432992641291330218,13369848269461881373,6566929033482514328,10528843620895852018,2440717563631837473,4774168690703411130,172933418478711330,8872807578832360736,2861004387942430647,8871566928389022175,7721905693589524703,4701794809007987490,2675250338275162946,16081114817128966181,2977124692611676496,6857710284292946271,3108234652352119311,7359007007323970290,15140524108042862630,2315544789363956107,16317147703392888160,16078531446629785457,2810811348573694544,7088667885575500687,1448202311193094,5416505775308539397,4618687961909932139,16150436442267467792,16204547328814854229,1154052077455127473,2184246862684299743,339868621387747808,1374742554775519486,798176301413503806,16183573184105026481,76914210749750801,12696738400419512593,289357391407876867,16150791691010318337,16148661114199224881,2531904928716763709,2692628119659946854,2428053395309535893,2531606959874056761,4481687619783238323,9868286331689972537,2171634636494616463,10500454319585636015,2158037386362302943,3617014070625116739,14498103279746167346,3512596256271211673,2170791135099959270,12836158581437038646,2007228686842279218,3121683617246056889,16358080121307099831,13706293094200062722,10500454318885188031,158249596659032859,17501041340839043870,4253979262175948843,5622375329692319920,436619975877264385,10605418291531996974,12906740057020510355,10860829637815249904,17469232070063582096,16398612675610095675,6150564550542239057,3626052267332711707,2676639253977707829,530094287821717]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w93,w84,w6,w4,w5,w223],[w93,w84,w4,w5,w25,w223],[w93,w6,w4,w5,w25,w223,w242],[w93,w227,w6,w4,w5,w25,w223],[w93,w6,w4,w92,w5,w25,w223],[w93,w94,w6,w4,w5,w25,w223],[w93,w6,w4,w234,w5,w25,w223],[w364,w93,w6,w4,w5,w25,w223],[w93,w6,w4,w5,w235,w25,w223],[w93,w6,w4,w5,w25,w223,w249],[w282,w93,w6,w4,w5,w25,w223],[w93,w276,w6,w4,w5,w25,w223],[w84,w6,w4,w5,w23,w25,w223],[w84,w188,w6,w4,w5,w25,w223],[w188,w6,w4,w5,w25,w223],[w407,w6,w4,w5,w25,w223],[w6,w408,w4,w5,w25,w223],[w84,w6,w4,w92,w5,w25,w223],[w84,w6,w4,w5,w25,w55,w223],[w94,w84,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1091 [2658130061822522677,2441828760618423086,18388724920083595102,12620024391021073265,11904504037019429678,9770721246119613240,10341147276261007947,3677533471503249961,17668394309451384144,12804330028612662727,16092245016840624989,8454015349173867073,3677533471448716114,1969568387577283920,3627015456697834933,13295392400306480357,3751846345240688062,14631161553170756,15788454275307492179,3972798239462241051,4914626834677592947,4913984876705952021,229893773213241652,1980936444192970544,12837285577847697849,3654445367878431538,2160517332818156339,2397098150110290820,10672956278502220546,4188966906993721823,17448931987580632499,2534175544927287094,2433102628757010226,12837822046265291553,12908198525709528509,3919855856413403957,16081096918256460544,3323704611615980880,2905757444777337520,15788454506070118274,17471558774781341467,484107333109510779,3593599163977310327,9164587086406549561,1008315793234277090,2482177674838915045,12622215534067053171,15842294123360048429,12887330992102191906,12334221444739400226,195455922032783552,10316608811680564159,7360683891527656124,700034924136919045,6282529616578093175,12804223793015902687,10336367162320958333,6103867699798112122,16511644518711510046,6146089212093614902,6143844350086881928,2319887282045932725,11782917156125140229,2488272104326503976,1228096975410385169,1230765901695816625,3535696333991055632,14648824967171278133,207600933110942283,1169528531189433678,16501190610939560000,9562470622712634881,16164072174155472864,145155189979292961,6917546895779838720,483211947280441344,13284470426535068190,5192958527085744478,6365847333380364356,10989777336963547011,2488391113722476619,6604449177214139071,12737573528342371018,13460402995144896674,11792825426546758452,5419328862103244707,4072578676545413018,11943466464207381155,3976857348623057403,846580194282442231]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w60,w84,w6,w4,w5,w25,w223],[w84,w6,w4,w234,w5,w25,w223],[w275,w84,w6,w4,w5,w25,w223],[w84,w6,w4,w5,w235,w25,w223],[w276,w84,w6,w4,w5,w25,w223],[w409,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w410,w223],[w411,w6,w4,w5,w25,w223],[w227,w412,w6,w4,w5,w25],[w412,w6,w4,w5,w25,w242],[w352,w6,w5,w25,w223],[w6,w4,w92,w5,w25,w223,w242],[w6,w4,w5,w25,w55,w223,w242],[w94,w6,w4,w5,w25,w223,w242],[w60,w6,w4,w5,w25,w223,w242],[w6,w4,w234,w5,w25,w242],[w6,w4,w278,w5,w25,w223],[w6,w4,w278,w25,w223],[w413,w6,w4,w25,w223],[w6,w4,w5,w235,w25,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1173 [9805766322061608020,2159907739054343509,2459502200000055477,9635587247202180600,13873492521537274283,9838881086573326466,1556879543192123523,2382726522812103201,10808337579975748,10716679400438518354,12115424484532576479,3770817124229587850,2689305541205171698,4049125152571831187,82265604327059938,3895036652611330098,698809175571690254,2306518480364523562,17880738714953867784,10962492634465379869,2892026236984014923,2689236057527810078,2173024904659310923,631069580447736031,17609320459812348006,2461263418788627981,1228096975947251985,1445957919420847025,8480678695804945,678805566974394370,2315415229368295710,3674974701444474446,4261007447431943856,297522361805177010,443078859876598817,2356010590086178336,2513026468834982690,279788463818016294,11001055290673201698,3315251722828382752,3161562151744045115,10500456999678771685,3468618476185313307,2158954998878183424,3593905833014060358,217021493883812099,13020110297640099942,6421680828785407152,6581480830237497689,238779146614235615,2162572254389952991,14893522738070095033,6205387190754983606,73746450860748800,676067074048615937,13854976894099906603,13569301487781766,13459342696440345776,3100080411971336898,16080968002596183600,8803177176754113377,12900107499798987642,3761743963977293298,12686184813170984195,16068850067578029236,17487495041366630241,13812587336195639069,7358304228612423602,4684026032066572288,5994425769156422465,5425486419197506357,3971594562843967539,8205325649626674228,14294670614528537396,12347565249801883122,3175937894533246043,9425681365711811039,14393716151367559,2162345953132227855,13764121907421428075,6935103344138254015,7453984852722949894,5071121071011213411,3834940286075954272,1305785704610337045,12757312020890858801,13597687877378715155,1232141176695546020,1230627358883082719,1231015276034351583,17660104340953633040,7351321677843984673,5442052544321538832,1977606972916654303,18320755434599510495,13020441243259458304,194202801912788149,2976601362520879602,12684029226246865451,6980345412935756690,968800586389536361,11474714892036932272,77545059]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w6,w4,w5,w246,w25,w223],[w240,w6,w4,w5,w25,w223],[w6,w4,w414,w5,w25,w223],[w6,w4,w5,w25,w415,w223],[w6,w4,w5,w358,w25,w223],[w416,w227,w6,w4,w5,w25],[w416,w6,w4,w92,w5,w25,w223],[w416,w94,w6,w4,w5,w25,w223],[w363,w6,w4,w5,w25,w223],[w227,w6,w4,w5,w25,w256,w223],[w6,w4,w5,w25,w256,w223],[w227,w243,w6,w4,w5,w25,w223],[w243,w6,w4,w5,w25,w223],[w227,w6,w4,w5,w25,w55,w223],[w60,w227,w6,w4,w5,w25,w223],[w227,w6,w4,w234,w5,w25],[w364,w227,w6,w4,w5,w25],[w227,w6,w4,w5,w235,w25],[w282,w227,w6,w4,w5,w25],[w6,w4,w92,w5,w224,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1158 [6140760618599494987,2190247732604951339,12876838777223438155,16610597829186139312,6802874723230589313,17317850983729999456,824364756545270642,136822433584200523,9724761797483427046,5412875227916072309,13118413370332077943,17502825564575003110,1374742556104189513,12754200742372512574,11101675576345299731,1238790287021443531,1229533357700878593,3684844111291101664,3718880811982070578,8122588946715220425,1671806567254636859,2522831680063084355,4058362641631093539,10608800796946866994,11061043249086698424,9548093217541888043,6800486428764768819,461221350917676533,7377038985188607584,382856890849185872,216657785125011941,17307633445366575107,8652612325456877597,3472278624664552323,3315526748987305984,6945256370187862019,4913984876705743120,13598775439462660,3315493792629393691,1445961217901538819,2158316290246226235,1243293973568622904,6004161510397661953,11870561391404257760,16153872560963850720,17319146384733286483,5766391297308979033,16153250956460483760,17326760962479382562,15813919109513958820,8596046809082777701,17561517863536111435,1184454398615489522,16068975540438503495,3062974416157542529,7095685262948179186,5832994530647219442,5971872014163182768,433047072939488614,170576358291079253,12338611415851296056,325562110365972491,6103867334993260033,5788634005357084496,5452534788249808898,4469823317362214987,1459636894675501090,16082429054415839344,3796587284798639233,3238091444003016595,4629806184268624608,6138406568317804291,3797857406967321395,12323449687928484320,9254994119867253761,3461032819243888640,4921878040253690592,8655340004329054272,2251240359872049152,30168438699926276,10511223438284601776,16109376042663997442,16167927686828524433,2305992671375671363,1006187142900211742,11386856930738662342,16188221780690601871,9362987396325124529,7753791223143512306,7074700256648129435,7376898278482114918,2334659011718017120,2451051119617695776,17775826296332361248,274452812009297421,1231521274720784863,14893716305281613960,1698384214387445425,5133558286551954193,2062715982193]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w6,w4,w5,w224,w25,w223],[w52,w6,w4,w92,w5,w25,w223],[w52,w6,w4,w5,w25,w223],[w94,w6,w4,w92,w25,w223],[w6,w4,w231,w5,w25,w223],[w274,w6,w4,w5,w25,w223],[w6,w4,w92,w25,w55,w223],[w6,w4,w92,w5,w25,w223,w249],[w282,w6,w4,w92,w5,w25,w223],[w53,w6,w4,w5,w25,w223],[w417,w6,w4,w5,w25,w223],[w6,w4,w234,w25,w55,w223],[w6,w4,w5,w235,w25,w55,w223],[w6,w4,w5,w25,w55,w223,w249],[w282,w6,w4,w5,w25,w55,w223],[w276,w6,w4,w5,w25,w55,w223],[w6,w4,w5,w25,w295,w223],[w94,w6,w296,w4,w5,w25,w223],[w6,w296,w4,w5,w25,w223],[w94,w108,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1211 [9174643147459862044,1216465590132153949,4255369738113981468,13843533679822183452,6075659743526977985,13066425764507490225,1162491681032897629,1279372710942473905,2157277287778882334,9805249065327386777,72393912281575680,12901459103883387185,15795588653468889363,2157277424984981571,13776002268670321577,10462724172522844937,85903783074314523,2158034611272118273,4475893993417281993,1289893294822734827,9761585254455801886,7753841773352391136,3596438699716483947,3423107299688390129,4255901759266371325,13263407330826588337,1157932176963045818,6043932885874986225,1418633929928224768,1441158495026283521,9151316209850620689,12687168654475480852,17298854395879555334,17501006848222898717,9310940182321576477,4945479394337732087,5221784641332228126,2157756396726168622,17298410768481252442,17904656215276857885,3418239951702100509,506497290332238712,504409474953089527,12258225341755055344,18367470719065968,10282715901573209608,1229129448161402715,1172141041147733064,4539831962654769153,12324868595443863439,17293928124366490288,576470243635903005,4265105707813258304,5986226131262694420,3692461187760612099,10500454319605561519,16081866781412669723,2160296385748815265,4275412160572835066,375229462760055828,3595348330261341541,6791958332788589285,3547623792075026914,3099009644064187179,11604357531185459871,3098882122464242475,4661752974652936235,16080948067490181599,4927751884853256881,194265196048429744,14916382329336410800,11529356333316849988,12816970890028900256,17542408054775954949,8845756723192621853,3107044462723270071,1475806249981489631,2070508983026804,4573130987825913607,2158203062827697728,12442507179874466459,8277804260203447457,3110760077806711463,196619619398449162,842699798099293952,16073422112202709763,8089595503874346161,12858614892844773382,31648343886002041,434366497704620511,45927914492605875,4611903850341740624,12685236832597883422,424486547486948867,10024432232782905088,12759596268163186688,3535689968256753148,13096379787438522625,1230011169354162101,5841702053123895775,23925745594028309,6075659040599659445,6219476945148793108,1162493735552094214,1248359259927745299,8133442728373707057,1225261886960693525,16187136757336333307,20964004032785]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w108,w6,w4,w5,w25,w223],[w94,w6,w145,w5,w25,w223],[w6,w145,w5,w25,w223],[w418,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w257,w223],[w94,w60,w6,w4,w25,w223],[w94,w6,w4,w234,w25,w223],[w94,w275,w6,w4,w25,w223],[w94,w6,w4,w5,w25,w223,w249],[w282,w94,w6,w4,w5,w25,w223],[w6,w419,w4,w5,w25,w223],[w37,w6,w4,w5,w25,w223],[w6,w236,w5,w25,w223],[w6,w4,w5,w25,w420],[w6,w4,w5,w237,w25,w223],[w6,w4,w5,w237,w25],[w60,w6,w4,w5,w235,w25,w223],[w60,w6,w4,w5,w25,w223,w249],[w282,w60,w6,w4,w5,w25,w223],[w276,w60,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1126 [1419490611345174801,374982063449977905,1239353143809422896,3530878183810305843,16073507255648106771,76475290346405009,1229513613191012099,1423050728491823583,1157732697403154193,8799502288692228113,1134827920289816743,3315459855295439134,10488762138142748857,18091133846338097631,14630805130421711355,13970021010801549072,414857836162572051,1518012674665267679,1783952166042145553,12686925966975122206,16188041655305549497,16167379368886803985,15344045515867601329,217580192730655531,11173431775275900702,265724488487480107,1243012464015114558,2157228645395857680,17630499575344136348,12768583117828090397,6562802247060430325,16429414308375486379,6574061244681294103,9761555675681884851,2158034597819101872,7341232559267844603,1291602773092156385,3869184147765790,17645417844037100001,61957411573976093,17703651441131995200,72079876328348701,3869455328640740928,13221638184837018571,1004303549573787141,41085107511091063,116000607040438384,8320733769623488065,13257320829973962227,61957411623142847,12042070151412138241,18102796074456129008,11672199567312287162,2157259435948442692,34935849994879004,3110757953758608811,4900039542028935856,4282451915454029396,5858691995283797333,388828015353353555,2172393213361697508,4878255125165716548,5256786211576557121,16374597738435928835,10500457274531978738,3251024866095249691,3878126276450701791,2158113671090866955,16431697645608498101,827830400760352241,15122926049180257149,4769938528900292087,6601184422201074462,6571286623817194396,13598760319863219,2157225068121544179,793671485808980023,1611565039092656,4485941750875467867,4921537192839376448,53231690132090880,16069376282431534515,3336251698580569297,13093846941761695967,2157307517558736310,3251020763353706669,9707993360960039816,282850541191232,282915271380698632,12347463611067633503,577864957233988624,2810261689230952448,2160444551334796786,7421940402706151293,8664644254554851174,12373373856237089651,594828607032941431,9819087986548072927,4048206067182670029,4936329657883253640,17449328698684469636,13297108658397138205,16071207867134938074,11583700104276388817,766139083901665408,4907428648912740831,15525546046715332353,2163816461445701109,504526988467111431,2110]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w6,w4,w234,w5,w345,w25,w223],[w6,w4,w5,w345,w25,w223],[w340,w6,w4,w234,w5,w25,w223],[w340,w6,w4,w5,w25,w223],[w6,w4,w234,w5,w25,w421,w223],[w6,w4,w5,w25,w421,w223],[w225,w6,w4,w234,w5,w25,w223],[w225,w6,w4,w5,w25,w223],[w6,w4,w234,w5,w25,w249],[w276,w6,w4,w234,w5,w25],[w422,w6,w4,w5,w25,w223],[w423,w6,w4,w5,w25,w223],[w6,w4,w5,w424,w25,w223],[w425,w6,w4,w5,w25,w223],[w6,w337,w4,w5,w25,w223],[w426,w6,w4,w5,w25,w223],[w6,w366,w5,w25,w223],[w6,w4,w5,w25,w427,w223],[w6,w4,w5,w281,w25,w223],[w364,w276,w6,w4,w5,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1298 [4746548889771909393,12784334742107456009,1251470673203850025,4773270366191293217,4786796381862891963,5859497919740118530,25405174446219605,6031809822170611797,9087689052101367099,1244511995762318923,16275815608309978437,6220602868905235800,3004845642668442630,4242917726599897425,4472656158603477834,7717779979425009427,77407521730584881,12901462401711389457,17524369555597638448,3621120728435506717,1378402967786554918,2531025410831807025,2450443200317558832,13479311068384924432,7714871921283371451,11953021483994231147,3320457915231489441,4613382839754300944,11634793108562245300,3110586167237782135,8122026056323528464,1256803548604185147,1229500378254700823,2540147181524920064,13383200428311423538,739682435809407398,13527425403732639750,2169114437723319056,4035236265805617680,13276578575888081375,9363510338871229107,2160057917381651211,1231192378171491339,2157338999979453504,12029584980090504413,16109971768407428108,17306338438588435265,13316318145066117405,2160057708989942458,283179036381451,12704405992678481708,7998598685068943142,16081899563842205483,14343391969419134449,6926090339169132295,16096975435924360966,13969887532107720433,2158033764333412477,289406870845120639,1107333238734042654,8791033842265192961,12816963404324921511,12682171988522041347,144117387118920003,16149384776462106926,3333191608244444739,793671766556810816,216174080288862208,6044989928804057856,4746827315227648030,5764640792693039230,12690653230894940208,2164111012652911363,16146214790539529908,12682148661144059992,85010137016582467,4746832640986985008,4638217098101234718,1536028623441748014,4273949444549857105,1244476812349715797,6169682954060504565,2182859545570067968,459368266623682144,1241622071721271569,9625271658431042,2454776395222893670,3680007032412451345,1374460341579750289,2387104135763067142,4115709956977142041,6920848503897174193,6944568635731325190,11633381502312696582,7351320952768177954,8122026056323528464,1662234052721162811,1231172673756796017,3075963374647909984,13052418790060355807,461058359893185074,3115226214866129375,588612008148675339,1270319114524627046,5063284031543578648,17428653369335946736,16149920297695575562,17802151445051490374,754249446709665282,30]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w6,w428,w4,w5,w25,w223],[w429,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w349,w223],[w6,w4,w238,w5,w25,w223],[w6,w4,w5,w235,w25,w299,w223],[w6,w4,w5,w25,w299,w223],[w350,w6,w4,w5,w235,w25,w223],[w350,w6,w4,w5,w25,w223],[w305,w6,w4,w5,w25,w223],[w276,w6,w4,w5,w235,w25],[w6,w4,w5,w235,w25,w249],[w430,w6,w4,w5,w25,w223],[w230,w6,w4,w5,w25,w223],[w6,w4,w328,w5,w25,w223],[w6,w291,w4,w5,w25,w223],[w431,w6,w4,w5,w25,w223],[w6,w367,w5,w25,w223],[w6,w4,w432,w25,w223],[w6,w4,w229,w5,w25,w223],[w6,w4,w229,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 1121 [8536489430242372,4878818232430297173,23984013099459605,2450772604224562533,12914973823113133632,3688780427636706096,2381544243911717343,2531935869543122470,124160778138821120,7725277557538308130,8300523199489323492,16430023169795814197,8338051552192984753,4623836724474394379,3130011516708121422,12336963637208314336,9359792792499607352,825205481575822195,8649178421224244151,5671169606230443867,9687528964070956878,17538043137114118,144117936857342087,7719850538061998878,1148944742326672882,2440989163751748098,441165091100024928,12682230206763959797,6141594554212222132,153122584715285429,206973231974777520,6153357469814948945,456640373726229861,5774143154318682910,10942752758311718,4468329157833197696,12901462402465443842,5936325139901725488,17307441545863380403,3617238443826029432,3459611352524791282,3472277649627396355,12768005458447442656,12948377931992838419,1230627384652480019,12878639167423952560,11664604567611310242,18239001114605923115,16081794630252757729,13166755097712919554,8612536734860577206,2315273379427819016,8932654769414807559,3098607407037623906,9286289494044540971,216980924719439457,6921502628399669104,505211737446755936,4260601107583493632,5909323259513553426,16299338705280361990,7041689805767205426,6128083757210657566,3410721715436737461,5412851962261753951,7342026221583790821,16112223541660633918,16096394895322642097,14636246902009390577,356876397422128306,12757312020890677921,2164674104576908819,1230627359655113185,207582426364645648,5935584151257088273,4274115424046802462,13066375135765021973,2190408239129059421,17352896696551186911,2355983192552779293,12849334964285739579,16300464400846840365,16581006677356203617,2965937780991335985,818345742461970729,2188955923903351643,16598892866118132191,4748521490847248949,6573019005076954910,1354225255540736486,11607886280629884177,4255902060231532018,1282150073525538993,1230676844683771066,2157524667643007437,1225279532109468075,5192072899120726017,15632829873166086674,14684855825739441666,324505237350907057,1365117467816300646,2536431698706448]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w282,w276,w6,w4,w5,w25],[w276,w6,w294,w4,w5,w25,w223],[w6,w294,w4,w5,w25,w223],[w276,w309,w6,w4,w5,w25,w223],[w309,w6,w4,w5,w25,w223],[w6,w4,w329,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 371) (nx := s17_x_6) (decHints s17_P 337 [569265745679277926,2441109525015586400,16189040641453191682,2884309458944222817,16177053588651470887,157068192760668195,12869880849771802096,16151562094205067302,1521638215060037201,5815648207052820485,7306304314476400699,339089387707236437,17346491306412613195,17294386065019260445,144120823108747309,11177373721884105502,16151712295517121387,12906765689053644657,4846735470386940723,7089229117272568592,2440708019389145856,13331552099075367741,2513061574824958865,7734947708089101058,8620194199451554065,2167270506828471818,1288213636142432479,1243293943293143838,207269060195324161]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := (((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ (s17_d_7_3 ++ (s17_d_7_4 ++ s17_d_7_5))) ++ ((s17_d_7_6 ++ (s17_d_7_7 ++ s17_d_7_8)) ++ ((s17_d_7_9 ++ s17_d_7_10) ++ (s17_d_7_11 ++ s17_d_7_12))))
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2)) (LevelN_append s17_l_7_3 (LevelN_append s17_l_7_4 s17_l_7_5))) (LevelN_append (LevelN_append s17_l_7_6 (LevelN_append s17_l_7_7 s17_l_7_8)) (LevelN_append (LevelN_append s17_l_7_9 s17_l_7_10) (LevelN_append s17_l_7_11 s17_l_7_12))))
def s17_x_7 := toC16 s17_d_7
set_option maxHeartbeats 0 in
theorem s17_n_7 : 246 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := [[w0,w6,w4,w5,w25,w223],[w6,w4,w5,w12,w25,w223],[w13,w6,w4,w5,w25,w223],[w3,w6,w4,w5,w25,w223],[w54,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w81,w223],[w93,w6,w4,w5,w25,w223],[w84,w6,w4,w5,w25,w223],[w412,w6,w4,w5,w25,w223],[w6,w4,w5,w25,w223,w242],[w416,w6,w4,w5,w25,w223],[w227,w6,w4,w5,w25,w223],[w6,w4,w92,w5,w25,w223],[w6,w4,w5,w25,w55,w223],[w94,w6,w4,w5,w25,w223],[w60,w6,w4,w5,w25,w223],[w6,w4,w234,w5,w25,w223],[w6,w4,w5,w25,w223,w433],[w364,w6,w4,w5,w25,w223],[w275,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 246) (nx := s17_x_7) (decHints s17_P 1380 [13361319644841579588,15072858684010785811,4237994315594258899,1098527858152655161,4957355097820172090,17369478906785874380,1099247544261940275,1100344167490731788,5931895276391317065,4916597860860818148,13021999204755522484,4584178102132126901,4919970680509776966,7850979692576306246,16445813546758914996,8025947266340919027,16470670620501155402,1098631185773663218,15897075448380485438,3399741008598834633,11816213930293796416,12943892481912280132,2134479926224481299,438538559649954623,10661221998651587535,1486737702186726708,2452807356756834847,1094412110363104272,13365825512211692991,17523251008694852915,9179302095360322816,2234332849888248563,17510262738447966705,10131068585013146417,17528559385172547785,6340856378618409977,16282097003219432751,2373695117054640629,10039177100068741621,975888096074500877,4274150495976393485,946471819622157643,17388181520965627983,9201968142630408034,13254703379511463753,4968074773046079759,17362346287175163122,4410065194118395855,946020970268934979,7171127488889705715,2223552245414426959,17879045265410814691,17130654185339703255,16713954376895681785,2258466852501976307,13021830037978697942,9161997658937765715,7112016678523712255,6561556319729742437,2261357872345472799,13174353981210613752,13174951641672365780,6900347368629522980,6855206476791838198,2940578767446238826,9155025311807885371,1083308285157400354,2531870852075700467,12696495137554303222,3315497050921593750,16209901970227769446,4494750094267331061,5424291857012843535,13134452434119472239,10332505919147359075,3417774539887552753,7378128121265860206,7687414120394444644,17742890396001996590,7234019479911794957,16097668412773658575,2531906049337092385,10608728796837373475,17560130821864147356,17312106020210631642,17311907370451553088,2161202115847967261,17299203547055911154,15489292314512772912,7377757132016702448,17631675283438969311,1082624185803426624,3593594540395507460,2014904256766341124,10600896000540405424,3742811186809140159,18252813304783073092,4317556907870580805,18097418092366466795,3593597719303623748,4702926731489440846,12409021206229479489,4746588807446344164,5669816835504025154,4918973523845426206,6605755548158522427,3335917584216350532,4746631264750466299,4401219994948591432,16119493247188484575,16437575362214100033,4268021543587667963,1589083560750032625,17385040182726745862,18257324812851969857,18157108451657126106,5313993294445965072,4918204565293809473,4271754265925997023,12948381899661827908,5355307043465670211,3869653237402558238,6860019286233314397,16081865200864485174,15399449477814540656,18212308715904583093,15954852830797487881,7052379859402714077,1188691237238349298,5739837308743402749,4836285930897700350,4745971257908310961,6979853596235732189,16093083255470186758,4728628004942452321,1604488452400693572,3647641465010914374,17583847499143987762,13971509775941547549,4916594225131931065,5640264043242406836,2158038779740554848,7358707928264893670,15850928401491718623,17753714615746520673,12989567827070494493,9161763188808208172,14633393635264454702,4702046497971943887,5124516273511851105,13036782120710566980,17574236810317455171,15944017143520327453,9165358234061190579,10439113315392708411,2179854394373551797,438192458431]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w6,w4,w5,w235,w25,w223],[w6,w4,w5,w25,w223,w249],[w282,w6,w4,w5,w25,w223],[w276,w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 246) (nx := s17_x_7) (decHints s17_P 269 [3445518058648833899,12042055246129131521,9201681726663520735,7615411692256582388,7726770046603627504,5834049443396498703,289566284491067243,918456624351113695,5329553808500876830,17462411313847141990,7063318720167735891,17402435825416920878,8039476669372002193,13143257632983716341,11522737340304158563,7098199878142123872,7354165318411118180,7242315306637582158,12819030274981455419,16097631270244082611,7378320497561171841,17490277542674035389,18145494579596685911,4592849167256108307,2161604040089083489,2158718483799926517,14972249908407553960,13165727079367129858,7377968230717820675,13118810852269439472,17604380661911154438,483590504375279482,17295617388535222123,11804383107908637,934046371751948767,6]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := (s17_d_8_0 ++ s17_d_8_1)
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append s17_l_8_0 s17_l_8_1)
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 24 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w6,w4,w5,w25,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 24) (nx := s17_x_8) (decHints s17_P 28 [11330262321649688123,13479169201313500653,1152151791692151267,15129349778466362364,13694783]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 3843066308397650034
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,1,17),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[0,3,4,5,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446744069414584320,10,[0,1,3,4,2],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[0,3,4,5,2],false),(18446744069414584320,10,[0,1,3,4,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,4,6,12,14,20,22,28,29,33,36,48,58],[0,2,3,7,9,13,16,17,21,25,26,30,31,32,35,41])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,64,4096,16384,1048576,4194304,268435456,536870912,8589934592,68719476736,281474976710656,288230376151711744]
def stop_QM : List Nat := [1,4,8,128,512,8192,65536,131072,2097152,33554432,67108864,1073741824,2147483648,4294967296,34359738368,2199023255552]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 65535 13 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w6,w4,w5,w25,w223,w434]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 8 [792085844499235297]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3843066308397650034
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 8]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 29) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127245__k13

theorem PEqualNP.Outside.V_meta_127245__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3843066308397650034 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3843066308397650034 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127245__k13.upper, PEqualNP.Outside.V_meta_127245__k13.lower⟩
