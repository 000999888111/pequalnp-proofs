import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127331__k13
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
def w0 : Nat := 1012762419733073422
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17216961135462248174
def w3 : Nat := 17361641481138401520
def w4 : Nat := 723401728380766730
def w5 : Nat := 12297829382473034410
def w6 : Nat := 9838263505978427528
def w7 : Nat := 17506321826814554866
def w8 : Nat := 9982943851654580874
def w9 : Nat := 18374966859414961920
def w10 : Nat := 10127624197330734220
def w11 : Nat := 4919131752989213764
def w12 : Nat := 11574427654092267680
def w13 : Nat := 13889313184910721216
def w14 : Nat := 3472328296227680304
def w15 : Nat := 5787213827046133840
def w16 : Nat := 13902824189954408688
def w17 : Nat := 17294086455919964160
def w18 : Nat := 1148435428713435120
def w19 : Nat := 18442521884633399280
def w20 : Nat := 12320347724212513530
def w21 : Nat := 14770906264011328764
def w22 : Nat := 14703351238792891404
def w23 : Nat := 17221464803810143998
def w24 : Nat := 4630896978723881028
def w25 : Nat := 12658122850304700330
def w26 : Nat := 67555025218437360
def w27 : Nat := 1080880403494997760
def w28 : Nat := 72056494543077120
def w29 : Nat := 18413117198488340616
def w30 : Nat := 6872316011595390720
def w31 : Nat := 5497853135693827148
def w32 : Nat := 16493559407081481444
def w33 : Nat := 18374686483949813760
def w34 : Nat := 18446742978492890880
def w35 : Nat := 64427962608706788
def w36 : Nat := 12948890169216578304
def w37 : Nat := 17072280789786094828
def w38 : Nat := 6866947422733225036
def w39 : Nat := 14718964544429114436
def w40 : Nat := 18446462603027742720
def w41 : Nat := 11579795882177180416
def w42 : Nat := 219563727564573708
def w43 : Nat := 1244194456199251012
def w44 : Nat := 6144110851919201348
def w45 : Nat := 17362488173811462912
def w46 : Nat := 284838382846341888
def w47 : Nat := 71209647251193036
def w48 : Nat := 3689348595698578176
def w49 : Nat := 17361640450346250240
def w50 : Nat := 7378697629483820646
def w51 : Nat := 17149707385019826176
def w52 : Nat := 15963159000628365448
def w53 : Nat := 12321847483842952960
def w54 : Nat := 8608480056630015744
def w55 : Nat := 17168922742289089604
def w56 : Nat := 18393901841219077188
def w57 : Nat := 17072279776173812736
def w58 : Nat := 280375465148160
def w59 : Nat := 18419899089289257120
def w60 : Nat := 11574532107696930720
def w61 : Nat := 6845471435196989440
def w62 : Nat := 11529495424217972480
def w63 : Nat := 18394077763079562308
def w64 : Nat := 5497852809276312576
def w65 : Nat := 1374463202319078144
def w66 : Nat := 52841429331589888
def w67 : Nat := 6196951989193015040
def w68 : Nat := 4971973182320803652
def w69 : Nat := 17651002172490708212
def w70 : Nat := 66688592875678956
def w71 : Nat := 18446743304910405452
def w72 : Nat := 17005851681654631424
def w73 : Nat := 18396162471486049356
def w74 : Nat := 17005852695266913516
def w75 : Nat := 6866967987036643072
def w76 : Nat := 260498356497644
def w77 : Nat := 11565525097418653644
def w78 : Nat := 11574532434114445292
def w79 : Nat := 6850923913360400128
def w80 : Nat := 18446546492328987724
def w81 : Nat := 11529495750635487052
def w82 : Nat := 12948693356635160576
def w83 : Nat := 17027264997028069196
def w84 : Nat := 6866968313454157644
def w85 : Nat := 18374862405810298880
def w86 : Nat := 1374526200899390540
def w87 : Nat := 6872295447291972684
def w88 : Nat := 14738179901698377864
def w89 : Nat := 18432332555757604044
def w90 : Nat := 48038393173158570
def w91 : Nat := 57646071807790284
def w92 : Nat := 11574426966897500160
def w93 : Nat := 2459678464767330440
def w94 : Nat := 3689517697150995660
def w95 : Nat := 14846690163102976522
def w96 : Nat := 3732583368597753036
def w97 : Nat := 3746993791333039872
def w98 : Nat := 17709495984943580356
def w99 : Nat := 14771805681702928128
def w100 : Nat := 12249791719444316330
def w101 : Nat := 17723341293061797120
def w102 : Nat := 69230749659034880
def w103 : Nat := 723401685431093760
def w104 : Nat := 12321848213987393450
def w105 : Nat := 792632478039801610
def w106 : Nat := 12249978636421081770
def w107 : Nat := 17348129857619423280
def w108 : Nat := 2488426441822743210
def w109 : Nat := 3732415143318664140
def w110 : Nat := 3513072623749755120
def w111 : Nat := 1083689698654292490
def w112 : Nat := 3727778726121552640
def w113 : Nat := 18398705315464172800
def w114 : Nat := 2497996591033133738
def w115 : Nat := 14920160586650029824
def w116 : Nat := 3526583422635012336
def w117 : Nat := 12288221703838402696
def w118 : Nat := 14699749187159851008
def w119 : Nat := 1084254856221035532
def w120 : Nat := 2488388912398502024
def w121 : Nat := 1085102528146640640
def w122 : Nat := 220411399490178816
def w123 : Nat := 18226332609794863344
def w124 : Nat := 17348077699536568512
def w125 : Nat := 1098666103590043392
def w126 : Nat := 1084255680854756556
def w127 : Nat := 14411298908615424
def w128 : Nat := 17348077751076176076
def w129 : Nat := 18432331679584275456
def w130 : Nat := 18389097782858429184
def w131 : Nat := 1152920405363654400
def w132 : Nat := 868082074056920076
def w133 : Nat := 17293822573129236480
def w134 : Nat := 3743602897472189184
def w135 : Nat := 18378925101275877120
def w136 : Nat := 12288221849867290794
def w137 : Nat := 17362489204603614192
def w138 : Nat := 18226332661334470908
def w139 : Nat := 12153149036796881064
def w140 : Nat := 17723342323853948400
def w141 : Nat := 723402415575534250
def w142 : Nat := 18229723349036891340
def w143 : Nat := 868082898690641100
def w144 : Nat := 14771806557876256716
def w145 : Nat := 11574427697041940650
def w146 : Nat := 11577253441925982890
def w147 : Nat := 724814600822787850
def w148 : Nat := 14762199025270513100
def w149 : Nat := 14738180193756154060
def w150 : Nat := 17363054353580422640
def w151 : Nat := 12302633148775906218
def w152 : Nat := 6076574518398440532
def w153 : Nat := 936747674739146508
def w154 : Nat := 68665600682226432
def w155 : Nat := 17348077905694998768
def w156 : Nat := 3526582598001291312
def w157 : Nat := 12252617464328358570
def w158 : Nat := 14770958834411044044
def w159 : Nat := 14703140957194030284
def w160 : Nat := 71208771077864448
def w161 : Nat := 18158514784117457148
def w162 : Nat := 15987178124200500684
def w163 : Nat := 1225259474395135744
def w164 : Nat := 17149969068787297792
def w165 : Nat := 17216960113260031488
def w166 : Nat := 17149970090989514478
def w167 : Nat := 14757451334060670924
def w168 : Nat := 14757170958595522764
def w169 : Nat := 71776119077928960
def w170 : Nat := 12250071364765024000
def w171 : Nat := 12321567108377804800
def w172 : Nat := 6124988953138320640
def w173 : Nat := 6124895494649937920
def w174 : Nat := 6148914326164296960
def w175 : Nat := 16204198715729174752
def w176 : Nat := 67253750442421998
def w177 : Nat := 2459565876494606882
def w178 : Nat := 18384294162584445474
def w179 : Nat := 18422724877122972330
def w180 : Nat := 15987177248027172096
def w181 : Nat := 12731870419501494448
def w182 : Nat := 18420003542893920160
def w183 : Nat := 6845575888801652480
def w184 : Nat := 6872211557990727680
def w185 : Nat := 12249977906276641280
def w186 : Nat := 4919337361663655748
def w187 : Nat := 12249790989299875840
def w188 : Nat := 13527611517561453312
def w189 : Nat := 18432387754677305088
def w190 : Nat := 18374967735588290508
def w191 : Nat := 18441394953934143232
def w192 : Nat := 18374967873027244012
def w193 : Nat := 1013612282092
def w194 : Nat := 281251638476748
def w195 : Nat := 18389322083230547712
def w196 : Nat := 5498049948275244876
def w197 : Nat := 280701882662732
def w198 : Nat := 18425350880257900288
def w199 : Nat := 18432388630850633676
def w200 : Nat := 225176545447116
def w201 : Nat := 11600991167830753280
def w202 : Nat := 16095807897365105664
def w203 : Nat := 6845717502463369164
def w204 : Nat := 9165774122367803136
def w205 : Nat := 6845576215219167052
def w206 : Nat := 16126510436727971788
def w207 : Nat := 18446687779573189836
def w208 : Nat := 3674993371882992384
def w209 : Nat := 18396359284067467084
def w210 : Nat := 12898506148373639936
def w211 : Nat := 18446567056632405760
def w212 : Nat := 17050888365133589664
def w213 : Nat := 18446639212082995360
def w214 : Nat := 281062659915680
def w215 : Nat := 3689292520605548544
def w216 : Nat := 14699973487531969536
def w217 : Nat := 18401706982208700160
def w218 : Nat := 11574511543393512684
def w219 : Nat := 12948869965690413216
def w220 : Nat := 3689572896070696704
def w221 : Nat := 14757450457887342336
def w222 : Nat := 6845554998080719872
def w223 : Nat := 18446567383049920332
def w224 : Nat := 104780022177612
def w225 : Nat := 11579599069595762688
def w226 : Nat := 57702146900819916
def w227 : Nat := 18374911660495260876
def w228 : Nat := 14757394382794312704
def w229 : Nat := 16131858461286719436
def w230 : Nat := 9259542449691328716
def w231 : Nat := 17709549019199763712
def w232 : Nat := 18446686903399861248
def w233 : Nat := 3675217672255110912
def w234 : Nat := 3746713415867891712
def w235 : Nat := 17709549861013353924
def w236 : Nat := 18446518678120772352
def w237 : Nat := 2450145844981181098
def w238 : Nat := 14771525306237779968
def w239 : Nat := 14700029562624999168
def w240 : Nat := 3674937296789962752
def w241 : Nat := 14178673034449437696
def w242 : Nat := 18302063517580000716
def w243 : Nat := 578722224518203596
def w244 : Nat := 3544668258612359424
def w245 : Nat := 14771750482783227084
def w246 : Nat := 14699974363705298124
def w247 : Nat := 57683455203143372
def w248 : Nat := 17149932561565273292
def w249 : Nat := 18394051958916041932
def w250 : Nat := 4957618542620770252
def w251 : Nat := 3684787821465501440
def w252 : Nat := 14738310159466561280
def w253 : Nat := 15982429556817329920
def w254 : Nat := 8589489291790647040
def w255 : Nat := 6149008514797120170
def w256 : Nat := 18398892962585378730
def w257 : Nat := 12249884447788258560
def w258 : Nat := 12297641735351828480
def w259 : Nat := 3727573117447110656
def w260 : Nat := 18374967589559402410
def w261 : Nat := 18374779942438196480
def w262 : Nat := 18432201129758315844
def w263 : Nat := 187647121205930
def w264 : Nat := 48076068626287854
def w265 : Nat := 15982393049595305420
def w266 : Nat := 9838338564826909900
def w267 : Nat := 11574515958619894000
def w268 : Nat := 4557430618215890688
def w269 : Nat := 14974414888423640832
def w270 : Nat := 12288259087233755784
def w271 : Nat := 17348130476094714048
def w272 : Nat := 18374910784321932288
def w273 : Nat := 18374702976624234240
def w274 : Nat := 14700030438798327756
def w275 : Nat := 12297791853048793224
def w276 : Nat := 3675161597162081280
def w277 : Nat := 18389322959403876300
def w278 : Nat := 56951266358220
def w279 : Nat := 14699805262252880640
def w280 : Nat := 9838150917705703970
def w281 : Nat := 14973623240051457792
def w282 : Nat := 17361376567555522560
def w283 : Nat := 18374742559042843392
def w284 : Nat := 1081144286285725440
def w285 : Nat := 6148895926524396612
def w286 : Nat := 6144129543616877892
def w287 : Nat := 18446726485818470400
def w288 : Nat := 1152640029898506240
def w289 : Nat := 4554264024727158528
def w290 : Nat := 18158738002157816832
def w291 : Nat := 57698848365935820
def w292 : Nat := 18216212550151634124
def w293 : Nat := 18158738878331145420
def w294 : Nat := 18378289360216575180
def w295 : Nat := 868294004923223244
def w296 : Nat := 922393275557281740
def w297 : Nat := 14973624116224786380
def w298 : Nat := 13892479829939060940
def w299 : Nat := 3743335716146577408
def w300 : Nat := 6144111951430829380
def w301 : Nat := 17207353456827616460
def w302 : Nat := 4957562467527740620
def w303 : Nat := 6172933887823096490
def w304 : Nat := 3684544975424594466
def w305 : Nat := 17339035178468679840
def w306 : Nat := 14767002937602273006
def w307 : Nat := 15982374357897628876
def w308 : Nat := 9857478863247690956
def w309 : Nat := 11597033956761989360
def w310 : Nat := 17197745778192984746
def w311 : Nat := 67818908009165040
def w312 : Nat := 14703140132560309260
def w313 : Nat := 14770959040569474300
def w314 : Nat := 57645195634461696
def w315 : Nat := 18216159773593488588
def w316 : Nat := 922337200464252108
def w317 : Nat := 48037663028718080
def w318 : Nat := 14699750063333179596
def w319 : Nat := 17365880098464464880
def w320 : Nat := 4238617326063360
def w321 : Nat := 18229723555195321596
def w322 : Nat := 12297828652328593920
def w323 : Nat := 9838263798036203724
def w324 : Nat := 11574427997689651440
def w325 : Nat := 18442505391958978800
def w326 : Nat := 1080863910820577280
def w327 : Nat := 24018831514359040
def w328 : Nat := 18085043209519168250
def w329 : Nat := 67817877217013760
def w330 : Nat := 17293823603921387760
def w331 : Nat := 868293180289502220
def w332 : Nat := 17361377598347673840
def w333 : Nat := 18216212756310064380
def w334 : Nat := 17294087486712115440
def w335 : Nat := 18374836017531226112
def w336 : Nat := 9800113166905048832
def w337 : Nat := 8574984534393648896
def w338 : Nat := 8608349214746279936
def w339 : Nat := 6148820867675914240
def w340 : Nat := 9838394347862163336
def w341 : Nat := 12297922840961417130
def w342 : Nat := 18374705175647490304
def w343 : Nat := 262705969688302
def w344 : Nat := 18374723867345166848
def w345 : Nat := 2450238573325123328
def w346 : Nat := 15924971278159633664
def w347 : Nat := 15986934255957377024
def w348 : Nat := 2459808868564401954
def w349 : Nat := 18446537661876225092
def w350 : Nat := 18374761250740519936
def w351 : Nat := 13474770088229863424
def w352 : Nat := 4900196771185098496
def w353 : Nat := 13474975696904305408
def w354 : Nat := 13527405908887011328
def w355 : Nat := 6125175870115086080
def w356 : Nat := 9280934547926319308
def w357 : Nat := 14757170082422194176
def w358 : Nat := 12943542831852598176
def w359 : Nat := 18446743665687658400
def w360 : Nat := 104453604663040
def w361 : Nat := 12297642465496268970
def w362 : Nat := 17207390840222969548
def w363 : Nat := 17149931685391944704
def w364 : Nat := 13474826163322893056
def w365 : Nat := 4957412933946328268
def w366 : Nat := 4919281870686178508
def w367 : Nat := 18446649520004508160
def w368 : Nat := 15982430432990658508
def w369 : Nat := 9857254562875572428
def w370 : Nat := 6196671613727866880
def w371 : Nat := 14738254668489084040
def w372 : Nat := 18432107379212156928
def w373 : Nat := 18446463479201071308
def w374 : Nat := 18389041707765399552
def w375 : Nat := 17197782431443897344
def w376 : Nat := 6144317044709195724
def w377 : Nat := 12250053549240676044
def w378 : Nat := 13489312229022214656
def w379 : Nat := 6149101243141062400
def w380 : Nat := 12297922110816976640
def w381 : Nat := 3684563667122271010
def w382 : Nat := 17339123139398922400
def w383 : Nat := 48131851661541290
def w384 : Nat := 18374874131071019690
def w385 : Nat := 14757432788391882478
def w386 : Nat := 14700010870927322624
def w387 : Nat := 14766965554206919918
def w388 : Nat := 3675142905464404736
def w389 : Nat := 14757245141270676548
def w390 : Nat := 14719114078010526788
def w391 : Nat := 18446463333172183210
def w392 : Nat := 18432351247455280588
def w393 : Nat := 38505773387009228
def w394 : Nat := 18398611856975790080
def w395 : Nat := 14700011601071763114
def w396 : Nat := 18398836449405684804
def w397 : Nat := 57421771435671756
def w398 : Nat := 3675143635608845226
def w399 : Nat := 15987159432502824140
def w400 : Nat := 9857404096456984780
def w401 : Nat := 11596945995831746800
def w402 : Nat := 18446556061516125440
def w403 : Nat := 18374897590182395904
def w404 : Nat := 13835338433968537344
def w405 : Nat := 4539697694678990592
def w406 : Nat := 4557361348983324672
def w407 : Nat := 18374739260507959296
def w408 : Nat := 3459044890090995456
def w409 : Nat := 14916149568230969088
def w410 : Nat := 14974187289516638208
def w411 : Nat := 17361587673788104704
def w412 : Nat := 264913582878960
def w413 : Nat := 9847684267636293802
def w414 : Nat := 3675218548428439500
def w415 : Nat := 17361588498421825728
def w416 : Nat := 18389266008137518080
def w417 : Nat := 18446463633819894000
def w418 : Nat := 18378908608601456640
def w419 : Nat := 18216198479838769152
def w420 : Nat := 18229670572478745804
def w421 : Nat := 14700027294882266352
def w422 : Nat := 14771749606609898496
def w423 : Nat := 1084258154755919628
def w424 : Nat := 1084522862180368332
def w425 : Nat := 18379132960513182732
def w426 : Nat := 18432108255385485516
def w427 : Nat := 9757796331596458
def w428 : Nat := 38468243962768042
def w429 : Nat := 17294100526232829132
def w430 : Nat := 57685860384829692
def w431 : Nat := 18442520853841248000
def w432 : Nat := 17524614461899665408
def w433 : Nat := 3675205508907725808
def w434 : Nat := 3746769490960921344
def w435 : Nat := 17510051430386381568
def w436 : Nat := 922126094231669964
def w437 : Nat := 14700026264090115072
def w438 : Nat := 14757448241684217084
def w439 : Nat := 3675204478115574528
def w440 : Nat := 18432335854292488140
def w441 : Nat := 54268372086475980
def w442 : Nat := 9838338272769133704
def w443 : Nat := 2459584568192283426
def w444 : Nat := 11574515615022510240
def w445 : Nat := 18229670778637176060
def w446 : Nat := 18413248040372076424
def w447 : Nat := 18384537154654240546
def w448 : Nat := 18394107449893519172
def w449 : Nat := 18422817605466914560
def w450 : Nat := 18422818335611355050
def w451 : Nat := 18374873400926579200
def w452 : Nat := 281105609588650
def w453 : Nat := 18398892232440938240
def w454 : Nat := 18429010879589711808
def w455 : Nat := 18388477864458649392
def w456 : Nat := 224300372118528
def w457 : Nat := 18446743854666219468
def w458 : Nat := 56075093029632
def w459 : Nat := 876173328588
def w460 : Nat := 18374967890207113200
def w461 : Nat := 18446744069414584320

def s0_T : Nat := 14033993530586874562
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,64,128]
def s0_QM : List Nat := [1,4,8,16,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,2,1]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w2,w3],[w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8391460049216894068
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 4 2 4 85 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 9114861777597660798
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s2_d_2 : List (List Nat) := [[w6,w2,w3],[w5,w1,w7],[w8,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w6,w5,w1,w3],[w5,w1,w2,w3],[w4,w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 4 [8448]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 3 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 12 [205163978892336]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3995879741670569844
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4,5,6,8,9,10],[0,1,3,7,11,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32,64,256,512,1024]
def s3_QM : List Nat := [1,2,8,128,2048,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 7 6 64 69810262081 4398046511103 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [36832]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 8970181431921507452
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64]
def s4_QM : List Nat := [1,2,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_1 : List (List Nat) := [[w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w6,w1,w3],[w11,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 6944656592455360608
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [32,64]
def s5_QM : List Nat := [2,4,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 2 4 16 17 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2]]
def s5_d_1 : List (List Nat) := [[w12,w13],[w14,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w12,w1,w3],[w14,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [4896]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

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
def s6_d_2 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 2148249801946308048
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,3,[1,2,0],true) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (17361641481138401520,3,[1,3,0],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(18374966859414961920,3,[1,2,0],true),(17361641481138401520,3,[1,3,0],true)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[2]],[4,7,8,11,12],[0,5,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,128,256,2048,4096]
def s7_QM : List Nat := [1,32,512,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 7 7 63 5 6 64 17043521 1073741823 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,6,4,1,8,0,3,5,7,10,11,9]]
def s7_d_3 : List (List Nat) := [[w5,w16,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [5]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w5,w13,w1,w3,w9],[w14,w5,w1,w3,w9],[w5,w1,w17,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 1) (nx := s7_x_3) (decHints s7_P 7 [24389123]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 17 [838277840205906688,289]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 9219009108142751728
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[4,5,6,7,8,9,10,11,13,14],[0,1,2,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192,16384]
def s8_QM : List Nat := [1,2,4,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 15 10 4 16 73300775185 1099511627775 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [2784]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 2302500442861740020
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(1,3,0)]),(1,[]),(0,[(2,1,2),(3,3,0)]),(2,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[2]],[2,4,5,6,7,8,9,10,11,12],[0,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32,64,128,256,512,1024,2048,4096]
def s9_QM : List Nat := [1,8,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 10 10 31 10 5 32 36319351833633 1125899906842623 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,5,10,7,13,6,9,1,11,12,14,15,19,8,20],[22,23,2,4,16,17,18,27]]
def s9_d_3 : List (List Nat) := [[w18,w5,w1,w3],[w18,w5,w1,w17],[w18,w5,w1,w19],[w20,w21,w3,w9],[w20,w22,w3,w9],[w20,w23,w3,w9],[w24,w25,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 7 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w26,w5,w1,w17,w9],[w5,w1,w17,w3,w19],[w5,w1,w17,w19],[w26,w5,w1,w3,w19],[w26,w20,w1,w3,w9],[w20,w1,w3,w9],[w26,w5,w21,w3,w9],[w26,w5,w22,w3,w9],[w26,w27,w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 7) (nx := s9_x_3) (decHints s9_P 21 [12803932754544198528,3473297996630]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 9 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w5,w1,w17,w3,w9],[w5,w1,w3,w9,w19],[w26,w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 9) (nx := s9_x_4) (decHints s9_P 64 [4263575281809252454,1303518345717589177,12705880759212854162,12331464569884252992,57345386577486609]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 3 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 3) (nx := s9_x_5) (decHints s9_P 14 [1993179363282131936]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 17618350576968463488
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[7,10,12,13,14],[2,3,5,6,8,9,11])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,1024,4096,8192,16384]
def s10_QM : List Nat := [4,8,32,64,256,512,2048]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 5 7 128 270549121 34359738367 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1438890477733017412
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (13889313184910721216,4,[0,3,4],true) := mkSlice (w := 6) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (9838263505978427528,4,[3,4,2],false) := mkSlice (w := 3) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (12297641735351828480,3,[2,3,1],true) := mkSlice (w := 17) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (12249977906276641280,3,[2,4,1],true) := mkSlice (w := 9) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SliceProp true s11_R s11_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_14 : SliceProp true s11_R s11_T (18446462603027742720,5,[2,0,3,1],true) := mkSlice (w := 16) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_15 : SliceProp true s11_R s11_T (18374966859414961920,5,[2,0,4,1],true) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(13889313184910721216,4,[0,3,4],true),(16557098929935,3,[0,1,3],false),(1085102592571150095,6,[0,1,3,4],false),(5787213827046133840,5,[1,3,4],false),(2459565876494606882,4,[2,3,4],false),(9838263505978427528,4,[3,4,2],false),(3472328296227680304,4,[0,3,4],false),(12297641735351828480,3,[2,3,1],true),(361700864190383365,5,[1,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(12249977906276641280,3,[2,4,1],true),(4222189076152335,3,[0,1,4],false),(17361641481138401520,7,[0,1,3,4],false),(18446462603027742720,5,[2,0,3,1],true),(18374966859414961920,5,[2,0,4,1],true)]
set_option maxRecDepth 16384 in
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_15
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,1,2),(1,1,2)]),(3,[]),(4,[(3,0,1),(3,3,2)]),(3,[(2,1,2),(1,3,0)]),(5,[]),(6,[(3,0,2)]),(7,[]),(8,[]),(9,[]),(8,[(0,1,2),(1,1,2)]),(9,[(0,2,3),(1,2,3)]),(3,[(1,1,2)]),(9,[(1,2,3),(2,4,1)]),(10,[(0,0,1)]),(4,[]),(11,[]),(12,[]),(3,[(0,1,2)]),(3,[(2,1,2)]),(13,[]),(0,[(1,0,1)]),(9,[(2,0,1),(3,1,2)]),(10,[(0,0,1),(3,4,2)]),(3,[(3,1,2),(3,3,0)]),(6,[(3,0,1)]),(10,[(0,0,1),(0,4,2)]),(4,[(0,0,1)]),(13,[(3,0,1),(0,2,3)]),(13,[(3,0,1),(1,2,3)]),(13,[(2,2,3),(3,0,1)]),(4,[(3,0,2),(3,3,1)]),(9,[(2,0,1),(3,1,3)]),(2,[(2,1,2)]),(3,[(1,0,1)]),(4,[(3,0,1)]),(2,[(1,2,3)]),(9,[(0,2,3)]),(3,[(3,0,1),(3,3,2)]),(13,[(0,2,3),(1,2,3)]),(3,[(3,1,2)]),(8,[(0,1,2)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(3,[(2,1,2),(3,3,0)]),(13,[(1,0,1),(1,2,3)]),(14,[]),(6,[]),(9,[(3,1,2)]),(9,[(1,1,2)]),(15,[]),(13,[(1,0,1),(0,2,3)]),(13,[(2,2,3),(1,0,1)]),(3,[(3,0,1)]),(2,[(1,1,2)]),(2,[(1,1,3)]),(9,[(3,1,3)]),(13,[(0,1,2),(1,4,0)]),(13,[(0,1,3),(1,4,2)]),(2,[(2,1,3)]),(3,[(2,0,2)]),(2,[(2,1,3),(1,4,2)]),(13,[(2,1,3),(1,4,2)]),(13,[(2,2,3),(1,4,0)]),(4,[(3,0,2)]),(13,[(0,1,3),(3,4,2)]),(3,[(0,0,1)]),(3,[(0,0,2)]),(13,[(2,1,3),(3,4,2)]),(3,[(3,0,2)]),(13,[(2,2,3),(0,2,3)]),(13,[(1,2,3)]),(13,[(1,2,3),(2,2,3)]),(13,[(3,2,3),(2,2,3)]),(3,[(2,0,1)]),(3,[(1,0,2)]),(8,[(1,0,1)]),(8,[(2,0,2)]),(9,[(0,1,2)]),(2,[(1,1,2),(2,4,0)]),(9,[(0,1,3)]),(3,[(2,0,2),(1,3,1)]),(2,[(2,1,2),(1,4,3)]),(3,[(2,0,2),(3,3,1)]),(3,[(2,0,1),(3,3,2)]),(3,[(3,0,2),(1,3,1)]),(3,[(3,0,1),(1,3,2)]),(3,[(3,0,2),(3,3,1)]),(3,[(3,1,2),(1,3,0)]),(13,[(0,2,3)]),(13,[(2,2,3)]),(13,[(0,1,2)]),(13,[(2,1,3)]),(13,[(3,2,3)]),(8,[(3,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[3]],[2,6,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,25,28],[0,1,3,4,5,7,11,19,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,64,256,512,1024,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,268435456]
def s11_QM : List Nat := [1,2,8,16,32,128,2048,524288,67108864,134217728,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 99 99 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[7,4,19,1,17,2,11,9,16,22,0,18,50,54,3,14],[38,21,20,39,47,46,31,13,10,63,32,41,75,30,36,51],[94,93,42,27,29,37,95,58,15,12,57,96,44,64,70,59],[110,66,69,97,35,101,104,105,106,62,112,115,45,52,72,102],[103,118,123,26,154,195,307,99,100,107,113,25,127,130,152,153],[43,77,109,117,124,125,138,148,157,164,232,253,49,111,114,116],[120,24,131,132,147,149,155,160,161,162,163,173,174,249,263,71],[82,572,108,119,121,126,133,135,136,139,140,141,146,151,159,178],[179,180,181,183,185,186,189,223,233,234,242,247,255,261,344,348],[383,74,83,6,122,128,137,150,156,158,165,170,171,206,219,224],[237,239,241,254,259,265,268,269,274,65,328,339,343,374,79,516],[323,129,134,169,376,377,176,177,175,184,187,191,193,194,196,197],[198,199,203,207,208,226,229,235,240,243,250,257,258,262,270,271],[272,273,277,290,291,302,303,182,55,56,309,321,322,337,350,352],[356,385,375,73,395,78,479,488,521,522,540,567,614,144,145,358],[363,368,167,168,378,388,190,200,202,209,211,212,220,227,236,248],[251,252,256,266,267,276,280,282,285,292,294]]
def s11_d_3_0 : List (List Nat) := [[w28,w12,w1,w29],[w28,w30,w6,w1],[w31,w32,w33,w34],[w35,w12,w1,w34],[w11,w12,w36,w33],[w5,w36,w37,w33],[w28,w30,w5,w37],[w28,w31,w30,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3_0 : LevelN true s11_T 3 s11_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_d_3_1 : List (List Nat) := [[w38,w39,w9,w40],[w41,w5,w1,w33],[w42,w43,w9,w40],[w44,w1,w45,w33],[w46,w5,w1,w33],[w47,w48,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3_1 : LevelN true s11_T 3 s11_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_d_3 : List (List Nat) := (s11_d_3_0 ++ s11_d_3_1)
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := (LevelN_append s11_l_3_0 s11_l_3_1)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 14 = s11_d_3.length := rfl
def s11_d_4_0 : List (List Nat) := [[w50,w1,w3,w33,w34],[w6,w1,w51,w3,w34],[w12,w1,w33,w29,w34],[w28,w6,w12,w1,w9],[w30,w6,w1,w33,w34],[w28,w6,w12,w1,w33],[w28,w6,w12,w1,w34],[w28,w5,w1,w3,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [869143034121485327]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w1,w52,w3,w33,w34],[w6,w53,w1,w3,w33],[w28,w54,w5,w1,w3],[w1,w55,w3,w33,w34],[w28,w0,w5,w1,w33],[w37,w3,w9,w56,w40],[w11,w37,w3,w33,w34],[w11,w57,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_2 : List (List Nat) := [[w31,w32,w33,w9,w40],[w31,w32,w9,w40,w34],[w58,w31,w32,w9,w40],[w1,w32,w9,w59,w40],[w35,w12,w1,w9,w40],[w12,w1,w32,w33,w34],[w60,w1,w32,w9,w40],[w12,w37,w9,w56,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_2 : LevelN true s11_T 4 s11_d_4_2 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [71446043798957]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_3 : List (List Nat) := [[w11,w37,w9,w59,w40],[w11,w12,w37,w33,w34],[w11,w30,w37,w9,w40],[w11,w12,w57,w9,w40],[w11,w31,w61,w9,w40],[w11,w31,w62,w9,w40],[w31,w12,w9,w56,w40],[w11,w31,w12,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_3 : LevelN true s11_T 4 s11_d_4_3 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 4 [84913578]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_4 : List (List Nat) := [[w11,w12,w36,w9,w40],[w11,w31,w30,w9,w40],[w11,w31,w60,w9,w40],[w12,w1,w9,w63,w40],[w12,w1,w33,w56,w34],[w28,w11,w12,w1,w33],[w11,w64,w30,w9,w40],[w65,w11,w30,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_4 : LevelN true s11_T 4 s11_d_4_4 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 1 [1295]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_5 : List (List Nat) := [[w66,w5,w1,w3,w33],[w11,w67,w1,w3,w33],[w68,w5,w1,w3,w33],[w28,w5,w1,w69,w33],[w70,w5,w1,w3,w34],[w70,w5,w37,w3,w34],[w28,w5,w37,w3,w34],[w5,w36,w1,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_5 : LevelN true s11_T 4 s11_d_4_5 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_6 : List (List Nat) := [[w31,w5,w3,w33,w71],[w31,w5,w36,w3,w33],[w28,w31,w5,w3,w34],[w28,w30,w5,w1,w3],[w28,w4,w12,w1,w34],[w31,w5,w72,w40,w34],[w5,w37,w9,w73,w40],[w31,w5,w37,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_6 : LevelN true s11_T 4 s11_d_4_6 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [54246739]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_7 : List (List Nat) := [[w5,w36,w37,w9,w40],[w31,w5,w57,w9,w40],[w31,w5,w74,w9,w40],[w75,w5,w37,w9,w40],[w30,w5,w1,w72,w40],[w70,w12,w5,w1,w34],[w30,w5,w72,w37,w40],[w76,w30,w5,w37,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_7 : LevelN true s11_T 4 s11_d_4_7 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 2 [3025]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_8 : List (List Nat) := [[w70,w12,w5,w37,w34],[w30,w5,w37,w33,w34],[w28,w12,w5,w37,w34],[w31,w77,w5,w9,w40],[w31,w78,w5,w9,w40],[w31,w79,w5,w9,w40],[w12,w5,w36,w1,w33],[w31,w61,w5,w9,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_8 : LevelN true s11_T 4 s11_d_4_8 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [22533344319098317]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_9 : List (List Nat) := [[w31,w62,w5,w9,w80],[w31,w81,w5,w9,w40],[w31,w12,w5,w33,w71],[w31,w60,w5,w9,w80],[w31,w62,w5,w82,w9],[w31,w60,w5,w82,w9],[w31,w5,w83,w9,w40],[w31,w12,w5,w36,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_9 : LevelN true s11_T 4 s11_d_4_9 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [347822102623]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_10 : List (List Nat) := [[w31,w30,w5,w33,w34],[w28,w31,w12,w5,w34],[w84,w5,w1,w85,w40],[w86,w87,w5,w9,w40],[w12,w88,w1,w33,w34],[w12,w39,w9,w89,w40],[w12,w39,w1,w33,w34],[w90,w38,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_10 : LevelN true s11_T 4 s11_d_4_10 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [1013275796952833501]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_11 : List (List Nat) := [[w90,w91,w12,w1,w34],[w90,w30,w1,w33,w34],[w90,w28,w12,w1,w34],[w38,w5,w1,w33,w34],[w48,w92,w5,w1,w33],[w28,w30,w12,w5,w1],[w28,w30,w5,w1,w33],[w28,w30,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_11 : LevelN true s11_T 4 s11_d_4_11 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 7 [2200087833704255]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_12 : List (List Nat) := [[w28,w4,w5,w1,w33],[w4,w93,w94,w9,w40],[w5,w1,w95,w33,w34],[w4,w96,w5,w9,w40],[w4,w97,w5,w1,w33],[w5,w1,w98,w33,w34],[w4,w5,w1,w99,w33],[w28,w4,w100,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_12 : LevelN true s11_T 4 s11_d_4_12 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_13 : List (List Nat) := [[w48,w5,w1,w101,w33],[w102,w5,w1,w101,w34],[w28,w5,w1,w101,w33],[w28,w103,w5,w1,w33],[w28,w4,w104,w1,w33],[w28,w4,w100,w1,w33],[w4,w105,w5,w1,w34],[w102,w4,w5,w1,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_13 : LevelN true s11_T 4 s11_d_4_13 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 1 [59]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_14 : List (List Nat) := [[w28,w4,w100,w1,w34],[w28,w4,w106,w1,w40],[w94,w5,w1,w107,w9],[w108,w109,w1,w3,w40],[w110,w109,w5,w1,w40],[w108,w109,w3,w9,w40],[w28,w111,w5,w1,w33],[w112,w5,w1,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_14 : LevelN true s11_T 4 s11_d_4_14 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_15 : List (List Nat) := [[w28,w5,w1,w3,w113],[w28,w114,w1,w3,w34],[w5,w1,w115,w33,w34],[w28,w116,w5,w1,w34],[w117,w118,w1,w3,w34],[w96,w5,w1,w3,w34],[w96,w117,w3,w9,w40],[w96,w44,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_15 : LevelN true s11_T 4 s11_d_4_15 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_16 : List (List Nat) := [[w119,w44,w118,w9,w40],[w119,w96,w5,w9,w40],[w120,w96,w3,w9,w40],[w43,w96,w3,w9,w40],[w42,w96,w5,w9,w40],[w121,w97,w5,w1,w33],[w122,w97,w5,w1,w33],[w28,w5,w1,w123,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_16 : LevelN true s11_T 4 s11_d_4_16 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 2 [7468831]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_17 : List (List Nat) := [[w91,w117,w1,w3,w34],[w28,w117,w1,w3,w9],[w28,w117,w1,w3,w33],[w28,w117,w1,w3,w34],[w44,w1,w124,w33,w34],[w119,w44,w1,w33,w34],[w28,w44,w1,w3,w33],[w91,w5,w1,w124,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_17 : LevelN true s11_T 4 s11_d_4_17 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 1 [93]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_18 : List (List Nat) := [[w125,w5,w1,w33,w34],[w28,w5,w1,w124,w34],[w5,w1,w45,w33,w89],[w28,w119,w5,w1,w9],[w48,w5,w49,w33,w89],[w126,w5,w1,w33,w34],[w127,w5,w1,w49,w33],[w5,w1,w128,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_18 : LevelN true s11_T 4 s11_d_4_18 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [15900040507]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_19 : List (List Nat) := [[w28,w119,w5,w1,w33],[w28,w119,w5,w1,w34],[w28,w5,w1,w3,w129],[w5,w1,w49,w33,w130],[w28,w5,w1,w3,w130],[w91,w48,w5,w49,w33],[w91,w28,w48,w5,w3],[w121,w5,w1,w99,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_19 : LevelN true s11_T 4 s11_d_4_19 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_20 : List (List Nat) := [[w121,w131,w5,w1,w33],[w132,w131,w5,w1,w33],[w28,w121,w5,w1,w133],[w134,w5,w1,w3,w33],[w28,w5,w1,w3,w135],[w28,w136,w1,w3,w9],[w28,w5,w1,w137,w9],[w28,w5,w1,w138,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_20 : LevelN true s11_T 4 s11_d_4_20 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 1 [559]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_21 : List (List Nat) := [[w28,w139,w1,w3,w9],[w28,w5,w1,w140,w33],[w141,w48,w5,w1,w33],[w48,w5,w49,w142,w33],[w143,w48,w5,w49,w33],[w47,w5,w1,w3,w34],[w28,w141,w5,w1,w33],[w47,w5,w1,w49,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_21 : LevelN true s11_T 4 s11_d_4_21 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 5 [4248567159]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_22 : List (List Nat) := [[w5,w1,w144,w49,w33],[w28,w145,w5,w1,w33],[w28,w121,w5,w1,w135],[w28,w146,w1,w3,w34],[w28,w147,w5,w1,w33],[w28,w5,w148,w3,w33],[w28,w5,w149,w3,w33],[w28,w5,w1,w150,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_22 : LevelN true s11_T 4 s11_d_4_22 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 1 [7]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_23 : List (List Nat) := [[w28,w151,w1,w3,w33],[w28,w136,w1,w3,w33],[w28,w5,w1,w137,w33],[w28,w5,w1,w138,w33],[w28,w139,w1,w3,w33],[w28,w152,w1,w3,w33],[w153,w5,w1,w3,w33],[w154,w5,w1,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_23 : LevelN true s11_T 4 s11_d_4_23 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_24 : List (List Nat) := [[w28,w136,w1,w3,w34],[w28,w5,w1,w137,w34],[w28,w5,w1,w155,w34],[w28,w5,w1,w138,w34],[w28,w156,w5,w1,w34],[w28,w157,w1,w3,w34],[w28,w5,w158,w3,w34],[w28,w5,w159,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_24 : LevelN true s11_T 4 s11_d_4_24 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_25 : List (List Nat) := [[w105,w5,w1,w3,w34],[w102,w5,w1,w3,w34],[w160,w5,w1,w3,w34],[w5,w1,w3,w161,w34],[w28,w139,w1,w3,w34],[w141,w1,w162,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_25 : LevelN true s11_T 4 s11_d_4_25 := levelStep_fast (nl := 14) (nx := s11_x_3) (decHints s11_P 0 []) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_d_4 : List (List Nat) := ((((s11_d_4_0 ++ (s11_d_4_1 ++ s11_d_4_2)) ++ (s11_d_4_3 ++ (s11_d_4_4 ++ s11_d_4_5))) ++ ((s11_d_4_6 ++ (s11_d_4_7 ++ s11_d_4_8)) ++ ((s11_d_4_9 ++ s11_d_4_10) ++ (s11_d_4_11 ++ s11_d_4_12)))) ++ (((s11_d_4_13 ++ (s11_d_4_14 ++ s11_d_4_15)) ++ (s11_d_4_16 ++ (s11_d_4_17 ++ s11_d_4_18))) ++ ((s11_d_4_19 ++ (s11_d_4_20 ++ s11_d_4_21)) ++ ((s11_d_4_22 ++ s11_d_4_23) ++ (s11_d_4_24 ++ s11_d_4_25)))))
set_option maxRecDepth 16384 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_4_0 (LevelN_append s11_l_4_1 s11_l_4_2)) (LevelN_append s11_l_4_3 (LevelN_append s11_l_4_4 s11_l_4_5))) (LevelN_append (LevelN_append s11_l_4_6 (LevelN_append s11_l_4_7 s11_l_4_8)) (LevelN_append (LevelN_append s11_l_4_9 s11_l_4_10) (LevelN_append s11_l_4_11 s11_l_4_12)))) (LevelN_append (LevelN_append (LevelN_append s11_l_4_13 (LevelN_append s11_l_4_14 s11_l_4_15)) (LevelN_append s11_l_4_16 (LevelN_append s11_l_4_17 s11_l_4_18))) (LevelN_append (LevelN_append s11_l_4_19 (LevelN_append s11_l_4_20 s11_l_4_21)) (LevelN_append (LevelN_append s11_l_4_22 s11_l_4_23) (LevelN_append s11_l_4_24 s11_l_4_25)))))
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 206 = s11_d_4.length := by decide +kernel
def s11_d_5_0 : List (List Nat) := [[w50,w1,w3,w33,w9,w40],[w50,w1,w3,w9,w40,w34],[w58,w50,w1,w3,w9,w40],[w6,w1,w51,w3,w9,w40],[w163,w6,w1,w3,w9,w40],[w6,w1,w164,w3,w40,w34],[w58,w6,w1,w164,w3,w40],[w6,w1,w2,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 13 [1111561227498011663,14362047739405]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := [[w6,w1,w165,w3,w9,w40],[w6,w1,w166,w3,w9,w40],[w12,w1,w33,w9,w29,w40],[w58,w6,w12,w1,w33,w40],[w6,w12,w1,w33,w9,w34],[w6,w12,w1,w33,w34],[w30,w6,w1,w9,w40,w34],[w30,w6,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 19 [12746229347897758171,17423790688719583964,14437200]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := [[w58,w6,w12,w1,w9,w34],[w58,w6,w12,w167,w9,w40],[w58,w6,w12,w168,w9,w40],[w58,w169,w6,w12,w1,w9],[w6,w170,w1,w3,w33,w40],[w58,w6,w171,w1,w3,w9],[w172,w6,w1,w3,w33,w34],[w5,w1,w3,w33,w29,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 12 [3727536576086966587,56635]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3 : List (List Nat) := [[w1,w52,w3,w33,w9,w40],[w173,w6,w1,w3,w33,w34],[w28,w6,w5,w1,w3,w9],[w54,w5,w1,w3,w33,w34],[w174,w6,w1,w3,w33,w34],[w28,w6,w5,w1,w3,w33],[w28,w6,w5,w1,w3,w34],[w5,w1,w175,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3 : LevelN true s11_T 5 s11_d_5_3 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 25 [1090072595008650767,2268639787419303620,8318961305268440279]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_4 : List (List Nat) := [[w5,w1,w51,w3,w34],[w1,w55,w3,w33,w9,w40],[w90,w1,w2,w3,w33,w34],[w176,w5,w1,w3,w33,w34],[w176,w5,w1,w3,w34],[w28,w5,w1,w2,w3,w33],[w177,w1,w3,w9,w56,w40],[w177,w11,w1,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_4 : LevelN true s11_T 5 s11_d_5_4 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 23 [6733853184424197391,2518390086986838877,49396]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_5 : List (List Nat) := [[w5,w1,w3,w33,w178,w34],[w177,w1,w3,w33,w179,w34],[w28,w177,w5,w1,w3,w9],[w5,w1,w180,w3,w33,w34],[w28,w177,w5,w1,w3,w33],[w28,w177,w5,w1,w3,w34],[w5,w181,w1,w33,w34],[w11,w37,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_5 : LevelN true s11_T 5 s11_d_5_5 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 14 [1224261612332596751,987099]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_6 : List (List Nat) := [[w11,w37,w3,w9,w40,w34],[w58,w11,w37,w3,w9,w40],[w11,w61,w1,w3,w9,w40],[w11,w62,w1,w3,w9,w40],[w12,w1,w3,w9,w56,w40],[w11,w12,w1,w3,w33,w34],[w11,w30,w1,w3,w9,w40],[w11,w60,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_6 : LevelN true s11_T 5 s11_d_5_6 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 21 [7744901567276057391,13021599491717569277,27494]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_7 : List (List Nat) := [[w31,w32,w9,w40],[w1,w32,w9,w182,w40],[w12,w1,w32,w33,w9,w40],[w12,w1,w32,w9,w40,w34],[w58,w12,w1,w32,w9,w40],[w11,w12,w37,w33,w9,w40],[w11,w12,w37,w9,w40,w34],[w58,w11,w12,w37,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_7 : LevelN true s11_T 5 s11_d_5_7 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 47 [17595283325358866913,16100665503794954113,1589490256239290128,3388984295945110522,1661557093329638389,41078458689722655]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_8 : List (List Nat) := [[w11,w31,w183,w9,w40],[w11,w31,w12,w33,w9,w40],[w11,w31,w12,w9,w40,w34],[w58,w11,w31,w12,w9,w40],[w11,w12,w1,w85,w9,w40],[w11,w61,w12,w1,w9,w40],[w11,w62,w12,w1,w9,w40],[w11,w183,w184,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_8 : LevelN true s11_T 5 s11_d_5_8 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 36 [2233894224676663057,1145073126704480752,9524869056403892208,2241454654677260079,993711198545803256]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_9 : List (List Nat) := [[w12,w1,w33,w9,w56,w40],[w12,w1,w9,w56,w40],[w11,w12,w1,w9,w59,w40],[w11,w12,w1,w33,w34],[w11,w30,w12,w1,w9,w40],[w11,w30,w1,w9,w40],[w11,w12,w60,w1,w9,w40],[w185,w1,w3,w9,w56,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_9 : LevelN true s11_T 5 s11_d_5_9 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 38 [1085836348715156470,17560578588928964262,17430938236612430787,13022906195029034963,30187727313942004]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_10 : List (List Nat) := [[w186,w185,w1,w3,w9,w40],[w187,w1,w3,w9,w56,w40],[w5,w1,w3,w33,w56,w34],[w11,w187,w1,w3,w33,w34],[w5,w188,w1,w3,w33],[w28,w11,w5,w1,w3,w33],[w5,w37,w3,w9,w189,w40],[w5,w37,w3,w9,w190,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_10 : LevelN true s11_T 5 s11_d_5_10 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 19 [17579201086094033910,4541033874246323147,2009841798654]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_11 : List (List Nat) := [[w5,w1,w72,w3,w40,w34],[w70,w5,w1,w3,w9,w40],[w5,w1,w37,w3,w33,w34],[w5,w1,w57,w3,w9,w40],[w5,w1,w74,w3,w9,w40],[w5,w37,w3,w9,w191,w40],[w5,w72,w37,w3,w40,w34],[w5,w37,w3,w9,w192,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_11 : LevelN true s11_T 5 s11_d_5_11 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 17 [3691610225825079123,1549508018092081375,3]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_12 : List (List Nat) := [[w193,w5,w37,w3,w9,w40],[w76,w5,w37,w3,w9,w34],[w76,w169,w5,w37,w3,w9],[w70,w5,w37,w3,w9,w40],[w5,w37,w3,w33,w34],[w5,w57,w37,w3,w9,w40],[w5,w74,w37,w3,w9,w40],[w58,w5,w82,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_12 : LevelN true s11_T 5 s11_d_5_12 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 30 [17362417522204279377,12912712880271602611,9293194414802583347]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_13 : List (List Nat) := [[w194,w31,w5,w3,w9,w40],[w31,w5,w3,w9,w195,w40],[w5,w1,w3,w9,w73,w40],[w31,w5,w1,w3,w33,w34],[w5,w36,w1,w3,w9,w40],[w196,w5,w1,w3,w9,w40],[w31,w5,w3,w33,w9,w80],[w58,w31,w5,w3,w9,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_13 : LevelN true s11_T 5 s11_d_5_13 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 18 [6030688733871821649,36825273589]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_14 : List (List Nat) := [[w31,w5,w3,w9,w40,w71],[w197,w31,w5,w3,w9,w40],[w31,w5,w3,w9,w198,w40],[w58,w31,w5,w82,w3,w9],[w31,w5,w3,w9,w73,w40],[w31,w5,w3,w33,w34],[w31,w5,w36,w3,w9,w40],[w31,w196,w5,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_14 : LevelN true s11_T 5 s11_d_5_14 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 34 [1743266361887364353,3725534592748466512,368203447326161715]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_15 : List (List Nat) := [[w5,w1,w3,w85,w199,w40],[w200,w201,w5,w1,w3,w9],[w5,w1,w202,w3,w9,w40],[w77,w5,w1,w3,w9,w40],[w203,w5,w1,w3,w9,w40],[w204,w5,w1,w3,w9,w40],[w75,w5,w1,w3,w9,w40],[w78,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_15 : LevelN true s11_T 5 s11_d_5_15 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 5 [350553]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_16 : List (List Nat) := [[w205,w5,w1,w3,w9,w40],[w79,w5,w1,w3,w9,w40],[w30,w5,w1,w3,w33,w34],[w28,w12,w5,w1,w3,w34],[w31,w5,w72,w9,w40],[w31,w5,w37,w33,w9,w40],[w31,w5,w37,w9,w40,w34],[w58,w31,w5,w37,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_16 : LevelN true s11_T 5 s11_d_5_16 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 48 [4322434416007023749,869440078028438063,2530797590994000981,3425285497422644255,10444082783028640699,50027504]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_17 : List (List Nat) := [[w12,w5,w37,w9,w189,w40],[w12,w5,w37,w9,w190,w40],[w12,w5,w1,w72,w40,w34],[w76,w169,w12,w5,w1,w9],[w5,w1,w37,w9,w59,w40],[w70,w12,w5,w1,w9,w40],[w12,w5,w1,w37,w33,w34],[w30,w5,w1,w37,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_17 : LevelN true s11_T 5 s11_d_5_17 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 27 [13190897293893697119,2250551851602024583,5449910305066628025,919625486300]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_18 : List (List Nat) := [[w12,w5,w1,w57,w9,w40],[w12,w5,w1,w74,w9,w40],[w12,w5,w37,w9,w191,w40],[w12,w5,w72,w37,w40,w34],[w12,w5,w37,w9,w192,w40],[w193,w12,w5,w37,w9,w40],[w76,w12,w5,w37,w9,w34],[w76,w169,w12,w5,w37,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_18 : LevelN true s11_T 5 s11_d_5_18 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 17 [6161202601342754143,3387362491497578079,14]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_19 : List (List Nat) := [[w5,w37,w9,w59,w40],[w70,w12,w5,w37,w9,w40],[w12,w5,w37,w33,w34],[w30,w5,w37,w9,w40,w34],[w30,w5,w37,w9,w40],[w12,w5,w57,w37,w9,w40],[w12,w5,w74,w37,w9,w40],[w12,w5,w1,w33,w9,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_19 : LevelN true s11_T 5 s11_d_5_19 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 49 [17300675013650091899,13699724911645537266,17723340133374333427,13822385218667418081,4599855677844102646,31273767418]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_20 : List (List Nat) := [[w183,w5,w82,w1,w9,w40],[w58,w12,w5,w82,w1,w9],[w183,w84,w5,w1,w9,w40],[w31,w183,w5,w206,w9,w40],[w31,w61,w5,w1,w9,w40],[w31,w62,w5,w1,w9,w40],[w31,w183,w5,w9,w199,w40],[w31,w183,w5,w9,w40,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_20 : LevelN true s11_T 5 s11_d_5_20 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 24 [2268407963382514257,1855800664314047233,1740614716565039]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_21 : List (List Nat) := [[w208,w31,w184,w5,w9,w40],[w31,w84,w5,w9,w40],[w194,w31,w12,w5,w9,w40],[w31,w12,w5,w9,w195,w40],[w12,w5,w1,w9,w73,w40],[w31,w12,w5,w1,w33,w34],[w12,w5,w36,w1,w9,w40],[w31,w30,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_21 : LevelN true s11_T 5 s11_d_5_21 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 46 [117692411850919408,2273180047000155473,10446239509253546244,17686464129295064891,8999215677575]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_22 : List (List Nat) := [[w196,w12,w5,w1,w9,w40],[w31,w60,w5,w1,w9,w40],[w31,w183,w5,w9,w209,w40],[w31,w183,w5,w209,w40],[w31,w84,w5,w9,w209,w40],[w31,w183,w5,w9,w40,w80],[w31,w12,w5,w33,w9,w80],[w58,w31,w12,w5,w9,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_22 : LevelN true s11_T 5 s11_d_5_22 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 42 [12967746200874120545,15141136040505317826,12398757333635168713,17409774896144997058,2273722387951458]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_23 : List (List Nat) := [[w31,w12,w5,w9,w40,w71],[w197,w31,w12,w5,w9,w40],[w31,w183,w5,w210,w40],[w31,w183,w5,w82,w9,w40],[w31,w12,w5,w9,w198,w40],[w58,w31,w12,w5,w82,w9],[w31,w183,w84,w5,w9,w40],[w31,w61,w5,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_23 : LevelN true s11_T 5 s11_d_5_23 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 57 [2243502331742060805,2121722250862002672,4089078341421957650,25550653371889656,3680292959492841339,3351313]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_24 : List (List Nat) := [[w31,w183,w5,w9,w40,w211],[w31,w183,w201,w5,w9,w40],[w31,w62,w5,w9,w40],[w31,w183,w5,w9,w40,w34],[w58,w31,w184,w5,w9,w40],[w31,w12,w5,w9,w73,w40],[w31,w12,w5,w33,w34],[w31,w12,w5,w36,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_24 : LevelN true s11_T 5 s11_d_5_24 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 53 [1005048145837027891,7734144086809079570,17298418661751665458,12917713785148650384,12895581664378303283,296101107503]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_25 : List (List Nat) := [[w31,w30,w5,w9,w40,w34],[w31,w30,w5,w9,w40],[w31,w196,w12,w5,w9,w40],[w31,w60,w5,w9,w40],[w5,w1,w212,w9,w40,w213],[w84,w5,w1,w9,w40,w213],[w12,w5,w1,w85,w199,w40],[w214,w215,w12,w5,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_25 : LevelN true s11_T 5 s11_d_5_25 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 31 [2184553885652243701,4590283680996722783,17820471412533606385,116]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_26 : List (List Nat) := [[w30,w5,w1,w9,w40],[w183,w184,w5,w1,w9,w211],[w183,w30,w5,w1,w9,w40],[w12,w5,w216,w1,w217,w40],[w183,w184,w62,w5,w1,w40],[w200,w12,w201,w5,w1,w9],[w12,w5,w1,w202,w9,w40],[w77,w12,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_26 : LevelN true s11_T 5 s11_d_5_26 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 8 [1005838738403380121,106]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_27 : List (List Nat) := [[w183,w87,w5,w1,w9,w40],[w203,w12,w5,w1,w9,w40],[w183,w218,w5,w1,w9,w40],[w204,w12,w5,w1,w9,w40],[w183,w5,w219,w1,w9,w40],[w75,w12,w5,w1,w9,w40],[w75,w5,w1,w9,w40],[w84,w5,w216,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_27 : LevelN true s11_T 5 s11_d_5_27 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 19 [17985914970624797776,8456065303715585]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_28 : List (List Nat) := [[w94,w12,w5,w9,w40],[w30,w5,w216,w1,w9,w40],[w220,w12,w5,w1,w9,w40],[w12,w5,w1,w221,w9,w40],[w222,w87,w5,w1,w9,w40],[w84,w5,w1,w9,w40,w223],[w224,w84,w5,w1,w9,w40],[w84,w225,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_28 : LevelN true s11_T 5 s11_d_5_28 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 16 [8429261497607258931,180370435]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_29 : List (List Nat) := [[w84,w5,w1,w33,w9,w40],[w58,w84,w5,w1,w9,w40],[w226,w12,w5,w1,w9,w40],[w12,w5,w1,w227,w9,w40],[w12,w78,w5,w1,w9,w40],[w205,w12,w5,w1,w9,w40],[w79,w12,w5,w1,w9,w40],[w208,w30,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_29 : LevelN true s11_T 5 s11_d_5_29 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 13 [777091370456232896,79546559]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_30 : List (List Nat) := [[w12,w88,w1,w33,w9,w40],[w12,w1,w33,w179,w34],[w12,w39,w1,w33,w9,w40],[w90,w12,w1,w9,w89,w40],[w90,w91,w12,w1,w9,w40],[w90,w12,w1,w33,w34],[w38,w5,w1,w33,w9,w40],[w12,w5,w1,w33,w89,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_30 : LevelN true s11_T 5 s11_d_5_30 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 51 [5725142950691700752,17935575119820438712,17897767751475167124,16086351790005236727,4201589412355587248,223457416821744]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_31 : List (List Nat) := [[w91,w12,w5,w1,w33,w34],[w12,w5,w1,w33,w34],[w30,w5,w1,w33,w9,w40],[w28,w12,w5,w1,w9,w40],[w28,w12,w5,w1,w9],[w92,w5,w1,w33,w34],[w30,w12,w5,w1,w33,w34],[w30,w5,w1,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_31 : LevelN true s11_T 5 s11_d_5_31 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 59 [4283824000120900411,2555572112516658123,3689489380662174219,18311481092256002999,1095284259172512596,8182824175951279989,655]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_32 : List (List Nat) := [[w12,w5,w228,w1,w33,w34],[w48,w12,w5,w1,w33,w34],[w28,w12,w5,w1,w33,w34],[w28,w12,w5,w1,w33],[w28,w12,w5,w1,w34],[w92,w5,w228,w1,w9,w40],[w48,w92,w5,w1,w9,w40],[w30,w5,w228,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_32 : LevelN true s11_T 5 s11_d_5_32 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 36 [5724514067900775607,4413454097367118715,16102450040667262750,10336173997784264896,112]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_33 : List (List Nat) := [[w48,w30,w5,w1,w9,w40],[w64,w30,w5,w1,w9,w40],[w30,w5,w1,w229,w9,w40],[w65,w30,w5,w1,w9,w40],[w30,w230,w5,w1,w9,w40],[w5,w1,w231,w9,w40],[w4,w5,w1,w33,w9,w232],[w4,w233,w5,w1,w33,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_33 : LevelN true s11_T 5 s11_d_5_33 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 18 [5466486265454480348,6174995160904191755,244027]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_34 : List (List Nat) := [[w58,w4,w234,w5,w1,w9],[w4,w94,w5,w9,w40],[w4,w5,w216,w1,w33,w34],[w5,w216,w1,w101,w9,w40],[w4,w220,w5,w1,w9,w40],[w4,w5,w1,w221,w9,w40],[w5,w1,w235,w33,w9,w40],[w58,w5,w1,w235,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_34 : LevelN true s11_T 5 s11_d_5_34 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 13 [12782543109821271811,15360]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_35 : List (List Nat) := [[w226,w4,w5,w1,w9,w40],[w4,w5,w1,w227,w9,w40],[w4,w5,w1,w33,w9,w236],[w4,w237,w1,w238,w9,w40],[w4,w5,w239,w1,w33,w40],[w58,w4,w5,w1,w238,w9],[w4,w208,w5,w1,w33,w34],[w208,w5,w1,w101,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_35 : LevelN true s11_T 5 s11_d_5_35 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 7 [2287942963182433]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_36 : List (List Nat) := [[w5,w1,w95,w33,w9,w40],[w4,w5,w118,w9,w89,w40],[w4,w5,w118,w1,w33,w34],[w5,w1,w98,w33,w9,w40],[w4,w5,w1,w33,w89,w34],[w91,w4,w240,w5,w9,w40],[w91,w4,w5,w1,w33,w34],[w4,w240,w5,w1,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_36 : LevelN true s11_T 5 s11_d_5_36 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 14 [17563110234918548623,10361441114849591144,10227189]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_37 : List (List Nat) := [[w58,w169,w4,w5,w1,w33],[w5,w1,w101,w33,w9,w40],[w28,w4,w5,w1,w9,w40],[w28,w4,w5,w1,w33,w9],[w28,w4,w5,w1,w9],[w5,w1,w101,w33,w34],[w4,w5,w228,w1,w33,w34],[w4,w48,w5,w1,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_37 : LevelN true s11_T 5 s11_d_5_37 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 27 [13766162081413233167,8716451251206360957,15856597816332836620,2029239479]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_38 : List (List Nat) := [[w28,w4,w5,w1,w33,w34],[w28,w4,w5,w1,w33],[w28,w4,w5,w1,w34],[w5,w228,w1,w101,w9,w40],[w48,w5,w1,w101,w9,w40],[w5,w241,w1,w101,w9,w40],[w5,w1,w101,w242,w9,w40],[w243,w5,w1,w101,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_38 : LevelN true s11_T 5 s11_d_5_38 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 29 [17910776195535813579,8273358719970162584,5412889486774304703,13509585808516675471]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_39 : List (List Nat) := [[w244,w5,w1,w101,w9,w40],[w4,w106,w1,w245,w9,w40],[w4,w106,w246,w1,w9,w40],[w58,w169,w4,w106,w1,w40],[w58,w28,w4,w5,w1,w9],[w247,w5,w1,w3,w9,w40],[w5,w1,w248,w3,w9,w40],[w5,w1,w3,w9,w249,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_39 : LevelN true s11_T 5 s11_d_5_39 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 5 [29853021096685775]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_40 : List (List Nat) := [[w250,w5,w1,w3,w9,w40],[w251,w5,w1,w3,w9,w40],[w5,w252,w1,w3,w9,w40],[w5,w1,w253,w3,w9,w40],[w254,w5,w1,w3,w9,w40],[w255,w1,w3,w9,w256,w40],[w255,w257,w1,w3,w9,w40],[w220,w258,w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_40 : LevelN true s11_T 5 s11_d_5_40 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 0 []) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_41 : List (List Nat) := [[w226,w185,w5,w1,w3,w40],[w94,w185,w5,w3,w9,w40],[w28,w185,w5,w1,w3,w40],[w58,w259,w5,w1,w3,w9],[w233,w5,w1,w3,w260,w40],[w5,w239,w1,w3,w260,w40],[w5,w1,w3,w261,w189,w40],[w5,w1,w3,w261,w195,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_41 : LevelN true s11_T 5 s11_d_5_41 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 1 [7]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_42 : List (List Nat) := [[w5,w216,w3,w9,w262,w40],[w263,w109,w5,w3,w9,w40],[w264,w215,w5,w3,w9,w40],[w263,w5,w1,w3,w33,w195],[w5,w1,w265,w3,w33,w34],[w266,w5,w1,w3,w33,w34],[w267,w5,w1,w33,w34],[w268,w5,w1,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_42 : LevelN true s11_T 5 s11_d_5_42 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 13 [13200961722836562891,51]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_43 : List (List Nat) := [[w28,w5,w13,w1,w3,w34],[w5,w1,w269,w3,w33,w34],[w28,w14,w5,w1,w3,w34],[w233,w5,w1,w3,w195,w40],[w5,w239,w1,w3,w189,w40],[w97,w5,w1,w3,w9,w40],[w94,w5,w3,w9,w189,w40],[w270,w1,w3,w9,w40,w232]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_43 : LevelN true s11_T 5 s11_d_5_43 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 10 [32685566538555]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_44 : List (List Nat) := [[w5,w1,w271,w9,w40,w232],[w5,w1,w3,w33,w189,w207],[w5,w1,w3,w272,w189,w40],[w5,w1,w3,w9,w129,w40],[w5,w1,w3,w273,w189,w40],[w233,w94,w5,w3,w9,w40],[w233,w270,w1,w3,w9,w40],[w5,w274,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_44 : LevelN true s11_T 5 s11_d_5_44 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 5 [365989]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_45 : List (List Nat) := [[w233,w275,w1,w3,w9,w40],[w194,w234,w5,w1,w3,w9],[w233,w97,w5,w1,w3,w40],[w58,w270,w216,w1,w3,w40],[w94,w5,w1,w3,w33,w9],[w58,w109,w5,w1,w3,w40],[w276,w94,w5,w1,w3,w9],[w94,w5,w1,w3,w9,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_45 : LevelN true s11_T 5 s11_d_5_45 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 3 [4]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_46 : List (List Nat) := [[w278,w109,w5,w1,w3,w40],[w94,w5,w279,w1,w3,w9],[w93,w94,w5,w3,w9,w40],[w94,w280,w5,w3,w9,w40],[w276,w94,w5,w3,w9,w40],[w94,w5,w3,w9,w277,w40],[w278,w109,w5,w3,w9,w40],[w94,w5,w279,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_46 : LevelN true s11_T 5 s11_d_5_46 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 13 [2160120463722421754,263075607441805146]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_47 : List (List Nat) := [[w5,w1,w281,w3,w9,w40],[w220,w5,w1,w282,w3,w9],[w28,w5,w216,w1,w3,w40],[w270,w1,w3,w283,w9,w40],[w58,w270,w1,w3,w33,w40],[w284,w285,w1,w3,w9,w40],[w284,w286,w1,w3,w9,w40],[w286,w1,w3,w273,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_47 : LevelN true s11_T 5 s11_d_5_47 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 4 [242041]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_48 : List (List Nat) := [[w5,w1,w3,w33,w199,w287],[w194,w288,w5,w1,w3,w9],[w226,w5,w1,w17,w3,w40],[w5,w239,w1,w3,w190,w40],[w284,w5,w1,w3,w190,w40],[w5,w1,w3,w9,w130,w40],[w5,w1,w3,w283,w195,w40],[w200,w5,w1,w3,w33,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_48 : LevelN true s11_T 5 s11_d_5_48 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 1 [59]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_49 : List (List Nat) := [[w94,w5,w3,w9,w195,w40],[w94,w5,w239,w3,w9,w40],[w5,w1,w99,w3,w9,w40],[w5,w1,w3,w273,w195,w40],[w5,w239,w1,w99,w3,w40],[w289,w5,w1,w3,w9,w40],[w28,w208,w5,w1,w3,w40],[w5,w1,w3,w290,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_49 : LevelN true s11_T 5 s11_d_5_49 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 3 [883]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_50 : List (List Nat) := [[w291,w5,w1,w3,w9,w40],[w5,w1,w3,w292,w33,w34],[w5,w1,w3,w293,w9,w40],[w5,w1,w3,w9,w294,w40],[w295,w5,w1,w3,w33,w34],[w296,w5,w1,w3,w9,w40],[w132,w284,w5,w297,w9,w40],[w132,w284,w5,w298,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_50 : LevelN true s11_T 5 s11_d_5_50 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 9 [10265294582709]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_51 : List (List Nat) := [[w58,w299,w5,w1,w3,w9],[w300,w1,w3,w273,w9,w40],[w5,w1,w301,w3,w33,w34],[w302,w5,w1,w3,w33,w34],[w303,w1,w3,w9,w40],[w187,w88,w1,w3,w9,w40],[w91,w187,w5,w1,w3,w34],[w67,w5,w1,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_51 : LevelN true s11_T 5 s11_d_5_51 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 9 [65107412628283]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_52 : List (List Nat) := [[w67,w5,w1,w3,w33],[w28,w187,w5,w1,w3,w34],[w5,w88,w1,w3,w33,w34],[w304,w5,w1,w3,w33,w34],[w5,w1,w305,w33,w34],[w28,w5,w1,w3,w33,w179],[w91,w5,w306,w3,w9,w40],[w5,w1,w306,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_52 : LevelN true s11_T 5 s11_d_5_52 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 20 [9580057161904372531,14671898499297522611]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_53 : List (List Nat) := [[w5,w39,w3,w9,w89,w40],[w5,w39,w1,w3,w33,w34],[w90,w1,w307,w3,w9,w40],[w90,w5,w118,w1,w3,w34],[w90,w91,w5,w1,w3,w34],[w90,w28,w5,w1,w3,w9],[w5,w1,w3,w33,w113,w34],[w90,w174,w1,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_53 : LevelN true s11_T 5 s11_d_5_53 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 19 [16126039761720778367,17451307591957498576,822]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_54 : List (List Nat) := [[w90,w28,w5,w1,w3,w33],[w90,w28,w5,w1,w3,w34],[w5,w1,w307,w3,w33,w34],[w308,w5,w1,w3,w33,w34],[w309,w5,w1,w33,w34],[w5,w53,w1,w3,w33],[w1,w310,w3,w33,w34],[w114,w1,w3,w9,w89,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_54 : LevelN true s11_T 5 s11_d_5_54 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 39 [8303297113173195955,14644781571445607404,8301201999738925875,1261939]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_55 : List (List Nat) := [[w114,w1,w3,w33,w34],[w91,w5,w1,w3,w33,w34],[w116,w5,w1,w9,w89,w40],[w116,w5,w1,w33,w34],[w117,w118,w1,w3,w9,w40],[w96,w5,w1,w3,w9,w40],[w5,w118,w1,w3,w89,w34],[w117,w118,w3,w9,w89,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_55 : LevelN true s11_T 5 s11_d_5_55 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 30 [5600442864765711283,1067598568277095347,5712527325603552017,129083066108]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_56 : List (List Nat) := [[w44,w118,w3,w9,w89,w40],[w96,w5,w3,w9,w89,w40],[w96,w5,w3,w9,w40],[w119,w5,w118,w9,w89,w40],[w97,w5,w1,w3,w33,w34],[w97,w5,w1,w3,w33],[w121,w5,w118,w1,w33,w34],[w28,w5,w118,w1,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_56 : LevelN true s11_T 5 s11_d_5_56 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 36 [17557549095423113871,1005268148167855629,12920279717484491646,7562445189003998067,9160105535386738483,16290272309711]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_57 : List (List Nat) := [[w91,w117,w1,w3,w9,w40],[w117,w1,w3,w33,w89,w34],[w58,w117,w1,w3,w33,w40],[w117,w1,w3,w33,w9,w34],[w117,w1,w3,w33,w34],[w44,w1,w124,w33,w9,w40],[w119,w44,w1,w33,w9,w40],[w44,w1,w3,w33,w89,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_57 : LevelN true s11_T 5 s11_d_5_57 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 23 [17560037371297971343,4318047128728058684,17306478428673668463,931847420888]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_58 : List (List Nat) := [[w44,w1,w133,w3,w9,w40],[w311,w44,w1,w3,w9,w40],[w44,w1,w3,w33,w34],[w91,w5,w1,w124,w9,w40],[w91,w5,w1,w3,w89,w34],[w5,w312,w3,w9,w89,w40],[w5,w1,w124,w33,w89,w34],[w5,w1,w124,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_58 : LevelN true s11_T 5 s11_d_5_58 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 26 [17651708045838699328,4280388619254876403,17575565779191676751,20237]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_59 : List (List Nat) := [[w119,w5,w1,w33,w89,w34],[w5,w1,w3,w33,w89,w34],[w5,w246,w3,w9,w89,w40],[w28,w5,w1,w3,w9,w89],[w5,w228,w3,w33,w89,w34],[w48,w5,w3,w33,w89,w34],[w5,w1,w49,w33,w89,w34],[w121,w5,w1,w33,w89,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_59 : LevelN true s11_T 5 s11_d_5_59 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 30 [4374048085980941811,16078048373516013371,430071799803750128,8340542519082700019]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_60 : List (List Nat) := [[w28,w5,w1,w3,w33,w89],[w28,w5,w1,w3,w89,w34],[w5,w1,w3,w33,w129,w34],[w127,w5,w1,w3,w33,w34],[w5,w228,w3,w9,w89,w40],[w5,w1,w49,w9,w89,w40],[w91,w240,w5,w1,w3,w34],[w91,w96,w5,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_60 : LevelN true s11_T 5 s11_d_5_60 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 24 [17153638534317798767,17560382631110970871,8409385931785358082,4651205]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_61 : List (List Nat) := [[w91,w5,w1,w133,w3,w34],[w91,w5,w313,w3,w9,w40],[w91,w311,w5,w1,w3,w34],[w91,w5,w167,w3,w9,w40],[w91,w28,w5,w1,w3,w9],[w314,w5,w1,w3,w33,w34],[w5,w1,w3,w33,w130,w34],[w91,w5,w228,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_61 : LevelN true s11_T 5 s11_d_5_61 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 6 [3392897229371]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_62 : List (List Nat) := [[w91,w48,w5,w3,w33,w34],[w91,w5,w1,w49,w33,w34],[w91,w121,w5,w1,w33,w34],[w91,w28,w5,w1,w3,w33],[w91,w28,w5,w1,w3,w34],[w91,w48,w5,w3,w9,w40],[w91,w5,w1,w49,w9,w40],[w5,w1,w99,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_62 : LevelN true s11_T 5 s11_d_5_62 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 14 [17813935029664479183,28533399265045]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_63 : List (List Nat) := [[w5,w1,w99,w3,w33],[w121,w240,w5,w1,w33,w34],[w28,w240,w5,w1,w3,w34],[w5,w1,w3,w315,w33,w34],[w316,w5,w1,w3,w33,w34],[w131,w5,w1,w3,w33,w34],[w131,w5,w1,w3,w33],[w28,w5,w1,w133,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_63 : LevelN true s11_T 5 s11_d_5_63 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 26 [14644327140021767667,3691103662076541747,2734586581388356844]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_64 : List (List Nat) := [[w5,w1,w313,w3,w33,w34],[w5,w312,w1,w3,w33,w34],[w311,w28,w5,w1,w3,w34],[w28,w5,w1,w3,w33],[w28,w27,w5,w1,w3,w40],[w317,w28,w5,w1,w3,w9],[w28,w100,w5,w1,w3,w9],[w314,w28,w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_64 : LevelN true s11_T 5 s11_d_5_64 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 16 [3707376441595507515,35999327943183]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_65 : List (List Nat) := [[w28,w5,w1,w144,w3,w9],[w127,w28,w5,w1,w3,w9],[w28,w5,w318,w1,w3,w9],[w28,w5,w1,w3,w319,w9],[w320,w28,w5,w1,w3,w9],[w28,w4,w5,w1,w3,w9],[w28,w5,w1,w3,w321,w9],[w28,w132,w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_65 : LevelN true s11_T 5 s11_d_5_65 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 13 [14925125595301011211,798044130088]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_66 : List (List Nat) := [[w48,w322,w5,w1,w3,w33],[w28,w322,w5,w1,w3,w33],[w5,w1,w162,w3,w33,w34],[w323,w5,w1,w3,w33,w34],[w324,w5,w1,w33,w34],[w28,w174,w5,w1,w3,w33],[w48,w5,w228,w1,w3,w33],[w28,w5,w228,w1,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_66 : LevelN true s11_T 5 s11_d_5_66 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 25 [12955574574991314891,4282702463854626611,49492847]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_67 : List (List Nat) := [[w48,w5,w1,w49,w3,w33],[w48,w5,w1,w49,w33],[w28,w48,w5,w1,w3,w33],[w5,w1,w3,w142,w33,w34],[w143,w5,w1,w3,w33,w34],[w141,w5,w1,w33,w34],[w5,w1,w49,w142,w33,w34],[w143,w5,w1,w49,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_67 : LevelN true s11_T 5 s11_d_5_67 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 51 [2591943884954614587,6866286974466035575,4374033860421450992,13218315265138448883,17038981917106746163,11460662385173543415,4]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_68 : List (List Nat) := [[w28,w5,w1,w49,w33],[w145,w5,w1,w33,w34],[w28,w121,w5,w1,w33],[w5,w1,w144,w3,w33,w34],[w5,w318,w1,w3,w33,w34],[w28,w5,w1,w3,w325,w34],[w28,w326,w5,w1,w3,w34],[w28,w121,w5,w1,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_68 : LevelN true s11_T 5 s11_d_5_68 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 48 [7634506486109114847,4268136169081813811,17469246847233535223,1287809003328872364,3702273316228641715,39793651]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_69 : List (List Nat) := [[w317,w28,w5,w1,w3,w33],[w28,w5,w104,w1,w3,w33],[w327,w28,w5,w1,w3,w33],[w28,w100,w5,w1,w3,w33],[w314,w28,w5,w1,w3,w33],[w28,w5,w1,w144,w3,w33],[w127,w28,w5,w1,w3,w33],[w28,w5,w318,w1,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_69 : LevelN true s11_T 5 s11_d_5_69 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 18 [2160548530995038455,17307220064318836625,1581850869326917917,4067807]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_70 : List (List Nat) := [[w28,w5,w1,w3,w319,w33],[w320,w28,w5,w1,w3,w33],[w28,w5,w1,w3,w328,w33],[w28,w4,w5,w1,w3,w33],[w28,w5,w1,w3,w321,w33],[w28,w132,w5,w1,w3,w33],[w317,w28,w5,w1,w3,w34],[w28,w100,w5,w1,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_70 : LevelN true s11_T 5 s11_d_5_70 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 9 [2440934634001855295,1134686072569208304]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_71 : List (List Nat) := [[w314,w28,w5,w1,w3,w34],[w28,w5,w1,w144,w3,w34],[w127,w28,w5,w1,w3,w34],[w28,w5,w318,w1,w3,w34],[w329,w28,w5,w1,w3,w34],[w28,w5,w1,w3,w319,w34],[w320,w28,w5,w1,w3,w34],[w28,w5,w1,w330,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_71 : LevelN true s11_T 5 s11_d_5_71 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 14 [17663645422417047903,9375922068756877058,14425189332361695]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_72 : List (List Nat) := [[w28,w4,w5,w1,w3,w34],[w28,w5,w1,w3,w321,w34],[w28,w132,w5,w1,w3,w34],[w5,w1,w162,w49,w9,w40],[w323,w5,w1,w49,w9,w40],[w141,w174,w1,w9,w40],[w174,w145,w1,w9,w40],[w5,w228,w3,w142,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_72 : LevelN true s11_T 5 s11_d_5_72 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 22 [2157874866609136095,12696174529848451026,14176700376026308468,1152694477]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_73 : List (List Nat) := [[w141,w5,w228,w1,w9,w40],[w5,w228,w49,w142,w9,w40],[w143,w5,w228,w49,w9,w40],[w143,w48,w5,w3,w9,w40],[w141,w48,w5,w1,w9,w40],[w48,w5,w49,w142,w9,w40],[w143,w48,w5,w49,w9,w40],[w28,w106,w5,w1,w3,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_73 : LevelN true s11_T 5 s11_d_5_73 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 14 [4176908813218445079,849055]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_74 : List (List Nat) := [[w331,w5,w167,w3,w9,w40],[w132,w5,w167,w332,w9,w40],[w58,w139,w167,w3,w9,w40],[w28,w5,w1,w167,w3,w9],[w5,w246,w167,w3,w9,w40],[w5,w246,w3,w333,w9,w40],[w132,w5,w246,w334,w9,w40],[w58,w139,w168,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_74 : LevelN true s11_T 5 s11_d_5_74 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 4 [360696]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_75 : List (List Nat) := [[w28,w5,w246,w1,w3,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_75 : LevelN true s11_T 5 s11_d_5_75 := levelStep_fast (nl := 206) (nx := s11_x_4) (decHints s11_P 0 []) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_d_5 : List (List Nat) := ((((((s11_d_5_0 ++ s11_d_5_1) ++ (s11_d_5_2 ++ s11_d_5_3)) ++ ((s11_d_5_4 ++ s11_d_5_5) ++ (s11_d_5_6 ++ (s11_d_5_7 ++ s11_d_5_8)))) ++ (((s11_d_5_9 ++ s11_d_5_10) ++ (s11_d_5_11 ++ (s11_d_5_12 ++ s11_d_5_13))) ++ ((s11_d_5_14 ++ s11_d_5_15) ++ (s11_d_5_16 ++ (s11_d_5_17 ++ s11_d_5_18))))) ++ ((((s11_d_5_19 ++ s11_d_5_20) ++ (s11_d_5_21 ++ s11_d_5_22)) ++ ((s11_d_5_23 ++ s11_d_5_24) ++ (s11_d_5_25 ++ (s11_d_5_26 ++ s11_d_5_27)))) ++ (((s11_d_5_28 ++ s11_d_5_29) ++ (s11_d_5_30 ++ (s11_d_5_31 ++ s11_d_5_32))) ++ ((s11_d_5_33 ++ s11_d_5_34) ++ (s11_d_5_35 ++ (s11_d_5_36 ++ s11_d_5_37)))))) ++ (((((s11_d_5_38 ++ s11_d_5_39) ++ (s11_d_5_40 ++ s11_d_5_41)) ++ ((s11_d_5_42 ++ s11_d_5_43) ++ (s11_d_5_44 ++ (s11_d_5_45 ++ s11_d_5_46)))) ++ (((s11_d_5_47 ++ s11_d_5_48) ++ (s11_d_5_49 ++ (s11_d_5_50 ++ s11_d_5_51))) ++ ((s11_d_5_52 ++ s11_d_5_53) ++ (s11_d_5_54 ++ (s11_d_5_55 ++ s11_d_5_56))))) ++ ((((s11_d_5_57 ++ s11_d_5_58) ++ (s11_d_5_59 ++ s11_d_5_60)) ++ ((s11_d_5_61 ++ s11_d_5_62) ++ (s11_d_5_63 ++ (s11_d_5_64 ++ s11_d_5_65)))) ++ (((s11_d_5_66 ++ s11_d_5_67) ++ (s11_d_5_68 ++ (s11_d_5_69 ++ s11_d_5_70))) ++ ((s11_d_5_71 ++ s11_d_5_72) ++ (s11_d_5_73 ++ (s11_d_5_74 ++ s11_d_5_75)))))))
set_option maxRecDepth 16384 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_5_0 s11_l_5_1) (LevelN_append s11_l_5_2 s11_l_5_3)) (LevelN_append (LevelN_append s11_l_5_4 s11_l_5_5) (LevelN_append s11_l_5_6 (LevelN_append s11_l_5_7 s11_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s11_l_5_9 s11_l_5_10) (LevelN_append s11_l_5_11 (LevelN_append s11_l_5_12 s11_l_5_13))) (LevelN_append (LevelN_append s11_l_5_14 s11_l_5_15) (LevelN_append s11_l_5_16 (LevelN_append s11_l_5_17 s11_l_5_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_5_19 s11_l_5_20) (LevelN_append s11_l_5_21 s11_l_5_22)) (LevelN_append (LevelN_append s11_l_5_23 s11_l_5_24) (LevelN_append s11_l_5_25 (LevelN_append s11_l_5_26 s11_l_5_27)))) (LevelN_append (LevelN_append (LevelN_append s11_l_5_28 s11_l_5_29) (LevelN_append s11_l_5_30 (LevelN_append s11_l_5_31 s11_l_5_32))) (LevelN_append (LevelN_append s11_l_5_33 s11_l_5_34) (LevelN_append s11_l_5_35 (LevelN_append s11_l_5_36 s11_l_5_37)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_5_38 s11_l_5_39) (LevelN_append s11_l_5_40 s11_l_5_41)) (LevelN_append (LevelN_append s11_l_5_42 s11_l_5_43) (LevelN_append s11_l_5_44 (LevelN_append s11_l_5_45 s11_l_5_46)))) (LevelN_append (LevelN_append (LevelN_append s11_l_5_47 s11_l_5_48) (LevelN_append s11_l_5_49 (LevelN_append s11_l_5_50 s11_l_5_51))) (LevelN_append (LevelN_append s11_l_5_52 s11_l_5_53) (LevelN_append s11_l_5_54 (LevelN_append s11_l_5_55 s11_l_5_56))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_5_57 s11_l_5_58) (LevelN_append s11_l_5_59 s11_l_5_60)) (LevelN_append (LevelN_append s11_l_5_61 s11_l_5_62) (LevelN_append s11_l_5_63 (LevelN_append s11_l_5_64 s11_l_5_65)))) (LevelN_append (LevelN_append (LevelN_append s11_l_5_66 s11_l_5_67) (LevelN_append s11_l_5_68 (LevelN_append s11_l_5_69 s11_l_5_70))) (LevelN_append (LevelN_append s11_l_5_71 s11_l_5_72) (LevelN_append s11_l_5_73 (LevelN_append s11_l_5_74 s11_l_5_75)))))))
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 601 = s11_d_5.length := by decide +kernel
def s11_d_6_0 : List (List Nat) := [[w5,w1,w3,w335,w9,w40],[w336,w5,w1,w3,w9,w40],[w337,w5,w1,w3,w9,w40,w34],[w58,w338,w5,w1,w3,w9,w40],[w50,w1,w3,w9,w40],[w6,w1,w164,w3,w9,w40],[w6,w1,w2,w3,w33,w9,w40],[w6,w1,w2,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 92 [3461396005392572672,6455098632261759761,2389092738288824576,1576292948887081803,7976683827655085918,17586387950236671494,5904513848475192365,3313472698245276687,15194980749084]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 : List (List Nat) := [[w58,w6,w1,w2,w3,w9,w40],[w6,w12,w1,w33,w9,w40],[w6,w12,w1,w9,w40,w34],[w58,w6,w12,w1,w9,w40],[w6,w170,w1,w3,w9,w40],[w172,w6,w1,w3,w33,w9,w40],[w172,w6,w1,w3,w9,w40,w34],[w58,w172,w6,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 136 [13605673186513254016,8867712942313288391,578847893809232641,16078686057006066525,13496017245186283714,1491055737147861835,17329995608050938187,14041943262017806114,4520555288852428,2233790017257040657,18116656393555925128,6985099915960228715,13165198215627129567,17425235666010183270,2131312034516506193,1098896320358374268,21233]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 : List (List Nat) := [[w58,w339,w6,w1,w3,w9,w40],[w5,w1,w3,w33,w9,w29,w40],[w173,w6,w1,w3,w33,w9,w40],[w58,w6,w5,w1,w3,w33,w40],[w6,w5,w1,w3,w33,w9,w34],[w6,w5,w1,w3,w33,w34],[w54,w5,w1,w3,w9,w40,w34],[w174,w6,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 71 [4012842997292941387,9507470409916084524,2725717439911351007,11671429432529271563,10805036777900543547,13678481273997472571,2250552902600872419,5412507064670076609,80865907317004863]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 : List (List Nat) := [[w58,w6,w5,w1,w3,w9,w34],[w58,w340,w5,w1,w3,w9,w40],[w58,w6,w341,w1,w3,w9,w40],[w58,w6,w5,w167,w3,w9,w40],[w58,w6,w5,w168,w3,w9,w40],[w58,w169,w6,w5,w1,w3,w9],[w5,w1,w175,w33,w9,w40],[w5,w1,w175,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 89 [2382193166456516923,3521606569127599872,17730426241745547776,3896482524104461137,17519902171423867011,7017095696807179041,6175942865319964507,154023033906046811]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_4 : List (List Nat) := [[w58,w5,w1,w175,w9,w40],[w5,w1,w51,w3,w9,w40],[w163,w5,w1,w3,w9,w40],[w5,w1,w164,w3,w40,w34],[w58,w5,w1,w164,w3,w40],[w5,w1,w3,w342,w9,w40],[w343,w169,w5,w1,w3,w9],[w90,w1,w2,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_4 : LevelN true s11_T 6 s11_d_6_4 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 168 [12840697283578697313,17519620680866009333,1768566864421686080,3976452191209231640,7148788586765182483,4157556178049706930,17519009563796034338,2307639780714426994,2565690303817332326,578865547812844082,13196433553243674005,12353380796402807329,50651422948002571]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_5 : List (List Nat) := [[w176,w5,w1,w3,w33,w9,w40],[w176,w5,w1,w3,w9,w40],[w5,w1,w2,w3,w33,w34],[w5,w1,w165,w3,w9,w40],[w5,w1,w166,w3,w9,w40],[w5,w1,w3,w344,w9,w40],[w345,w5,w1,w3,w9,w40],[w5,w1,w346,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_5 : LevelN true s11_T 6 s11_d_6_5 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 171 [6345995625422588790,13310585950207092121,14644541858990800752,2250875613558292286,8283187549967266738,13243806414721240011,7017078677138831228,6455792792157858731,8356446025042770614,9331652724012398607,12325056514511306993,9261113960087905846,7355067659178301776,1349694802485575809,142401024996]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_6 : List (List Nat) := [[w58,w5,w1,w347,w3,w9,w40],[w177,w11,w1,w3,w33,w9,w40],[w177,w11,w1,w3,w9,w40,w34],[w58,w177,w11,w1,w3,w9,w40],[w5,w1,w3,w33,w9,w178,w40],[w177,w1,w3,w33,w9,w179,w40],[w58,w177,w5,w1,w3,w33,w40],[w177,w5,w1,w3,w33,w9,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_6 : LevelN true s11_T 6 s11_d_6_6 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 32 [1130956242791698251,1932408312132830237,2572105080512974399,82983691]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_7 : List (List Nat) := [[w177,w5,w1,w3,w33,w34],[w5,w1,w180,w3,w9,w40,w34],[w58,w177,w5,w1,w3,w9,w34],[w58,w348,w5,w1,w3,w9,w40],[w58,w177,w5,w167,w3,w9,w40],[w58,w177,w5,w168,w3,w9,w40],[w58,w169,w177,w5,w1,w3,w9],[w5,w181,w1,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_7 : LevelN true s11_T 6 s11_d_6_7 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 66 [16425529112858922555,16410695788448166715,13746040765962498544,16089986060078550515,5693713495784406656,591437420862450736,901321204114184]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_8 : List (List Nat) := [[w5,w181,w1,w9,w40,w34],[w58,w5,w181,w1,w9,w40],[w5,w1,w3,w33,w9,w349],[w5,w1,w3,w350,w9,w40],[w5,w351,w1,w3,w9,w40],[w352,w5,w1,w3,w9,w40],[w5,w353,w1,w3,w33,w40],[w58,w5,w354,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_8 : LevelN true s11_T 6 s11_d_6_8 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 163 [6175943324359310171,13777083041815311707,9593319655085388579,2464084389204801536,11202854369935014067,1592218230497676811,8315388915159695494,6455083239722063378,6455206413129036579,2177968274240419379,2457683788543977650,11183432569697907336,47003]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_9 : List (List Nat) := [[w11,w37,w3,w9,w40],[w11,w183,w1,w3,w9,w40],[w11,w12,w1,w3,w33,w9,w40],[w11,w12,w1,w3,w9,w40,w34],[w58,w11,w12,w1,w3,w9,w40],[w12,w1,w32,w9,w40],[w11,w12,w37,w9,w40],[w11,w31,w12,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_9 : LevelN true s11_T 6 s11_d_6_9 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 154 [16239419372247844321,12529823137500435701,2373696074579644698,1161926702309249377,1510435350082423630,12907067706790683377,8204160746543747835,18428079963032728049,1252312062292523969,1809908233120128351,6818591125239044369,112359038748327199,17717264357179392481,2169594688908898242,1159685734635613976,17500757388455450088,17500823285336629756,15]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_10 : List (List Nat) := [[w11,w12,w1,w9,w182,w40],[w11,w183,w12,w1,w9,w40],[w11,w12,w1,w33,w9,w40],[w11,w12,w1,w9,w40,w34],[w58,w11,w12,w1,w9,w40],[w11,w355,w1,w3,w9,w40],[w11,w185,w1,w3,w33,w9,w40],[w58,w11,w185,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_10 : LevelN true s11_T 6 s11_d_6_10 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 182 [5984704588296827103,3320614036376465631,17435026757038347,1230062854417550199,17372636116819177999,17302567062452795275,15130036939225346546,7827501442124905339,4548107595850233483,1012073448769896208,5425683040967267319,8174585266429455030,506664272654751729,13148741846955194123,13222577404191533497,13382084224029010808,11200653993403474681,7358336437276709275,12733385570487071201,2976273648]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_11 : List (List Nat) := [[w5,w1,w3,w33,w9,w56,w40],[w5,w1,w3,w9,w56,w40],[w11,w187,w1,w3,w33,w9,w40],[w11,w5,w1,w3,w33,w34],[w5,w188,w1,w3,w9,w40],[w186,w5,w1,w3,w9,w40],[w5,w216,w37,w3,w9,w40],[w200,w5,w37,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_11 : LevelN true s11_T 6 s11_d_6_11 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 194 [5704009638520090991,16079250053265045687,7273748001526955168,1159882529355380246,9435998027025832272,14685053045678061135,4374034017837857595,13243902590846972863,17563110251027020977,11514520158846569393,16713393933740899516,6156702280393823767,13126504603118311801,5836684247250259824,9653074011724588441,17897194233462896735,5842580687214966661,81065017188676608,16151215532896748560,53]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_12 : List (List Nat) := [[w5,w1,w72,w3,w9,w40],[w5,w1,w37,w3,w33,w9,w40],[w5,w1,w37,w3,w9,w40,w34],[w58,w5,w1,w37,w3,w9,w40],[w5,w72,w37,w3,w9,w40],[w76,w5,w37,w3,w9,w40],[w5,w37,w3,w33,w9,w40],[w5,w37,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_12 : LevelN true s11_T 6 s11_d_6_12 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 196 [369383473978368256,9165514636992512542,289595905215123247,3437641868065501235,13798847856092838841,17388522113886928368,2270163788210635956,3314932085502377916,3643761687411102978,5778399874620858848,242634320212075793,17515903711316250368,277520038502793689,3684812237816792463,17706235168420171570,16075864055591534866,17351229787586034963,3607716544099602592,9180489359]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_13 : List (List Nat) := [[w58,w5,w37,w3,w9,w40],[w5,w210,w1,w3,w9,w40],[w31,w5,w3,w9,w199,w40],[w208,w31,w5,w3,w9,w40],[w31,w5,w1,w3,w33,w9,w40],[w31,w5,w1,w3,w9,w40,w34],[w58,w31,w5,w1,w3,w9,w40],[w31,w5,w3,w9,w209,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_13 : LevelN true s11_T 6 s11_d_6_13 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 204 [5842613740998103041,16857749654535860787,7003699820828486130,6455159374310663265,16082286409531159432,1157442697531753251,14704275963398374400,72079586299490442,3481913565065056277,13897971707467022848,5800780094538691469,629247173700822769,38326293178029320,2902645808358171928,14718890586968024100,4380898258539300156,18155050502120005512,12495]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_14 : List (List Nat) := [[w31,w5,w210,w3,w9,w40],[w31,w5,w3,w33,w9,w40],[w31,w5,w3,w9,w40,w34],[w58,w31,w5,w3,w9,w40],[w5,w216,w1,w3,w9,w40,w213],[w5,w1,w3,w9,w182,w40,w207],[w200,w5,w1,w3,w9,w182,w40],[w208,w5,w1,w3,w9,w40,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_14 : LevelN true s11_T 6 s11_d_6_14 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 168 [2442078002958844964,3324746383773213013,9452196065827365411,17001829930239512799,1375028578625858611,4094017467979084579,13389447500659014579,6608394417253391285,10164047260243268955,108839616519484210,13524929071667029264,3436929372312887087,1168816393431546658,176823318597677279,12827103860934541488,2]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_15 : List (List Nat) := [[w5,w1,w3,w85,w9,w40],[w183,w5,w1,w206,w3,w9,w40],[w183,w356,w5,w1,w3,w9,w40],[w61,w5,w1,w3,w9,w40],[w183,w5,w1,w3,w9,w40,w211],[w183,w201,w5,w1,w3,w9,w40],[w62,w5,w1,w3,w9,w40],[w183,w5,w1,w3,w9,w199,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_15 : LevelN true s11_T 6 s11_d_6_15 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 118 [5924186794648541107,9233280102047103321,7174608212175490832,3842583362137528630,6591923724259668786,1612593382544200482,13054727177014444040,16079735398916605430,1522482330667791667]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_16 : List (List Nat) := [[w200,w184,w5,w1,w3,w9,w40],[w183,w5,w357,w1,w3,w9,w40],[w183,w5,w1,w3,w9,w40,w207],[w200,w183,w5,w1,w3,w9,w40],[w208,w184,w5,w1,w3,w9,w40],[w183,w5,w1,w3,w9,w40,w34],[w58,w184,w5,w1,w3,w9,w40],[w5,w1,w212,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_16 : LevelN true s11_T 6 s11_d_6_16 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 93 [587213836437165389,17398317886497444635,14947536398787810592,1279882056585961217,9813930019139050245,2705872686063839593,403236355775681669,203521741784821845]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_17 : List (List Nat) := [[w12,w5,w1,w3,w9,w189,w40],[w84,w5,w1,w3,w9,w40],[w194,w12,w5,w1,w3,w9,w40],[w218,w5,w1,w3,w9,w40],[w12,w5,w1,w3,w9,w190,w40],[w5,w358,w1,w3,w9,w40],[w12,w5,w1,w3,w9,w195,w40],[w5,w1,w3,w9,w59,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_17 : LevelN true s11_T 6 s11_d_6_17 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 201 [6832489359434139983,23991989580704089,6360583548299137104,14700362756924651379,6316568599872708794,16972209484362439061,12732337542906004821,16948321125628118304,13045774684023338797,10778534369792544592,6126393028144818537,2305898480953219337,17657298284435147294,7600731851929046541,6436578660710579049,3664498728505]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_18 : List (List Nat) := [[w12,w5,w1,w3,w33,w34],[w30,w5,w1,w3,w9,w40,w34],[w30,w5,w1,w3,w9,w40],[w60,w5,w1,w3,w9,w40],[w31,w5,w37,w9,w40],[w12,w5,w216,w37,w9,w40],[w200,w12,w5,w37,w9,w40],[w12,w5,w1,w72,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_18 : LevelN true s11_T 6 s11_d_6_18 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 239 [2806646983626011571,17562788639559700703,12948380045213383473,13177777922829401651,11209260853026837947,10716679619836152166,13053038464622482873,5430034154670211572,5430016631203650379,10759803234113112923,1111072285270549906,2480114781326324265,5208506775706145387,16203676448326764616,18383445190437187079,4982390986156953556,4464193147810939144,4683767040255734852,2267948928716608,6077573470575657475,5910135609691734568,10536836606722560]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_19 : List (List Nat) := [[w76,w12,w5,w1,w9,w40],[w12,w5,w1,w37,w33,w9,w40],[w12,w5,w1,w37,w9,w40,w34],[w58,w12,w5,w1,w37,w9,w40],[w12,w5,w72,w37,w9,w40],[w76,w12,w5,w37,w9,w40],[w12,w5,w37,w33,w9,w40],[w12,w5,w37,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_19 : LevelN true s11_T 6 s11_d_6_19 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 218 [2320854641843198021,4199038849132299,7421685818226835459,289374467321427893,17651248473733697283,6264577771276414795,8000379272374247179,16500419234814492743,2829350361171373931,81766341574677072,3667124110472904705,1535363701834449408,12682784095900545280,17293875408989645582,3701711768247045923,216668626211788239,3617273437858496817,15345366121074339887,12781082657368528309,4465020921169695476,14918120044201500453,601652443689476]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_20 : List (List Nat) := [[w58,w12,w5,w37,w9,w40],[w12,w5,w1,w9,w209,w40],[w12,w5,w210,w1,w9,w40],[w31,w183,w5,w1,w9,w40],[w31,w12,w5,w9,w199,w40],[w208,w31,w12,w5,w9,w40],[w31,w12,w5,w1,w33,w9,w40],[w31,w12,w5,w1,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_20 : LevelN true s11_T 6 s11_d_6_20 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 268 [11906936881486582309,17779735440562434611,14140232056835011298,794045054129683523,5216401338649561216,13059867731757974824,2468541065896358667,9827172576919895538,9450584488351376708,12394573635323372674,16915725557033988368,12393941539050591984,140703499023499093,14964382710781517615,298372272584784584,17310799373750189066,4521275093367990,10418975522435204,4463208041231155536,17447510389012050038,6043611115308133532,17848679425977196331,9996783492518121697,6866818408184717191,1508933775]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_21 : List (List Nat) := [[w58,w31,w12,w5,w1,w9,w40],[w31,w12,w5,w9,w209,w40],[w31,w12,w5,w210,w9,w40],[w31,w183,w5,w9,w40],[w31,w12,w5,w33,w9,w40],[w31,w12,w5,w9,w40,w34],[w58,w31,w12,w5,w9,w40],[w183,w5,w1,w9,w182,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_21 : LevelN true s11_T 6 s11_d_6_21 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 270 [9225723683957448184,17779735515704564731,13997896313682029069,14222682047575374915,4374955744168792147,4900199227105309663,2158129385640812424,2892586549886705585,17429495728998531656,81421041355584220,4463685737118926916,1164967131534455447,14272434408959979294,1287937946112872234,17481276791025122846,17509136074800357356,16108847192048863293,10456780160181176353,2560845272988331059,3617273413737054515,6898208224419848671,13527161674755334031,6584108583397160379,13987612140582426037,2536416240594977025,3071211232999628674,3336986055608898898,2315377754849206267,1239091820515959547,2691677161692172773,11]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_22 : List (List Nat) := [[w12,w5,w216,w1,w9,w40,w213],[w12,w5,w1,w9,w182,w40,w207],[w200,w12,w5,w1,w9,w182,w40],[w208,w12,w5,w1,w9,w40,w213],[w12,w5,w1,w85,w9,w40],[w12,w5,w1,w9,w40,w359],[w214,w12,w5,w1,w9,w40],[w360,w12,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_22 : LevelN true s11_T 6 s11_d_6_22 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 129 [17408732483024346015,9272914357977568013,13276033566411008011,8932805075337951155,3593599859748332385,6578451956200842017,9261255260288120590,36422512951829296,7718649358834685224,618797576953651063,7742288552992584576,7]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_23 : List (List Nat) := [[w183,w12,w5,w1,w206,w9,w40],[w183,w356,w12,w5,w1,w9,w40],[w61,w12,w5,w1,w9,w40],[w183,w12,w5,w1,w9,w40,w211],[w12,w5,w1,w9,w217,w40],[w183,w12,w201,w5,w1,w9,w40],[w62,w12,w5,w1,w9,w40],[w183,w184,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_23 : LevelN true s11_T 6 s11_d_6_23 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 151 [9232644381438769154,11040123932411472978,4554044890998341640,17987150587333675507,3340346407033062173,13479004696651085067,7142135158776574132,6580422412801148939,2472638785388590371,5934428433982514709,5917158172356912818,1818876072645585698,827272446699609907,16092843670201491217,12442338601909842993,6157298035140166623,31524593]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_24 : List (List Nat) := [[w183,w12,w5,w1,w9,w199,w40],[w200,w184,w12,w5,w1,w9,w40],[w183,w12,w5,w357,w1,w9,w40],[w183,w12,w5,w1,w9,w40,w207],[w200,w183,w12,w5,w1,w9,w40],[w208,w184,w12,w5,w1,w9,w40],[w183,w12,w5,w1,w9,w40,w34],[w58,w184,w12,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_24 : LevelN true s11_T 6 s11_d_6_24 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 60 [15136337073363983620,2971804300309727060,12044897544822658,17416297124440806367,6715393885551327264,3492891089898249719,4165579176572130271,2440798557559545807,55]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_25 : List (List Nat) := [[w12,w5,w1,w212,w9,w40],[w12,w5,w1,w9,w189,w40],[w233,w12,w5,w1,w9,w40],[w12,w5,w216,w9,w199,w40],[w12,w5,w216,w1,w9,w40,w34],[w58,w12,w5,w357,w1,w9,w40],[w84,w12,w5,w1,w9,w40],[w84,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_25 : LevelN true s11_T 6 s11_d_6_25 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 188 [2488318244796030786,5211324928586427295,10326423160875189285,793792372618081612,9259550943351439535,1612660460482134840,9521770858415685640,121317915092988702,4746548320420168766,11096979561633103348,4994492352842588265,17310761688361300824,2158282360725650614,11096904685873740803,803314055999689184,4746784045673692332,17717190607478463993,206991100982301]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_26 : List (List Nat) := [[w12,w5,w1,w33,w9,w199,w40],[w58,w12,w5,w1,w9,w199,w40],[w12,w5,w1,w272,w9,w40],[w194,w12,w5,w1,w9,w40],[w12,w218,w5,w1,w9,w40],[w12,w5,w1,w9,w190,w40],[w12,w5,w1,w283,w9,w40],[w200,w215,w12,w5,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_26 : LevelN true s11_T 6 s11_d_6_26 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 174 [2159678003984211443,13565368913962666964,1589773221048101302,17590485268375494150,11530204752026952023,5672425254644641536,16968773808796749496,12732384598726055529,4392255608985748768,9246417047696172788,8683081405423817800,9377147895475798071,9259546270359766552,303288205731431198,58843184]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_27 : List (List Nat) := [[w200,w12,w5,w1,w33,w9,w40],[w200,w169,w12,w5,w1,w9,w40],[w12,w5,w358,w1,w9,w40],[w12,w5,w1,w9,w195,w40],[w12,w5,w239,w1,w9,w40],[w208,w12,w5,w1,w9,w40,w34],[w58,w215,w12,w5,w1,w9,w40],[w12,w5,w1,w9,w59,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_27 : LevelN true s11_T 6 s11_d_6_27 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 128 [174019667429310943,2981498991489966670,4059226857634332777,816052715487626023,3701402635604077301,1383170588111545780,12911824691726779926,17448385260717733050,17757473099489170461,7567164142304572252,6003952547204249955,53]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_28 : List (List Nat) := [[w12,w1,w33,w9,w179,w40],[w90,w12,w1,w33,w9,w40],[w12,w5,w1,w33,w9,w89,w40],[w91,w12,w5,w1,w33,w9,w40],[w58,w12,w5,w1,w33,w40],[w58,w12,w5,w1,w9,w40],[w12,w5,w1,w33,w9,w40,w34],[w12,w5,w1,w33,w9,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_28 : LevelN true s11_T 6 s11_d_6_28 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 137 [2561149541542311139,2176454538988558259,1374501924171276155,2536145718172835635,2157388177377277427,8909560388870962021,3653859604367884427,2177311420415603497,12840747734786986533,17524108250476378917,802524394397881629,2453092839209509666,801113726993546418,54481375]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_29 : List (List Nat) := [[w12,w5,w1,w33,w34],[w92,w5,w1,w9,w40,w34],[w30,w12,w5,w1,w9,w40,w34],[w30,w12,w5,w1,w9,w40],[w30,w5,w1,w9,w40,w34],[w30,w5,w1,w9,w40],[w12,w5,w228,w1,w9,w40,w34],[w48,w12,w5,w1,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_29 : LevelN true s11_T 6 s11_d_6_29 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 197 [11470720438842952763,16084407001237560821,4308815898994405729,17560750868652965835,5899500779541345077,12643633981136641530,6590488041722617333,5410876700740180811,2981910132740191409,16106830644573784819,6589155341759789857,6581225484125247081,1585072847649987410,818461191359650651,13728061673065914203,17362884386067568628,8621611512412095671,8122086217672078783,7052519084407737207,17734610603975515644,8640224010550951839,13257969197351127899,15874023529974062155,16079290964190183903,9030244718851095955,8104898092062339255,10817074883892485624,24418219455]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_30 : List (List Nat) := [[w58,w12,w5,w1,w9,w34],[w12,w60,w5,w1,w9,w40],[w58,w12,w5,w1,w167,w9,w40],[w58,w12,w5,w168,w1,w9,w40],[w12,w5,w1,w33,w9,w40],[w12,w5,w1,w9,w40,w34],[w58,w169,w12,w5,w1,w9,w40],[w58,w169,w12,w5,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_30 : LevelN true s11_T 6 s11_d_6_30 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 136 [17807838935152615202,2540275841064445696,10838237008077967138,17777156564328808456,17474137439184880327,1781089348107813761,2536142868726355510,13068139605603337715,1924368615867767637,3689087955294520854,4562673136498356002,3202816739582579]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_31 : List (List Nat) := [[w4,w5,w1,w9,w189,w40],[w4,w233,w5,w1,w9,w40],[w4,w5,w216,w9,w199,w40],[w4,w5,w216,w1,w33,w9,w40],[w4,w5,w216,w1,w9,w40,w34],[w58,w4,w5,w216,w1,w9,w40],[w58,w4,w5,w357,w1,w9,w40],[w5,w1,w235,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_31 : LevelN true s11_T 6 s11_d_6_31 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 119 [17118385643195512045,4629775484745858827,15640926395665497588,294530017239661975,8205351880456422464,305686351650242034,17311915826169627615,6277441786992334621,2157457177511143418,8555066896444280919,7753958258733445599,14600757816769270496,3267682967170729]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_32 : List (List Nat) := [[w4,w5,w1,w33,w9,w199,w40],[w58,w4,w5,w1,w9,w199,w40],[w4,w5,w1,w272,w9,w40],[w194,w4,w5,w1,w9,w40],[w4,w5,w1,w9,w190,w40],[w4,w5,w1,w283,w9,w40],[w200,w4,w215,w5,w9,w40],[w200,w4,w5,w1,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_32 : LevelN true s11_T 6 s11_d_6_32 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 123 [844176409226805036,13166766071916393408,3196999477485015081,16147200830879530052,8073441891116666801,5105124394975653131,289431473979722516,3528924883367786308,289431461089390841,2157302801158554084,35028100777705543]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_33 : List (List Nat) := [[w200,w169,w4,w5,w1,w9,w40],[w4,w5,w1,w9,w195,w40],[w4,w5,w239,w1,w9,w40],[w4,w208,w5,w1,w33,w9,w40],[w4,w208,w5,w1,w9,w40,w34],[w58,w4,w208,w5,w1,w9,w40],[w58,w4,w215,w5,w1,w9,w40],[w4,w5,w118,w1,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_33 : LevelN true s11_T 6 s11_d_6_33 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 89 [12225489624155608031,7871718067768721578,12297546084904580107,5035131573938249825,708155126619372475,17584537703408333828,7706173392811850346,17330378530671821888,13308914811401859194,5386230653604978439,360927]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_34 : List (List Nat) := [[w4,w5,w1,w33,w9,w89,w40],[w91,w4,w5,w1,w33,w9,w40],[w4,w240,w5,w1,w33,w9,w40],[w58,w4,w5,w1,w33,w9,w40],[w58,w4,w5,w1,w33,w40],[w4,w5,w1,w33,w9,w40,w34],[w4,w5,w1,w33,w9,w34],[w4,w5,w1,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_34 : LevelN true s11_T 6 s11_d_6_34 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 110 [4660091707369578284,9358348212928741855,9808260052903354185,12641798457153716703,6859840365119125369,18195069351666607606,12948060868695283741,12951424199870694320,17831632236589817340,12731886711090178077,4254840671678361795,13189982331592182796,14644522067741765827,14644522070998502203,17978896894431429087,2962796197030373405,401347346940793311]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_35 : List (List Nat) := [[w5,w1,w101,w9,w40,w34],[w5,w1,w101,w9,w40],[w4,w5,w228,w1,w9,w40,w34],[w4,w48,w5,w1,w9,w40,w34],[w58,w4,w5,w1,w9,w34],[w58,w4,w341,w1,w9,w40],[w58,w4,w361,w1,w9,w40],[w58,w4,w5,w1,w167,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_35 : LevelN true s11_T 6 s11_d_6_35 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 148 [8543855660482906971,13526310839878491639,8578080796298382235,13210385181464818871,9880325060973513588,18127515892588319199,18175950310743935783,14677425463275806583,10091291091433928561,10511198140943995359,17478997302131679137,11222883138095531021,7741889503742069538,8358752438587703519,4674512172735969163,7753816157365254003,8896566254999166838,17572895574265869495,4429709176951]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_36 : List (List Nat) := [[w58,w4,w5,w168,w1,w9,w40],[w58,w169,w4,w5,w1,w9,w40],[w58,w169,w4,w5,w1,w9],[w15,w5,w1,w3,w33,w34],[w5,w216,w362,w3,w9,w40],[w5,w1,w363,w3,w9,w40],[w5,w1,w362,w3,w33,w9,w40],[w58,w5,w1,w362,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_36 : LevelN true s11_T 6 s11_d_6_36 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 105 [853465077161868788,13804060046594382716,16072047404927950320,12908010384205215731,12890223469311245107,12818154058065591091,9430556329094747955,10736599172563165440,14055869845401174105,16095901034448023602,12803554035]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_37 : List (List Nat) := [[w5,w364,w1,w3,w9,w40],[w208,w365,w5,w3,w9,w40],[w366,w5,w1,w3,w33,w9,w40],[w58,w365,w5,w1,w3,w9,w40],[w5,w216,w1,w3,w9,w40,w367],[w208,w5,w1,w3,w9,w40,w367],[w5,w1,w3,w33,w9,w367],[w355,w5,w1,w368,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_37 : LevelN true s11_T 6 s11_d_6_37 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 82 [9825047958058721633,2163981687913459715,4187774203114167798,16086284658365108226,2317716583195783330,2484612745207157115,698480305581270978]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_38 : List (List Nat) := [[w355,w369,w5,w1,w3,w9,w40],[w355,w5,w1,w3,w9,w199,w40],[w200,w370,w5,w1,w3,w9,w40],[w355,w5,w357,w1,w3,w9,w40],[w208,w370,w5,w1,w3,w9,w40],[w355,w5,w1,w3,w33,w40],[w58,w370,w5,w1,w3,w9,w40],[w58,w370,w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_38 : LevelN true s11_T 6 s11_d_6_38 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 54 [17741914418426081920,12898314690224089629,8625291325978784016,5414229119947970483,30153791552742161]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_39 : List (List Nat) := [[w255,w1,w3,w9,w40],[w185,w371,w1,w3,w9,w40],[w185,w5,w1,w3,w9,w40,w232],[w233,w258,w5,w1,w3,w9,w40],[w185,w5,w216,w3,w199,w40],[w185,w5,w216,w1,w3,w40,w34],[w185,w5,w1,w3,w33,w199,w40],[w185,w5,w1,w3,w9,w372,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_39 : LevelN true s11_T 6 s11_d_6_39 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 75 [16102798448723574788,16214088973740284321,4616504507944367925,84074234113601856,12682208982077800450,13411148703133093370,51069249]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_40 : List (List Nat) := [[w194,w185,w5,w1,w3,w9,w40],[w185,w5,w1,w3,w9,w40,w373],[w185,w5,w1,w3,w9,w374,w40],[w200,w169,w258,w5,w1,w3,w9],[w185,w5,w1,w3,w9,w40,w236],[w185,w5,w1,w238,w3,w9,w40],[w58,w215,w258,w5,w1,w3,w9],[w5,w1,w375,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_40 : LevelN true s11_T 6 s11_d_6_40 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 73 [1157443482591433793,5616182344683622422,12327514027471282240,1590977634297127729,11058964305977754694,27990692101]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_41 : List (List Nat) := [[w185,w5,w357,w3,w9,w40,w207],[w376,w5,w1,w3,w9,w40],[w377,w5,w1,w3,w9,w40],[w185,w5,w1,w3,w190,w40],[w185,w5,w1,w3,w283,w40],[w200,w215,w185,w5,w3,w9,w40],[w5,w378,w1,w3,w9,w40],[w185,w5,w1,w3,w195,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_41 : LevelN true s11_T 6 s11_d_6_41 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 121 [4897250892095967,3316338594432784721,5069247237269643580,8036744667822293352,9818522417854955710,7081380734891869730,5836682735398986207,202384328385945,27215532183978035]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_42 : List (List Nat) := [[w185,w5,w239,w1,w3,w40],[w185,w5,w1,w3,w33,w40,w34],[w185,w5,w1,w3,w33,w34],[w379,w5,w1,w3,w9,w40],[w58,w169,w185,w5,w1,w3,w40],[w5,w380,w1,w3,w9,w40],[w5,w371,w1,w3,w33,w9,w40],[w58,w5,w371,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_42 : LevelN true s11_T 6 s11_d_6_42 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 125 [7063366257185523202,12887646213846512096,2531642162474519331,12842896299083381515,7355954169624225296,11190120829483662097,13120700117866722123,8647059421038820022,3148404363128912213,576604479097439025,8]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_43 : List (List Nat) := [[w381,w5,w1,w3,w33,w9,w40],[w58,w381,w5,w1,w3,w9,w40],[w5,w1,w382,w33,w9,w40],[w58,w5,w1,w382,w9,w40],[w383,w5,w1,w3,w33,w9,w40],[w383,w5,w1,w3,w9,w40],[w5,w1,w3,w384,w9,w40],[w5,w216,w385,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_43 : LevelN true s11_T 6 s11_d_6_43 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 128 [14069254307602006080,3616761380872787474,6052909805850506019,1378734471194555665,11049582241516794035,12837148660904169765,9260304727318966448,1689713209112090960,3101103844507649]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_44 : List (List Nat) := [[w5,w386,w1,w3,w9,w40],[w5,w1,w385,w3,w33,w9,w40],[w58,w5,w1,w387,w3,w9,w40],[w388,w5,w1,w3,w9,w40],[w208,w5,w389,w3,w9,w40],[w5,w390,w1,w3,w33,w9,w40],[w58,w5,w390,w1,w3,w9,w40],[w5,w216,w1,w3,w9,w40,w391]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_44 : LevelN true s11_T 6 s11_d_6_44 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 100 [25215104723214689,121668125619137208,5836684247287726212,17476293132261295513,2111136414658637,223925473099428092,9124820026652656312,2156397791]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_45 : List (List Nat) := [[w208,w5,w1,w3,w9,w40,w391],[w5,w1,w3,w261,w9,w392,w40],[w393,w5,w1,w3,w9,w394,w40],[w5,w1,w3,w261,w9,w199,w40],[w200,w5,w1,w3,w9,w394,w40],[w5,w216,w1,w3,w9,w394,w40],[w208,w5,w1,w3,w9,w394,w40],[w58,w5,w1,w3,w9,w394,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_45 : LevelN true s11_T 6 s11_d_6_45 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 46 [10020556725860453879,12317671197449392642,577481433841435519,13132561405523804203,820]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_46 : List (List Nat) := [[w5,w395,w1,w3,w9,w40],[w263,w234,w5,w1,w3,w9,w40],[w263,w5,w216,w3,w9,w199,w40],[w5,w1,w3,w9,w396,w40],[w263,w5,w1,w3,w9,w372,w40],[w264,w5,w1,w3,w9,w40],[w263,w5,w1,w3,w9,w374,w40],[w263,w5,w1,w3,w9,w374]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_46 : LevelN true s11_T 6 s11_d_6_46 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 98 [1178137159224549729,17560061639297230849,1601013189871422237,6435855308485039622,1612676800714245641,1153280393577070872,3713291784913024068,27412138763]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_47 : List (List Nat) := [[w263,w397,w208,w5,w3,w9,w40],[w398,w5,w1,w3,w9,w40],[w263,w5,w1,w238,w3,w9,w40],[w263,w5,w1,w238,w3,w9],[w263,w5,w1,w3,w9,w189,w40],[w263,w233,w5,w1,w3,w9,w40],[w263,w169,w5,w357,w1,w3,w9],[w263,w5,w1,w3,w9,w195,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_47 : LevelN true s11_T 6 s11_d_6_47 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 67 [1253712300457460959,28719317899628800,7359501013791805376,13119003382714927872,12682188922952941853,5094098124891954672]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_48 : List (List Nat) := [[w263,w5,w239,w1,w3,w9,w40],[w263,w215,w5,w1,w3,w33,w9],[w5,w1,w3,w33,w384,w9,w40],[w263,w169,w5,w1,w3,w33,w9],[w58,w383,w5,w1,w3,w9,w40],[w5,w1,w265,w3,w33,w9,w40],[w5,w1,w265,w3,w9,w40,w34],[w58,w5,w1,w265,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_48 : LevelN true s11_T 6 s11_d_6_48 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 46 [2158374451096273217,10029711237395476843,12356502924623365062,12817139333719393284,41675670535]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_49 : List (List Nat) := [[w58,w5,w1,w399,w3,w9,w40],[w266,w5,w1,w3,w33,w9,w40],[w266,w5,w1,w3,w9,w40,w34],[w58,w266,w5,w1,w3,w9,w40],[w58,w400,w5,w1,w3,w9,w40],[w267,w5,w1,w33,w9,w40],[w267,w5,w1,w9,w40,w34],[w58,w267,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_49 : LevelN true s11_T 6 s11_d_6_49 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 119 [16071104073264269376,3248518032816900273,7494016202592268767,13051208747634395823,3616461170490619416,13095160618713740067,5050253383167988053,2464369062905585728,12840677348862939413,882056109226789]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_50 : List (List Nat) := [[w58,w401,w5,w1,w9,w40],[w5,w1,w3,w33,w9,w402],[w170,w5,w1,w3,w33,w40],[w58,w5,w171,w1,w3,w9],[w172,w5,w1,w3,w33,w34],[w5,w1,w3,w403,w9,w40],[w5,w404,w1,w3,w9,w40],[w405,w5,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_50 : LevelN true s11_T 6 s11_d_6_50 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 159 [12840677348862939685,10025894826635950885,896791517065359974,9507996853027288626,2766112072250471307,2493632676837409963,3536696968973593778,3612767944756562978,8246692123692842866,10778567497169854883,11700740179451126579,3831355140159668232,173363]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_51 : List (List Nat) := [[w58,w406,w5,w1,w3,w9,w40],[w5,w13,w1,w3,w33,w34],[w268,w5,w1,w3,w9,w40,w34],[w5,w1,w3,w407,w9,w40],[w408,w5,w1,w3,w9,w40],[w5,w1,w409,w3,w9,w40,w34],[w58,w5,w1,w410,w3,w9,w40],[w14,w5,w1,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_51 : LevelN true s11_T 6 s11_d_6_51 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 99 [16373734485180330843,3513901777829098356,12330286625098281439,10778530115267670259,9225648443395232547,15167319989707561365,4373939900449524775,4373522141781668667,12817016673815769868,13]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_52 : List (List Nat) := [[w5,w1,w269,w3,w9,w40,w34],[w5,w1,w3,w283,w9,w40],[w5,w216,w1,w3,w9,w40,w236],[w5,w216,w1,w238,w3,w9,w40],[w208,w5,w1,w3,w9,w40,w232],[w208,w234,w5,w1,w3,w9,w40],[w208,w5,w216,w1,w3,w40,w34],[w58,w215,w5,w357,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_52 : LevelN true s11_T 6 s11_d_6_52 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 69 [7008950249683531195,2492062380302287969,13290489699256763272,9317370946866260875,11685446510854403971,13475739089626116098,674]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_53 : List (List Nat) := [[w5,w239,w1,w3,w9,w40],[w233,w5,w1,w3,w9,w40],[w5,w118,w1,w3,w9,w40,w34],[w233,w5,w1,w3,w9,w189,w40],[w5,w216,w3,w9,w199,w40,w232],[w5,w216,w1,w411,w9,w40,w232],[w5,w216,w1,w411,w9,w40],[w5,w1,w3,w9,w189,w40,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_53 : LevelN true s11_T 6 s11_d_6_53 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 103 [13510805038240391521,6341210550724395074,3713292671285495193,10101787129252891563,2495734499770179715,2475240630236443299,16078454035898118693,18364576331285678868,13969885349768285213,45062]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_54 : List (List Nat) := [[w5,w1,w17,w3,w9,w40,w232],[w412,w5,w1,w3,w9,w189,w40],[w5,w1,w3,w33,w9,w232],[w5,w1,w3,w272,w9,w40],[w233,w5,w357,w3,w9,w40,w207],[w233,w413,w5,w1,w3,w9,w40],[w233,w5,w1,w3,w9,w199,w40],[w233,w5,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_54 : LevelN true s11_T 6 s11_d_6_54 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 69 [6323580592650476469,5618382861220010586,2361893578539213521,42103865152507907,9241783092222834755,9016250971940569567,50]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_55 : List (List Nat) := [[w233,w5,w1,w238,w3,w9,w40],[w233,w5,w1,w3,w9,w40,w207],[w233,w5,w1,w3,w33,w40],[w58,w234,w5,w1,w3,w9,w40],[w58,w234,w5,w1,w3,w9],[w270,w216,w1,w3,w9,w40],[w94,w5,w1,w3,w9,w40],[w5,w216,w1,w271,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_55 : LevelN true s11_T 6 s11_d_6_55 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 139 [2656842443738587323,5930662903617953267,8205333330617973044,17452306303764628354,3971596675118031437,17582230052598055169,4612812203109919773,4818923508144922411,71496890539415888,18014673454760964,2656872112179769834,11241083361027702281,702572263077298655,2273948]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_56 : List (List Nat) := [[w5,w216,w1,w3,w33,w199,w40],[w58,w5,w216,w1,w3,w199,w40],[w5,w216,w1,w3,w9,w372,w40],[w194,w5,w216,w1,w3,w9,w40],[w94,w5,w1,w3,w9],[w94,w5,w357,w3,w9,w40],[w94,w5,w3,w9,w40],[w270,w357,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_56 : LevelN true s11_T 6 s11_d_6_56 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 116 [16105027388265614832,9710288021246312129,13970028295977258483,16887949679503345786,14001113799770054129,2162266603277046239,2158407514595787912,419361433765934108,17857299440443661808,48728097077300509,16070094575646536516,11747361507470412961,288231480888583075,2164474260535681300,4]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_57 : List (List Nat) := [[w414,w5,w1,w3,w9,w40],[w5,w216,w1,w415,w9,w40],[w5,w1,w3,w9,w416,w40],[w5,w216,w3,w292,w9,w40],[w5,w216,w1,w3,w9,w40,w287],[w284,w5,w357,w1,w3,w9,w40],[w5,w216,w1,w17,w3,w40,w34],[w5,w216,w1,w3,w9,w40,w417]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_57 : LevelN true s11_T 6 s11_d_6_57 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 90 [613691974035183201,8286713633270793326,16168310789898248242,6043980526074288469,13284413836052398117,18136983873114416027,3893446202189]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_58 : List (List Nat) := [[w5,w216,w1,w3,w9,w418,w40],[w5,w1,w3,w419,w9,w40],[w5,w216,w3,w420,w9,w40],[w5,w421,w1,w3,w9,w40],[w5,w216,w3,w9,w89,w40],[w5,w216,w1,w3,w33,w40,w34],[w5,w216,w1,w3,w33,w34],[w220,w5,w357,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_58 : LevelN true s11_T 6 s11_d_6_58 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 120 [17091928251764258984,10751596823024787809,6127574535780539541,1297040197378462944,5789823195906057750,229723026550790149,14640588720205690880,3612743581533413947,12876401710216655395,14091]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_59 : List (List Nat) := [[w220,w5,w1,w3,w9,w40],[w5,w216,w1,w49,w9,w40],[w5,w216,w167,w3,w9,w40],[w58,w169,w5,w216,w1,w3,w40],[w5,w216,w1,w422,w3,w9,w40],[w5,w1,w221,w3,w9,w40],[w270,w1,w3,w9,w372,w40],[w194,w270,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_59 : LevelN true s11_T 6 s11_d_6_59 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 138 [9224596435394631265,2159387322161834928,2536015674769611690,2473080502220891319,161568982407721587,13203940440378114082,9907747785083850800,13474915244674871424,1880936744971416322,4504358568528763,555081210965663233,758898502478]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_60 : List (List Nat) := [[w200,w270,w1,w3,w9,w40],[w270,w1,w3,w33,w9,w40],[w58,w270,w1,w3,w9,w40],[w286,w1,w271,w9,w40],[w423,w286,w1,w9,w40],[w286,w1,w3,w9,w372,w40],[w194,w286,w1,w3,w9,w40],[w286,w1,w17,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_60 : LevelN true s11_T 6 s11_d_6_60 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 156 [16087056472885956609,8897705506049494737,12616748023008198913,13471025907485423291,7715065559352606987,2159113958545931183,18303386108696669164,12875987816162306572,13105522942071700992,12682242516120154290,12732972783008108034,5310282850317131776,4351954299549255860,12253059405087790074,11581755436289193466,42847]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_61 : List (List Nat) := [[w286,w1,w282,w3,w9,w40],[w412,w286,w1,w3,w9,w40],[w286,w1,w3,w33,w9,w40],[w58,w286,w1,w3,w9,w40],[w5,w1,w3,w283,w9,w199,w40],[w200,w5,w1,w271,w9,w40],[w200,w5,w1,w3,w9,w372,w40],[w5,w1,w3,w9,w199,w40,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_61 : LevelN true s11_T 6 s11_d_6_61 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 138 [321438332976696822,2157418523140794884,7455330584552778270,16100570596885135524,7545986416974144225,8498363148669273739,8266091084077757946,18061475218190874123,826162710591354741,613350621628407287,13887348203727133726,6290130298378248233,505374730901982139]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_62 : List (List Nat) := [[w284,w5,w1,w3,w9,w40,w207],[w5,w1,w17,w3,w33,w199,w40],[w194,w5,w1,w17,w3,w9,w40],[w5,w1,w271,w9,w372,w40],[w194,w5,w1,w271,w9,w40],[w5,w1,w271,w33,w9,w40],[w58,w5,w1,w271,w9,w40],[w423,w5,w1,w9,w372,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_62 : LevelN true s11_T 6 s11_d_6_62 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 119 [3437669412423122946,2158002546351617247,16275858238047966558,13385273266868166148,260095134880227376,270277219766217310,3617273637138710684,6467179801248674603,2534161762801104162,5620775642437582898,12144774679340]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_63 : List (List Nat) := [[w194,w423,w5,w1,w9,w40],[w284,w5,w1,w3,w9,w199,w40],[w424,w5,w1,w3,w9,w40],[w5,w22,w3,w9,w40,w207],[w5,w1,w3,w273,w9,w199,w40],[w5,w1,w3,w9,w425,w40],[w58,w5,w1,w3,w33,w199,w40],[w226,w5,w1,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_63 : LevelN true s11_T 6 s11_d_6_63 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 125 [13889015351733230249,12731676334114079434,7358799457103034832,9535696738711830609,12307249998135361685,11935897197931545804,4819378797919578709,5788838673258458192,10416995905345791184,459146963056613445,176307]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_64 : List (List Nat) := [[w226,w5,w1,w3,w9,w40],[w58,w5,w1,w3,w9,w426,w40],[w5,w1,w3,w227,w9,w40],[w58,w5,w1,w3,w9,w372,w40],[w194,w5,w1,w3,w9,w372,w40],[w427,w5,w1,w3,w9,w372,w40],[w5,w1,w3,w283,w9,w190,w40],[w208,w5,w1,w3,w9,w40,w373]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_64 : LevelN true s11_T 6 s11_d_6_64 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 80 [3459425962406975073,16120386364765061128,804840441125190561,14347903546743107595,4653789836367913313,897976582013704,17325615282684723222,275021]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_65 : List (List Nat) := [[w5,w1,w17,w3,w190,w40],[w5,w1,w17,w3,w9,w40,w373],[w428,w5,w1,w3,w9,w374,w40],[w208,w5,w1,w3,w9,w374,w40],[w5,w1,w17,w3,w283,w40],[w412,w5,w1,w3,w9,w374],[w58,w5,w1,w3,w9,w374,w40],[w200,w5,w1,w238,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_65 : LevelN true s11_T 6 s11_d_6_65 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 88 [14449481024214531695,13364305342753716681,5783993523081547952,4698528287457933914,12701035291323707139,14540015498073005858,17479078353818653225,16360226732794311472,2252019042194625]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_66 : List (List Nat) := [[w200,w5,w1,w3,w9,w195,w40],[w200,w5,w239,w1,w3,w9,w40],[w200,w215,w5,w1,w3,w33,w9],[w200,w169,w215,w5,w1,w3,w9],[w208,w109,w5,w3,w9,w40],[w200,w215,w5,w3,w9,w195,w40],[w200,w215,w5,w239,w3,w9,w40],[w5,w1,w429,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_66 : LevelN true s11_T 6 s11_d_6_66 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 67 [17350953242839867147,2157939736747486749,12546457898642309742,2315659724048190960,16164630656873001024,13120706320837516787,11048237849635030750,21480703125]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_67 : List (List Nat) := [[w200,w288,w5,w1,w3,w9,w40],[w430,w5,w1,w3,w9,w40],[w200,w5,w21,w3,w9,w40],[w200,w5,w1,w3,w9,w418,w40],[w200,w5,w1,w3,w9,w431,w40],[w200,w284,w5,w1,w3,w9,w40],[w200,w169,w5,w1,w282,w3,w9],[w5,w1,w3,w33,w227,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_67 : LevelN true s11_T 6 s11_d_6_67 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 60 [385503643057938765,21565050611931216,9570204046490031363,16080288197479243952,1961048134125234145]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_68 : List (List Nat) := [[w200,w169,w5,w1,w3,w33,w9],[w58,w226,w5,w1,w3,w9,w40],[w240,w5,w1,w3,w9,w40,w34],[w5,w239,w1,w3,w9,w195,w40],[w5,w1,w17,w3,w195,w40],[w5,w1,w17,w3,w9,w40,w236],[w412,w5,w1,w3,w9,w195,w40],[w5,w1,w3,w33,w9,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_68 : LevelN true s11_T 6 s11_d_6_68 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 69 [16393588970664048,3691315665052950320,14248072157354169146,819340530308781351,5827426409938891973,2541401418527727402,214957169486]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_69 : List (List Nat) := [[w237,w5,w1,w238,w3,w9,w40],[w5,w239,w1,w3,w9,w40,w34],[w5,w239,w1,w17,w3,w40],[w412,w5,w1,w238,w3,w9],[w5,w239,w1,w3,w33,w40],[w58,w5,w1,w238,w3,w9,w40],[w58,w5,w1,w238,w3,w9],[w295,w215,w5,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_69 : LevelN true s11_T 6 s11_d_6_69 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 95 [3036591524301246470,10523110273551753011,9371415658157518905,17534188565429412608,229898124161758477,16078763134963036211,17446443874932230176,2546015932013217821,10699912]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_70 : List (List Nat) := [[w208,w5,w1,w3,w9,w40,w287],[w284,w215,w5,w1,w3,w9,w40],[w58,w215,w5,w1,w282,w3,w9],[w208,w5,w1,w3,w9,w40,w417],[w208,w5,w1,w3,w9,w418,w40],[w5,w1,w3,w432,w9,w40],[w295,w208,w5,w3,w9,w40],[w433,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_70 : LevelN true s11_T 6 s11_d_6_70 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 94 [148370268583336880,3490351265829746171,1887980546936737546,41439877338781206,4072754089636156745,11048737610428195907,730192409082221893]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_71 : List (List Nat) := [[w91,w208,w5,w3,w9,w40],[w208,w5,w1,w3,w33,w40,w34],[w208,w5,w1,w3,w33,w34],[w208,w5,w1,w422,w3,w9,w40],[w208,w5,w1,w49,w9,w40],[w208,w5,w168,w3,w9,w40],[w58,w169,w208,w5,w1,w3,w40],[w208,w434,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_71 : LevelN true s11_T 6 s11_d_6_71 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 89 [2533054081481048100,2525151266890445279,2460846809957933874,5415334510540796459,18168408418067566770,9377660192967274978,12930713168552149624,0]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_72 : List (List Nat) := [[w5,w1,w3,w290,w9,w40],[w5,w1,w3,w292,w33,w9,w40],[w5,w1,w3,w292,w9,w40,w34],[w58,w5,w1,w3,w292,w9,w40],[w58,w5,w1,w3,w420,w9,w40],[w5,w1,w3,w435,w9,w40],[w295,w5,w1,w3,w33,w9,w40],[w295,w5,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_72 : LevelN true s11_T 6 s11_d_6_72 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 113 [10736669816185250048,8872920156897214613,17960106756506059659,13426831707412844317,17428657942788591099,11199295921928162308,2493704792850087970,10774867629150651435,4066501944628447381,11936975566791373699,520671]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_73 : List (List Nat) := [[w58,w295,w5,w1,w3,w9,w40],[w58,w436,w5,w1,w3,w9,w40],[w5,w1,w3,w33,w9,w287],[w284,w5,w1,w297,w3,w9,w40],[w284,w5,w298,w1,w3,w9,w40],[w284,w5,w1,w3,w9,w40,w34],[w284,w5,w1,w3,w33,w40],[w58,w288,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_73 : LevelN true s11_T 6 s11_d_6_73 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 70 [9407771106104475816,3842201730414762634,16104910959816159790,10569699777845090801,3678370330190229429,6571654784723674611,51]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_74 : List (List Nat) := [[w58,w288,w5,w1,w3,w9],[w5,w1,w17,w3,w33,w34],[w5,w437,w1,w3,w9,w40],[w5,w1,w438,w3,w33,w9,w40],[w58,w5,w1,w21,w3,w9,w40],[w439,w5,w1,w3,w9,w40],[w5,w22,w1,w3,w33,w9,w40],[w58,w5,w22,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_74 : LevelN true s11_T 6 s11_d_6_74 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 123 [1222198580357715378,17513429382842425122,5634217746190257949,16168310975366378283,3150268324097709393,121680788457529348,167026947603302476,4623983542090945856,12125183275641897604,12108634277661060104,200400760]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_75 : List (List Nat) := [[w5,w1,w3,w273,w9,w440,w40],[w441,w5,w1,w3,w9,w418,w40],[w58,w5,w1,w3,w9,w418,w40],[w5,w1,w301,w3,w33,w9,w40],[w302,w5,w1,w3,w33,w9,w40],[w187,w1,w3,w9,w179,w40],[w187,w5,w1,w3,w9,w89,w40],[w91,w187,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_75 : LevelN true s11_T 6 s11_d_6_75 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 57 [4037525788800704379,228610668229768633,2158213234064220008,18383122702269612271,10021770554207559475,1111851995155]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_76 : List (List Nat) := [[w187,w5,w1,w3,w33,w34],[w5,w88,w1,w3,w33,w9,w40],[w304,w5,w1,w3,w33,w9,w40],[w5,w1,w305,w33,w9,w40],[w5,w1,w3,w33,w179,w34],[w5,w1,w306,w3,w33,w9,w40],[w5,w39,w1,w3,w33,w9,w40],[w90,w173,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_76 : LevelN true s11_T 6 s11_d_6_76 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 139 [4535651756882736051,11473817449548406606,12902863449339149116,9655768112031891251,4648067003535851536,4631524932670849759,8083384238691537744,12993411851940252467,3313724856376441660,4525772391200836432,921895642027188171,13598469553598970743,4516838531430026419,12711612476430832095,13847997864803011368,4396321673697948539,857987886]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_77 : List (List Nat) := [[w90,w5,w118,w1,w3,w9,w40],[w90,w5,w1,w3,w9,w89,w40],[w90,w91,w5,w1,w3,w9,w40],[w90,w240,w5,w1,w3,w9,w40],[w58,w90,w5,w1,w3,w33,w40],[w90,w5,w1,w3,w33,w9,w34],[w90,w5,w1,w3,w33,w34],[w5,w1,w307,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_77 : LevelN true s11_T 6 s11_d_6_77 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 88 [16072787280608303280,10022288041312656130,17405160969298711003,18109219504528744215,16301846628373070349,17563668265585159665,4308602561754284077,4268202919848786891,17560444497496323571,17073196756354670893,17765364820700487483,365599814010064941]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_78 : List (List Nat) := [[w308,w5,w1,w3,w33,w9,w40],[w309,w5,w1,w33,w9,w40],[w173,w5,w1,w3,w33,w34],[w1,w310,w3,w33,w9,w40],[w114,w1,w3,w33,w9,w40],[w91,w5,w1,w3,w33,w9,w40],[w116,w5,w1,w33,w9,w40],[w5,w118,w1,w3,w9,w89,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_78 : LevelN true s11_T 6 s11_d_6_78 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 147 [3831496837664606209,15796294562021187381,8155441832729264198,1359863967660159795,3706794490859369270,4374063490899566451,10029657688387761075,3311028849478110051,1359950834321011601,3311028849528091530,6005466518530306993,2538008385392849971,1359809177628652083,3313825652568829434,78080688898]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_79 : List (List Nat) := [[w5,w118,w3,w9,w89,w40],[w5,w118,w1,w3,w33,w34],[w117,w1,w3,w33,w9,w89,w40],[w117,w1,w3,w33,w9,w40],[w44,w1,w3,w33,w9,w89,w40],[w44,w1,w3,w33,w9,w40],[w91,w5,w1,w3,w9,w89,w40],[w5,w1,w133,w3,w9,w89,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_79 : LevelN true s11_T 6 s11_d_6_79 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 123 [3615812307443774259,3828868108550087475,10461285563563695923,3855608169114759995,3678371344270885599,16100982140373642739,10533343260077586466,2234386708644900339,13239495348724823989,12839183031351644183,16099192387732707248,17835626586820822660,8892443213850210861,1382024761953166047,10045479679300939252,3665828060588147758,8445057927172700068,7146635687739994891,14234808794733395852,2]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_80 : List (List Nat) := [[w311,w5,w1,w3,w9,w89,w40],[w5,w1,w124,w33,w9,w89,w40],[w5,w1,w124,w33,w9,w40],[w119,w5,w1,w33,w9,w89,w40],[w58,w5,w1,w3,w33,w89,w40],[w58,w5,w1,w3,w9,w89,w40],[w5,w1,w3,w33,w9,w89,w34],[w5,w1,w3,w33,w89,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_80 : LevelN true s11_T 6 s11_d_6_80 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 111 [3312312612640992752,13848624788898235715,250857094908161522,3698388105904009435,17848666524143002418,3665802579685610285,459147062868852491,12869998192577909983,16072258694202711855,16115319761231621682,13772816635539994497,17668429630316262332,17522929125737828909,11758328199022396127,4818584090019345211,4818583319092669937,3312244981028367859,100]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_81 : List (List Nat) := [[w5,w1,w3,w33,w9,w89,w40],[w5,w1,w3,w9,w89,w40,w34],[w91,w240,w5,w1,w3,w9,w40],[w91,w240,w5,w3,w9,w40],[w91,w5,w1,w133,w3,w9,w40],[w91,w311,w5,w1,w3,w9,w40],[w58,w91,w5,w1,w3,w33,w40],[w58,w91,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_81 : LevelN true s11_T 6 s11_d_6_81 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 56 [13021665203438455675,9524545544726523386,17329970241969995642,17556207795989053997,6523496990618374701,17666593485312155436,13329239637344437293,175626907650]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_82 : List (List Nat) := [[w91,w5,w1,w3,w33,w9,w34],[w91,w5,w1,w3,w33,w34],[w91,w5,w1,w3,w9,w40,w34],[w240,w5,w1,w3,w33,w34],[w5,w1,w3,w315,w33,w9,w40],[w316,w5,w1,w3,w33,w9,w40],[w5,w1,w133,w3,w33,w34],[w5,w1,w313,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_82 : LevelN true s11_T 6 s11_d_6_82 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 121 [12952144579458543794,861097079206034620,17389206813511906879,16073397619734328605,3311153076080951042,4818768235758542629,7290753108064677373,17927413980137476831,12968951620529259821,11902438647681727292,3311054480517845727,13642211671440044948,5971658771082000567,13597481277669474462,16133351762877793075,3331329875733856082,3513620343701922527,200845877231903455,221919]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_83 : List (List Nat) := [[w5,w312,w1,w3,w33,w9,w40],[w311,w5,w1,w3,w33,w34],[w5,w1,w167,w3,w33,w9,w40],[w5,w246,w1,w3,w33,w9,w40],[w58,w169,w5,w1,w3,w33],[w5,w1,w3,w33,w34],[w5,w228,w1,w3,w33,w9,w40],[w48,w5,w1,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_83 : LevelN true s11_T 6 s11_d_6_83 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 121 [3665704431246716035,4268483660840748424,12890223721632378355,16083212157931686963,17318079939004480834,123878883447071789,2431717486437261104,17567200515553161699,12915139776524008261,4554048773809224883,1958557551909141238,17877913870643999547,1983627687012887581,1983041720337615600]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_84 : List (List Nat) := [[w5,w1,w49,w33,w9,w40],[w28,w5,w1,w3,w33,w9,w40],[w28,w5,w1,w3,w9,w40],[w28,w5,w1,w3,w33,w9],[w28,w5,w1,w3,w9],[w322,w5,w1,w3,w33,w34],[w174,w5,w1,w3,w33,w34],[w5,w228,w1,w3,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_84 : LevelN true s11_T 6 s11_d_6_84 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 268 [16106048689968461747,4482547491676043602,8228986584955036466,10772619200883202827,12732532795985307481,2161026191974408747,12803933872659281882,17433961009040399856,3114877817303294797,2361257440469986803,806345688732081139,3351204939975236386,17447704384498753291,2500256659199222573,12734036656880034606,13127423791419764208,16586180004383843039,13772203032960787167,5899469978491134449,12839623857554714815,2482291635282649264,8338148882439516338,13200908188016898875,4283965270123035443,4283893974603904827,13074757922845913823,12948064143921327612,4373297463070744380,2390832976089791291,13224589371677330235,16084076067986586803,4818626455799296401,16076609518435642869,8277465598601854770,30404844302777]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_85 : List (List Nat) := [[w48,w5,w1,w3,w33,w34],[w5,w1,w49,w3,w33,w34],[w5,w1,w49,w33,w34],[w121,w5,w1,w33,w34],[w28,w5,w1,w3,w33,w34],[w28,w5,w1,w3,w33],[w28,w5,w1,w3,w34],[w322,w5,w228,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_85 : LevelN true s11_T 6 s11_d_6_85 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 270 [3725518641451223867,8277394300968709619,3310869064560636345,16083812154160913207,16076644702876301682,12906145749488745586,18334962443323913148,3310624065419736877,13890006347316257719,14360558087669816112,3595911852754218494,4818626373972230879,17417420259031592433,3310621680466118445,9430271791508167480,14100985597261824948,4283969136531452128,4818730852428772279,13218553445429358066,14684895998601195953,4818684672824500027,7052412388388646390,8363993149424082421,16106893108405629663,3312207169829337634,15505314837746081749,17681940862989394655,17517656945567438893,13271533619368405037,18339466752183534303,16075930856155248685,12918907530253382290,17874220945912152497,10583275703258529407,3312400683592392182,3713549909087957809,3310958699772855007,16120966895378593689,3314247865910295698,11736127938563858425,8268457728911602098,4192278914832720095,3313437522976412127,8582694436606238538,8510309175852994075,124981610946040]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_86 : List (List Nat) := [[w48,w322,w5,w1,w3,w9,w40],[w5,w1,w162,w3,w9,w40,w34],[w323,w5,w1,w3,w9,w40,w34],[w324,w5,w1,w9,w40,w34],[w174,w5,w1,w49,w9,w40],[w121,w174,w5,w1,w9,w40],[w48,w5,w228,w1,w3,w9,w40],[w5,w228,w1,w49,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_86 : LevelN true s11_T 6 s11_d_6_86 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 138 [12205282137727920817,16075603287997885943,17329992195731596962,6608388632729123373,12330205931246040411,8277389632965228107,8548640746811634471,6105669165662053087,8410222931654937381,13364163032001748299,2182939138719808964,1786431262715126495,14827170947589569611,10893635184364471485,12262727547050367925,8]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_87 : List (List Nat) := [[w5,w228,w1,w49,w9,w40],[w48,w5,w1,w49,w3,w9,w40],[w48,w5,w1,w49,w9,w40],[w5,w1,w3,w142,w9,w40,w34],[w143,w5,w1,w3,w9,w40,w34],[w141,w5,w1,w9,w40,w34],[w5,w1,w49,w142,w9,w40,w34],[w143,w5,w1,w49,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_87 : LevelN true s11_T 6 s11_d_6_87 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 159 [3312505138340738891,3616586607672784826,12735514403327046439,17319643179552298864,8410319177572674093,3635287855002754135,12889295733922062199,1957789352337288688,3313159151168549599,13509585827559485610,10067807257311967616,13096312545874977503,14360594624740975797,5410144167228296049,8627258582089299121,14371130307120177887,3313702506409192311,13508296882210851339,15721487713296286431,44177912083167]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_88 : List (List Nat) := [[w145,w5,w1,w9,w40,w34],[w58,w442,w5,w1,w3,w9,w40],[w58,w443,w5,w1,w3,w9,w40],[w58,w444,w5,w1,w9,w40],[w106,w5,w1,w245,w3,w9,w40],[w106,w5,w246,w1,w3,w9,w40],[w58,w169,w106,w5,w1,w3,w40],[w5,w246,w1,w245,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_88 : LevelN true s11_T 6 s11_d_6_88 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 101 [12775398987927370683,12775327520366727028,17801506278311386996,1155303834859817005,7360326902664937600,18096067700022314091,6992686291954503458,14492003822254026929,16105137299183243441,3692549132178554257]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_89 : List (List Nat) := [[w5,w1,w167,w332,w3,w9,w40],[w58,w5,w167,w3,w321,w9,w40],[w58,w132,w5,w167,w3,w9,w40],[w58,w169,w5,w1,w167,w3,w9],[w58,w5,w1,w245,w3,w9,w40],[w5,w246,w1,w334,w3,w9,w40],[w58,w5,w168,w3,w321,w9,w40],[w58,w132,w5,w168,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_89 : LevelN true s11_T 6 s11_d_6_89 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 49 [6897637431520734704,12114161497849089973,1575985759925875423,6448119420981018752,2349522176114029948,1576132337013042674,1826]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_90 : List (List Nat) := [[w58,w169,w5,w246,w1,w3,w40],[w58,w5,w246,w1,w3,w9,w40],[w58,w5,w1,w3,w445,w9,w40],[w58,w331,w5,w1,w3,w9,w40],[w58,w28,w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_90 : LevelN true s11_T 6 s11_d_6_90 := levelStep_fast (nl := 601) (nx := s11_x_5) (decHints s11_P 45 [3312409353726440159,18089131309246085243,3312696288069458795,6769485424960960571,16303415421819548336,4382512120273907]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_d_6 : List (List Nat) := ((((((s11_d_6_0 ++ s11_d_6_1) ++ (s11_d_6_2 ++ (s11_d_6_3 ++ s11_d_6_4))) ++ ((s11_d_6_5 ++ (s11_d_6_6 ++ s11_d_6_7)) ++ (s11_d_6_8 ++ (s11_d_6_9 ++ s11_d_6_10)))) ++ (((s11_d_6_11 ++ s11_d_6_12) ++ (s11_d_6_13 ++ (s11_d_6_14 ++ s11_d_6_15))) ++ ((s11_d_6_16 ++ (s11_d_6_17 ++ s11_d_6_18)) ++ (s11_d_6_19 ++ (s11_d_6_20 ++ s11_d_6_21))))) ++ ((((s11_d_6_22 ++ s11_d_6_23) ++ (s11_d_6_24 ++ (s11_d_6_25 ++ s11_d_6_26))) ++ ((s11_d_6_27 ++ (s11_d_6_28 ++ s11_d_6_29)) ++ (s11_d_6_30 ++ (s11_d_6_31 ++ s11_d_6_32)))) ++ (((s11_d_6_33 ++ (s11_d_6_34 ++ s11_d_6_35)) ++ (s11_d_6_36 ++ (s11_d_6_37 ++ s11_d_6_38))) ++ ((s11_d_6_39 ++ (s11_d_6_40 ++ s11_d_6_41)) ++ (s11_d_6_42 ++ (s11_d_6_43 ++ s11_d_6_44)))))) ++ (((((s11_d_6_45 ++ s11_d_6_46) ++ (s11_d_6_47 ++ (s11_d_6_48 ++ s11_d_6_49))) ++ ((s11_d_6_50 ++ (s11_d_6_51 ++ s11_d_6_52)) ++ (s11_d_6_53 ++ (s11_d_6_54 ++ s11_d_6_55)))) ++ (((s11_d_6_56 ++ (s11_d_6_57 ++ s11_d_6_58)) ++ (s11_d_6_59 ++ (s11_d_6_60 ++ s11_d_6_61))) ++ ((s11_d_6_62 ++ (s11_d_6_63 ++ s11_d_6_64)) ++ (s11_d_6_65 ++ (s11_d_6_66 ++ s11_d_6_67))))) ++ ((((s11_d_6_68 ++ s11_d_6_69) ++ (s11_d_6_70 ++ (s11_d_6_71 ++ s11_d_6_72))) ++ ((s11_d_6_73 ++ (s11_d_6_74 ++ s11_d_6_75)) ++ (s11_d_6_76 ++ (s11_d_6_77 ++ s11_d_6_78)))) ++ (((s11_d_6_79 ++ (s11_d_6_80 ++ s11_d_6_81)) ++ (s11_d_6_82 ++ (s11_d_6_83 ++ s11_d_6_84))) ++ ((s11_d_6_85 ++ (s11_d_6_86 ++ s11_d_6_87)) ++ (s11_d_6_88 ++ (s11_d_6_89 ++ s11_d_6_90)))))))
set_option maxRecDepth 16384 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_6_0 s11_l_6_1) (LevelN_append s11_l_6_2 (LevelN_append s11_l_6_3 s11_l_6_4))) (LevelN_append (LevelN_append s11_l_6_5 (LevelN_append s11_l_6_6 s11_l_6_7)) (LevelN_append s11_l_6_8 (LevelN_append s11_l_6_9 s11_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append s11_l_6_11 s11_l_6_12) (LevelN_append s11_l_6_13 (LevelN_append s11_l_6_14 s11_l_6_15))) (LevelN_append (LevelN_append s11_l_6_16 (LevelN_append s11_l_6_17 s11_l_6_18)) (LevelN_append s11_l_6_19 (LevelN_append s11_l_6_20 s11_l_6_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_6_22 s11_l_6_23) (LevelN_append s11_l_6_24 (LevelN_append s11_l_6_25 s11_l_6_26))) (LevelN_append (LevelN_append s11_l_6_27 (LevelN_append s11_l_6_28 s11_l_6_29)) (LevelN_append s11_l_6_30 (LevelN_append s11_l_6_31 s11_l_6_32)))) (LevelN_append (LevelN_append (LevelN_append s11_l_6_33 (LevelN_append s11_l_6_34 s11_l_6_35)) (LevelN_append s11_l_6_36 (LevelN_append s11_l_6_37 s11_l_6_38))) (LevelN_append (LevelN_append s11_l_6_39 (LevelN_append s11_l_6_40 s11_l_6_41)) (LevelN_append s11_l_6_42 (LevelN_append s11_l_6_43 s11_l_6_44)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_6_45 s11_l_6_46) (LevelN_append s11_l_6_47 (LevelN_append s11_l_6_48 s11_l_6_49))) (LevelN_append (LevelN_append s11_l_6_50 (LevelN_append s11_l_6_51 s11_l_6_52)) (LevelN_append s11_l_6_53 (LevelN_append s11_l_6_54 s11_l_6_55)))) (LevelN_append (LevelN_append (LevelN_append s11_l_6_56 (LevelN_append s11_l_6_57 s11_l_6_58)) (LevelN_append s11_l_6_59 (LevelN_append s11_l_6_60 s11_l_6_61))) (LevelN_append (LevelN_append s11_l_6_62 (LevelN_append s11_l_6_63 s11_l_6_64)) (LevelN_append s11_l_6_65 (LevelN_append s11_l_6_66 s11_l_6_67))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_6_68 s11_l_6_69) (LevelN_append s11_l_6_70 (LevelN_append s11_l_6_71 s11_l_6_72))) (LevelN_append (LevelN_append s11_l_6_73 (LevelN_append s11_l_6_74 s11_l_6_75)) (LevelN_append s11_l_6_76 (LevelN_append s11_l_6_77 s11_l_6_78)))) (LevelN_append (LevelN_append (LevelN_append s11_l_6_79 (LevelN_append s11_l_6_80 s11_l_6_81)) (LevelN_append s11_l_6_82 (LevelN_append s11_l_6_83 s11_l_6_84))) (LevelN_append (LevelN_append s11_l_6_85 (LevelN_append s11_l_6_86 s11_l_6_87)) (LevelN_append s11_l_6_88 (LevelN_append s11_l_6_89 s11_l_6_90)))))))
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 725 = s11_d_6.length := by decide +kernel
def s11_d_7_0 : List (List Nat) := [[w5,w1,w3,w9,w446,w40],[w337,w5,w1,w3,w9,w40],[w6,w1,w2,w3,w9,w40],[w6,w12,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_0 : LevelN true s11_T 7 s11_d_7_0 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 133 [454307076468969185,5877567314181621248,50296827439845777,423619955914191839,1230917668674350598,18309722792922296320,3737753299287793670,8973462119997723,3345002641807728990,18292730949326943199,6994531748512260064,8354318598172332001,224377820959]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_1 : List (List Nat) := [[w172,w6,w1,w3,w9,w40],[w6,w5,w1,w3,w33,w9,w40],[w6,w5,w1,w3,w9,w40,w34],[w58,w6,w5,w1,w3,w9,w40],[w5,w1,w175,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_1 : LevelN true s11_T 7 s11_d_7_1 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 266 [15786873809715749217,16240284013014442257,17365833852085920003,14090371782821147439,1707150333680104130,12932960658553249840,12788951304758607063,17852224626784343575,1087532977007121469,4465388835370301110,16481841887975911364,12733001864395995824,5411694936375737044,15325912191290377985,13767238303091909821,10805848634053377524,12775337417581297798,8139464421441814292,1110987496784679903,1255097058744799527,738450798461493745,6986966582987661056,18098191082485911419,1111112241751204603,1039026524279338676,6877267175295857455,6437439841127185914,305776477567587733,17446777787263484932,139714418]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_2 : List (List Nat) := [[w5,w1,w164,w3,w9,w40],[w343,w5,w1,w3,w9,w40],[w5,w1,w2,w3,w33,w9,w40],[w5,w1,w2,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_2 : LevelN true s11_T 7 s11_d_7_2 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 257 [71601736429497302,4612816333833506884,7373116697097798656,16071969526714478374,2846005765245643347,73255161402801215,12805793923308287041,431902732079297201,16068913856449348612,13437082817873813840,8920922458265426801,13122116120962215563,4084835564163561399,17549180583197984383,3959788046264088194,2140084532587236134,13187937248543994331,13120695363654505648,8088543276045628596,2070437273923861168,12734696193616751451,8843586787201432242,7689588560469142299,8204289369698318251,11200653966267429233,7]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_3 : List (List Nat) := [[w58,w5,w1,w2,w3,w9,w40],[w5,w1,w3,w9,w447,w40],[w5,w1,w346,w3,w9,w40],[w177,w11,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_3 : LevelN true s11_T 7 s11_d_7_3 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 181 [7616072620089546337,12760745301174085158,11199292248686037885,17481823658374294318,4551365010862635890,11201267277451868604,18278150047234487,1171012887284826116,804822828050879790,4734484245470513963,4927012789166550548,1171006289044693344,4734483948432333077,17443833742629265220,10238389842296800829,16149370492473847316,4466550084063944213,182]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_4 : List (List Nat) := [[w177,w5,w1,w3,w33,w9,w40],[w177,w5,w1,w3,w9,w40,w34],[w58,w177,w5,w1,w3,w9,w40],[w5,w181,w1,w9,w40],[w5,w1,w3,w9,w448,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_4 : LevelN true s11_T 7 s11_d_7_4 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 270 [4697591698409852539,8875227296818086479,8917673615109593906,4631415317436785019,7196588660529764272,2284168765447927758,13500572385864465908,8408589163008056251,12774250658830475083,5450183364148851732,15788858349256270155,18402798315982492849,8349528742153756594,4775194328485197490,931567233996468,8881651180601887791,18157152162435874079,13344002378465749794,15128751594474434790,7014731994776861999,4633048848089047393,16132455921353769024,7362000994672994675,4630830990846453270,12953109268269187073,17959318170557920192,7377952068138173709,12875987806764392235,800280753949064690,43]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_5 : List (List Nat) := [[w5,w353,w1,w3,w9,w40],[w11,w12,w1,w3,w9,w40],[w11,w12,w1,w9,w40],[w11,w185,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_5 : LevelN true s11_T 7 s11_d_7_5 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 186 [2162080008021370390,13773809015191654932,5581049602035003575,3323727169762639936,16071975671981654780,10455547534365826931,16113335685235175009,6780188497089010848,12759220083239190656,284040897847038237,13255893070770598207,4969753520612729105,17404228866963231985,17820471081115883581,7413313974289584073,16242479450873539430,4629771077232901618,3277578551909904]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_6 : List (List Nat) := [[w11,w5,w1,w3,w33,w9,w40],[w11,w5,w1,w3,w9,w40,w34],[w58,w11,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_6 : LevelN true s11_T 7 s11_d_7_6 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 234 [14322230438187993995,18410587060880488626,12861140940969397005,9796045571406820024,4464065088897267891,286185419740773351,13120704590921643855,3209914512295153512,13382197467475871788,5452639839671251168,6605579010551012171,12356382843519811375,12351885157156170599,18066804857193040119,12356382843687706387,5155420591689392497,12786126004602040448,7361023024377347952,7616072619217779127,1693362330985208598,13166759197188783537,16281247106796854054,13380677846845469362,11224648923785228153,8771410754005171583,7745839037339]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_7 : List (List Nat) := [[w5,w1,w37,w3,w9,w40],[w5,w37,w3,w9,w40],[w31,w5,w1,w3,w9,w40],[w31,w5,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_7 : LevelN true s11_T 7 s11_d_7_7 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 204 [1806252521009645281,1519654116527301889,34126573185069141,16501234045949656560,3098487603261412754,5765082514359971840,13348094866349068126,16527670849098412769,4463306090773804305,17996629707147964617,10583900072472711131,9418232015923778533,17602349124810760004,6188316553715456573,15856594055846777173,5200036821964615752,10309554366322458096,5900113801331579128,5746385114414535957,5845206827222410207,16072486351411238369,3276404746483152]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_8 : List (List Nat) := [[w5,w1,w3,w9,w182,w40],[w183,w5,w1,w3,w9,w40],[w12,w5,w216,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_8 : LevelN true s11_T 7 s11_d_7_8 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 194 [10453299905553125857,811246826154775521,10164057714796413104,16507071397164077279,801836783117882770,12732153450772250098,17302861603345930514,2658695606466567437,5112062884381118687,2187800399406609375,16116397696760668497,16203873346186586291,17444382086462651894,17592614041853752049,4618705473670301156,4463767679540527176,4664643173633581467,4613186411725870468,2324420909634470879,197311534]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_9 : List (List Nat) := [[w12,w5,w1,w3,w9,w199,w40],[w200,w12,w5,w1,w3,w9,w40],[w208,w12,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_9 : LevelN true s11_T 7 s11_d_7_9 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 214 [4323697594698841610,5787125866287807499,17567877900625834044,7016890839613877053,6488469636846379104,14748383921571432784,18353388391144370250,4906215862912478733,7418648260767204696,4623209911833788452,1008447673338626120,12988531052169915246,3308791145106505950,2329771537825738219,1226780104414072207,4635621908094996480,7999024067286679024,16203717060888240130,732466221804563975]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_10 : List (List Nat) := [[w12,w5,w1,w3,w33,w9,w40],[w12,w5,w1,w3,w9,w40,w34],[w58,w12,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_10 : LevelN true s11_T 7 s11_d_7_10 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 231 [17526251489854698179,6867764389734305672,2175856815347020627,7005001204404076411,289417538186588515,2532029684570625333,13525222890667188963,17705266139337438651,17703844635837783960,6176083523170425841,5696479262963513179,5457037922571514079,5425530649901210811,6578452059912406107,13084286595183106891,2536422207703529813,2428045965083694370,11035316896841228629,2520649863739550098,7858217021701944719,2791527445150463202,7727656576729072235,52573874]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_11 : List (List Nat) := [[w12,w5,w1,w37,w9,w40],[w12,w5,w37,w9,w40],[w31,w12,w5,w1,w9,w40],[w31,w12,w5,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_11 : LevelN true s11_T 7 s11_d_7_11 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 197 [6796025321696940373,1806252521195243489,1353521720858113,3874537243329503,15266921328632922687,418553358079426560,6040417295882218736,14407825953103238421,4463169751326520801,10876649440114700365,9300383005138277343,9512129373370945889,4938711422269022020,5791349729239159775,9087089628658442078,325172886759359736,327869827698393567,16113027137568363487,4703149860899999971,16087389892143696751,17502459242233549539,7635183883283152445,451551]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_12 : List (List Nat) := [[w12,w5,w1,w9,w182,w40],[w183,w12,w5,w1,w9,w40],[w12,w5,w216,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_12 : LevelN true s11_T 7 s11_d_7_12 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 185 [16561694461354987861,1806252748707933713,4661237992972661310,4465213120820010754,16419878715479381438,16072099253014294716,4797144567557087203,6146307240963543519,2662717962669903653,1537684461932379343,6732693785583154405,17473428133575696222,18227512309217222553,10528838544493322719,2158447203868163570,16305287738138580146,6924477107673308658,289361223869292564,1174863667888670724,327248745828578376,361659248542777472]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_13 : List (List Nat) := [[w12,w5,w1,w9,w199,w40],[w200,w12,w5,w1,w9,w40],[w208,w12,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_13 : LevelN true s11_T 7 s11_d_7_13 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 181 [11474058303830745248,86095080464909577,16085905957980352991,432633640595098611,13478997286572736006,45121689650142704,8295054747487116784,9531891015491277896,662556105635913540,16953803266980893696,18354397681733777311,289360693432451308,16114756816348907528,2157313020462070577,27133748223934675,13877967050694673,9231802957266243056,16177525738316886754,4746549782259822639,102031136]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_14 : List (List Nat) := [[w12,w5,w1,w33,w9,w40],[w12,w5,w1,w9,w40,w34],[w58,w12,w5,w1,w9,w40],[w12,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_14 : LevelN true s11_T 7 s11_d_7_14 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 255 [8012079027381365883,15921160482901412346,8902336596106486563,8891653126939430795,3637654120183373297,2157316709138267019,3603246917559006308,4746551784480703711,18236446812459497207,16136764677087532061,13552702607086005057,17704106445230948804,10528841643173715852,2158732679488845659,18249112724398110148,5405759909887206429,12343181282350118687,12775493109451303755,17343568458367978346,5858610767948874781,16069496439822566063,2161469296924817729,17345654505198843828,576301839132119373,1320342981686719058,383332918245074587,9183998466514345730,17463935070572150641,8278295586703765382,11199215723926920690,13166755863020120143,2157806197970951977,9184882391627298563,17459886559935667696,4631355606630816153,16138353904477814848,3348]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_15 : List (List Nat) := [[w4,w5,w216,w1,w9,w40],[w4,w5,w1,w9,w199,w40],[w200,w4,w5,w1,w9,w40],[w4,w208,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_15 : LevelN true s11_T 7 s11_d_7_15 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 232 [19220888185752516,93391128976080036,289389287198246470,5617189402100106244,5899434119790871555,5899498840423138381,16874435875576957695,7052366575257061635,6922138249487982242,17314617448337760352,3809764590104557085,4903656108582699018,2158319422607987860,954763697030710390,983931901995909188,4629771061636907488,8621611493573467652,3317464114334860735,301179350462564330,163500677606465280,7052388587850891518,28233219848936958]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_16 : List (List Nat) := [[w4,w5,w1,w33,w9,w40],[w4,w5,w1,w9,w40,w34],[w58,w4,w5,w1,w9,w40],[w15,w5,w1,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_16 : LevelN true s11_T 7 s11_d_7_16 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 290 [14322228304763907195,14035123856082758802,13237982313629270726,10022680204251019192,13238533108639774646,2157284823300251128,7052420345413628999,3696890565463592435,17529381554193183967,4962883561314561831,13827262494212094172,4962883561346508793,2070280044096373948,14392127943916391355,2051702560271748017,8205478385330276795,13022919986484262076,13162637128049013946,16071952842599344916,17601438946994028385,17358876224418797341,6879740893066854295,6115761898539315381,14365458752417520756,7352159349943017397,9358276690833749659,8859283344909600514,13794345798765770604,14967086432534902223,7753909230549054917,7753909498717891483,7777792282563227547,17473710496693707231,16093646231197579130,9165805145788529236,3616726209669452625,3896593563919261234,3619021976779494166,220790125347]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_17 : List (List Nat) := [[w15,w5,w1,w3,w9,w40,w34],[w58,w15,w5,w1,w3,w9,w40],[w5,w1,w362,w3,w9,w40],[w366,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_17 : LevelN true s11_T 7 s11_d_7_17 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 201 [6582938135810522043,13021512590125544287,1538913080599860405,1996426924027851083,5446423543795435030,5918349151906427689,294529843894292773,12896943405201462592,12856420342522080038,16227071056474126006,9358198962496463108,5879750104402976263,60039864841666656,17346038236149973424,5877638803908962333,9225071535088383048,9243647065781573188,8635685227363454448,222431]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_18 : List (List Nat) := [[w5,w1,w3,w9,w449,w40],[w355,w5,w1,w3,w9,w40],[w185,w1,w3,w9,w450,w40],[w185,w5,w216,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_18 : LevelN true s11_T 7 s11_d_7_18 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 192 [4806098025316413409,16102416293242291975,10471310440272893284,826241541616230801,6779794702587094827,4868917871890259778,2050863038580494673,215643363743266242,10511166668037234162,10511163905954150262,9088093485861302904,289459700831838486,3319223577161047542,1450693490457611798,16069553781009171992,2157787300925540225,7007992865998369528,4612267953212359140,2157790971961381343,140154701049]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_19 : List (List Nat) := [[w185,w5,w1,w3,w9,w199,w40],[w200,w258,w5,w1,w3,w9,w40],[w208,w185,w5,w1,w3,w9,w40],[w185,w5,w357,w1,w3,w9,w40],[w185,w5,w1,w3,w9,w40,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_19 : LevelN true s11_T 7 s11_d_7_19 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 261 [4629704585802604604,73117385996634940,2166110333295419745,1881924381291174658,2162750225261911819,17595867501779247380,596446194217293645,32324739572362112,11664168004831412708,6922332132624830726,16069971642402541670,17303920658406639521,2346902209400326173,16078446614645543391,5617126833284972148,4225361648463987191,2181455341507687168,4662387885159497536,16156646395843903490,16102400496699614418,17296936454753098084,1589788500962580557,15781209079568860678,4445293314305]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_20 : List (List Nat) := [[w200,w185,w5,w1,w3,w9,w40],[w208,w258,w5,w1,w3,w9,w40],[w185,w5,w1,w3,w33,w9,w40],[w185,w5,w1,w3,w9,w40,w34],[w58,w185,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_20 : LevelN true s11_T 7 s11_d_7_20 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 284 [1460447905546191128,17344560706837636625,3242866738232355357,8273128710437601412,289026430696234487,7515934937087417840,299506861150688,3460880933849400081,12838252006490014943,9574404385906110402,2760128881799363365,7161041588916924963,16082954129690534690,1595989173720300900,11664045975712282130,12817006779268469281,5407431493450145268,5452534631225842443,5456196644778325175,7016972480100059915,15783744779385348575,12817045656507298081,7359183203530967845,293057670839084642,16079735555270709824,2429514077830064769,11886893402175380978,2462190122920490674,504287]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_21 : List (List Nat) := [[w58,w258,w5,w1,w3,w9,w40],[w5,w371,w1,w3,w9,w40],[w381,w5,w1,w3,w9,w40],[w5,w1,w382,w9,w40],[w5,w1,w3,w33,w9,w450,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_21 : LevelN true s11_T 7 s11_d_7_21 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 230 [4612836526535866039,7741941423291969811,11199087466394680103,2159312655547283307,1614001965641986970,649935508534590694,1125904218850569,3137966621206019588,13380721761567132812,7355194124345744882,72339090641061126,16141743719899725828,13524836753478967365,6166942334728216050,4630234098321940825,17491332100695015488,8890494391369329437,13380721176236664754,12906667664408967352,8559287643158552056,796044188342935451,12901531688030141195,12728]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_22 : List (List Nat) := [[w58,w5,w1,w3,w9,w450,w40],[w5,w1,w3,w451,w9,w40],[w452,w5,w1,w3,w9,w40],[w5,w1,w385,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_22 : LevelN true s11_T 7 s11_d_7_22 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 207 [10051384656777188961,13382933064616638903,11212743842373724966,2159953394339197407,8554224420346067947,7356883546746089655,306249448664196630,2964811390017339456,14007997707250968869,2427636517998563510,4746868855208807195,13098527898046215540,289917468325014289,12758416544309183492,13194257690843853494,13969885942998834033,367352422862642690,6935543610834403807,1953238554958168160,693471]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_23 : List (List Nat) := [[w5,w390,w1,w3,w9,w40],[w5,w1,w3,w9,w260,w40],[w5,w1,w3,w261,w9,w40],[w263,w339,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_23 : LevelN true s11_T 7 s11_d_7_23 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 163 [5877638786732556257,4936424887911736392,9243685549579670751,13969988045976307716,12749656647528215224,4661237995422134450,11880244148987359275,3120459170220158480,13117697271771568907,2158386336070699873,13969919908827230412,1953254154219179518,10239238425275704543,2943002160845141698,17731087683120405275,16226020724649867549,1171006547894021730,3634014]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_24 : List (List Nat) := [[w263,w5,w216,w1,w3,w9,w40],[w263,w5,w1,w3,w9,w199,w40],[w263,w397,w5,w1,w3,w9,w40],[w263,w208,w5,w1,w3,w9,w40],[w263,w5,w357,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_24 : LevelN true s11_T 7 s11_d_7_24 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 271 [4700946520878879805,9512378526546282561,5048537644022278692,1233493733136536598,2157309012561100861,14108268840072512605,283588603134131,80514646083354881,6709784965239824737,17312119550069948896,16089865136624401693,37342664090459556,16071952524165949912,15785473216586187940,16113067976713257984,16068918240116755153,129792885121883089,13969901903094218753,7354381473574726183,123567793882857473,1134923400664129008,9225623854851940158,17600059981992770211,4612605628387449421,16275810794476605726,2170156334781497344]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_25 : List (List Nat) := [[w263,w215,w5,w1,w3,w9,w40],[w263,w5,w1,w3,w33,w9,w40],[w263,w169,w5,w1,w3,w9,w40],[w5,w1,w265,w3,w9,w40],[w266,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_25 : LevelN true s11_T 7 s11_d_7_25 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 238 [16107954929567544324,7354385496690847908,207692286225612801,16101459589610070495,8884509114595652833,2159391548649608415,13236777679975472990,4862615694905685944,1707281309190172736,8194048268261258935,10727516373149737439,10727429904019211061,5618170955659246654,8953160553376480378,8969884157777247249,17415949582848213884,6923411442527333917,4818925131193540966,4611703956636193504,14624852651750211600,6972944061996589535,5805298594669997665,1170935971840000064,2162904316531191782,3264033635137498444,18366206900472439263,19533]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_26 : List (List Nat) := [[w267,w5,w1,w9,w40],[w5,w1,w3,w9,w453,w40],[w170,w5,w1,w3,w9,w40],[w172,w5,w1,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_26 : LevelN true s11_T 7 s11_d_7_26 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 226 [7356307945628718485,289360692918706529,17506018551305138655,4892622673045523533,306249448726741056,5959582497056505920,12814062386605504843,12875995589861140068,5430262650146828976,5927896013148676449,2432138577263628946,289073023760272220,12889869498785481732,17343937618109426470,14186106482054052941,3917091482555392561,1955444128580243990,13824578469065191903,8872761011885673256,8217699470752628802,36172255]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_27 : List (List Nat) := [[w172,w5,w1,w3,w9,w40,w34],[w58,w172,w5,w1,w3,w9,w40],[w58,w339,w5,w1,w3,w9,w40],[w5,w1,w3,w9,w454,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_27 : LevelN true s11_T 7 s11_d_7_27 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 234 [3192483387140935339,16094646513467894619,8842724936871360196,12342975335384319199,800800725601946443,9159748940145482610,1234288002745174898,2594144932648326754,12546450885174223377,16078455135407054322,17428774572078801905,4478462771626455798,18408121145727863,16072955280806318388,14968191572317420513,11181068922103906229,11199060957285758642,6493717753226540907,4883663028243151938,762274138321474620,10585047805420896916,17441069932113204565,11689603554381]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_28 : List (List Nat) := [[w405,w5,w1,w3,w9,w40],[w5,w13,w1,w3,w33,w9,w40],[w5,w13,w1,w3,w9,w40,w34],[w58,w5,w13,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_28 : LevelN true s11_T 7 s11_d_7_28 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 241 [10665098498780980242,11681117125372908885,4781167291489078778,5351435607582164220,12618508538183197732,1640215955710496242,3864991407822090256,3690350125967975221,3684951190781888520,13092875551225557795,13524327349511107770,6606532119444383163,12059326667325044151,13482842638786450869,2043258033245019067,17428704684676830645,2473919854497968940,11066003993662759466,13990073468157375826,6683093299221429029,13458850786]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_29 : List (List Nat) := [[w5,w1,w3,w9,w455,w40],[w5,w1,w409,w3,w9,w40],[w14,w5,w1,w3,w33,w9,w40],[w14,w5,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_29 : LevelN true s11_T 7 s11_d_7_29 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 243 [1297230369319178720,2184486671209270112,10394511367339028482,16543222912791396492,12732754626297858852,15420643845771828001,15005152126586675219,16541801459526679811,10090526108937247681,13025749526585627984,17473496877500209953,8879043947401445421,3834054441100849859,72458014681085123,6005894594913594419,6571631662988472889,796675045950446507,15339079416869478235,6581365560015412053,12686659691141595871,10762283971610004405,3689046426495032469,34]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_30 : List (List Nat) := [[w58,w14,w5,w1,w3,w9,w40],[w200,w5,w357,w3,w9,w40],[w200,w5,w1,w3,w9,w40],[w208,w5,w216,w1,w3,w9,w40],[w208,w5,w216,w1,w3,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_30 : LevelN true s11_T 7 s11_d_7_30 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 217 [96020016062932306,2716289985106936848,3310837194295784091,5202259164644360720,4920262068194789448,9548902846301489179,8587863951963960388,10689369037580140931,324053026355041432,289360691356255310,12804261815568041992,13218551902720682926,5777537917755538945,4774572377719713264,2163982778943856450,16212199939054428740,5208492151289022787,43656798280]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_31 : List (List Nat) := [[w208,w5,w1,w3,w9,w40],[w5,w118,w1,w3,w9,w40],[w5,w216,w1,w3,w9,w40,w232],[w5,w1,w3,w9,w189,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_31 : LevelN true s11_T 7 s11_d_7_31 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 234 [10416915960897232912,5615988851295387728,11736976575784017934,1469409433395311266,6360362387342125076,206959240896092484,5208492443637249100,15000912991202003016,5495733241703097394,16491975695395728884,3311304946177335107,84990084306715888,12836028925291336415,2440890464304900866,4662363932359388492,4788697924671783179,4903087713853655983,3311274599216006187,17080758294488675361,13397453222186235179,17095996233058934674,804749801675732036,14029206227467053867,181]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_32 : List (List Nat) := [[w456,w5,w1,w3,w9,w40],[w233,w5,w357,w1,w3,w9,w40],[w233,w5,w1,w3,w9,w40],[w5,w216,w1,w3,w9,w199,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_32 : LevelN true s11_T 7 s11_d_7_32 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 225 [9891457601704059928,9531898591408571721,2631373786985040868,17582125179936188206,9487457139853418541,5198417782418119432,10220038938783919604,5062366163578838856,2346707407930994166,163331529578456128,18091768239897580255,9028910070177730125,10511201027775153247,17600709270664503118,15339066469996859693,18235883203304697389,357155733452792109,5350351252958142430,9101199180871778314,3315845611644734964,9620658592547844,3310905638422887434,442160926588611394]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_33 : List (List Nat) := [[w5,w216,w1,w3,w199,w40],[w5,w216,w3,w9,w199,w40],[w5,w216,w1,w3,w9,w40,w207],[w208,w5,w357,w1,w3,w9,w40],[w5,w216,w1,w17,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_33 : LevelN true s11_T 7 s11_d_7_33 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 222 [16069974337498685408,2162267604113460468,959794076745597956,193657741883547122,419361433644378880,3161331168167601188,16491987234209068255,5344122090090606124,10232935002255962692,741475749962183903,26441394472044352,3310182973147709504,16177686337259438274,577316172383772483,3117135532004487195,2401528025805152292,10544485640750251266,2689380781269227913,2512762864697270066,3311802319863038606,3313456228127863538,531]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_34 : List (List Nat) := [[w412,w5,w357,w1,w3,w9,w40],[w5,w216,w1,w282,w3,w9,w40],[w412,w5,w216,w1,w3,w9,w40],[w5,w216,w1,w3,w33,w9,w40],[w5,w216,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_34 : LevelN true s11_T 7 s11_d_7_34 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 257 [3690700488195698691,1662734285300762079,1359864545324256307,1004638844863328820,9931206974953890117,2689285083770069589,590564403332065621,16333361796701433330,9600830127386796711,596767793134563877,11325359136849584768,3040619289723377957,160706989141441598,17448132644329693245,1955444059558928685,2342703995642254047,13250208226563227839,5414051527699652386,16137837806304840619,12731869922680025249,206932327307918261,17491705937332664189,9263252470537847133,3054551819328105968,10605405594903626426,35709618]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_35 : List (List Nat) := [[w58,w5,w216,w1,w3,w9,w40],[w58,w5,w357,w1,w3,w9,w40],[w270,w1,w3,w9,w199,w40],[w270,w1,w3,w9,w40],[w286,w1,w3,w9,w199,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_35 : LevelN true s11_T 7 s11_d_7_35 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 185 [3099284831916511234,9371202333029204480,5400421482170633764,2429514027104947698,4768748036985794034,4895417467392620002,9225628432083574555,7753908947613072035,12859771578819403675,12807866953850040255,230068348659627889,11537844976125609710,12690757825643744688,1454082185467996930,17316306482986086400,16071696561443177005,16081021858645869378,16153143035247637826,11736490777400843944,804741364690726384,3310146293823703851,148]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_36 : List (List Nat) := [[w286,w1,w3,w9,w40],[w200,w5,w1,w3,w9,w207],[w208,w5,w3,w9,w199,w40],[w200,w5,w1,w3,w9,w199,w40],[w5,w1,w17,w3,w9,w199,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_36 : LevelN true s11_T 7 s11_d_7_36 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 174 [4629771061636894694,12340671818957598192,3310916770988835551,9548902796344962020,18303167706427884548,2170858030671866626,12829383332721206240,16087056488186797568,3311236580667051842,12682208982081855540,17330080751740444430,12448015356863190317,11907264639036088107,2495744748766773983,3313739798986530994,11934744243884510245,5971678388117214613,3664378475188]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_37 : List (List Nat) := [[w5,w1,w271,w9,w199,w40],[w5,w1,w271,w9,w40],[w423,w5,w1,w9,w199,w40],[w5,w1,w17,w3,w9,w40,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_37 : LevelN true s11_T 7 s11_d_7_37 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 170 [9081019225493847776,138081755971772459,5971492398385246251,1289505069487554566,2184486671122894261,17298429454825169631,17489820272206808365,5809677225677264173,281479295664618,196434535096206047,46493880160029483,15003724897123118576,170567599353078180,12271520884839810052,46624873756718298,11878985319412192517,3110344299978054221,2795]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_38 : List (List Nat) := [[w412,w5,w1,w3,w9,w199,w40],[w5,w1,w3,w33,w9,w199,w40],[w58,w5,w1,w3,w9,w199,w40],[w5,w1,w3,w272,w9,w40,w207],[w5,w1,w3,w272,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_38 : LevelN true s11_T 7 s11_d_7_38 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 287 [16090446677675868220,5971503776222987061,6771949635017267807,16115878490989701715,12202883974151973954,12750669362187906249,1881924359862575583,13238529303960582955,2512731535882187448,3313185518247881507,14063762168763067205,7124460509783835314,3110592110410986162,1959260876115225355,12449075560943174427,12998196850693373130,17596090457646128626,13166754284410989402,3108647987793752761,13813379625238311394,795754145762162114,1576081760363593515,16148586706975530502,17338870822659563169,3881851396026331741,2000545961506974476,2330082817051927264,5616030524613981697,721140747760169162,17294385820339208258,2313454880414523997,2861127514269989,10210608083297744578,3155457092989362]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_39 : List (List Nat) := [[w5,w1,w3,w9,w40,w457],[w194,w5,w1,w3,w9,w199,w40],[w194,w5,w1,w3,w9,w40],[w458,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_39 : LevelN true s11_T 7 s11_d_7_39 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 190 [6944568630177701856,10398970214218640608,121600145068858256,7124460692399319662,162937994119274247,17339949465750134558,196842126619735341,6924071153549904651,11121430037042501472,1965587158885800858,18016142194648604780,506376439015010379,121644495293843978,11653674974834524272,4550996499307431,11024901910602735718,12683846149528158352,12858518706557091329,1]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_40 : List (List Nat) := [[w5,w216,w1,w3,w9,w40],[w200,w5,w1,w3,w9,w190,w40],[w5,w1,w3,w9,w190,w40],[w459,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_40 : LevelN true s11_T 7 s11_d_7_40 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 257 [4901114726426370072,10689369033188327488,17602349124596815000,20313477457911373,3108243104426231816,16088129214926476516,4734488244704463202,1964766258230476846,1979200845294292044,5202184677827550064,5666055045744025453,17744476531221342987,4921386370258474829,194851101016278027,13127415391911362996,833365129183300363,5103060862724183765,7794335735305939780,9674163904484323339,4942869109856829766,16466365419518379093,12877062939252917387,13218549548055052464,0]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_41 : List (List Nat) := [[w200,w5,w1,w3,w283,w9,w40],[w5,w1,w3,w283,w9,w40],[w5,w1,w3,w9,w199,w40],[w200,w208,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_41 : LevelN true s11_T 7 s11_d_7_41 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 218 [3140748316739957988,4907591297498215496,12989656793323144196,8194445502753517233,17623462692558172592,5034852938110066480,16883419933163283474,4907598084773487839,2612356262083576591,17589725633547465792,3310869559410570333,17451714797960635126,16069436225003734064,6769387544404088389,6944568630178537572,361697451989710816,12875861835081385225,1945568116645868208,11818604355305538560,9289530123982386212,4611759548924817520,4]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_42 : List (List Nat) := [[w200,w215,w5,w1,w3,w9,w40],[w200,w215,w5,w1,w3,w9],[w200,w215,w5,w3,w9,w40],[w200,w5,w1,w17,w3,w9,w40],[w200,w26,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_42 : LevelN true s11_T 7 s11_d_7_42 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 243 [3793161313067392772,12024668583225417204,320563729401843376,306249189954977288,16076473356076050944,301186071432267378,2207115524906174536,329376284278725403,3882132847803540544,4942469627145744432,17336076775359373108,3490342536322485021,1496671804007004730,13305654196067194931,6191210960084396878,17459377916863493314,1002898438350370349,1075017410439546888,12744830097562500794,6187923126114898158,3533930519013419905,5479520699148507475,13271264689105690098,1075033110438141710,3521461359242608314,3505304490]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_43 : List (List Nat) := [[w200,w5,w1,w282,w3,w9,w40],[w200,w5,w1,w3,w33,w9,w40],[w200,w169,w5,w1,w3,w9,w40],[w240,w5,w1,w3,w9,w40],[w208,w5,w1,w3,w9,w40,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_43 : LevelN true s11_T 7 s11_d_7_43 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 215 [13469038541887835633,1951287834024842590,9259645682125290146,3310408181539200688,1003087415153257463,8869889982416730091,1959842931497733003,2428199232313918175,3289349542551427867,6281942806487892688,1961368178662289075,6769389089590458139,4017405170998960021,6769104517204835379,9225673315448462180,17416408080273091307,12906025834069869341,16076469880465337841,73753045382165378,12695066829044385054,2531881700588576512,11575623449081410275,17344872841909120496,5034899042914514269,4805941834257939981,43]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_44 : List (List Nat) := [[w5,w1,w3,w9,w195,w40],[w208,w5,w1,w238,w3,w9,w40],[w5,w239,w1,w3,w9,w40],[w208,w5,w1,w17,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_44 : LevelN true s11_T 7 s11_d_7_44 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 257 [2160054578642874848,193848483209326790,897587829443789067,792680856534835679,15338979133678168832,12070455327140798218,17988797044042115851,3098488192353621341,17488234584549053919,291427941119401293,16069698897942273870,71507107525953026,3110653266079139295,73849755061329922,7052532507525389830,16081032588635795981,279749900762022836,2964816011904278594,2435465393897211177,721172210436595548,852551422525173762,16078651311511597791,16138699784816042853,17394693919322614914,5300905146960712275,3311027900212913493,2742122767712400008,3035556294716039234,10835082605921297058,714540753634]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_45 : List (List Nat) := [[w412,w215,w5,w1,w3,w9,w40],[w208,w5,w1,w282,w3,w9,w40],[w412,w208,w5,w1,w3,w9,w40],[w208,w5,w1,w3,w33,w9,w40],[w208,w5,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_45 : LevelN true s11_T 7 s11_d_7_45 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 268 [3692956689222552627,8157081456921173491,2564850510990779155,1275613409552606003,16078507121660154079,5951949277692562789,17519782507702268453,4620774723209537117,11953294662813953522,12190666007175668258,2594161071451284773,3613462888417008206,2495812427566947186,2534162863118491178,4845908692427616306,16082963960870675234,17442371187272262757,833974226762636109,3310756496945831714,13455265514084556745,15777723284443934900,16075139237355380523,17312363983150431890,12735527803470804509,12651419679554814130,15649441987921849250,35709618]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_46 : List (List Nat) := [[w58,w208,w5,w1,w3,w9,w40],[w58,w215,w5,w1,w3,w9,w40],[w5,w1,w3,w292,w9,w40],[w295,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_46 : LevelN true s11_T 7 s11_d_7_46 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 226 [10206492333580290,11736171721757016066,2500178569971060256,10583187742284429150,17429691823464824609,12911247792367409709,4225291263658690735,8605142604840639283,13740239139019669426,1988935108272261873,12906007211114462895,360821499674189297,16527654305353040129,16081806862319805698,5806641383961659909,9754216870294098014,11736180715111428096,9674167912455876085,3117763460843065670,10684795169136309320,16527723831818208328,5207438333051421827,3310679045868524255,9646633633492164506,1]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_47 : List (List Nat) := [[w5,w1,w3,w9,w431,w40],[w284,w5,w1,w3,w9,w40],[w5,w1,w17,w3,w33,w9,w40],[w5,w1,w17,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_47 : LevelN true s11_T 7 s11_d_7_47 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 261 [12849264401345874763,5431926872664581296,2453066662237915915,16086961154945646772,5645374145508013861,2658562582743541020,833776207810168287,13125419036986163740,11736101415836140054,3312717370360157519,7771923872970054667,7721067184813893083,3310802967344147419,3310201660018909125,2874784398803394357,8673354587214820063,17396336066335114719,4500748912318165331,3685161513712760515,3684951189177472309,10765958208357543411,3617273284658541971,13093295306231296735,6580868647803335109,2043327973934080735,13094826853174162143,13080106276677729205,14248181616785019573,3311035353792863057,573780555]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_48 : List (List Nat) := [[w58,w5,w1,w17,w3,w9,w40],[w58,w5,w1,w282,w3,w9,w40],[w5,w1,w438,w3,w9,w40],[w5,w22,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_48 : LevelN true s11_T 7 s11_d_7_48 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 233 [10544374520919249905,3842302285876205865,1222096345480977187,6639091099457740578,16078443804199575026,2465090647966479026,2471396617351126803,2716289985062195740,16103233936567724955,16310118041658731426,5621374358688772020,6188033979229210113,122406590986969198,25664733131937109,6795941772028543664,1785780544902443743,4748280840241812580,10684884216856272453,9646504250716980376,3311417071522823773,3310679797487913189,3000888142747]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_49 : List (List Nat) := [[w5,w1,w3,w9,w460,w40],[w5,w1,w3,w273,w9,w40],[w412,w5,w1,w3,w33,w9,w40],[w412,w169,w5,w1,w3,w9,w40],[w187,w5,w1,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_49 : LevelN true s11_T 7 s11_d_7_49 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 264 [12851252318372105084,8962752347777411008,2453066662237928459,1977183522393882804,6437149572910669595,14322021976148849230,15815475840135434903,7068319192203051493,16562968237179387314,2601213548297057313,6769531867723128608,6437152835000540032,7812660502404684117,2427917993483565353,16084522004607524635,2561737016926484146,3803909009526960931,12908216131086013211,6769891213478469169,16082551305131652040,10758037592933085845,1959940556099793753,17576192494510744547,4076284480839744301,8897770701366644211,2030546399615790579,3617273490542084831,53723871]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_50 : List (List Nat) := [[w5,w1,w3,w33,w9,w179,w40],[w90,w5,w1,w3,w33,w9,w40],[w173,w5,w1,w3,w33,w9,w40],[w5,w118,w1,w3,w33,w9,w40],[w5,w1,w3,w33,w9,w89,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_50 : LevelN true s11_T 7 s11_d_7_50 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 268 [8879046223377670027,2175843585407856115,3312600612434019332,17920802934215745372,11202361793234889773,13236795227314944891,4015155929636069232,11253923416784206643,8902251468937151171,17544752777576287026,17544752095213339677,3313456214752537645,12789075249123745740,8956074123340209943,17425235487465984735,3311143209284926509,3690351569513870125,3887133295136527071,7172889194974170611,16358204884068301667,10030419974888239906,3710172191794212339,16083687074803380703,11325976040090843346,17644878838572920883,3762965493727440370,16083424291506565694,16069339209392846145,17090595243075243202,1021753971641645963,2174671078196695775,16114691864597241904,14259204897079796706,9092194556801133618,4747602754656592607,3108243348083488223,18078258056205558495,223802554048282157]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_51 : List (List Nat) := [[w5,w1,w3,w9,w89,w40],[w91,w5,w1,w3,w33,w9,w40],[w91,w5,w1,w3,w9,w40],[w240,w5,w1,w3,w33,w9,w40],[w5,w1,w133,w3,w33,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_51 : LevelN true s11_T 7 s11_d_7_51 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 256 [16168028285707492576,11664534544679177206,16902168077214437406,13703877719665860353,987941495027589855,13310300754943927519,2174661566135482296,12804616316431098591,14042020357175631665,2174662717749780290,17524120651994882783,3312609675296177709,14258234096042041119,5705489831685991927,7522164131327242975,4937433420407261204,16088124800643318912,5208492951147416020,6770181587724006532,5515867809085410311,17500811328037773196,3311125634507103730,17527872169630229438,14041945835864016477,16347853216991609614,3706231540640001598,4014148962934569139,3946060314289581555,2563361818759324383,7796690132629828319,4175645211225175349,3]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_52 : List (List Nat) := [[w311,w5,w1,w3,w33,w9,w40],[w58,w5,w1,w3,w33,w9,w40],[w58,w5,w1,w3,w33,w40],[w58,w5,w1,w3,w9,w40],[w5,w1,w3,w33,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_52 : LevelN true s11_T 7 s11_d_7_52 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 291 [3311182762940774579,3945965963590099903,17573854107905013023,3618293975847472941,12840834758823064115,4421957449510189864,11178637012073853475,16347823360240460395,6769300425405312504,8226698978007376517,1956575650007429659,1979732654188278194,3981735541287935771,17812716149762638303,7347164516749409325,8589243196618497843,2781837106286032867,5927212236539041462,2025343031725691538,18157377844524325739,13166755863020118620,8192658136410880809,13194191979076788663,13366565075388903857,8266158233194117812,13310301500937438431,3313772876736100535,3110724201045221215,16076473876573098719,278971504970822005,2360744080263853490,3657771579123745292,278953845796379436,12901435735319376308,140082]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_53 : List (List Nat) := [[w5,w1,w3,w33,w9,w34],[w5,w1,w3,w33,w34],[w322,w5,w1,w3,w9,w40,w34],[w174,w5,w1,w3,w9,w40,w34],[w5,w228,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_53 : LevelN true s11_T 7 s11_d_7_53 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 285 [11825874328035047487,949679744452856843,2499694265222946594,2453349236653683167,3665686276452508383,13660225959854518457,2644421320463397042,873894805487399436,3125566253967716907,5715897726369465311,14646233654934614768,4336393053890408640,17713465600819839711,2159761753068240957,14784739245873171663,17794530608861078239,3313246207628517437,13852492791900212383,16158335752760787935,12759787365698831327,14131721362276577508,13021959702261222331,8410097695645725882,1276571806835624779,1431994191184179531,8120354155381093555,16913105087804998623,13093393343021399536,7007026777620073402,16481687732652542891,5438853778197012240,8201125572433898166,9312871507924816863,8770491407476324107,2157980099973720907,13094062102024544215,8192804945099340731,8120183760596365751,16109725462277353911,10095817682557450771,12806552747149839387,14791345]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_54 : List (List Nat) := [[w5,w228,w1,w3,w9,w40],[w48,w5,w1,w3,w9,w40,w34],[w48,w5,w1,w3,w9,w40],[w5,w1,w49,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_54 : LevelN true s11_T 7 s11_d_7_54 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 233 [14864205647910822936,3117763392929367112,9547706533891540040,14143584626958054532,17924811147232590020,12370063450013634621,804837820276111179,13336248230629550859,16133897116670981953,4465161459732251411,13552421012652454033,12878636465857314289,1016453536330825201,10416915960897232912,1945559437115654224,1958505845840953344,12876268187756224160,5429965067610536629,4467029730425391899,1431963382820068337,796675069617222074,6598032619795626843,8913122528841194251,16082948129021080860,9180490755]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_55 : List (List Nat) := [[w5,w1,w49,w9,w40,w34],[w5,w1,w49,w9,w40],[w121,w5,w1,w9,w40,w34],[w58,w5,w1,w3,w9,w34],[w58,w5,w341,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_55 : LevelN true s11_T 7 s11_d_7_55 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 272 [2124645551779731229,12963342631121724383,17705642310638181245,12732438873240441405,12771629863881781936,13095645140416688567,13339130325460174256,12732159726573433521,2223400645723074737,13132248392844775909,12804039267293459122,1959133964229107185,16090160024990198555,12734967859739603747,13050039861803463115,5437172184851630964,9312871272725025975,1953285821965208363,1957688844307900236,10163246718611489759,12833894612145129243,6660828105916755489,8106241637043206428,16654512780115460319,802419247971098401,2817896714196857355,7719647708255633631,13204558578086994459,2243544099339695798,2342398695874619834,5926167236780718514,18130361124274740123,11203186425486582364,461687]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_56 : List (List Nat) := [[w58,w361,w5,w1,w3,w9,w40],[w58,w5,w1,w167,w3,w9,w40],[w5,w1,w167,w3,w9,w40],[w58,w5,w168,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_56 : LevelN true s11_T 7 s11_d_7_56 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 208 [8193932744966171547,12760595457915024863,2840494497479490422,7743572784544152571,13196227445339417499,6768912129444411254,13832207022196634319,12843697284763835889,5738696095898459931,16092801801828021939,3252689381247558273,12838402592006154098,16148749644529252209,45106229190615060,649925838766944991,1125947199653129,16081780229782831108,6770108381309901595,6770179144905858015,5795561836608860927,13382078719562473243,16097305412064377270,3110618433274913665,3737727372510065074,1981704720879153698]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_57 : List (List Nat) := [[w5,w246,w1,w3,w9,w40],[w58,w5,w1,w332,w3,w9,w40],[w5,w1,w3,w33,w9,w40],[w5,w1,w3,w9,w40,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_57 : LevelN true s11_T 7 s11_d_7_57 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 272 [13711242361862120472,3117763392929367112,2183669984491209800,5207430780972190792,10100320848819647620,17491685044699040844,16079735305425077053,2689372615220341539,2480246606003395618,13989926326740316764,3612774357277298213,3182945371428719483,10026756026494169964,3687370794537267835,2320634936454688244,4122257225440963371,3873572997276252469,2306932741924162859,17706663598949053211,5452534628558289717,7688009237979155371,3124297179878568267,8366310931141692171,6609977738340185200,13383380557031496635,16076490692239145813,1985255221518626819,112071]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_58 : List (List Nat) := [[w58,w169,w5,w1,w3,w9,w40],[w58,w169,w5,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_58 : LevelN true s11_T 7 s11_d_7_58 := levelStep_fast (nl := 725) (nx := s11_x_6) (decHints s11_P 118 [13884799707984636699,4109217018160214455,13382077615745236092,3737754535162197689,10745010537222634276,9574497465183107775,3110829754080669884,16076473193672581855,2746956213213148789,12805717256066770463,803615315550486002,7922643450194779634,3317793925476049536,12732251611832453931,16078058679469207985,12836809109310323281,12732281012758913200,11808]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_d_7 : List (List Nat) := (((((s11_d_7_0 ++ (s11_d_7_1 ++ s11_d_7_2)) ++ ((s11_d_7_3 ++ s11_d_7_4) ++ (s11_d_7_5 ++ s11_d_7_6))) ++ ((s11_d_7_7 ++ (s11_d_7_8 ++ s11_d_7_9)) ++ ((s11_d_7_10 ++ s11_d_7_11) ++ (s11_d_7_12 ++ s11_d_7_13)))) ++ (((s11_d_7_14 ++ (s11_d_7_15 ++ s11_d_7_16)) ++ ((s11_d_7_17 ++ s11_d_7_18) ++ (s11_d_7_19 ++ s11_d_7_20))) ++ (((s11_d_7_21 ++ s11_d_7_22) ++ (s11_d_7_23 ++ s11_d_7_24)) ++ ((s11_d_7_25 ++ s11_d_7_26) ++ (s11_d_7_27 ++ s11_d_7_28))))) ++ ((((s11_d_7_29 ++ (s11_d_7_30 ++ s11_d_7_31)) ++ ((s11_d_7_32 ++ s11_d_7_33) ++ (s11_d_7_34 ++ s11_d_7_35))) ++ (((s11_d_7_36 ++ s11_d_7_37) ++ (s11_d_7_38 ++ s11_d_7_39)) ++ ((s11_d_7_40 ++ s11_d_7_41) ++ (s11_d_7_42 ++ s11_d_7_43)))) ++ (((s11_d_7_44 ++ (s11_d_7_45 ++ s11_d_7_46)) ++ ((s11_d_7_47 ++ s11_d_7_48) ++ (s11_d_7_49 ++ s11_d_7_50))) ++ (((s11_d_7_51 ++ s11_d_7_52) ++ (s11_d_7_53 ++ s11_d_7_54)) ++ ((s11_d_7_55 ++ s11_d_7_56) ++ (s11_d_7_57 ++ s11_d_7_58))))))
set_option maxRecDepth 16384 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_7_0 (LevelN_append s11_l_7_1 s11_l_7_2)) (LevelN_append (LevelN_append s11_l_7_3 s11_l_7_4) (LevelN_append s11_l_7_5 s11_l_7_6))) (LevelN_append (LevelN_append s11_l_7_7 (LevelN_append s11_l_7_8 s11_l_7_9)) (LevelN_append (LevelN_append s11_l_7_10 s11_l_7_11) (LevelN_append s11_l_7_12 s11_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append s11_l_7_14 (LevelN_append s11_l_7_15 s11_l_7_16)) (LevelN_append (LevelN_append s11_l_7_17 s11_l_7_18) (LevelN_append s11_l_7_19 s11_l_7_20))) (LevelN_append (LevelN_append (LevelN_append s11_l_7_21 s11_l_7_22) (LevelN_append s11_l_7_23 s11_l_7_24)) (LevelN_append (LevelN_append s11_l_7_25 s11_l_7_26) (LevelN_append s11_l_7_27 s11_l_7_28))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_7_29 (LevelN_append s11_l_7_30 s11_l_7_31)) (LevelN_append (LevelN_append s11_l_7_32 s11_l_7_33) (LevelN_append s11_l_7_34 s11_l_7_35))) (LevelN_append (LevelN_append (LevelN_append s11_l_7_36 s11_l_7_37) (LevelN_append s11_l_7_38 s11_l_7_39)) (LevelN_append (LevelN_append s11_l_7_40 s11_l_7_41) (LevelN_append s11_l_7_42 s11_l_7_43)))) (LevelN_append (LevelN_append (LevelN_append s11_l_7_44 (LevelN_append s11_l_7_45 s11_l_7_46)) (LevelN_append (LevelN_append s11_l_7_47 s11_l_7_48) (LevelN_append s11_l_7_49 s11_l_7_50))) (LevelN_append (LevelN_append (LevelN_append s11_l_7_51 s11_l_7_52) (LevelN_append s11_l_7_53 s11_l_7_54)) (LevelN_append (LevelN_append s11_l_7_55 s11_l_7_56) (LevelN_append s11_l_7_57 s11_l_7_58))))))
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 250 = s11_d_7.length := by decide +kernel
def s11_d_8_0 : List (List Nat) := [[w6,w5,w1,w3,w9,w40],[w5,w1,w2,w3,w9,w40],[w177,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8_0 : LevelN true s11_T 8 s11_d_8_0 := levelStep_fast (nl := 250) (nx := s11_x_7) (decHints s11_P 177 [17370754923394851553,15356695363225457088,4680614046179455249,16219184037020891105,14825108972263981121,7002641238412603357,4688635757942871569,17682825402210583009,7382515065991303648,17754962102607814134,2139732218562176625,7125158733253062493,1292798149740564817,2157524783071310577,4629717875994911174,1117442666843357248,27638]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8_1 : List (List Nat) := [[w11,w5,w1,w3,w9,w40],[w12,w5,w1,w3,w9,w40],[w12,w5,w1,w9,w40],[w4,w5,w1,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8_1 : LevelN true s11_T 8 s11_d_8_1 := levelStep_fast (nl := 250) (nx := s11_x_7) (decHints s11_P 229 [7390857106826532454,10661821674353492981,3971601365014017638,1123074230931514897,17394615426840879383,4629770914872301095,17427555832762839104,16544424576675364769,8282716879848449521,6575067818223819097,3320665120516988757,5974404641303992671,16120057080861423487,6428921441599287425,2276949601780586905,6456306018858034171,13832821605279854671,16094087507143278418,1591757904263715969,17878723308270523926,11744967676632366175,16087406659033403871,1591488009272398737,2160988618445166102,17767227578801610617,15203078346651066321,758239]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8_2 : List (List Nat) := [[w15,w5,w1,w3,w9,w40],[w185,w5,w1,w3,w9,w40],[w5,w1,w3,w9,w450,w40],[w263,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8_2 : LevelN true s11_T 8 s11_d_8_2 := levelStep_fast (nl := 250) (nx := s11_x_7) (decHints s11_P 219 [1122963477721602457,6147788774149543257,4749430717356270561,17509484484456628288,1294208619543133727,1247938625074241009,11664060327340740886,11391995299558796818,4540744024412581999,17717647046988519409,1594170773956022084,16578181172775949846,11484249693706655250,15788969658768371308,13360233310798701921,13424996932928002845,7832005382883106658,1779448592353672726,1229640001803327765,1796988896363462879,17622366513571361249,13600692850665397080,2618159537]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8_3 : List (List Nat) := [[w172,w5,w1,w3,w9,w40],[w5,w13,w1,w3,w9,w40],[w14,w5,w1,w3,w9,w40],[w5,w216,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8_3 : LevelN true s11_T 8 s11_d_8_3 := levelStep_fast (nl := 250) (nx := s11_x_7) (decHints s11_P 278 [6222881729244034022,1255411335954536801,13969997164946876001,1252306456764813080,1468562409788610145,2139732108271420417,18356558799505830363,4702133036334304285,2203408194159634777,6128542942592587157,16855880444885605877,5974404944355435603,1006221224521363945,10472371432964874109,17678191003402867998,17678085519006080269,1157963147689147677,342357334641610768,8047103459008495692,4703518633259638003,12897118093402119750,9952379084437980916,10168556014438459636,5115050502358940756,15122855528390320351,4747320733950775118,17646507759748039868,17638616526314503453,8051533416529620509,10373187901022862278,15605246]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8_4 : List (List Nat) := [[w5,w1,w3,w9,w199,w40],[w200,w5,w1,w3,w9,w40],[w208,w5,w1,w3,w9,w40],[w5,w1,w17,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8_4 : LevelN true s11_T 8 s11_d_8_4 := levelStep_fast (nl := 250) (nx := s11_x_7) (decHints s11_P 296 [17354051669121561056,1005974932624158742,16090499861112184943,18383423242184362401,17937906713675845588,17320314200368483824,17307151547967008860,17428808922744000646,2159706777764011946,17428697010263924543,2158138095810059774,1469409416300064896,10705290804439354868,8019626281489352012,5669789976907168252,17641146011445182238,13027240217690371255,7634829472620926017,16129345468338343412,6998014204891165457,13614612230993731341,434035552553999131,6525885529957830401,2160829557975219279,16131043320084488113,6890725113300125714,900440382679039758,17313803233873495183,207113003802484728,18082266897275960574,18053235537010663725,1162737197598560153,10778610714422391259,6186571162846081310,6437088823182761461,16073679083125797353,16103174413722976017,3615815821782522642,6456281603091854677,2160639165880725993,136503250]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8_5 : List (List Nat) := [[w412,w5,w1,w3,w9,w40],[w5,w1,w3,w33,w9,w40],[w5,w1,w3,w9,w40,w34],[w58,w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8_5 : LevelN true s11_T 8 s11_d_8_5 := levelStep_fast (nl := 250) (nx := s11_x_7) (decHints s11_P 296 [6177238109694289237,3593684869909196277,2139660151158691153,15788971423087286747,1359816597121703345,2157701129861827056,1953349420738341122,18023197857482551775,18315916444040318897,17398282729524425209,3178971030848176925,14696285583766845583,16099361914864910815,11753826097062345424,18244609594569208287,3310602534490465053,18226595174584786721,10864356986226663356,7832355659051975135,1111353565421314783,3665745317238339275,16088016742191686651,789891214763488577,2521125460498051503,2025548900469045279,11021067729929174063,16117290090358481375,16100209314733168449,12880100556705744592,3310622625895542002,11464937725044580321,14131727466104287666,7074576408177811935,4746615069769210652,17950312070288514558,17672651896432166173,3110564257744286509,4818802320609067743,5899453496022266299,16120900608817765218,2160161134460400721,10793259487907209061,13353699676930397023,6989549076448488177,15201273563399319839,13779921920757923359,1005095323508110590,17973840763122637949,1967806908670619949,2512829174612217627,17343181962615584206,17608992208272169754,25901]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8 : List (List Nat) := ((s11_d_8_0 ++ (s11_d_8_1 ++ s11_d_8_2)) ++ (s11_d_8_3 ++ (s11_d_8_4 ++ s11_d_8_5)))
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := (LevelN_append (LevelN_append s11_l_8_0 (LevelN_append s11_l_8_1 s11_l_8_2)) (LevelN_append s11_l_8_3 (LevelN_append s11_l_8_4 s11_l_8_5)))
def s11_x_8 := toC16 s11_d_8
theorem s11_n_8 : 23 = s11_d_8.length := rfl
def s11_d_9 : List (List Nat) := [[w5,w1,w3,w9,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_9 : LevelN true s11_T 9 s11_d_9 := levelStep_fast (nl := 23) (nx := s11_x_8) (decHints s11_P 42 [13641671619483073551,15577797171122916761,2520678175154840053,4826485729545682329,10961730638238317887,17888181238779318351,737754962]) s11_cfg s11_l_8 s11_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 10 := lowSearch s11_B s11_l_9 (by decide +kernel)

def stop_T : Nat := 3535735809167949052
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,7,15),(4,0,16),(5,11,43)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,10,[0,4,3,1,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,10,[0,4,3,1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[2,3,4,6,10,11,12,16,18,20,24,27,29,34,35,36,42,48],[0,8,17,19,21,22,25,32,43,49,50,59])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,64,1024,2048,4096,65536,262144,1048576,16777216,134217728,536870912,17179869184,34359738368,68719476736,4398046511104,281474976710656]
def stop_QM : List Nat := [1,256,131072,524288,2097152,4194304,33554432,4294967296,8796093022208,562949953421312,1125899906842624,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 4095 18 12 4096 (ofL [281543712968705,281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w5,w1,w3,w9,w40,w461]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [200672]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3535735809167949052
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 10]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 17) (p2 := 27) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127331__k13

theorem PEqualNP.Outside.V_meta_127331__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3535735809167949052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3535735809167949052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127331__k13.upper, PEqualNP.Outside.V_meta_127331__k13.lower⟩
