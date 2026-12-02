import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129102__k13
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


def wBank : List (List Nat) := [[0xffff000000000000,0x5555000055550000,0xf0f00000f0f00000,0xffffaaaaaaaaaaaa,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0x5555000000000000,0xf000f000f000f00,0x4444444444444444,0xffaaaaaaaaaaaaaa,0xcccc0000cccc0000,0x5500550055005500,0x5050505050505050,0x5555555500000000,0xfafaaaaafafaaaaa,0xf0f0f0f0f0f0],[0xfffff0f0f0f0f0f0,0xcc00cc00cc00cc00,0xaaaa0000aaaa0000,0xfafafafafafafafa,0xff00aa00aa00aa00,0x5050000050500000,0xf00ff000f00ff00,0xff00ff0000000000,0xf0f0a0a0a0a0a0a,0xa0a0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0x8888888888888888,0xffccffccffccffcc,0xeeeeaaaaeeeeaaaa,0x4444000044440000,0xf0f0a0a0a0a0a0a0],[0xf5f5f0f0f0f0f0f0,0xff00000000000000,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xf0f00000f0f0000,0xff000f000f000f00,0xf0ff0000f0ff0000,0xfaaafaaafaaafaaa,0xf0f0f0f00000000,0xffff0000aaaa0000,0xf0000000f0000000,0xf005f005f005f00,0xff00ff00ff00,0xf0f0f0f000000000,0x2222aaaa2222aaaa,0xaaaa0000aaaa],[0xfa00fa00fa00fa00,0xffff0000,0xafaf0000afaf0000,0xffffaaaaffffaaaa,0xbbbb0000bbbb0000,0xa0a0f0f0a0a0f0f0,0x55000055550000,0xfafa0000fafa0000,0xffffffffaaaaaaaa,0xfff0fff0fff0fff0,0x3f3f00003f3f0000,0xfffffafafafafafa,0xf5f5f5f5f0f0f0f0,0x5555505050505050,0x550055005500,0xf5f50000f0f00000],[0xff000000ff000000,0xeaeaeaeaeaeaeaea,0x8888cccc8888cccc,0xffff0000f0f00000,0xf0f0f0f0f0f0f0,0xff00f000f000f000,0xaaaafafafafafafa,0xf000f000f000f0,0x2a2a2a2a2a2a2a2a,0xcccc4444cccc4444,0x8888000088880000,0xee00ee00ee00ee00,0x505050505050,0xf000f0f0f0f0f0,0xf0f0000000000000,0xff80ff80ff80ff80],[0xaa00ff00ff00ff00,0xeeaaeeaaeeaaeeaa,0xa0a0a0a0f0f0f0f0,0x8080808080808080,0x4444cccc4444cccc,0x7777000077770000,0xf000f000f0f0f0f0,0xf0f00000f0f0,0x4040404040404040,0xff00ee00ee00ee00,0x500550005005500,0xfa00aa00fa00aa00,0xfaaaaaaafaaaaaaa,0xffaaffaaaaaaaaaa,0xcc00cc00cc00cc,0x5f000f000f000f00],[0x8888cccccccccccc,0xffff0f000f000f00,0xfff00000fff0000,0xffc0ffc0ffc0ffc0,0x2222222222222222,0x8080c0c08080c0c0,0xd5d5c0c0d5d5c0c0,0xffff5050ffff5050,0xbfbf0000bfbf0000,0xc0c00000c0c00000,0xffffc0c0ffffc0c0,0xfafaaaaaaaaaaaaa,0xf0f000000000000,0xfafafafafafa,0xff0000ffff0000,0xf0fff0fff0f0f0f0],[0xfcfcfcfcfcfcfcfc,0xfff0ff00fff0ff00,0xb0b0f0f0b0b0f0f0,0xc4c4c0c0c4c4c0c0,0xffffaaaafafaaaaa,0x444444444444,0xffeeeeeeeeeeeeee,0xff000055ff0000,0xdd55cc00cc00cc00,0xf0ffa0aaa0aaa0aa,0xf0fffff00000000,0xfffff000f000f000,0x5000500050005000,0xc0c0c0c0c0c0c0c,0x5555aaaa5555aaaa,0x5f5f00005f5f0000],[0xf0a0a0a0a0a0a0a,0xf0a0a0a0a0a0a0a0,0xfffff0f0fafaf0f0,0xff0fff0f00000000,0xf0a0f0a0f0a0f0a0,0xafafafafaaaaaaaa,0xff00ff00000000,0x505000005050000,0xaaaa0000ffff0000,0xf000f00000000000,0xaa00aa00aa00aa,0xff22ff22ff22ff22,0xff00c000ff00c0,0x4c4c4c4c4c4c4c4c,0xc0c04040c0c04040,0xffff4444ffff4444],[0xff00ffaaff00ffaa,0xd0d05050d0d05050,0x8c8c00008c8c0000,0xcccc8888cccc8888,0xf000a000a000a000,0xfff0aaa0aaa0aaa,0x5055000050550000,0xf000f500f500f500,0xff00af00af00af00,0xffaaafaaafaaafaa,0xf000f000f000,0xaf00ff00af00ff00,0xaaaaaaaaffffaaaa,0xfaffaaaafaffaaaa,0xf0a0f0a0a0a0a0a0,0xf0000000f0f00000],[0xf0ff0000f0f00000,0xf000ff00f000ff00,0xfff0fff0f0f0f0f0,0xfc00fc00fc00fc,0xa8a8a8a8a8a8a8a8,0x22002200220022,0xf0cffcc0f0cffcc,0x30f0f00030f0f0,0xc0c00000c0c0,0xffff4040ffff4040,0x2a2aaaaa2a2aaaaa,0x8080f0f08080f0f0,0x3030f0f03030f0f0,0xf5f5f0f0f5f5f0f0,0xb0b0b0b0b0b0b0b0,0xaaaafafaaaaafafa],[0xfffffffff0f0f0f0,0xf0a0f0f0a0a0f0f0,0xff00fa00fa00fa00,0xffff505050505050,0xf0f05050f0f0,0xf0a0f0a0f0a0f0a,0xff00ff00ff00ff0,0x5050000000000000,0x5050000055550000,0x5500000000000000,0x5500550000000000,0xfa00ff00fa00ff00,0xafafaaaaafafaaaa,0x5f005f000f000f00,0xf000f0f0f0f0f0f0,0xf0fff0f0f0f0f0f0],[0xf0f00000ffff0000,0xafaaafaaafaaafaa,0x55550000,0xfafafafaaaaaaaaa,0xaf00af00af00af00,0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc0000,0xfff00000fff00000,0xc0c0eaeac0c0eaea,0xeaeaaaaaeaeaaaaa,0x4c4c0c0c4c4c0c0c,0x7f7f00007f7f0000,0x8080aaaa8080aaaa,0xeaea0000eaea0000,0x444400004444,0x7070707070707070],[0x8c8c8c8c8c8c8c8c,0xcccc0c0ccccc0c0c,0xf0f05050f0f05050,0xaaaaeeeeaaaaeeee,0x55505050505050,0xff000011ff0000,0x5f550f000f000f00,0xa000f000f000f000,0xa0f0f0f0f0f0f0f0,0xf0f0a0f0a0f0a0f0,0xff0f00000f0f0000,0x500ff000500ff00,0xff0fffff00000000,0xafafaaaaaaaaaaaa,0xf0f00000a0a00000,0xf0000000f00000],[0xfff0fff00000000,0x5000000050000000,0x5050505000000000,0xffaaaaaaffaaaaaa,0xfaaa0000faaa0000,0xfa000000fa000000,0xa0a0a0a0a0a0a0a,0xf8f8f8f8f8f8f8f8,0xaa00aa00aa00aa00,0xaaa0aaa0aaa0aaa0,0xf020f020f020f020,0xf0d0f0d0f0d0f0d0,0xffd0ffd0ffd0ffd0,0xd0d0d0d0d0d0d0d0,0xffa0ffa0ffa0ffa0,0xfcfcccccfcfccccc],[0x2a2aeaea2a2aeaea,0x4444aaaa4444aaaa,0x4c004c004c004c,0xff004400ff0044,0x4444040444440404,0xaaaa2a2aaaaa2a2a,0xaaaaeaeaaaaaeaea,0x4444c4c44444c4c4,0x4444f4f44444f4f4,0x4c4c00004c4c0000,0xaaaa8080aaaa8080,0xff80ffaaff80ffaa,0xececa0a0ececa0a0,0x888800008888,0x4040cccc4040cccc,0x5d5d0c0c5d5d0c0c],[0xffff8888ffff8888,0xa0a0e0e0a0a0e0e0,0xaaaa0a0aaaaa0a0a,0xbfbfaaaabfbfaaaa,0xd5d50000d5d50000,0xcccc0000cccc,0x5050f0f05050f0f0,0xa0a00000a0a00000,0xffffee00ee00ee00,0xaa55aa55aa55aa,0xffffeeaaeeaaeeaa,0xf050f050f050f0,0xfff0f0f0f0f0f0,0x404444404044444,0xdc50cc00dc50cc00,0xf500f000f000f000],[0xf555f000f000f000,0xfa00ff00ff00ff00,0xffaafaaafaaafaaa,0xf000f000f00,0xff0000f0ff0000,0x50505050505050,0xf00000f0f00000,0xfafafafafafafa,0x505000000000000,0x505555500000000,0x808cccc0c0ccccc,0xf0f0f000f000f00,0x1050105010501050,0x1155115500000000,0x5000550050005500,0x8c8ccccc8c8ccccc],[0x50ff000050ff0000,0x5500050005000500,0xafffaaaaafffaaaa,0xaa00fa00fa00fa00,0xaaaafaaafaaafaaa,0xaafaaafafafafafa,0xaafafafafafafafa,0xfa00fa0000000000,0xfa00fa00aa00aa00,0xf0f0f000f000f000,0xff0f000000000000,0xffff00f000f000f0,0xfff0f0f0f0f0f0f0,0xf0f00000f5f50000,0xf0f50000f0f50000,0xfafa000000000000],[0xfafaaaaa00000000,0xfaff0000faff0000,0xff000000aa000000,0xff00050005000500,0xfff00000f0f00000,0xfffafafafafafafa,0xff000000000000,0x500050005000500,0x555000005550000,0xf0f0000ffff0000,0xfff00000f0f0000,0xf000f000ff00ff00,0x5f5f00000f0f0000,0xa0f0a0f0f0f0f0f0,0xf500f500f000f000,0xfaaafaaaaaaaaaaa],[0xff0f0000ff0f0000,0xffffff00ff00ff00,0xff000000ffff0000,0x505050500000000,0xf0000000f000000,0x5500000055000000,0xaa00aa00ff00ff00,0x8a8a8a8a8a8a8a8a,0xf2f2f2f2f2f2f2f2,0xbb00bb00bb00bb00,0xf0c0f0c0f0c0f0c,0x88aa88aa88aa88aa,0xf3f0f3f0f3f0f3f0,0xfc00fc00fc00fc00,0x3300330033003300,0xa0f0a0f0a0f0a0f0],[0xffc00000ffc0,0x2a002a002a002a,0xd000d000d000d0,0xec00ec00ec00ec,0xffc00000ffc00000,0xf0c00000f0c00000,0xaa22aa22aa22aa22,0xc0c0f0f0c0c0f0f0,0xf3f30000f3f30000,0xfcfc0000fcfc0000,0xecececececececec,0x3030303030303030,0x3333000033330000,0x7f0040007f0040,0x7f0050007f0050,0x2a2afafa2a2afafa],[0x3f3f04043f3f0404,0xa0a05050a0a05050,0x6666aaaa6666aaaa,0x6a6a6a6a6a6a6a6a,0x7777888877778888,0x7f7f40407f7f4040,0x7f7f50507f7f5050,0xbbbb4444bbbb4444,0xbbbb8080bbbb8080,0xeeee2a2aeeee2a2a,0xe2e2eaeae2e2eaea,0x8080c0c08080c0c,0xf2f2fafaf2f2fafa,0xf4f4f0f0f4f4f0f0,0xc4c4c4c4c4c4c4c4,0xf0f04040f0f04040],[0x4f4f00004f4f0000,0x5555404055554040,0xf7f7f0f0f7f7f0f0,0x8080cccc8080cccc,0x8888080888880808,0xf0f07070f0f07070,0xff00ff88ff00ff88,0x8888c8c88888c8c8,0x8888f8f88888f8f8,0x8a8a0a0a8a8a0a0a,0x8f8f00008f8f0000,0xaaaaccccaaaacccc,0xbabafafababafafa,0xccccc0c0ccccc0c0,0xdcdc5050dcdc5050,0xaaaa2222aaaa2222],[0xfcf0cc00fcf0cc00,0xfff0ee00fef0ee00,0xffff0000fafa0000,0xcf0fce0ace0ace0a,0xf0f5a5a5a5a5a5a,0xfff00005fff0000,0xf0000000f5550000,0xf000f0f0a000f0f0,0xffffcccccccccccc,0xfffaaaaafafaaaaa,0xf0f0f050f0f0f0,0xf0ff0f0f0f0f0f0,0xf00f0000f00f0000,0xff0ff000ff0ff00,0xbafabafabafabafa,0x5500500050005000],[0x5555050005000500,0x5555500050005000,0xf5f5000000000000,0xff000f00af000f00,0xff00500050005000,0xff00f000fa00f000,0xe0a0e0a0f0f0f0f0,0xefafefafeeaaeeaa,0xff005500ff00,0x50005050505050,0x500050f0f0f0f0,0xf00000f0f0f0f0,0xf00000ffff0000,0xf000f0ffff00f0,0xfa00fafafafafa,0x5ff000005ff0000],[0xf0affaa0f0affaa,0xf0f00000a0a0000,0xff0fff0000000000,0xf5f00000f5f0000,0xfff00ff0f0f0000,0x5000500055005500,0x5000ff005000ff00,0xafafffff00000000,0xafaaffaaafaaffaa,0xafafffffaaaaaaaa,0xafff0000afff0000,0xafffafffaaaaaaaa,0xf0000000f0f0f0f0,0xf0a00000f0a00000,0xf0a0a0a0f0a0a0a0,0xf0a0ffaaf0a0ffaa],[0xf0ff00fff0f00000,0xfaaafaaa00000000,0xfaaaffaafaaaffaa,0xfafa0000aaaa0000,0xff0f0f0f00000000,0xff0fff000f0f0000,0xffaa0000aaaa0000,0xfff0ff00f0f00000,0xfefafefafefafefa,0xf0f0f000f0f0f0,0xffffff00000000,0xf000f0000000000,0xf000f00ff00ff00,0xff0fff00ff0fff00,0xafafafaf00000000,0xf000f0f0f000f0f0],[0xf0f0ffff00000000,0xf0fff0f0f0fff0f0,0xf0fff0ff00000000,0xfafafafa00000000,0xff00ffff00000000,0xffaa0000ffaa0000,0xffaaffaa00000000,0xfff0f0f0fff0f0f0,0xfff0fff000000000,0xff000000ff0000]]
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

def n1_T : Nat := 0x606060606060606
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4]
def n1_QM : List Nat := [1,8,0x10,0x20,0x40,0x80]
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

def n2_T : Nat := 0x1e1e1e1e1e1e1e1e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x10]
def n2_QM : List Nat := [1,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x2e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2828282828282828
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,0x20]
def n3_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 63 2 6 64 0x41 0xfff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2c2c2c2c2c2c2c2c
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,0x20]
def n4_QM : List Nat := [1,2,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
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

def n5_T : Nat := 0x2e2e2e2e2e2e2e2e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x20]
def n5_QM : List Nat := [1,0x10,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d2_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 := lowSearch n5_B n5_l2 (by decide +kernel)

def n6_T : Nat := 0x3e3e3e3e3e3e3e3e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x10,0x20]
def n6_QM : List Nat := [1,0x40,0x80]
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

def n7_T : Nat := 0x6e6e6e6e6e6e6e6e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x20,0x40]
def n7_QM : List Nat := [1,0x10,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 7 5 3 8 0x1249 0x7fff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x1e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0x7e7e7e7e7e7e7e7e
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x10,0x20,0x40]
def n8_QM : List Nat := [1,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 3 6 2 4 0x555 0xfff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0,11,7,1,2,9,6,10,15,8,3,12]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 9 3 [0x14817471c220d94]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxHeartbeats 0 in
theorem n8_len2 : 3 = n8_d2.length := by decide +kernel
def n8_d3_0 := decStates n8_I wBank 9 3 [0x110f0d8f730f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 3) (nx := n8_x2) (decHints n8_P 4 [0x21]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxHeartbeats 0 in
theorem n8_len3 : 3 = n8_d3.length := by decide +kernel
def n8_d4_0 := decStates n8_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 := levelStep_fast (nl := 3) (nx := n8_x3) (decHints n8_P 12 [0xba9280176543]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 := lowSearch n8_B n8_l4 (by decide +kernel)

def n9_T : Nat := 0xacacacacacacacac
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,0x20,0x80]
def n9_QM : List Nat := [1,2,0x10,0x40]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n9_d2_0 := decStates n9_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 := lowSearch n9_B n9_l2 (by decide +kernel)

def n10_T : Nat := 0x2c002c002c002c
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n4_B n4_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,0x20]
def n10_QM : List Nat := [1,2,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x7e0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n13_T : Nat := 0x2ca02ca02ca02ca
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n13_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n9_B n9_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,0x40,0x80,0x200]
def n13_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0,3,1,2]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 9 2 [0x1cc3c5e17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxHeartbeats 0 in
theorem n13_len3 : 2 = n13_d3.length := by decide +kernel
def n13_d4_0 := decStates n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 2) (nx := n13_x3) (decHints n13_P 4 [0x3210]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 := lowSearch n13_B n13_l4 (by decide +kernel)

def n14_T : Nat := 0x2ec02ec02ec02ec
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n14_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n14_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n14_B n2_B n2_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,0x20,0x40,0x80,0x200]
def n14_QM : List Nat := [1,2,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0,1,2]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d5_0 := decStates n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 12 [0xe17e01e2121e13e0,1]) n14_cfg (LevelN_nil true n14_T 4) rfl rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 := lowSearch n14_B n14_l5 (by decide +kernel)

def n17_T : Nat := 0x6ae06ae06ae06ae
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xcccccccccccccccc,3,[3,2,0],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf000f000f000f00,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n17_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n17_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n17_B n0_B n0_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x20,0x80,0x200,0x400]
def n17_QM : List Nat := [1,0x10,0x40,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[1,2,0,4,5,3,6]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 9 2 [0x1ce374917]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxHeartbeats 0 in
theorem n17_len3 : 2 = n17_d3.length := by decide +kernel
def n17_d4_0 := decStates n17_I wBank 9 3 [0x3a05c363e081f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 2) (nx := n17_x3) (decHints n17_P 8 [0x55110431]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxHeartbeats 0 in
theorem n17_len4 : 3 = n17_d4.length := by decide +kernel
def n17_d5_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 3) (nx := n17_x4) (decHints n17_P 22 [0x201e1611e03224,0x1e0212120]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 := lowSearch n17_B n17_l5 (by decide +kernel)

def n18_T : Nat := 0x7ac07ac07ac07ac
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,4,[1,3,0],false),(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0xcccccccccccccccc,3,[3,2,0],true),(0xff00ff00ff00ff,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n18_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n18_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n18_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n18_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n18_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n18_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n18_B n9_B n9_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,0x20,0x80,0x100,0x200,0x400]
def n18_QM : List Nat := [1,2,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[2,0,3,1,4,5,6,7,8,10,15,11,9,14,13,12],[16]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d3_0 := decStates n18_I wBank 9 2 [0x7073a90e148a32c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 1 [0]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxHeartbeats 0 in
theorem n18_len3 : 2 = n18_d3.length := by decide +kernel
def n18_d4_0 := decStates n18_I wBank 9 10 [0x6a50f9c1465aa31f,0x3c7052162907a963,0x4b6983e3974973a4,0x70a6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 := levelStep_fast (nl := 2) (nx := n18_x3) (decHints n18_P 27 [0x504000405055172,0x515344752e08]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxHeartbeats 0 in
theorem n18_len4 : 10 = n18_d4.length := by decide +kernel
def n18_d5_0 := decStates n18_I wBank 9 9 [0x70f81c7cfa3a8a1f,0x1f0e0f9c07dd03f4,0x1c07472]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 10) (nx := n18_x4) (decHints n18_P 199 [0x4330332442100136,0xe123e14400043336,0x6155143341e25e01,0x3330022622244222,0x115001125a215905,0x4332442100136115,0x100144000436333,0x2122e1303030b500,0x31e015756115151,0x4111b2525151e153,0x15122343433b2b44,0x4002002226262225,0x1e2111040440404b,0x5855b]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
def n18_x5 := toC16 n18_d5
set_option maxHeartbeats 0 in
theorem n18_len5 : 9 = n18_d5.length := by decide +kernel
def n18_d6_0 := decStates n18_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l6_0 : LevelN true n18_T 6 n18_d6_0 := levelStep_fast (nl := 9) (nx := n18_x5) (decHints n18_P 26 [0x4b13730b34321031,0x1b22b2913b1281a]) n18_cfg n18_l5 n18_len5 rfl (by decide +kernel)
def n18_d6 : List (List Nat) := n18_d6_0
theorem n18_l6 : LevelN true n18_T 6 n18_d6 := n18_l6_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 7 := lowSearch n18_B n18_l6 (by decide +kernel)

def n19_T : Nat := 0x7ae07ae07ae07ae
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n19_B n8_B n8_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,0x20,0x80,0x100,0x200,0x400]
def n19_QM : List Nat := [1,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d5_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0x8fe0]) n19_cfg (LevelN_nil true n19_T 4) rfl rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 := lowSearch n19_B n19_l5 (by decide +kernel)

def n20_T : Nat := 0x8a808a808a808a8
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,0x20,0x80,0x800]
def n20_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d3_0 := decStates n20_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 0 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 := lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0xac00ac00ac00ac0
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n21_B n4_B n4_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[0,2]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [0x40,0x80,0x200,0x800]
def n21_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d4_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0x5e0]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 := lowSearch n21_B n21_l4 (by decide +kernel)

def n26_T : Nat := 0x2cec2cec2cec2cec
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n26_B n4_B n4_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000]
def n26_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d4_0 := decStates n26_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 2 [0x5e0]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 := lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x2eea2eea2eea2eea
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n27_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n27_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n27_B n5_B n5_L (by decide +kernel)
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n27_QM : List Nat := [1,4,0x10,0x100,0x1000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0,1,2,4,3]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d4_0 := decStates n27_I wBank 9 1 [0x41f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 1 [2]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
def n27_d5_0 := decStates n27_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 := levelStep_fast (nl := 1) (nx := n27_x4) (decHints n27_P 10 [0x42239e05e11e0]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 6 := lowSearch n27_B n27_l5 (by decide +kernel)

def n28_T : Nat := 0x3efc3efc3efc3efc
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n28_B n8_B n8_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n28_QM : List Nat := [1,2,0x100,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d5_0 := decStates n28_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 2 [0xcfe0]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 := lowSearch n28_B n28_l5 (by decide +kernel)

def n29_T : Nat := 0x6eea6eea6eea6eea
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf000f000f000f000,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n29_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n29_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 12) n29_B n0_B n0_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(0,[(3,0,2),(2,1,3)]),(0,[(0,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n29_QM : List Nat := [1,4,0x10,0x100,0x1000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 7 7 63 10 6 64 0x41041041041041 0xfffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0,1,3,2,7,4,6,5,8,12,10,9]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d4_0 := decStates n29_I wBank 9 3 [0x71b620309c460c2b,0x29]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 7 [0x2777320]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxHeartbeats 0 in
theorem n29_len4 : 3 = n29_d4.length := by decide +kernel
def n29_d5_0 := decStates n29_I wBank 9 2 [0x463e0c1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := levelStep_fast (nl := 3) (nx := n29_x4) (decHints n29_P 48 [0x9283332214500511,0x6006111225151114,0x2126164111233214]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxHeartbeats 0 in
theorem n29_len5 : 2 = n29_d5.length := by decide +kernel
def n29_d6_0 := decStates n29_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 2) (nx := n29_x5) (decHints n29_P 16 [0x29e00b33a41181e0,0x131]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 := lowSearch n29_B n29_l6 (by decide +kernel)

def n30_T : Nat := 0xaac0aac0aac0aac0
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n30_B n9_B n9_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[1]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [0x40,0x80,0x200,0x800,0x2000,0x8000]
def n30_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n30_d3_0 := decStates n30_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 1 [0]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 := lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0xaaecaaecaaecaaec
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n31_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000,0x4000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n31_d3_0 := decStates n31_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 := lowSearch n31_B n31_l3 (by decide +kernel)

def n33_T : Nat := 0x2acca0002acca0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n33_B n18_B n18_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[5,7,10,11,14,15,17,19,21],[0,1,2,3,4,6,8,9,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [0x20,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000]
def n33_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 1 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d7_0 := decStates n33_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 2 [0x1cfe0]) n33_cfg (LevelN_nil true n33_T 6) rfl rfl (by decide +kernel)
def n33_d7 : List (List Nat) := n33_d7_0
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := n33_l7_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 := lowSearch n33_B n33_l7 (by decide +kernel)

def n34_T : Nat := 0x2cf0ec002cf0ec
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,6,22)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[2,1,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff000000ff0000,4,[0,1,2],false),(0x5555555555555555,5,[1,2,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0x3333333333333333,4,[2,0,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0x555500005555,3,[2,1,3],false),(0xaa000000aa0000,3,[1,2],false),(0xf000f000f000f0,3,[0,1,4],false),(0x4444444444444444,3,[4,3,2],true),(0xaa00aa00aa00aa,4,[1,2,4],false),(0x8888888888888888,3,[4,3,2],true)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n34_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 3) n34_B n9_B n9_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(0,0,3)]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,2,4)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,5,6,7,12,13,14,15,18,19,21],[0,1,4,8,9,10,11,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000]
def n34_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x800,0x10000,0x20000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 17 17 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[5,3,1,12,6,2,4,0,13,9,10,11,8,24,23,34],[17,22,19,20,18,21,27,31,26,29,33,32,7,41,30,28],[35,37,39,42,38,25,40,16,36,47,49,50,52,14,51,53],[15,45,43,44,46,48]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d3_0 := decStates n34_I wBank 9 8 [0x184c6a721a994a4c,0x128c8a6260e438a7,0x190721c759c004ea,0x1d81c2a0711602]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxHeartbeats 0 in
theorem n34_len3 : 8 = n34_d3.length := by decide +kernel
def n34_d4_0 := decStates n34_I wBank 9 26 [0x7004a53618ea047,0x18ea2561c8714a74,0x228ac1c539354e2f,0x11cad531f5487c63,0x1b038a626a985e8b,0x134c754238700464,0x194721c629c43955,0x19438632a9c43802,0x89cea1f0e438c6,0x17038ed2e3b07c8b,0x3b8a81c4595038eb,0x1c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 8) (nx := n34_x3) (decHints n34_P 30 [0xb8ba37ba2b6b5b3b,0xb3bab7b119b8b3b5,0xa0b1e3a3b6b0e2ba,0x33]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 26 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 9 37 [0x170465727190ae4e,0x2289c054517838a5,0x190bc5c23978aa02,0x136ac5e2e08cbc5c,0x11cbc1c2f154045e,0x17004642728c6e64,0x8cb802119383864,0xfeae3f0e014ba1c,0x70044f778089ec5,0x5645f58179c4044f,0xdd8e2f630bcc63f,0x70044d0e314ba63,0xf8721c2a8718c4d,0x3b87c8b1f5687ced]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 26) (nx := n34_x4) (decHints n34_P 394 [0x9a00aaa0001b09,0x3bc3a00a00aa01b0,0x3338a9b87b1e32c8,0x192e19a99a23b68,0x4841e10002280b3e,0x1e0880834e088003,0xe10016e088003484,0x1000330022404402,0xe0300b3a0db2b613,0x3090eb0996c00095,0xeb007337332c837c,0x900b90b09003344a,0x33001e38c83830a0,0x795324b383300a0b,0x9091beba95940236,0x40b90b00441fb9bb,0x3bcc550330b1e055,0x3911a33359244b67,0x15151e11e0ab91e1,0xc0044b408bcc0044,0xb00c1cb24b3385b3,0x4ccb1fb119ba11a0,0xb15c333a11a30110,0xc007b80011316bc,0x71015c44b1e10220,0x66002b9c6607c007,0xc8300ac377300300,0x6c2bdcdb87887382,0xb833388c839866a,0x9866a0b77]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 37 = n34_d5.length := by decide +kernel
def n34_d6_0 := decStates n34_I wBank 9 19 [0xf4bc3f450f8ae2f,0x907e7d1f91c7e5e,0xfab83fad8fcc83e,0x85e0a1f8147e23,0xfc383f380fc043f,0x707a39]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 37) (nx := n34_x5) (decHints n34_P 697 [0x5b0e1b01e51c7e5,0x1e03e11b1b009b1b,0x1e177785e68669e1,0x11e21e13e230b38b,0x664777461e21e1ab,0x8484155124040422,0x2420404220043b48,0x8488410021e122bb,0x2b81e12bb20404ac,0x26b1e21e13e28800,0x787660b1e21e1db1,0xc815512022433467,0xb22026b201e280b4,0x444664777461e10,0x44bc9455544240b2,0x60040b04440b0b00,0x1125540046607770,0x755501e11e01c502,0x44e61d660d2e677,0x8343433b4cb3404,0x81b805b1b03c904c,0x3024400677076609,0x3040432d2e05532,0x1125c00355677600,0x955541e11b333542,0x64d667776663d665,0x303032b0fb32e04e,0xb809b1b00c900b08,0xd004476467476981,0x2446d8c4204448b5,0x760044b440495542,0x455110044764674,0x5045551154211204,0xc2e903c91c1b051,0x1ab91c1b11c1b00,0x1db0ec9c11e0906c,0x91b10b01197c1555,0x4349559111b97676,0xe502112559550113,0x7676061e0155103,0x440300040430b7,0x52c902eb0b00220,0x22833cb338333055,0x2230b34b76367376,0x30dc201e1222bb24,0x155157d134219c0,0xfc2070767606221e,0x1e10222022040422,0x38fb3155158d1002,0x21e137b38333e288,0x1ec10b339d222fc2,0x1e1ad11e2bb221e]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxHeartbeats 0 in
theorem n34_len6 : 19 = n34_d6.length := by decide +kernel
def n34_d7_0 := decStates n34_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := levelStep_fast (nl := 19) (nx := n34_x6) (decHints n34_P 39 [0xe79b5e7bb772b1e7,0x7b5cfb2ac6b0c4c2,0xb2ab4b2db55eb28b,0x12523b5b553cc]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 := lowSearch n34_B n34_l7 (by decide +kernel)

def n36_T : Nat := 0x3fccf8003fccf8
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n36_B n18_B n18_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[3,4,5,6,7,10,11,14,15,16,17,18,19,20,21],[0,1,2,8,9,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n36_QM : List Nat := [1,2,4,0x100,0x200,0x1000,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[0]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n36_d7_0 := decStates n36_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_0 : LevelN true n36_T 7 n36_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 2 [0x20fe0]) n36_cfg (LevelN_nil true n36_T 6) rfl rfl (by decide +kernel)
def n36_d7 : List (List Nat) := n36_d7_0
theorem n36_l7 : LevelN true n36_T 7 n36_d7 := n36_l7_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 8 := lowSearch n36_B n36_l7 (by decide +kernel)

def n37_T : Nat := 0x6eaaea006eaaea
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14),(4,2,18)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xf0000000f00000,3,[0,1],false),(0xc0c0c0c0c0c0c0c,3,[0,4,3],false),(0xcc00cc00cc00cc,5,[0,2,4],false),(0xc0c0c0c0c0c0c0c0,3,[4,3,0],true)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n37_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 20) n37_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 20) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n37_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 6) n37_B n9_B n9_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(2,[(3,0,3),(2,2,4)]),(0,[(0,0,3)]),(6,[(3,0,2)]),(1,[(0,0,3)]),(6,[(0,0,2)]),(0,[(1,0,3)]),(6,[(3,1,2)]),(1,[(3,0,1),(2,3,4)]),(6,[(1,0,2)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,2,4)]),(0,[(2,0,3)]),(6,[(3,0,2),(2,1,3)]),(6,[(2,0,2)]),(6,[(2,0,2),(2,1,3)]),(1,[(3,0,1)]),(6,[(0,1,2)]),(6,[(3,0,2),(1,1,3)]),(6,[(1,0,1)]),(6,[(3,0,1)]),(6,[(3,0,1),(2,2,3)]),(6,[(2,0,1)]),(6,[(0,0,1)]),(2,[(3,0,3)]),(2,[(0,0,3)]),(2,[(0,0,3),(3,0,3)]),(2,[(3,0,2)]),(2,[(0,0,2),(3,0,2)]),(2,[(3,0,2),(2,3,4)]),(2,[(0,0,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,3,5,6,7,9,11,13,15,17,18,19,21,22],[0,2,4,8,10,12,14,16,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000]
def n37_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x4000,0x10000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 38 38 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[3,5,0,1,6,4,7,10,2,9,12,13,23,19,16,11],[17,8,30,15,44,27,67,116,32,38,31,43,41,42,80,104],[122,99,46,103,75,66,70,21,40,45,39,108,92,73,50,68],[101,72,88,90,96,20,115,117,130,36,51,49,119,149,97,139],[33,34,37,63,85,93,58,47,118,52,48,69,100,124,76,74],[132,133,26,98,140,123,126,121,18,109,83,89,77,105,86,54],[111,59,114,81,136,82,78,87,64,131,127,110,138,113,129,28],[137,29,134,142,95,145,106,53,61,112,60,79,65,71,84,91],[135,94,107,146,120,128,125,151,155,171,271,57,144,55,56,14],[143,102,148,147,62,152,150,153,157,160,161,164,165,189,141,211],[275,280,240,156,208,227,180,175,221,154,162,173,35,232,226,166],[220,169,170,236,172,200,176,186,190,230,241,244,243,242,24,22],[25,167,183,212,216,281,288,229,254,250,262,263,258,264,214,210],[287,256,255,257,209,222,219,158,238,185,187,195,196,194,206,207],[204,231,233,237,159,245,247,248,249,246,163,272,294,290,277,278],[291,279,301,282,213,215,292,253,251,239,223,168,184,293,295,283],[296,261,224,269,197,270,198,286,266,265,268]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d3_0 := decStates n37_I wBank 9 9 [0xd11861af0ceba33,0x1041070043c0b005,0x74ca5802bc4924f,0x13c3a05381986849]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 0 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxHeartbeats 0 in
theorem n37_len3 : 9 = n37_d3.length := by decide +kernel
def n37_d4_0 := decStates n37_I wBank 9 112 [0x145e69028785e69,0x1215078330bc961d,0x3c8aa4f02bc8e208,0x230e205043cce24f,0x230c6534614c0a08,0xb8b48d171700a12,0x1381405090b91035,0x120967217168642e,0x2154783392096a9,0xede03b042a8b805,0xe8d20a2c0e8d35f,0x1a40a341d1a40a54,0x1240a3a349251c3a,0x740a583c022c059,0x14241e349943c59,0x143c69028d03c69,0x1983c5939878b28f,0x15e8590e8143c78,0x19410592094c1078,0x15ea083c2ac1059,0x1a01069028c81069,0x14106947020b205,0x20e26702820d2a9,0x1649e05041c52005,0x20b291041659008,0x3d8107827820aa66,0x20f04134820f005,0x15ee59788bd9205,0x15f05935014a869,0x1e084ca2c815f259,0x1cc2401348740a0c,0x140278028d00269,0xd4fc4bb09f8961d,0x58c77621f014fc4b,0xbc9255269ccaa59,0x594760a02b2cd364,0x1a43a05299e2cc3b,0x164e6652c8280acc,0x1643a05251e01465,0x248d21d21170e642,0x1640a68491a40a32,0x1683a05119e00a92,0x1a52605091a43a35,0x220cc12258740a12,0x1424780e8280a12,0xc8d20a02be8d21d,0x1a466051a1a41405,0x5a0b367179a80a34,0x14d20a029a0d205,0x14c9e0a029c59a0a,0x14b2fc02965f605,0x1981459053209369,0x14d22492cda81459,0x1a89e537d8dc9e41,0x74e45a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 9) (nx := n37_x3) (decHints n37_P 59 [0xebdc07b1c0200c,0xc18b08b029b3301c,0x30c1cec2c002c9be,0x9b6407cfceb9bec3,0x2dc0c00c9b38b09b,0x9bebd1f2c2d1f7c]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxHeartbeats 0 in
theorem n37_len4 : 112 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 112) (nx := n37_x4) hs n37_cfg n37_l4 n37_len4 rfl
def n37_d5_0 := decStates n37_I wBank 9 192 [0xd19c4f028219c79,0x14742f35955fa4f,0x14102f3c8785e4f,0x45e6b050205e6d,0xbc9e05008bcd635,0x145e69210bc9e55,0x121505b0e8bc9e0a,0x120ae5b028215079,0x21e65702820ae79,0x1ac856b2d8151853,0x1743c2e2f048027d,0x1781408171f0102e,0xb8bc0117178182e,0x485c6e118b8bc4a,0x145c79090b8bc0a,0x2445c5b248b8ba0a,0x1e4b0482ddb05c5b,0x1e010482e8141048,0x1e418482d8141048,0xfc0aaa2d8280a48,0x155879042b0baaa,0x2074792c0e8b60a,0x30745b040e8ba05,0x48744f02848746b,0x147479050147469,0x160f20504160f20a,0x3f89e0a2c1741405,0x14101e3cbf87e32,0x1083c5d028043c79,0x16c241e278d43c5b,0x78f2340f13ce41e,0x78b2050f1741405,0x5b43c5b478789e05,0xfc3a1e2f2b43c5b,0x20f20506020f2f4,0x20bacf041740a01,0x20ba0529820f255,0x108105d25020ba53,0x1446083cb40105d,0x1424083c8d4105b,0xc8104f05048106d,0x1c8105b02ab81079,0xd0106d028d01079,0x1a41079340209e0a,0x14107934820ba05,0x20f24102820f36e,0x1e51e05041e40405,0x1a80a083c8cc0a08,0x344105d47828106d,0x16d26082e924105d,0x209ed20416ede08,0x2401057338209ea9,0x28107c208141078,0x17494542ebdc7e1d,0x1b40a122a1e43654,0x1640a542e8282454,0x3e07e0a2a1740a54,0x32876016516df23f,0x1740a8d2c86d1a5d,0x1fc185bb80fc148d,0x74185e050141879,0x16dfe012d9f8024f,0x1ac2435009acca01,0x2b42401358142401,0x13ce4012d8c8024f,0x16c1405009e46801,0x4b67300964e601,0x16e25b0e804bc66,0x3fc767e17848fc4f,0x16c247f278d4fe5b,0x1549eab2a96c0a7f,0x5c8aa5b091549e4a,0x14cf2cb1f815965b,0x14cb6412996c1405,0x16d983f02b30b66a,0x16ee63f328ec8465,0x149479558ec36ab,0x400944f24928ba0a,0x6cb7741f874945e,0x124365d1906c9e35,0x13eea1b2db48365b,0x6caf760d95cce1b,0x16eee3f2786cae90,0x108ba122113c6a42,0xfef03f56908b60a,0x165243f192489f79,0x2bc465bbd0fc0ad0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := n37_g5 (decHints n37_P 579 [0xd080f10de1f73f77,0xeb4f1f3c90f9eb01,0xdebdc4c08c49,0x440040b00083f609,0x5ffc21e50055ebfc,0x12f02f2da0f1c00,0x59b322d93f3b0f1c,0x14e0c0fec667c656,0x332f9e0f22f20d0f,0x15f23df0f3200ffd,0x3a3f1a3f03d020b0,0x162161c3f1bb3f10,0x6036f42f35b1c666,0x52f35f1025f02060,0x10e3f26d3f0362f0,0x44220072f68bf3f0,0x30002345f60662f6,0x92f05c01b04f82f6,0xf9c1b0b8b062f14f,0xac24f11f05d24d01,0x2ac21f6ac10f2bb,0xcb04d8b2ac320fbb,0xac333bc0b6d336d9,0xf73f077ebbb94d77,0x210fbc8b1bc8b101,0x2fa2f2332d16d20f,0x6331f9cc2f11f27b,0x629c207d341f434f,0xf4d9cb2f2bbb2b9c,0x35f08d25f44f0004,0x1f0641f32662631b,0x2751f9b4d2f3c90,0x3c04ec4654f1b61f,0xfa2f1082f103c3c2,0x8d71f6662241f6f1,0xa332233bb222a0f6,0x393f2f3f64faa97a,0xd1ad11130f1309d1,0x17b6619d7b12e2a,0x381fe2f05c031f0f,0xf2001ac6038c081f,0x1f8b203026c3bbf2,0x6bc165d927cb55f1,0xe5bd66bc004bd0f6,0x24f550006c4b06c1,0x65d21f210f0f2f16,0x505504c65f00021b,0x22329d1251005111,0x9d0103f29d174f10,0xb3f5b23f03f0413f,0x7c5b52f75f41f84f,0xf3272f66440f1b20,0x11ad11ac30f36885,0xad1131f11cbad19c,0x1f0dcd77ad131f11,0xd1f7d010d2cd22fe,0x3110fcb2030f3111,0x335c394ffd021d0f,0x1ab6615cab122]) (by decide +kernel)
def n37_d5_1 := decStates n37_I wBank 9 74 [0x104465b050144679,0x16c3a232f19c464b,0x486a5b808eda701,0x13c14352dabc6a5b,0x48dad30913ef612,0x1e41405091a41405,0xcc0a12358280a12,0x24c244f35014246b,0x74141237074244f,0x16c0b022d874245e,0x3d8b6057d16c0af5,0x14644b02abcb605,0x174143227814645b,0x1c8760a3916c14ae,0xd0b2051a176f83f,0x14d04b198d09e05,0x1a07e6817814d05b,0x1a4f3031f816065b,0x238b6413496c1405,0x1e51c3b24a38b249,0x10414053cdf41405,0x280a690e8280a79,0x1240a5968814b26a,0x16e08052da4c0a59,0x1496c90296d9a05,0x2400a533381496a9,0x1643a052e93c0a53,0x244145b640ec3a05,0x4107e911d904145d,0xfd9a3fbf0fccc3b,0xddf83f01104b6c9,0x4f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_1 : LevelN true n37_T 5 n37_d5_1 := n37_g5 (decHints n37_P 387 [0x11001b3a1f9d91f2,0x1103a1f1e0510015,0x2000f21fcb005115,0xf44bb2229661e020,0x21ea04bbb3da4fb1,0xf4b64fb4f4c033f7,0x33fa4fb1f1db4fc0,0xdd1b212fa0f2a0f2,0xfb2f12d212d2102f,0xf5c43f1143f00194,0xbe0f20fe2f2fd1e2,0xf228b31ad11ad11c,0x1faa74daa0011f51,0xf04f151f1daad3f6,0xc43f1143f8b8b1c1,0x18b43f18b1192f25,0x305f8d0638b125b6,0x5595f055003c10,0x63000511015003c1,0xa4f6dcd053f36620,0xd10440401060dd02,0x3301e2516015222,0xb4f70b225580f055,0x3f02206221e3b330,0x82f1c3f10244f5,0x2f142f11e0510015,0x1fcc1e051001500a,0x34f1184f001e500f,0x113f2c1175f17b11,0xd714f23f2381fa1f,0x65dfc33fb1f3b3b6,0x90f62fc220b1e3b6,0x83f0656563003,0x148f48f10032f102,0x3363dcf2fc2f6311,0x1058f6655f58f66,0xf0c1e1d1f7d191f0,0x1d1f1d1]) (by decide +kernel)
def n37_d5 : List (List Nat) := (n37_d5_0 ++ n37_d5_1)
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := (LevelN_append n37_l5_0 n37_l5_1)
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 266 = n37_d5.length := by decide +kernel
def n37_d6_0 := decStates n37_I wBank 9 130 [0x17c36fd2f8219c5f,0xbcbe011793c102f,0x285e4f028bcb61b,0x17c250527815505b,0x15cb61b2b97c1057,0x4fa5b0295cb623,0xfc142e2f848fa5b,0x17c903f02920b62e,0x14745b560fc14ac,0x160b6082c17c743f,0x17c101e2f9607e05,0x787e0a0f17c021e,0x17402082f830105f,0x20be230417c3608,0xd0105f57020be12,0x1740a082c814105d,0x20be020417c1408,0x48a85f19820be8f,0x42a5f468fca83f,0x30be010617c2a3f,0x48185f11830b61b,0x16c640c2f8c8184f,0x30b60a0617c0a0c,0x4a0c5f338309e02,0x4be1b0097e0c3f,0xd4025f11804be42,0x17c2401278d4025b,0x4b6050097c2401,0x2b4025b05004be05,0x33cbe7f1f88cfe5f,0xfc36552fb3c7e1b,0x14a65b0d94cbe55,0x128be1b2517ca63f,0x17c943f05128be12,0x6cbe120d97c461b,0xcc365f8006cbe02,0x4a0e5f680fc843f,0x8cb6121197e0e3f,0xec6a3f0508cbe05,0x14245b02848be35,0x13c14122f828244f,0xfefe3f810fc6612,0xc87e3217abc7ed3,0x14d25b1a0fd5c3f,0x14ba691f828d25f,0x1040a5b05014b20a,0x16c66052d8080a5b,0x3447e1d0517cd405,0xfd263f248f4923f,0x19c5ed21d8747e41,0x12037]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := levelStep_fast (nl := 266) (nx := n37_x5) (decHints n37_P 2811 [0xb46f99ebfc091f77,0x40f29dc04abf9bf5,0x9b0c02c4a3f83f1b,0x2c5e050f078f68f0,0x5507c1e5ec1e0f0f,0xf88f5b46f2922050,0xbf600902bc0f0498,0xf2b02220056f100b,0xb0b04400b8f504a8,0xc0550007c00550c2,0x90500000f02b52b1,0xd4400400022200b0,0x2b551e0559b2b2c3,0xcbf05052b0000f0,0x405466f1010dbf,0x106001500e0f1fd1,0xa0090076febf7005,0x6f0a0a9994422000,0xf042f1313f2e1f08,0xf0006b103196f0fb,0x15111e3051000c8,0x200e8f0d8f051010,0x5466f10222001022,0x153342f1c3f13340,0x1cf0cf0300510600,0x472270b077700303,0x377000b0f9b0f477,0xaa492292e0a90030,0x99a9b0f0007b0f4,0x2fd2f022cf0020ba,0x22b09d2f4dacd3f6,0x1bc33324f10001f2,0x2b200b28cccc83cf,0xccc95f14f2bf3f2b,0x160ecc0e2b80fbbc,0x4663f43362226366,0x62d6666d664cf006,0xf63f6fd663f6669c,0x3362336226316612,0x65cf0068663f8226,0x63f1e631f66641f6,0x82f01203c3f663f6,0x580102207cf16cf1,0x5101013c1233281,0x330009cf68cf6001,0x2f6164645f432262,0x45f6001c32ff1f6a,0x667d02f645f60606,0x33023223bcf6acf6,0xf034f6068658226,0x1e0500656060c2f9,0x8d11ba4f55fd0f63,0x1141ab4a6f1e166,0x66d61ecfdcf10ccf,0xb1a2f11ab1b1b8d1,0x1ab81b11166144fa,0x1b01dffcf1000118,0xb111b11dab11b11b,0xd22fb4f1bcd0b0b1,0x6fea0df0b6f293f5,0x99d6c81f74f30f7c,0xf62f0d9301df0d6f,0x33b3f1730f0b0d65,0x5d8778401df111f3,0x21b3e74c8c72c6c9,0x3fa1f15fd0f21323,0xf1bcd2c6f020b270,0x3fbd22442e252f94,0x2bd3164423fcb44e,0x5cc1f2cb06c2b10f,0xbfc5d021f2bd1b13,0xd3331b22f2fb1f2c,0xc4421f331b31b8db,0x1b10f641f6bdf8f8,0xe434fdd442203f1b,0x8d2221b42f1b61f1,0x93f3e472f31b3e2f,0x72f09fb1feb73f4c,0xf1e48d9c2d84f51f,0x33f3e452f0c54fc1,0xf221e4f1fe0f92f,0x53f4419f1dcb0004,0xd3ff3f85fcbf2f00,0x11e422443cdd9b5c,0x9022f61f2dd31100,0x41b36f240f53f73f,0xf54f20b2729f025f,0x5fc4f920f96c2291,0xaa81331920f9220a,0xe6fc5f99b5f92278,0x113223aa9d4fa999,0xf87b181b221b21b1,0xf1b111b1e5f100d5,0x11b1f6f7b11b1bf5,0x21001007f6b0311b,0x14b0181586b0112,0xf61307f030301051,0x7f11332333149f39,0x17f11331027f0111,0xb314b0017f106f11,0x4b0151ed4e12e04,0x1001014bed1114b1,0x221e122211334b13,0x59f01141ab4a6f11,0xf1631f6179f69f10,0x6fab190f11ab3303,0x21d37f1a21df111,0x3316f3195f47f89f,0x111e01511e011,0x7f02e10033105101,0x10100014b0151512,0x4b014b031e010005,0x81580112210330,0xe0105101014b0133,0xa9f730f299f5b0b1,0x13130067f57fb9f,0x6b5b9f1181f0031e,0xbc9f67f87f77f56b,0x976b6b0ec077f6b6,0xf04b097f57f6c002,0xb0fe4f0050f50f77,0x66100087f001e50f,0xdf10b00133128c1,0xa7f167f6921df63b,0x4f4774722724c79d,0xe7007c0e4f52f79e,0x9f0d6f292277b7f2,0x74f00b7f80fb6f9d,0x97f1e56b06ba9f66,0xf01b0df00097f4b0,0x6f1305055002b0d,0xdf22d5f370b3101,0x85586b0e9f33009c,0x550f9f0c7f06f001,0x23325b1e3f31e050,0xf00181ab8111221b,0xab1115b1e3f14e0d,0xfac0df5b0b5b115b,0x7227270b2dc26f23,0xf1cb0df333fb0df1,0x23f7926f8778bc0d,0xdfe5f635e7c0fd7f,0x5f1e16615bbd49d0,0x14411121df7b14f,0x72f11660af0c0df0,0x12af7b111af17b11,0xf21df7b18111b166,0xbbd11c0df0018811,0xf2b015b15b7b1e15,0xd7fbb226f3afcbb5,0xfd2f4af7d4f720f9,0x81331920f2bd2f5a,0xaaa999cb9726f8aa,0xf02029e5f2132321,0x3af131001b5f2d7,0xdf730f20b720b77,0x77813305f3a7f17c,0xe7f0f57fcd772298,0x111b12332777d6f1,0x10037f8ab1812212,0xb111a6f115b1d0f1,0x4b10c7f035b115ba,0x1001815801122100,0xc7f03032e0105101,0x221e122211334b13,0x9f001417b4f5f112,0x17b3310f11666aff,0x1e21df11e7f7b100,0xf1314f7aff6f2d5f,0x81580112213003e7,0x151100110010330,0x11a7f1008af12e01,0x156b16b6b19af1,0x6b6b594f1199fe9f,0x6bad6b156b0087f5,0x216615005100d9f1,0xbf7f0c2f01331c5f,0x4f222991661004b4,0x1f97e4f4aa4e6f9c,0xaafaa90e4f0008fc,0xaa9928f18f9a932f,0x44a5f2296c222900,0x905c96caccafbaf,0xaaa99928ff7f9aa0,0x8f0bbdafd4f27229,0x50f78f06b0df0001,0x500eaf55008f0,0x8033075f2296f005,0x550e8f1e07339855,0xaa8033092291e050,0xba0a999009972298,0xdf722700076f7700,0x7803303be0df0ae0,0x7702e72272976f87,0x22ad0df2e0c8f007,0x55803036b08afe1f,0xb0050550d8f73398,0x1a1f1149f004b4,0xf111e0df5eded51,0x79f15eded51001a,0x11ed43fed1514b0,0x7f004b30390ed14b,0x558033064f2237f0,0x10089f55069f018,0x111b232350051e05,0xf001817b81b11b22,0xb11b119f7b11b1fa,0x9229c6f29f202911,0xff8f975d8aa81331,0xaa8b8baa99a99909,0xf110bf1b2fd11df1,0xf00664138f42e033,0x31f4f38f16006138,0x4fc21df1f4f1060,0x68158010010dd11,0x2bf1d1bf00105101,0x30f7f16f00e7f8c,0x30f4f60004422303,0x1e01e4224482f330,0xaf44f12f3bf2af44,0xe44c65f4d5bf4bf5,0xfb7f00f0028f18f1,0x4f3e43003411dff4,0x223e47d02f06bf0f,0x4f651f2e60af3e42,0x262360bf71f3e618,0x1f6463bf71f62363,0xf117bf600c11df47,0x5200202133100161,0x4005121e02160001,0x8f3b3b54f0b33410,0x13b3b0b0070000,0xb28bf00b0b03b0b6,0x61af003b40420b20,0xf00cf0df0aaf92f6,0x5606000656005b0d,0x420232303006bf06,0xd4af0035f054040,0xf024bf022bcaf85f,0x1000113f1e1f1196,0x123328518022020,0xb29001000510066f,0xdf0040f2b2b46f22,0x85580330356f0111,0xb52e0a8f02b20b02,0xf2bdc0df52e02b52,0xdf2e01e51e040f01,0x6e055e03e51e0211,0xb00eaf91f0b720b2,0x200b283b3b803300,0xb3b0e0b8bf00b,0x3236666af61b663b,0x6322661bf71f6662,0x600b21df871f6823,0xf0d70b0b67bf71f6,0xddafbaf3b3b47f7a,0xf2bf0b20b20bb6f3,0xb3b813313b0e0b5b,0x3b3b203d0b220b83,0xe01e51e083f1188f,0x5e01555151e056f2,0x27f015f1139f8e05,0x51e059f2e01e51e0,0xc98fae057e015551,0xf2e01e51e0a3fccc,0x6e055e03e51e0b8]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 130 = n37_d6.length := by decide +kernel
def n37_d7_0 := decStates n37_I wBank 9 15 [0xecae3f828fc5e3f,0x47e0c1f8207e7d,0xfc243f118fc363f,0x87e0a1f8147605,0x663f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := levelStep_fast (nl := 130) (nx := n37_x6) (decHints n37_P 893 [0xe5f0020221e0db00,0x16f00030331e0f5f,0x881e068f50080,0xe03e51e0dc2b2b2c,0x5552b51e00c001c2,0x59e055e09b02b,0x300020283f00055f,0x1e04e282e4840030,0x2247e21e07c01e4,0xf0003e41e03e42e2,0xf020200036f00015,0x333800050803039a,0x51e300f3c0f11f0f,0x555151e33d31e01e,0xe02e303351e31e01,0x1e24e34332321e31,0xe241e2fd00e0f1e4,0x80fd3f2bc1e21e42,0x2e48485f2d31b31b,0x41f0eb004fbbd2f8,0x1b1b24f2e2bc275f,0x2201fdc3c6d1e44d,0xe212f2246e231f9c,0xe41bc0f1bb2f3e41,0xa4f1212180f13331,0x60f160f60f8137d3,0x47f093f090f185,0x11c2fa3f84f8d44f,0x560f60f52e37d34d,0x151e31d332f0002f,0x3100a0f160fab60f,0x51e364f3360f1e,0xf6c2727bb14f0005,0xd30330d090f34ff2,0x1efb8754f73f65f5,0x1f7781fdb8c4c87,0x4c7fbfb732f0011f,0x7b3f22f01c0008c,0x774f7fb7fb777fd,0x57071e07fb5fb077,0x35b35bcdbd2bc1e2,0xfd0f82e484e3f52f,0x272f23f0fc0b4fc1,0x1e4c2f5b5b5cbc3e,0x247e281f2cb1fa1f,0x45bf0f5b21f3e42e,0xf1f12121cd13331e,0x70f170f70f8137d3,0x5c03fe1f1e0dd185,0xf70f57d3e324f11,0xe351f311f00e2f57,0x61f170f7b70f151,0x5300f2e370f1e310,0x2929c1f10f000500,0xd3030dd33fa2f82f,0x8c4c8a1edb8a30f9,0x2f00e2f6d99a1ffb,0x4c00091f0adbdba0,0x9a9e0f0953f92f8c,0x7c0913f40f9dbadb,0xb004b000db5db0a9,0xfaf6cd1db50db0a4,0x1f39c2e280f135f6,0x2f0092f1e41d2e35,0xc4f182e4841e2322,0x43e2332e2f3f61e0,0x334333431e2a5f22,0xcb1e4333d333d4f3,0x431f2e295f25fe6f,0x232b3f0c86f53f1e,0xe262fecd5f20f3e4,0x94f1e41e2c5f2241,0xc42fc3f06fc9fc1f,0xf0061f12f2e2bba,0x4f9b0013f40f1e4a,0x5f3030c4fb5f2027,0xa5f2e282e484b0f0,0x3e42202e246e2c5f,0xd0b2f1121f3e41e0,0x1e564f2e390f2e0d,0xd4f3200020c4f2e0,0x3031e01555151e3,0x302e354e38050008,0x1e03c0b0bb1f1e03,0xfb3e091f03b1e53b,0x50b3b0b000b86f00,0xbf6f00b00b00b53b,0x35e051e020b0020,0x50800082e0300]) n37_cfg n37_l6 n37_len6 rfl (by decide +kernel)
def n37_d7 : List (List Nat) := n37_d7_0
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := n37_l7_0
def n37_x7 := toC16 n37_d7
set_option maxHeartbeats 0 in
theorem n37_len7 : 15 = n37_d7.length := by decide +kernel
def n37_d8_0 := decStates n37_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_0 : LevelN true n37_T 8 n37_d8_0 := levelStep_fast (nl := 15) (nx := n37_x7) (decHints n37_P 42 [0xf1e80c337c2c22ec,0x200ff0f9bebe0fc0,0x2fc23d28882821c3,0x1e83dc3fd388838]) n37_cfg n37_l7 n37_len7 rfl (by decide +kernel)
def n37_d8 : List (List Nat) := n37_d8_0
theorem n37_l8 : LevelN true n37_T 8 n37_d8 := n37_l8_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 9 := lowSearch n37_B n37_l8 (by decide +kernel)

def n39_T : Nat := 0x2cececa02cececa0
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[2,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n39_B n29_B n29_L (by decide +kernel)
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[3]],[5,7,10,11,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,3,4,6,8,9,12,16,17,20,24,25,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [0x20,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000]
def n39_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x1000000,0x2000000,0x10000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 1 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[0]]
def n39_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n39_d7_0 := decStates n39_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_0 : LevelN true n39_T 7 n39_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 2 [0x1cfe0]) n39_cfg (LevelN_nil true n39_T 6) rfl rfl (by decide +kernel)
def n39_d7 : List (List Nat) := n39_d7_0
theorem n39_l7 : LevelN true n39_T 7 n39_d7 := n39_l7_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 8 := lowSearch n39_B n39_l7 (by decide +kernel)

def n41_T : Nat := 0xf554e005e504e00
def n41_R : List Nat := [0,1,2,3,4,5]
def n41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,1,9),(4,4,20),(5,16,48)]
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := [(0xcccccccccccccccc,9,[3,4,5,0,2],false),(0x5555555555555555,8,[1,4,3,2,5],false),(0xffff0000ffff0000,8,[1,3,5,0,2],false),(0xffffffff00000000,8,[1,4,3,0,2],false),(0x3333000033330000,7,[3,5,0,2],false),(0x5555000055550000,6,[1,5,2,3],false),(0x5050505000000000,4,[1,4,3],false),(0x4040404000000000,3,[3,4],false),(0xff000000,4,[1,0,2],false),(0x33330000,4,[3,2,0],false),(0x33003300,4,[4,0,2],false),(0x5500000055000000,4,[1,2,5],false),(0x4444000044440000,5,[2,3,5],false),(0xf0f00000f0f0000,4,[3,5,1,0],false),(0x33333333,5,[4,3,0,2],false),(0xff0000000000,3,[1,0,2],false),(0x33000000,3,[0,2],false),(0x3333000000000000,3,[2,0,3],true),(0x1100000011000000,3,[2,5],false),(0xcccc000000000000,3,[2,0,3],true),(0x5500550000000000,3,[1,4,2],false),(0xcccccccc00000000,6,[3,4,0,2],false),(0x303000003030000,3,[3,5,0],false),(0xf0f0f0f00000000,4,[3,4,1,0],false),(0x3333333333333333,8,[4,3,5,0,2],false),(0x3300330033003300,6,[4,0,5,2],false),(0x5500550055005500,6,[1,4,2,5],false),(0x5050505050505050,5,[1,4,3,5],false),(0x4444444444444444,7,[3,4,2,5],false),(0x303030303030303,4,[3,5,4,0],false),(0xffff,4,[3,1,0,2],false),(0x5000500050005000,3,[1,4,5],false),(0xff00,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n41_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 36) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 38) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 24) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 24) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 18) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 40) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 24) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 48) n41_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 24) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 50) n41_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 40) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 34) n41_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 12) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n5_B n5_L (by decide +kernel)
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(2,1,2)]),(5,[]),(6,[]),(4,[(2,0,3)]),(4,[(0,0,3)]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(3,[(0,2,4)]),(3,[(2,0,3),(0,2,4)]),(0,[(2,1,2),(0,0,4)]),(15,[]),(3,[(2,1,3)]),(4,[(2,1,2)]),(3,[(2,2,3)]),(4,[(3,2,3)]),(4,[(1,2,3)]),(12,[(0,0,1)]),(4,[(1,2,3),(0,0,4)]),(3,[(1,1,3)]),(0,[(0,1,2)]),(0,[(0,1,2),(2,0,5)]),(0,[(0,1,4),(0,1,2),(2,0,6)]),(16,[]),(3,[(3,1,2)]),(4,[(1,1,2)]),(17,[]),(18,[]),(19,[]),(3,[(0,1,4)]),(0,[(0,1,2),(0,0,5)]),(0,[(0,0,2),(2,1,5),(0,1,2)]),(20,[]),(12,[(0,1,2)]),(0,[(0,1,4),(0,1,2),(0,0,6)]),(3,[(0,1,2)]),(3,[(0,1,2),(1,1,3)]),(3,[(0,1,2),(1,3,5),(1,1,3)]),(3,[(0,1,2),(1,3,5)]),(21,[(0,0,1),(1,2,4)]),(21,[(0,0,1)]),(0,[(0,1,4),(0,1,2)]),(4,[(1,1,3)]),(5,[(3,1,2)]),(0,[(0,1,4),(0,1,2),(2,4,6)]),(4,[(3,1,3)]),(5,[(0,1,2)]),(4,[(3,1,3),(2,0,4)]),(22,[]),(3,[(3,1,4)]),(3,[(3,1,4),(2,2,5)]),(0,[(0,1,4),(0,1,2),(1,4,6)]),(0,[(0,1,4),(0,1,2),(0,5,6)]),(0,[(2,0,4),(0,1,4),(0,1,2)]),(3,[(2,2,4)]),(0,[(0,0,4),(0,1,4),(0,1,2)]),(3,[(0,2,4),(1,1,3)]),(0,[(0,1,4),(0,1,2),(1,5,6)]),(5,[(1,1,2)]),(0,[(0,1,4),(0,1,2),(2,0,5)]),(0,[(3,0,4),(0,1,5),(0,1,2)]),(0,[(0,1,4),(1,0,5),(0,1,2)]),(0,[(0,1,4),(0,1,2),(0,0,5)]),(12,[(0,0,2)]),(4,[(1,1,2),(0,0,4)]),(3,[(1,1,3),(0,2,5)]),(4,[(1,1,2),(3,3,4)]),(4,[(1,1,2),(0,3,4)]),(3,[(1,1,3),(0,4,5)]),(3,[(1,2,3),(1,1,3),(0,4,6)]),(3,[(1,2,3),(1,1,3)]),(0,[(0,1,2),(3,4,5)]),(0,[(2,2,4),(2,1,5),(0,1,2)]),(0,[(0,1,2),(2,4,5)]),(0,[(2,0,4),(0,1,2),(2,4,6)]),(0,[(0,0,4),(0,1,2),(2,4,6)]),(12,[(2,0,2)]),(3,[(2,1,2)]),(4,[(3,1,3),(1,2,4)]),(0,[(0,1,2),(1,4,5)]),(0,[(0,0,4),(0,1,2),(1,4,6)]),(4,[(1,1,3),(3,2,4)]),(3,[(1,1,3),(2,1,3)]),(0,[(0,1,2),(0,4,5)]),(0,[(2,0,4),(0,1,2)]),(0,[(2,0,4),(2,1,5),(0,1,2)]),(0,[(0,1,2),(2,0,4),(1,5,6)]),(0,[(2,0,4),(1,3,5),(0,1,2)]),(0,[(0,0,4),(0,1,2)]),(23,[]),(5,[(2,1,2)]),(3,[(1,2,3),(1,1,3),(0,2,6)]),(24,[]),(25,[]),(0,[(0,0,2),(0,1,2)]),(0,[(0,1,4),(0,0,2),(0,1,2)]),(0,[(0,0,2),(2,4,5),(0,1,2)]),(26,[]),(27,[]),(28,[]),(29,[]),(0,[(2,2,4),(0,1,2)]),(30,[]),(0,[(0,2,4),(0,1,2)]),(31,[]),(0,[(0,1,4),(0,1,2),(2,2,5)]),(21,[]),(21,[(0,0,3)]),(0,[(0,0,2),(0,4,5)]),(0,[(0,0,2)]),(0,[(0,0,2),(2,1,5)]),(0,[(2,2,4),(0,0,2)]),(0,[(0,1,4),(0,0,2)]),(0,[(0,1,4),(2,0,5),(0,0,2)]),(3,[(0,0,2),(2,1,3)]),(3,[(2,2,4),(0,0,2)]),(3,[(3,2,4)]),(0,[(0,0,2),(2,4,5)]),(3,[(2,0,3)]),(3,[(0,0,2)]),(3,[(1,2,3)]),(3,[(1,2,3),(0,4,5)]),(3,[(2,1,2),(2,4,5)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,4,5)]),(0,[(2,2,4)]),(32,[]),(0,[(2,2,4),(2,1,5)]),(0,[(2,2,4),(2,0,5)]),(0,[(0,2,4)]),(0,[(2,1,4)]),(0,[(2,1,4),(0,0,4)]),(0,[(2,1,4),(2,0,5)]),(0,[(0,1,4)]),(0,[(2,0,4),(0,1,4)]),(0,[(3,0,4),(2,2,5)]),(0,[(0,0,4),(0,1,4)]),(0,[(0,0,4),(0,1,4),(2,0,6)]),(0,[(0,1,4),(2,2,5)]),(0,[(0,1,4),(0,2,5)]),(0,[(0,1,4),(2,0,5)]),(12,[(3,0,1)]),(0,[(3,0,4),(0,1,5)]),(0,[(0,1,4),(1,0,5)]),(0,[(0,1,4),(0,0,5)]),(0,[(0,0,4)]),(0,[(2,0,4)]),(0,[(2,0,4),(2,1,5)]),(0,[(2,0,4),(1,3,5)]),(0,[(0,0,4),(2,2,5)]),(0,[(0,0,4),(0,2,5)]),(0,[(0,0,4),(2,1,5)]),(0,[(0,0,4),(0,1,5)]),(3,[(0,0,2),(0,2,4)]),(3,[(2,1,3),(0,2,4)]),(3,[(0,2,4),(1,3,5)]),(3,[(0,0,2),(1,3,5)]),(3,[(2,2,3),(2,1,3)]),(12,[(2,1,2)]),(3,[(2,1,3),(2,0,5)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[9,10,11,14,20,22,25,26,27,28,30,41,42,43,46,48,50,52,54,56,57,58,59],[0,1,2,3,4,5,6,7,8,12,13,15,16,17,18,19,21,23,24,29,31,32,33,34,35,36,37,38,39,40,44,45,47,49,51,53,55,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t := mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [0x200,0x400,0x800,0x4000,0x100000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x20000000000,0x40000000000,0x80000000000,0x400000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def n41_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x20000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x100000000000,0x200000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 170 170 2199023255551 23 41 2199023255552 0x4000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_P : List (List Nat) := [[7,108,17,107,12,13,11,21,103,110,6,14,2,1,15,3],[16,4,109,9,8,102,10,36,0,37,27,35,114,53,128,56],[43,26,29,19,18,38,22,39,42,25,73,55,52,28,99,76],[23,124,112,77,191,189,172,58,129,170,173,184,182,188,292,288],[345,175,183,185,199,207,286,295,176,203,179,187,289,215,290,276],[126,98,171,174,180,186,196,201,178,279,216,293,92,284,265,266],[294,283,273,296,303,304,343,190,192,194,195,206,177,321,322,151],[243,280,100,239,242,275,297,333,334,48,340,381,24,49,202,181],[198,205,211,86,337,33,74,208,209,210,212,223,229,233,240,247],[259,261,269,278,300,324,66,308,353,417,45,193,197,200,204,309],[248,249,341,305,285,260,310,311,222,307,235,234,302,262,264,281],[282,257,287,291,301,75,347,339,167,59,567,513,362,359,360,382],[420,414,418,423,617,344,250,312,214,221,226,225,227,228,277,231],[306,236,246,270,274,267,299,298,136,331,329,346,320,338,348,313],[315,325,372,402,64,354,355,457,370,384,373,399,456,416,422,419],[65,87,51,255,335,213,217,224,230,232,241,256,244,263,272,254],[271,330,238,332,318,319,237,349,314,316,317]]
def n41_d3_0 := decStates xRoots6 wBank 9 6 [0x804b54c42cb5094,0x68566110c122b30a,0x131029800c182740,0x6041]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n41_P 0 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxHeartbeats 0 in
theorem n41_len3 : 6 = n41_d3.length := by decide +kernel
def n41_d4_0 := decStates xRoots6 wBank 9 38 [0x364100c150c1d508,0x12591b208030a044,0x2138092c8d8e4000,0x8080cef09318ecd,0x4b2d541000022591,0x22c12596a9c80004,0x5645e08564590c56,0x80009010ad023a0,0x1159a4030d008568,0xca5802456690401,0x440218410860940,0x6505004110c20214,0x705f0098a0901060,0xa08030897c02821,0x43c004c40a080220,0x51001850f0014102,0x12c7a6a000084b1e,0x14c192a744a11621,0x2d0100094044b404,0x182502650008a022,0x2024082009589944,0x125901208030d1e,0x2c9a90a04850d400,0x8024b26a42012]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 := levelStep_fast (nl := 6) (nx := n41_x3) (decHints n41_P 33 [0xdbdfd71fed5c5cfc,0xeb77eb7781fbdbdf,0xf00bbbdcb6ebeb66,0x24fed71f524f60]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxHeartbeats 0 in
theorem n41_len4 : 38 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 38) (nx := n41_x4) hs n41_cfg n41_l4 n41_len4 rfl
def n41_d5_0 := decStates xRoots6 wBank 9 48 [0x7543002060c1d50c,0x2063aa180303054,0x300619009d50c1d8,0x7262140310004ea8,0x61a0393112018040,0x19c0302004988500,0x10607c65804303e,0x7c6705002061f20c,0x4160707a8420008,0x500c020707a14000,0x40f32c06040083d0,0x400261103d090189,0xa0d8ce010605865,0x6c6700c123633806,0x3218031b11c10048,0x6048d90c00024443,0x9e3b0246c76000e,0x3380614849ac096a,0x300910ce0180616,0x2c886a80c044432c,0x2222124b2216a002,0x61a0a1dd06000084,0x4308f01824ee6700,0x730380c1586a1843,0x161503a045b00968,0x6402060581d42030,0x736806190081d0a0,0x61a0101d02019180,0xaccb01804566700,0x4d80c042b32c0002,0x1d8ac9b080ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 := n41_g5 (decHints n41_P 84 [0xb3b4edcb3bed3bfc,0x5c71f45c047eb60c,0x5cbd0b45c64734f4,0xdc50b660f81f72fd,0xb3b3b460fd0f5d0f,0x70b0b7700070a70e,0xb6677e0f06060707,0xf70f0f0f3b400ebb,0x91ff0f44]) (by decide +kernel)
def n41_d5_1 := decStates xRoots6 wBank 9 48 [0x48acd6580ac9b,0xc342b358122b2d8,0x640c060202059030,0x220b28200070102,0x120240214000101,0x401b41004a00da00,0x30305430852c012,0x610a018080c18428,0x2004306700c32010,0x41832c28110c1aa1,0x2141401060cb1080,0x48609e018680418,0x1c03c291e1fc2136,0x92a6580c02953,0x41542806024a9960,0x20c034b11c030f81,0x302d062f8040c0b,0x62f804167335802,0x41683080a00105a,0x1894020b39800250,0x20641400250102d0,0x220103208112f80,0xc281100819440a,0x623e1403008190c,0x80c854380c46ac4,0x7044be01394061f0,0x6d60099c032f804c,0x218030c980028600,0x6b804ce01880c001,0x2861e0320133406,0x6110c8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_1 : LevelN true n41_T 5 n41_d5_1 := n41_g5 (decHints n41_P 94 [0xb70f80f10f00ff0f,0xd0a1f2a1f2a1f0be,0xb20f01f54f01f6e,0x3b40adad020fadad,0x7ebbb1e7fc4cb064,0x6767c2f9d0cb77bb,0xb60b6d2f6606feb,0x6ebe2feb5c660b77,0xbeb77eb73b0ceb3b,0xf77709d704fc1e7e,0x9d6c2]) (by decide +kernel)
def n41_d5_2 := decStates xRoots6 wBank 9 48 [0x142806040c8050a,0x6d80099c030f864,0xa0c200214002818,0x4280050601810a00,0x40310044028600c2,0x10028500d280133,0x800c08014280620,0x2670ec060400a14,0xc401f00a14034b8,0x10099c036c804ce0,0x4ce01c3c026700cf,0x504001338071000,0x110098c0910004ce,0x4ce01894026700e,0x70ec280133820140,0x6450099c034c004c,0x4ce01ac8026700,0x661ac40013282009,0x6041e9b4033c004,0x60247a4f0507a4f0,0x221ea3000258f4d,0x21421110f4dc0001,0x1e188f0187c040d,0x769426c06024a196,0x92e6580f0e478,0x60232c06024b9960,0x196036c808cb3a07,0x19e40465800f202,0x424b354062501196,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_2 : LevelN true n41_T 5 n41_d5_2 := n41_g5 (decHints n41_P 100 [0x43b40d2f70eb0704,0x3b643bbbcb3b4777,0x704bb647d2f70bb4,0x7cbcb70cb7cb7cb,0x444eb74466644bb0,0xb776606fe2f640c6,0x40b1ff2fb1ff2f7c,0xbcb0cbbb043d16f0,0xfcb6000bbe0f000b,0x230dfb1]) (by decide +kernel)
def n41_d5_3 := decStates xRoots6 wBank 9 40 [0x252596a001292cd5,0x68965a8008a4b354,0x2424002501089096,0x610119200228084,0x118ce018108c6d62,0x182428114500602,0x28500c4e0202214,0x4012813680009012,0x15899cb004a04da0,0x4030d07c04850001,0x9c046700cb80233,0x6700c34140120c03,0x20090119c0304808,0x4838ce01868f26b0,0x46b00c3498358000,0x1890499c030d2c,0x598249e0810c1267,0x3c3b0493c820493c,0x2430071227806992,0x9111b800048084,0x88bc00264446e04,0x6a000ec090121899,0x38092c9680004964,0x40ec093]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_3 : LevelN true n41_T 5 n41_d5_3 := n41_g5 (decHints n41_P 81 [0xf90f0526fdc90fcb,0xc5c66cb677bbcb26,0xc1f10f4071f564f5,0x34fc1f80fc1f700f,0x20df00070ff40df6,0xf20df4e0f0bb4adf,0x6f0e24f1e7f20df4,0x5c503f5c36f5a0f3,0x24f5c5bd5c55c13f,0x5cfd5c524fd1f5c5,0x24f81fa0f5c55]) (by decide +kernel)
def n41_d5 : List (List Nat) := ((n41_d5_0 ++ n41_d5_1) ++ (n41_d5_2 ++ n41_d5_3))
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := (LevelN_append (LevelN_append n41_l5_0 n41_l5_1) (LevelN_append n41_l5_2 n41_l5_3))
def n41_x5 := toC16 n41_d5
set_option maxHeartbeats 0 in
theorem n41_len5 : 184 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 184) (nx := n41_x5) hs n41_cfg n41_l5 n41_len5 rfl
def n41_d6_0 := decStates xRoots6 wBank 9 48 [0x63aa18000144ccb,0x360003930db01804,0x818988700c0e4c3,0x6d80c024c338060,0x6022619e030213,0xc0f89f01868986f,0xc3e43802061f19c,0x3800011f19c03008,0x7008f8ae018047c6,0x4043e33c00021f19,0x4d15e0000a68cf01,0x686d800049a32c02,0x2c52045a1b62903a,0x8a03ccf14809686,0x50b0002c0e0f44c0,0x1c1e85800020707,0x980e0f42c0002,0x580f32c0607079b6,0x3800010583d0e011,0x20583d0b0082c1e7,0x4cb010181e678000,0x10020f42c040607,0xf3380801079d600,0x22303d0b01804,0x103ccf018101e6d8,0x300038040f42c060,0x1e85800260207a1,0x10c040f32c002501,0x207996030103ccb,0x981e67840]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 := n41_g6 (decHints n41_P 404 [0x41e6770060606000,0x81f43b43b4eb43b4,0xb71f3b4eb4eb4fd4,0x74f0ebebedbd1e43,0x4fcbac40060fd0f0,0xb4ccb43b3b474008,0xcbcbaccb0011f66c,0x523fcb00cb60f13f,0x4f5004c0033f13f0,0xf0fd1fd0f60a8f59,0x691f8a0dfeb4460b,0xb660b766644f6676,0xeb8a0df6ebac3b40,0xb6cbcbeb1b1b91f,0xb64a0666cb1e6766,0xcb43b3bcb3b0c4e,0xb0b76660bcbe1f0,0xb0b66cbd1fcbebcb,0x6676676cbcbeb1b1,0xc6cb5b03b6b6667,0x1bcbf0fcb46f03b,0xbcbac65b65b1b1b0,0x6705b5b1e65b5b6c,0xe7cbcbac007741e0,0xf10f010f041b4b05,0x70f580f074f00070,0x45b005b2e065b05b,0xb0666f310f56f664,0x46647e0ac4b8f5b0,0xf40644742c0744cb,0xb4443b3b47a00300,0xbaccbacb00b0f66c,0xcb0cbcb70f00fcbc,0x5e033f00f0223f40,0xcb5b004c0cb4ac4c,0x5b7cbcbac4075b40,0xcbcb00075b1e75b,0xbacaacb00c8fcb40,0xecbaccbcbac4466c,0x4bbcb5b5b2e0400,0x41b4b]) (by decide +kernel)
def n41_d6_1 := decStates xRoots6 wBank 9 48 [0xe0799e001b83ccf,0x34db000981e65800,0x5800086d36c00073,0x600011b4cf021b4b,0x60584f8006e6d33,0x11619c10008b0cf,0x858678f4584f80c,0x435c20021619e030,0xcf180b0b7000c05,0x1315378000e16,0x4f030d88f04c54be,0x38003623c00091b1,0x7048d8ae000246c6,0x13e032693e008b11,0x4433c538a27c070b,0x10cb00910af00004,0x4374064427c00022,0x49f11110bd000888,0xa1dccf8b8fe008b,0x6e6780c287733c00,0x219e033b91e03001,0x700030dc678004b1,0x4066e23c00133719,0x8561a96042184f,0x3457038025a3b81c,9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_1 : LevelN true n41_T 6 n41_d6_1 := n41_g6 (decHints n41_P 337 [0xa1f00041b0041b4b,0x4b001e677680fa4f,0x6cb01f01b4b00040,0x43b3b660c4667607,0xcb6660b6044600cb,0xb0c06ac7cb56cbeb,0xb2eb45b01fcb0cb3,0x747276fcb43beb1e,0xe49d0b48bf744002,0xd4d2f1b4646640b1,0xb4b5b5b440b45c4a,0x464449d40b6640b4,0x6f64471e4841df74,0xd4ad46664c2f4440,0x666474e2f6472e49,0xe5b4445b5bdc474,0xb44644dc4dc44b4b,0x7616f50dc70bdc65,0x1b1b00454f405b70,0x490f434f4405b65b,0xb0dc40e5b446445b,0xf26f6bdc290f54f0,0xb622b1b722c1f234,0xf020f0bb4feb5c61,0x4b4feb5ce0f636,0x60beb5ceb5c64b1b,0xb0b0086fdc9d0b74,0xdf1beb5c0b0b1e60,0xdc9d0b1e4745b930,0xf25c52225520b004,0xbeb3b03f6b3b3b64,0xb1ba0f0beb43fa13,0x2e7a0f0b0b43feb1]) (by decide +kernel)
def n41_d6_2 := decStates xRoots6 wBank 9 48 [0x5b2d16e0001168cf,0x41b65b8001c5a33c,0x68c99e0300c60ce1,0xad1f83634668001,0x4161503a443f8d,0x1503996060a81ccb,0x44010302c0e83000,0x581d060100416074,0x102c0e81800020,0x50e0c8040c0742c0,0x180e6580c020603,0x6700c000103a1c02,0x1c01039d4030081c,0x201d0b001180e6d8,0x10100e81800040,0x50b00038040742c0,0x80e85984000203,0x658a4040732c0600,0x340203a06030101c,0x3996001b81ccb000,0x7018680e6b0001c0,0xfe031593e001593,0x1641c020b0b1cc2b,0x8010b1ce000102c,0x205903020342c6b8,0x3070102c79800040,0x4ac162cc26040b1e,0x2d858b7018082c67,0x5c0b16e300b16e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_2 : LevelN true n41_T 6 n41_d6_2 := n41_g6 (decHints n41_P 522 [0xb7a0fdbeb1b03b6b,0x40070dbeb0ba03be,0x6000b61e00c4003b,0x7664bb64004c096f,0x4a4f4bb44bb444a0,0xbba4f0ebb474bb47,0x77477cb4474744bb,0x1133171a71747474,0xc4f070b0b0077,0x770777070071e077,0x5b0007077c4f72e0,0xf0df0a1e75e07707,0xb00b0b1e0a005,0xa00c4f07d4f0ebbb,0x70711330b0b61171,0xb00b0b1e0a00a007,0xaa010f0ebbb00070,0xbbb3e00b0b0664e0,0xd4f0e4f700ebbbe,0x7e4f0ebbb7a40a6f,0x775e066066061e06,0xf0ebbb40cb07a66,0x403b053f700aa007,0xb0763f0cb00b000,0x1760f06000ebbb0b,0x74f77ebbb0771a1,0x5b5e05b08b0bbcd6,0xebbb760a00cdbb5b,0xf0cba000bb009bbb,0x64e09bbbebbb66b6,0x60a3e03e76e0770,0xf4f62e0c6f00b,0x2e0ebbb0b0bebbb6,0x7700f4f6062e0606,0x6e03e75e074e01e6,0xebbb1e070000b06a,0xf00052e0ebbb0b0b,0xf4f60505bb559b,0xd8ff1f3b6b00d0f0,0xbf21fabfe8f3b205,0x332b2bad0dfdbabb,0x2b5b00771e0b3377,0xfcdcbf5b608b772b,0x5b775b5b7d6f5b05,0x5b90b7905f75b75b,0x7043b0c075b5b677,0x77dbeb7dbebd6f]) (by decide +kernel)
def n41_d6_3 := decStates xRoots6 wBank 9 48 [0x7058cf13858b7,0x55b81625d061625c,0x4a00de150882c7,0x4b532c12802f80,0xc21c03009b0ce00,0x303060de018040c,0x60ce018000218438,0x5800041832c06010,0x41832c0600010610,0x609f108609f0180,0x1b32c061a0c1bc14,0x3e03008a0ce0000a,0x233c06023d19f8b1,0x97c62d8b700038f,0x2549fc68ee005b,0x238e8e1f8034a93e,0xc78ae288323a7e1,0x2b733840015b9960,0x19a0605854ce0180,0xf8182a669800c15,0xc1532c32060a99f,0x299e1103054cd0c8,0x3020182a658100c1,0xc1533840060a99,0xa9960303054ce07,0xf000382a6700008,0x65c1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_3 : LevelN true n41_T 6 n41_d6_3 := n41_g6 (decHints n41_P 592 [0xb7905f9b003beb7,0x790b795b5b75b679,0xb25cdbeb5b5b75b6,0x77425c09ff8f7420,0x74e068b0600019f2,0x3b4007070001e67,0xb644c06060000c40,0xdbb43b4a40a0664b,0xf7423bed29fdbf04,0x4d4dbb40a043b15,0xc4003b3b0070a0cb,0x73f4c039f060000,0x49fcb0004dbbbb4d,0xaa059f0cb2e0d1f,0xe04dbbbb4d4dbb5e,0xdbb15f5ba01f25f1,0xc0e6f0cb6e04dbb4,0x4dbb15f00f6f1e04,0xf07f1e04dbbbb4d,0x49f69f525f69f0bf,0xf6f760053b07febf,0x774e068b0600069f,0x404070a066001e6,0x64bb644c0a060600,0x4070040520024e06,0x90b791e0553e08bb,0xb056b3b5b5b6775b,0xf17f0523b2035f71,0xb9bb9bbebabfbf83,0x117707115b11b1,0x63e0464044402f04,0xc40c4443b4440064,0x7774fc640064642,0xb0b3b0b1e7a777,0x73b2e7c4f7006e70,0x773b3b773b73b73b,0x73b73b73b4e73b3b,0x3b3b773b3b773b77,0x772c770072e01e7,0xe72c2c7700772c70,0xb73b7770cfeb73b4,0x7773b771e3b1e73,0xb0b3e70b4e70b707,0x7077707001e7000,0xa7770701e73e0777,0x7aa7703f3b02e700,0xcb7a7770012f3e,0x1f3b770077700777,0xb0b5b7729f93f777,0xe70b000b0b08c3e5,0x1e7cd3b001e5b002,0x440400040075ba5b,0x64600040]) (by decide +kernel)
def n41_d6_4 := decStates xRoots6 wBank 9 48 [0x7030ce002e08f,0x24185f000120c378,0x7002588f032588f0,0x40015c99e009011,0x4849f018057267,0x688f0063c9f908fe,0x3064020605a1c3f5,0x40b438a0010302d0,0x3201059dc200081,0x82ce6280041673,0x16872ec020b39936,0x7a0b3782000008,0x335c20000102d0b0,0xcf1282cb7000941,0x358020633cbe0103,0x64343260008190d,0x4001032182030004,0x321ad700818cf019,0x1008190b08864020,0x6030c8040c870103,0x40c83b60020633,0x1004402064340850,0xc67880080103216,0x1e20010319f0f008,0x818cd888040c6,0x40c863740206338f,0x100206438061100,0x700c3e010321c03,0x206338062000819,0x358]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_4 : LevelN true n41_T 6 n41_d6_4 := n41_g6 (decHints n41_P 465 [0x44641e04b4b0004,0xcd3b3bcdcd3b05b0,0x27147276f205b05b,0x7753f0700770700,0x4b4b007701e70007,0x1e70053f707000,0x2f1e71e04b4b0077,0xc4443b4449d74742,0x640b464c01df0040,0xb3e074000471b45c,0x1cf67a07d606644b,0xe6760b0b0660bd4f,0x4f00660b776645f1,0x679f3000a7745f64,0x67633670b0b2b2b0,0x31e0b2b2b6766116,0xb2b0b10b0b331e73,0xbbb00a7cb1107332,0xf56f05a0b0bb407c,0xcf77055f66f2b9b8,0xdf700bba6fbf0df1,0x77427f73b765f5f0,0x65f427f43b44743b,0x3b62e43b73b46464,0x3b737f32f72cf664,0x84f04042fbf0df67,0x7c01df47a04465f,0xb7743cf0775f89f7,0x57f747f775f499f3,0x3e04404496f04007,0x7f44452feb474646,0x64664ebeb71e4643,0x46404004400a0400,0x4452f444746465e0,0x4646432f43cf40c4,0x644cf62e43b7443b,0xebfb66cf0dfdf0df,0xb42f99f2cf457f4,0xf85f00a48dfc789f,0x7fbbfc43b93f0aa9,0x2f044400a772c042,0x444c700a4c4400,0x66644fc]) (by decide +kernel)
def n41_d6_5 := decStates xRoots6 wBank 9 48 [0x10321c1400818ce,0x1c0900818ce01850,0x1018cb1d80c02064,0x465808320633c045,0x404040319e020c81,0x1018cb010100c65,0xc478f0040632c40,0x1018ce1f8188f130,0x25780c3e06378060,0x15e1930004ed2f80,0x7584432013b5ae01,0x6190099c040c804,0x4004af0186402770,0x133c0850009ced,0x1ce0328004ce1014,0x5d84402728113601,0x257840000400a16,0x99e1010804cf588,0x26789402578004a0,0x4c2000099e002280,0x7004ad3d8000267,0x89c0099c780095b,0x6004ea0037402670,0x13ba44012b808b,0x21c0e02004ee2e01,0x2004ce018000801,0x27500c08013b806,0xe020]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_5 : LevelN true n41_T 6 n41_d6_5 := n41_g6 (decHints n41_P 492 [0xe606a0b6662f6676,0xf6ebeb5c06660b71,0xa4eb5c691f66cf0d,0xdf43b6465cf0b04,0x22f447491feb5cdf,0x440b704a0b444644,0x72ccbbb6645c6404,0x40011440404bd4,0x42c44e0644bb1e06,0x4772c42c6641e074,0xb0b6602e60b6064,0x4760044667770b00,0x4060464474e04440,0x604644bb4e04440,0x40066773e0606606,0x64471e0641e0440,0x4470046440444060,0x5f67f660cb4443b6,0xdf79f67f04fc23b1,0x70034201df344201,0x662cf4443b3b477a,0x4f84f32facb0055f,0x4dbfa9fe4f42ffd8,0x45f6644f7711e400,0xb660c4667766075f,0xb60446002cf43b3,0xcf689feb8a0df666,0x7770b0b770b72b65,0x7708bfa3f77b7b0b,0x930dfb0f56f7030f,0xcb4b031f930df66f,0xeb770cf77eb7cbbb,0x744777b7beb777eb,0x47b7b476640c74eb,0x3b44e07a7a764744,0x1b1b062e06663b4,0x6400446400a4062e,0x72b2b117711075b7,0xb4ebfb177115b5b7,0x77a7a700fa3f4cbc,0x66ebfb0b0b3b43b4,0x66083fcbcb72f00,0xbfb3e7400413f41f,0x110b0b77e]) (by decide +kernel)
def n41_d6_6 := decStates xRoots6 wBank 9 48 [0x1f00a1c0327004ce,0x5c030f804ce01800,0x18b4026700c3e013,0x6013b806200099c0,0x4ae2d804ae0716,0x12b8006b0099c5c,0x4026727402571ac,0x143800140099c031,0x6140099c03000500,0x4ae01850027700,0x133806170099c14,0x4ce04804ae00024,0x78ec060133820030,0x4db006449f006409,0x278423d27c00041e,0x55000887a6e00c7a,0x7c220d33422bd069,0x6069bc3f02034cb1,0x4de018081a671753,0x32c22bd2d4061f06,0x1064cb00008a4,0x213f231fc012327c,0x4231b7241fc012,0x88c678108c5d80,0x9313e009293e00,0x1261fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_6 : LevelN true n41_T 6 n41_d6_6 := n41_g6 (decHints n41_P 686 [0x6440c443b4440074,0xc43b006464cb44fc,0xa4cbcb00a4fc8df,0xc8d43bfc3b44c4c0,0xfcbcb8dfcfc8d3b0,0xb0cbcb000abf6672,0x4004cbcb4004bb43,0x40404004bb644004,0xa0012f070007040,0x81fbbbb3cf3b004,0xa06047f085f099f0,0xfbeb3b44f62f0cb0,0x2b2ba0f0b10b2deb,0xa0f772d7fbebfb77,0x5b1e7ebfb772b2b7,0x44644fc041b1b5b,0xb042b2b00a44c660,0x72b2b406600644b,0x7a4747710b77ebbb,0x6440c443b44409d4,0x660b464054f0445c,0xe6b4f6ebeb5c7606,0x3e60a60b6cb677f1,0xa4eb5ceb5ccb43b4,0x20f76664cbcb0b40,0xceb43b5c3b47609d,0x5c0b0bb4f0beb3b0,0x49f40f016f072feb,0x3b406cb0b6660bcb,0xb76cb4004eb5ccb4,0x4f6ebeb5c762b662,0x747466676cb6766b,0x70445c63e49d4,0x7441b441b0b77474,0x4666430f4445c644,0x64742b442b40a40b,0x12f074746664745c,0xb004cbcbbbcb0a00,0xfcb77f000cb0a3f3,0x12f07cb00a60031,0xb004cbcbbbcba0a0,0xcb40f1e0cb0041f3,0xbcb01b20cb60087f,0xf95f7c0fb9f7cb2b,0xbcb220012f7050b3,0x2f0cb000c0fcbcbb,0xbc9f1e06b6b00cb8,0xac95f2e0b9fcbcbb,0x7b7b655bb55bb500,0xb47466bb6bbbb5bb,0x4d9fbbbb4bb6474b,0xb1e1060606106664,0x3e03d9f61166a4fb,0x6000443b6443b044,0xb97f00bb23b097f0,0x95bbbb69bb9bbdbd,0x601b1b006599699,0xb0011446445b5e04,0xb2c42c440065b1b1,0x2205b446445b42c5,0x40033f023f22cb,0x21b72720]) (by decide +kernel)
def n41_d6_7 := decStates xRoots6 wBank 9 48 [0x3093844f51f844ad,0xc042a33e50112d4,0x64f99600070a8cf0,0x48f002f93e65800a,0x219e034a13e004f,0x13808088580c04,0x110b00038040442c,0x8088580026020,0x33d800040442c060,0x86584000020221,0x3ac0602021962901,0x7101011030180808,0x10cf000980867800,0x58001c0433c00370,0x131b8110b1f810a,0x10cb000dc086580,0x58001c043ac000e,0x436c204300011,0x21b63b00010db598,0x30800c086da08520,0x45632c7603021b,0x4b93e00012f8cb00,0x48432c069727c00,0x719e0301138cf000,0x301809bc678001c4,0x4061f0119e826f13,0xf8090b0007c0465,0x6b0187c046580c00,0x61f011]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_7 : LevelN true n41_T 6 n41_d6_7 := n41_g6 (decHints n41_P 466 [0x74666447477cb4bb,0xbdb5bbbb65bb6474,0xb06cf655bb5bb55d,0xb0b40b8beb3b60c3,0x1e46445b40b0b5b5,0xb40b4465b08c5b5b,0x46445b40b0b5b5b0,0x40b4465b445b5b1e,0x6445b40b0b5b5b0b,0x4465b4b4b5b5b1e4,0xf92f7cf023b72f02,0xfb5b00a5f00e9fa2,0xb05f0b8ba8bfbeb,0x5f5bcb8bfbebfb6a,0xb0b5b0b5f0b5f3,0x1e70044e760b70b0,0xe0b0a5f00b0b08c,0xaebfb0b0bebfb1e6,0x5fd6f0bfbf92f004,0x5b60e0b8b011c60b,0x8b8b65b65b1e65b,0x61166773e108b5b,0x5b0b000e0b060676,0xb0b08c004e70b,0xb0bebfb0b0b5b5b,0x10b5f000b0bebfb,0xbc0fa3f8c78c8c5b,0xb5fa2fc0f41fb5f5,0x445b40b5b0b0040b,0x5b4408b1b41b4446,0xb5b0b0040b08c5b,0x8b1b41b4446445b4,0x59f3b6b445b5b400,0xb0be6f3b239f005,0x1e65b5b60b5b0b00,0x60e5b6005b8b1b1b,0x40eb3b00cb00c3b0,0x3e71e0cb00c3b0,0xb0e4c1e00c3b0007,0xcfc8d1e5b4c4c005,0xcb5b1b01b5b1b8df,0xa5bd8f5b00e40df,0xcb48dfc8dfc67f0,0x4cf9f001e4c000cb,0xc8d8dfc8dfc67f4c,0xcbc5f00a4ca8dfcf,0xf0021f92f00e40df,0x5b100097]) (by decide +kernel)
def n41_d6_8 := decStates xRoots6 wBank 9 48 [0x5b0119e0094808cb,0x8cf000c00467800,0x78004e0233c005c0,0x6210119e0035808c,0x8cf08084046780,0x67800280233c0025,0x450119e030a008,0x50088f0185c04678,0x233c00090119f2,0x19e7400008cf3080,0x190c04679ec0002,0x68030119f2b0111e,0x7808cb002fc04659,0x465800400232c006,0xe01216001e00,0x11960012808cb08,0x100011404858008a,0x465802580232c,0x232cf60001196610,0x603004b4cf410a40,0x26c06c023c072d23,0x324f8ec3e4d8403e,0x2808f004b88f01b,0x2633c009d1319e0,0x11e0300098cf3080,0x7927c062623c5226,0xcf24f800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_8 : LevelN true n41_T 6 n41_d6_8 := n41_g6 (decHints n41_P 538 [0x65b5b60b005b0e0b,0xb5b608b5b61b1b1e,0xb008b2d08b02d6b3,0x9f05b06b3b6cf5b5,0xb06b3b45b5b005be,0xc00c3b0c3f005b04,0x4d3f25f90fe20dfd,0x65b04c30df40cd5b,0x5ba7f5b0b4f6b3b4,0xb4f0c3b8cf0c3f00,0x8b07f092fa7fdc0,0x5b5b0b40b00dc070,0xb5b1e46445b40b0b,0x51df40af4465b445,0xb06b3b4c3f0b0b70,0x4b00bb005be3f5,0x1bcb006b3bcbbb04,0xc3bcbbb705b5b0,0xb60b5b0e0b05b44b,0xbcbbb75b5b1e65b5,0x64476e0ac5f000c3,0x475e04008b000444,0x5e04008b00044464,0x5e041e0604446447,0xba41e060444644bb,0xb8f600a4f9cf044b,0xe6930df6cb776c8f,0xcf66065b5b677602,0x76441e67700a4fa,0x44464472e0665b60,0x77006cbcbac40060,0x660607661af6cb66,0x1e67700cbac005b6,0x4e71e05b5b066644,0x4dbb4dbb707070,0xb4d70071e0cb4b1b,0x222050022e04dbbb,0xbbbcb5b5b7e02bb5,0xdf05b05b1e0f1f5,0xa2fbbcbcbbb5e0e4,0x40df0cb0bcf00bbf,0xcb46f523be1f00e,0xb4b601b1b1e6773e,0x41b01b4464475e04,0xbebbb7644b4b4006,0x4b1b0606bb09b9bb,0x80f9bbbebbb67,0x4b4b70003e73e04b,0xbebbb600653f72e0,0xbb6b3b1e0ebbb0b0,0x3f9bf2001b0b6f00,0xc6f0bb23b6]) (by decide +kernel)
def n41_d6_9 := decStates xRoots6 wBank 9 48 [0xf0b8fc8f1fe488f,0x3c000e2d99e001f9,0x74bccf000dc606,0x41c678001d3033c0,0x33c00170719e0010,0x7400038cf218001c,0x3c009d23c013123c,0x7598849f0810c426,0x13e829913e3b1093,0x31293f331fc0133,0x7c539327c202527c,0x4f840284f803284,0x2609f002609f1d85,0x4300114cf4c0fe03,0x7c539527c064527c,0x24f80d644f801644,0x2647f002649f0802,0x4b004d08f004489f,0xdea032c00bf501,0x1cb17a1000098cb0,0x42223772e512f4a,0x1117a0012888dd08,0x445e8008a223744a,0x6d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_9 : LevelN true n41_T 6 n41_d6_9 := n41_g6 (decHints n41_P 290 [0x61e06447443e0,0x674060064473e064,0x61b1b4464475e07,0xb2deb3b644b04b1e,0x4eb3b0072d0b00,0xb0051df004b4eb3b,0x747e20dfdc04eb3,0xbbb71e04eb3b4bb7,0x1b3e76e0acbeb3bc,0xebbb0070004b4b1b,0x1b1b0b1bebbb0b0b,0xb2f776f64ff3f000,0x8f2b71b277651df7,0xcbdc0c8fcbb0f50a,0x7f22707cbc30df5b,0xfb2fa7f5bcb82f7,0x1bcba7fa2fcb82f4,0xdc0cb11f94f0a8f7,0x1f050fcb5b4608c9,0xcb87f2af050fcb73,0x5bb3fb2f30f42b7f,0xfccf71ba8f3afe3f,0xb1b064447643e050,0x44464475e04b4b1,0x464475e064400600,0x6770064400600044,0x2bb8997b0666001e,0xaf230df4af95fb7f,0xbccfdc6b9cfdcf03,0x2fcfacfecf5af2]) (by decide +kernel)
def n41_d6_10 := decStates xRoots6 wBank 9 31 [0x5e019189e6e3bc9d,0x7006c12780600609,0x60189c086f1450a5,0x12812f80009409b,0x4808ce199753c77,0x3e6f00c340233800,0x39bc382e13c030d0,0x65f00c4e4f00c002,0x17c000484cde0189,0x6b00c12143781213,0x135049bc030d050,0x70a4124f4d4125f0,0x49e080249e018249,0x37076030d1bc032e,0x5c04888bc0002444,0xec092f00076049]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_10 : LevelN true n41_T 6 n41_d6_10 := n41_g6 (decHints n41_P 397 [0xb0055447974479eb,0xf23fcbcbaccb227c,0xbbb27201ecb33f74,0xb2253f71e050bbe,0xb7babab1e0ebbb0b,0xf004252bb22bb557,0x7420bbd0df525ca5,0xd0df525c6af641df,0x774303741df2774c,0xc7f762e4e51df644,0x9f6af6644e3f477,0xe6774c3f46444d3f,0x60050df7666eb3b1,0xf6ff9f66f4f600,0x6e8f553b4c3f68cf,0x72270b77ebfbf9f0,0xebfb0b0b022ebfb7,0xb2277050be9f00,0x25c279472b2f2029,0xc20f5536f40341df,0xb1f68cf0055c5555,0xb2f560df655e0f65,0x51df4745c6427472,0x5c52477422554776,0x569fb2f4c3f25c2,0xdf444229d4ad4455,0x641df552d5f52f20,0x2f45522444d3ff8f,0x44e3ff3f4f2fb2fc,0x29d4744054725c52,0x7550fb2f52af0042,0x7f2226b26b555eb6,0x2d2f420b2540af2b,0x224f2ab2ab555eb4,0xdf2d5f4220bdc425,0x2555f51df5c54e51,0x24f422206f425c22,0x4222555061df5c52,0x4225ce2f]) (by decide +kernel)
def n41_d6 : List (List Nat) := (((n41_d6_0 ++ n41_d6_1) ++ (n41_d6_2 ++ (n41_d6_3 ++ n41_d6_4))) ++ ((n41_d6_5 ++ (n41_d6_6 ++ n41_d6_7)) ++ (n41_d6_8 ++ (n41_d6_9 ++ n41_d6_10))))
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := (LevelN_append (LevelN_append (LevelN_append n41_l6_0 n41_l6_1) (LevelN_append n41_l6_2 (LevelN_append n41_l6_3 n41_l6_4))) (LevelN_append (LevelN_append n41_l6_5 (LevelN_append n41_l6_6 n41_l6_7)) (LevelN_append n41_l6_8 (LevelN_append n41_l6_9 n41_l6_10))))
def n41_x6 := toC16 n41_d6
set_option maxHeartbeats 0 in
theorem n41_len6 : 511 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 511) (nx := n41_x6) hs n41_cfg n41_l6 n41_len6 rfl
def n41_d7_0 := decStates xRoots6 wBank 9 48 [0x16119a0105b08ce,0x449f020058467844,0x1338080c189b67c1,0x604008c4cf0082c6,0x10626d89c083137,0x301893e841893e13,0x7c011327c4e3127c,0x3f80c984f800984,0xc7c4f8007c4f93,0x343f801344f8f87f,0x1c1e6f8a5684fa,0x60f2ec0007079b60,0xa01e4f9b01e4f81,0xb0797e000583cdf,0x20f33c0c0f27c,0x10795e000083cef0,0x8c0f37c1a0f27c0,0x203cdb2303cbf00,0x40f33c080f2ec00,0x79d6000103ccb000,0x70004c1e6f800040,0x44a0f2fc0025079b,0x6f8401e4f80c1e4f,0x3693e00099b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_0 : LevelN true n41_T 7 n41_d7_0 := n41_g7 (decHints n41_P 1534 [0xad7f7d7f0b00b0b0,0x7f700b72e03b03b0,0xb1e3b0b3b71ea7d,0x7a007a7a70000b00,0x70b3b3b003ba77a7,0xb6d7007000b3b3b7,0x70c70c75d3b6d3b3,0xe3b6d770b77bb7bb,0x1e73b73b73b73b70,0x3b1e0c0b3b779e3b,0x1df000b00b770b0e,0x7e07a7a700b3e00c,0x70b0b3b0c3b0c0b,0x5b5b1e04b04b072e,0x5b0005b6b5b3b6b0,0x4e00b0b1e05b1b1b,0x1e05b0500052e05b,0x60460000b0b1e05b,0x62e06060a606a04,0xe3b0b3b61b61ba76,0x7a7a70000b000b1,0x3b3b003ba76a67a0,0x2e06000b3b3b660b,0x8b8b5e00c1df000b,0x6b0b4e08b007a7a7,0x62e060b8b8b6b8b,0xe00b2e050005b5b0,0x4b000751e00e0b5,0xb6b3b6b7e051e04b,0x1b1b5b3e08b05665,0x4b04b0005b05005b,0xb3b6b3b6b7e00b00,0xb74e08b0b0b2d0bf,0xb004b04b0071b1,0xb6b3b6b000b05b2e,0xe071b1b77e00b0b3,0x4b5050006b056b1,0x1e53e04b4b00e1b,0x5b3b6b2c5b1e0ed6,0x372df550e5b6b,0xac4b1b1b5b1b4b4b,0xcbaccb2c5b2ccbcb,0xcb005b5b00bd5bcb,0xccb23b3b2b82df2c,0x4cb1e0472df55cb4,0xcb2cd1fcbac007ca,0xccbcb2c60fcb2ccb,0xbcb13ffdd0fcbcba,0xbdbab09000ecb00c,0xb4b572df88999abd,0xb1b94b4b91b4b1b1,0x5b9909bb91e0901,0xb6b3b5cb56b6b555,0xb1b4b50b5cb5b005,0x60b6650b5550b4b1,0x555680f5cb1e510f,0xb3bcb3b0c2eb5556,0xbcb052df00cb23,0x1e0b550b0b557c44,0xa1febcb0b0b5570f,0xb1e0b55cbf0fcb0b,0xdbdbcbdbabab555c,0xb1b1b4b5cb9119ab,0xb1b1b54b4b0b1b4,0x5550b00f60b66555,0xb05b2f1df061e5cb,0xb4b55b55b556b556,0x1f5b5cb5ac4b1b1,0x5b5bad5b5b55b1e5,0xbab2b93f1df2b5b5,0xb1b1b4b5999abdbd,0x9ac1b1b94b4b91b4,0x5995b9595cb20f5b,0x7743b3b40cb2c05b,0x4b4b000f62df66cb,0xb2ccbcbac4ba4cb0,0xc2f9dcbcbaccb2cc,0x5007cbd2f73d7007,0xf556b1f05bbbf400,0x2255b662e055bd77,0x450dfcd0df616f66,0x1e5f2f6554fe2f55,0x9951100088000500,0xbf25b05555e02260,0x4201e22e05522009,0xc290090f40520020,0x4292204b4b51e90c,0xdf5b0b5b09590090,0x6fac260181df5371,0xdf87af33934fe2f2,0x2c0200c1fbb95281,0x21e41e01e53e202c,0x522c422c022022cb,0x4b004436f4e0f55,0xb3b6b02c2c07aa5b,0x9b1df6601f446b3,0xe2c00cb2c5b5b440,0xd2ccba0fcb2c26f0,0x4f2f64f0d84f84f0,0xb001b001b104b400,0x2b01104440dbbc,0x320f046b7b7b6b2b,0xb1b2c1101bab1df3,0xb0d00c1f1e02c041,0x2b22211022e003fb,0x53352227b7b22b00,0x200220024b114b,0xb2c0005b5b040552,0x2c02b99c4f4020c,0x555252525b4f1df2,0xf5b5b8c8c5b55b5b,0xe564f5b5d4f5550d,0x5b55b5b255b255b1,0x998899888995f1df,0x3f5b9550df99198c,0x529995b9095953d0,0xb3b6b05b6f1df05b,0xb4441b1b44b006b5,0x630df00232df5b65,0x2cf4f5b5bbd0dfcd,0x4ac45b5be0fe4f5b,0xcd630df630dfcd5b,0x5b65b00e7fcb5b44,0xb90f40f1fcb04b1f,0x45bcb4a2c5bc4fa5,0xb6ad5b41b41b5b5b,0x1df1fcb442dfabf5,0xf5b0d4ac630dfac4,0xcb434f662c5b2c74,0x30dfac436f4cb21f,0xdfac460d45b0d46,0x65b40d4630df4463,0x6490f45bd8f7475b,0x5b7400661b1b0046,0x4644747744cb4ac4,0xc44466445b74073e,0xb54ad0df20f4f004,0x2cb6c30dfe62df55,0xdf99806f4abf5b5,0x82df2ccb090995c3,0xcb2223b3b20cbcbb,0x7ca4cb1e0d62df55,0xb55cbacaacbcb000,0xaccb22a0fcb2ccbc,0xfcbe4f54fd4fcbcb,0x21e00ecb000ecb21,0x1b221e0e62df5b2,0xf1f5b005bbbcb3e,0xf1e0200e7f05b220,0x3b3b6b25b2c2cb09,0xb62df55cb20026b,0x4b1b1bcb1b4b4b00,0xaccb2ccb2ccbcbac,0xbcbf00e8fd6fcbcb,0xc]) (by decide +kernel)
def n41_d7_1 := decStates xRoots6 wBank 9 48 [0x586f8a7304f9b47f,0x619e0c1617e00060,0x678045857800022,0x40013161be00010b,0x4f80c584f84c585f,0x3f343fe647f080b0,0x4df2dc6c3f8046c5,0x4587f00009be6785,0xe4735f382fe6c7f,0x111ccf0b11cb7000,0x4d27c0e4d2ec000,0x49a578209a5e8a,0x3b08934bd069349f,0x693e832693e04269,0x79d17c664d2bc004,0x4f0fe441fc004427,0x186e2fc00029b19f,0x784cdc5f804dc578,0xcf0b218b7001b88,0x2fc013727c000243,0x345f808b45f858b4,0x71]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_1 : LevelN true n41_T 7 n41_d7_1 := n41_g7 (decHints n41_P 1704 [0xb9abdbdbab2b902b,0xb4bc62df88cb92b2,0x1bcb4b4b01b4b1b1,0xb00005fbbcb3e01b,0xb3b770c4700b600c,0xb444b6677700cb43,0xb77cb2e70b60e0b4,0x3beb5005b2e76670,0x275b7b99119472cb,0x6010f0b66a066760,0x1f6b3b3b666b6b,0xb67660b744664460,0x9f3e629f60b660b0,0xb662b60330466461,0x7b67b6b6b62b00f0,0x361b4461120f6b7b,0x660b0b76441b1b63,0x80f604664676667,0x7606b3b3b666b6b6,0x445bed060ad5b65b,0xb707fa4f020df66,0xf67441e6776dbf0b,0x66466649f1e6220d,0xcb5ebf500cb3beb4,0x25fa511cb7beb472,0xc255050b5550275,0x45022500cb23b555,0x665550b5550b5505,0xdbf5cb552229f60b,0x666555cb56f8fcb6,0x225555b55cb5cb,0x5fcb19f65ac1e55b,0xcb562266649f1e51,0xb0966220dfcb6555,0x94b884b99abdbdba,0x8894b4b985b1b1b,0x2b05b9909791e09,0x84b99abdbdbab2b9,0x94b4b9841b1b94b8,0x2999095920009088,0x1176b7b7b6b2e402,0x300703703307b1df,0xb0b47bcf4777444,0xab44777d7770b777,0x4b884b9119abdbdb,0x640b84b4b74b8447,0x4464647644771e46,0x3e90bf3f794483f4,0x5b90b79fcf69995b,0xb6b05b0b05b5b677,0xb5b6b6b5b5b3b3b5,0xcc65b465b8b8b5b8,0xb5b5b0e0bf7f45b0,0xb5b640df5beb60b0,0x665b5b662e5b1e65,0xedb9ab2b9dc2b5b,0xb4b98894b99abab9,0x49dc8894b4b98494,0x4493f44996969477,0x9abdbdbab2b9dc2b,0xb9841b1b94b884b9,0x95927749dc8894b4,0x244240b2e4229995,0xb4240b41e24552e4,0xb2e465565b0b0b5,0x5b42426525424242,0xc7f055452e4655,0x791e0559e0550555,0x79ecf69995b3e90b,0xb05b5b6775b90b88,0x5b5b3b3b5b6b05b0,0x8b5b8b1b1b5b6b6b,0xb5bd32df65b4008b,0xb0b5b5b0e0bf7f45,0xb061e5b1e65b5b60,0x668800055b66005,0x2905555e02299511,0x9220494b4b99909c,0x7b7bab0959009042,0x3c883c992b902bab,0x98893c3c9846b6b9,0x7022999092000590,0x6b7b7b6b2b002b1e,0x7043371103033004,0x11032e07770071e0,0x227b7b22b002b332,0x220021e44b334b2,0xb7b9dc7b05520020,0xb96d59881e9ab99a,0xbb9dc889929846b6,0x2299952e95927745,0xb9988998db899dc4,0x9595775b9dc99195,0x99839dc35b529990,0x9dc4949295889998,0xf042299959597427,0xb226b226b05b7f1d,0x3f45b2e25b24b504,0x53f2a60df41b41b9,0x245b20552252742,0x46b7b7b6b2b002b,0x34110341b1b40330,0x2e0405b640040003,0x4544500b444004,0x500b402551e45004,0x50b404406052e04,0x5b454565554540,0xf1df054540404005,0x5505226b226b05b8,0xb41b93f45b2e25b2,0x79f4266f2b8f41b1,0x6f45b225b2552252,0xb2b99f1df2b42445,0x1b9588999abdbdba,0xf0df2294b4b9941b,0x949595923d45f49b,0xbdbab2b902b42299,0x74b884b92b2b9abd,0xe08874b4b0871b1b,0x6b040b0070007773,0x2df7446b6b443b44,0x32df04408f5b4025,0xb4464d12df5b40f,0x1e4644740e0b70b4,0x9119461e4664476,0x42b420e2b2755f27,0x176b7b7b6b2b4744,0xb1b41b3401b1b041,0x6640b27224664431,0xf270411746476447,0x93f41e2483f1e4a6,0x2221b21b221e51e4,0xf0ba6f0b222920df,0xe259e265f221e555,0x696660b767e21e53,0xb4b4b771e646f96,0x46b040b06667760b,0x5b447446b6b443b4,0xf5b40042df04408f,0xb40b41b1b400c12d,0x761e4644740e0b70,0x3b6b001e4664b4b,0x1b0020cb20b0006b,0xb0b3e0562df700e,0xb43f9b2b1e0ebbb,0xb6b743feb77c6f9b,0xb742feb43f71b133,0xbeb43f37f8a13be,0xc01df0b0ba9f]) (by decide +kernel)
def n41_d7_2 := decStates xRoots6 wBank 9 48 [0x363f84db65f9687f,0x5a1cee0081a3067b,0x67584402873b4020,0x17e04439760400a1,0x381fc03382bc1d19,0x6c0215039d79f1fe,0x6000300e6d8540e5,0x41607398020b039e,0x39ae020581cf300,0x1f008180e6780016,0x3c0401039d606039,0x20681cdb000040e6,0x40e7a81022073d40,0x39f62a0397e1708,0x77010100e7980808,0x80737c8004039,0x20399e000201cd70,0x4cb070080e7d8000,0x4073ac000203,0x2039e6380101cdb,0x1ccf200980e77868,0x7984000737c00260,0x6290393e030001cd,0x340735c060727,0x5b0701cbb1b81cbb,0x13039]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_2 : LevelN true n41_T 7 n41_d7_2 := n41_g7 (decHints n41_P 1339 [0xbdb43fdbababeb77,0xf1b1b0b330b1babd,0x24b4b211b1b10ba9,0xe0b32f70b0b70b0b,0x2b775f7381b7beb3,0xbdb7dbabab72b0b7,0x1b1b1771b331babd,0x70b770e0b24b4b21,0x1df00961df70403e,0x61e0eb4003b40049,0x489f04008af6000b,0x116463e046404004,0x7b7b17150f0b1333,0x10104f713331e13b,0x7171e10b13b0b770,0xec3b7771e1777077,0x7333773b76b7eb6b,0x7773b747745b1df7,0x73b3b7771e3b773b,0x330b12c1df117177,0x771172e107771710,0x1776e1071880b2e1,0x42bb7d014ba17071,0x3c1df0b7775cf020,0x133131136b7b7b6b,0xb0b1e70b70b74004,0xdbab5b5b770b7770,0xb27718818118abdb,0xb770b770b0b24b4,0xb2b75b2b1e70b777,0x1b1b18118abdbdba,0xb770e0b24b4b2771,0x71e17711e70b7770,0x717003377b0f1711,0x71199f72e100a3f0,0x118877179111717,0x5b4e041f07775e10,0xb7e041f70bd054e0,0x1a12b2b00ebbb0b0,0xb33175e3881e1331,0x185f71eb0b0beb00,0x2b332e0e1f00b03e,0x1e13334e1a1132b3,0x9f10beb0beb02fe3,0xe01e11e039f01e19,0xb1664e1aa1101e11,0xbb1185f74e1330b0,0xa00063f00b0011eb,0xe00b000b0b057e0a,0xb0e2f0ebbbe1f0b7,0x40481df2e063f0,0x3b2e0e61df700aa,0xb96f057f000b0004,0xe0a3f070647f0ebb,0x5260000b0b39f0b6,0x400500020521e020,0x5055055a1df6004,0x70062f605000557e,0x2f072e19b8b161e1,0x5f72e1b0f7111006,0xaa1e03379b9b7118,0x9b6b1e0f61df700,0xb40cb1df08b0006b,0xe1f0bae041f0709,0x9bbb0b9b0096f22f,0x46161e10f2f06000,0xb5e10062f6000101,0xdb1e833113366ebb,0x9591c93e85e38388,0xbb1e833bbcd9bbbb,0x85e383555bb956d5,0xd70df5bb6659593e,0x6698bb1b65886555,0x19140f8879b88bb9,0x5b90119988997e19,0xf8b591191b0011f0,0xb040f505bbcde02d,0x5b005cdbbbe01b8,0x6b09b6b5e011f5b,0x40932df08b00066,0xbb9b9b009b9bbb9e,0x11f40f1e09b9bbb,0xbbb7761a0b1f0660,0xa031f1119bbbe,0x11f40f6669b09b0a,0x6ed0842df87f08b,0x31f09b9b0f30df9b,0xb0c0f6041f70b3f,0xb62f6052f30f063f,0x30df5e9bf30df9b9,0x670e9bf30df9b9bf,0x1e60009af769b6,0x669b9b7ee068b060,0xe06101019b009b9b,0x471611109b600662,0x11331e706e1011,0x2e16161110002f07,0x600118866771e16,0x2e0819b111b00c0f,0x2df01b9b0009b09b,0xbbb7e060452df0e0,0xe09b9b09bbbbb9b9,0x2452df61e016f062,0xac82df005087f0bb,0xf0cb0552df420cb2,0x5bbebbb22f55852d,0x3b5e0bd030f54f0,0xa40070cb00b0004,0xbb0b0b7e0652df70,0x2f70c2f06000eb,0x203b2a000d82df4e,0x2df0b00a4000b000,0xf52e0952df0cb075,0xb0b5096f0b2e0c9,0x52f0b05000ebbb,0xc9f5054e056e0fd0,0xf605050001e51e0,0x881e77e172e11e0c,0x6a4e10082f070011,0x11b0f72e171110b1,0xb001e1880b0bebbb,0xb9e00b057e0b3f00,0xe8f05000ebbb0b0,0x1e082f7]) (by decide +kernel)
def n41_d7_3 := decStates xRoots6 wBank 9 48 [0xc0b17e100001cdb,0x2c2c5b80816163dc,0x7068589f00858af0,0x404040b1e62a0b16,0x678102c5b8102c5f,0x7e0e0b17e0001058,0x627c2e162dc26162,0x16a5d8682c5b8e02,0x67e807f002d49f01,0x23619e00009b0,0x70a7424f80cd84f8,0x1121d60105890e,0x90eb02034486d81,0x5d8e0082436c0404,0x109f42090bb2b090,0x9c91e831213fa21,0x4001837c001827c0,0x46c9f018609f01,0xc2833c020b141dc,0x419e11008a0ed008,0x700004506785c022,0x4ba2827c00021419,0x57944505e80c504f,0x11e8cf009e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_3 : LevelN true n41_T 7 n41_d7_3 := n41_g7 (decHints n41_P 1567 [0x2282df6000200250,0x5003e57e02200,0xb99331b009af0605,0xb43f799918199937,0x2b772b90e2b792fe,0xb90b0b668843feb,0xb0b70b0b667790b,0x72b713311e0b17f7,0x7b6b6b9b2b32f0b7,0x8b71b331b6b7b7b7,0x79b0b1e79b9b4004,0xa2f79b0b717f70b7,0xb2b0b0b2b2002777,0x33427b7b43f7b22e,0xb0b3e676133167d4,0x966686f660b60b60,0x5b94af99cfdb99b7,0x95b5b695b2e97d77,0xb9e6f9390df96197,0x75b975b4e9d9f775,0x98981bfb85b5b59f,0x90df99679b390df9,0x90df988698db89b3,0xda2f5b9c5f9dcf93,0x975b9695b2e986f3,0x6b6b9b042f705b5b,0xb1b9b666b3b9b79b,0x7708b5b1b9b09b01,0xb0b75af9b540df4,0xb779b9b77b6f92f7,0x9f75b7765b65b0e9,0x2b13beb12e79b5b5,0xfe6f9b9b43f710b8,0x38a37beb5af9b6c6,0x90e4b7776c8fc5f6,0x67a4fb70df64b4b7,0xb0b72b4e67996776,0x33427b7b77b0c272,0xb0b74b4b71331777,0x4e73d776670b0b70,0x660e0b6788772b2b,0x9161113e69966677,0x118866775e11b1b,0x6b056b3e023f060,0xe1b0020528b0500,0x501e55e0152df60,0x2b0b72b1e023f605,0x1babdbdb7dbabab7,0x1b1b192b2b9b1b88,0xe67760b0b24b4b21,0xdf00018f700a7002,0xb003b406ba0001c1,0x67e04406060006b6,0x4400044640033f40,0x6b6b003b406b1e06,0xe04060601d004b70,0x41e062e044464475,0x223b22202026490f,0xd42df425252020c2,0x22233f41e05204c2,0x3b3b7e0551e02bb5,0xc70707060000c400,0x770070001e73e0c,0x2b2b150f0b133110,0x17331113b7b7b17,0x1110b13b0b1b1b01,0x1df1174e177701e7,0x77718b103361112c,0x1e101178b1172e10,0x663e106001061336,0x95e1019191114411,0x3611199111b1b799,0x44117705e10713,0xb880408048300307,0x641e011002002995,0x1885b111041b1b11,0x5b1b1b1e1666e109,0x5b88000804830030,0x1e05b645e0402042,0x8800080483003444,0x5b645e09920425b,0x4b01e23e0444909,0x221b21b221e04b00,0x259e20225e022202,0xb06b02207e21e03e,0xdf050006b6b003b3,0xe1b00200aa02e12,0x4dbbbb4d5e0cc70,0xf00741df73f0cb00,0xf420a223b00f8f6c,0x4dbb6afa5f5bb42d,0xcb0841dfcb04dbb,0xc2003b3b02022e,0xf00a400f12df0500,0x8cf1e04c0c42df73,0xda5f0641df73f1e0,0xe0f9f73f04dbbbb4,0x56b5e0f0fe9fcb2,0xb0020528b220006b,0x501e55e0cc600e1,0xc331005500c3f605,0x3111eb7b7b171a11,0x60611bba4f440163,0x4000602e1660673f,0x961df700aa00400a,0x4006060004042e0,0x63e0464040044d3f,0x6b7b4bb7b743b464,0xbbb2e46334746b44,0x644bb44644bb664b,0x404033003332e070,0xa1e040006462e07d,0x6b046b1e018f700a,0x4400e1b00606000,0xd3f4060004b04b1e,0xb1e0644000446400,0x6060001d7d06b046,0x44644bb5e041b1b0,0x33022040064b4b04,0x4402250204223332,0x202444b4b995200,0xf422a422525202e2,0x5204c22aa22d42d,0x9002bb5222d3f41e,0xdfbb27b04b04b559,0x2482df27b7b22e82,0x246b6b25882bb2eb,0x552bbbb455bbbb1e,0x2b100142522bb22,0xb111b6b7b7b6b2b0,0x61e04040463341,0x6b446b0470040064,0xb1b064641b001b00,0xf73f794f4370df41,0x2e464474051df73,0x4466]) (by decide +kernel)
def n41_d7_4 := decStates xRoots6 wBank 9 48 [0x6c5be8c7f071e8bf,0x795a745dad877022,0x4c44f804c457ce87,0x2188eb15188af06,0x622bc04622bc04,0x2bf483f8e0c44f9,0x63a5e946385e805c,0x7095e0400b84ef28,0x7e003e13ee11fc02,0x51fc4e7c2f8007c2,0x2dccfd30ff1e1ff4,0x1533c02b72bc0206,0x1e0105854ee00030,0x53b40c152bc0c152,0x61100854ed8f8042,0x42a7581002153b,0x152ec1c010a9dc04,0x548f000082a67810,0x60a97c000a95e000,0x136b81fc02b82bc1,0xc36d360c2fc78e2,0x2030fb00010]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_4 : LevelN true n41_T 7 n41_d7_4 := n41_g7 (decHints n41_P 1552 [0x42bb701124b2b17,0xdbab2b75b2b94f02,0x99188181b1b8abdb,0x66775b0b0b24b4b2,0x5e3833e80e5b6996,0x5b09095b95b93e8,0x2af5b5b1c5e81e3,0xe19e8de38883881e,0x448375b31e0c7f05,0xb2002995b880448,0x4965b6447740b5b4,0xbdbab2b75b2b4449,0x18818841b1b48abd,0x40b5b40b24b4b299,0xb744494965b64477,0x1df0b5b2b790e2b5,0x36b7b7b6b2b5b73c,0xb400411b1b131b1b,0xb7778b0b1e7998b8,0x2b0b0b2b200278b0,0x1c1331311327b7b2,0xc660b60b0b1e6766,0xc91cdb98b75b6661,0x75b799979991c791,0x1c0b991c5b61998b,0x5b99799979991c79,0x1b1b8b91bdb1b8b7,0x91c70b991c91c449,0x1b8b70b7972e9799,0xb0b8b1b1b8b91bdb,0x8b8b696968b67768,0x11327b7b22b70b2b,0xe0b74b4b77713313,0x2b1e70b7776670,0x1b1b08abdbdbab2b,0x291b1b414b4b1884,0x44005b645e024b4b,0xb7b6b2b002b74a40,0x4133133411036b7,0x41e0640061e0404,0x87b0eebbb6cebb2f,0xbbbb2eb6b6beb7b8,0xc25eebbb4eeb1e92,0xb382df2bb20c20c0,0xeb1e246b6b27b887,0xb22552ebeb455a8f,0xc1df42526a0df22e,0x70b4b1df0ba8bfb4,0xe7b76b2d1df0b1e,0x5b4004770b76b6b7,0x9770b7770b0b775b,0x99abab90edb9ab0b,0x5b90b24b4b95b979,0x3b6b0b0e5b790b77,0x25bcb2005b5b6b5b,0xb5b1e0b5b1b1b5b,0xb9005b5b00ebfb0e,0x1e309fb24b4b229c,0xbab155b5b11e31db,0x1b61134b4b3abdbd,0x11553e124b4b961b,0xb13abdbdbab15b05,0x25b1b1b91135b0e1,0xb1150f5b2e124b4b,0xab2b112b05b110b0,0xb91131b1b3abdbdb,0x773e124b4b25b1b1,0x91df4c43e00e5b11,0x642c4eb4443b4449,0xaf0444b7f4c40064,0x646644c4c744400,0x40e7b46b4d1df040,0x404046334046b6b,0x5b1b05b00640061e,0xb1e0a00e5bb61df0,0x5b05b05ba0005b05,0x5bec3b3bec6e05b0,0x771132f0b7333770,0x33377a7eb3b70e7b,0xb5b76006c71df77,0xaf2e7117110b0b3b,0xbc7799f7112e73,0x3b73b3b7a561dfa0,0x61dfa1e7aaae51df,0xf07ccf3b73b3b7a6,0x7061dff51df0461d,0xa00a00a0aa0aa01e,0x5f3b3b003b3afa07,0x70bafaaf3b3b77d,0x707770710101a3f,0x73e077110770772e,0x72e073b003b771e0,0xb76c3b77b3b1e700,0x73b75b5b47741e73,0xb773b3b77e51df1e,0xb6c3b2e73b7773b3,0x76b6b77eb1dfeb76,0x73b3b7477473373b,0x71e3b77d5f1e73b7,0xfb5c1df7773b3b77,0xf17a4b1df3a3378b,0x33777caf0b7111aa,0x70b75b5b00733773,0x777110b0b77baf1e,0xb773b3b771e1770b,0x7002e72b11aa76c3,0x61df77115b5b7117,0x91e7aa772cf3b775,0x11988998889990b,0x11790b775b1190b9,0xb6ba0e5b28f75b99,0xb006b6b5b5b3b3b5,0xaa007475b65ba5b5,0xb7aa5b5b038f5ba0,0x75bec5b3b3b5b3b5,0xb0075b75b70e5b1e,0x3b3b5ba38fa5b775,0x75b75baa5bec3b5b,0xaa0aa004b04b75b,0xba70aa0a0700a00a,0x73b3b77ec3b5b005,0x5b028f5b7ec0e3b,0x77702e705b05b41f,0xb4b04b05b10e4b10,0x73b003b1e77e074,0x11e905b70071e011,0x1179a97993b11db1,0x4115b5b38f75b15b,0x3371e16b7b7b6b41,0x961df0711143e077,0x1407117711711100,0x8614b4b1abdbdbab,0xe124b4b04b941168,0x10018f04041e1643,0x2e202e21211e212,0x57e11e252e206fe1,0xb9397b9993981b1e,0x12df0550055500b5,0xb0b5b5b28f0e5b7,0xe0b5b0b0b5b05b0,0xfb8c8c7912e0ebfb,9]) (by decide +kernel)
def n41_d7_5 := decStates xRoots6 wBank 9 48 [0x21061be0001030cf,0x5c186f884185f800,0x43e82611061f8000,0x41302030fa138101,0x3f81c0c2f84e0c2f,0x9830de2004c18,0x7c02962bca20c2f0,0x2065c99f201fd2c3,0xf1744f805725780,0x6059dc010302cce,0x2cee010041677004,0x7000020b3385a010,0x20599e000082ce,0x2cdf00008167780,0x7698002063342000,0x32010319e6000818,0x818cf0c8040c778,0x4768440206334a00,0x408010319e110081,0x818cf020040c77,0xc67880020633c5a,0x3806010319c17008,0x206818cf018040c7,0x4320627ca40627c0,0x4fa700c47a200c47,0x10188f02018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_5 : LevelN true n41_T 7 n41_d7_5 := n41_g7 (decHints n41_P 1827 [0x1ba5b06b5b06b00,0x405b05ba0001b1b,0xb5e0b61df5b1e05b,0x5bec3b3bec5b5,0x862df25b025b005b,0x55feb3b0c61df472,0x97b2bd61df271919,0xe7b55f3472025b02,0xcd3bb331e7b99db1,0x5b5b1311e312e3bb,0x5b311e313332b2b,0x1e3133db32b2b333,0x91105b1313332b2b,0xb993b1119db12b2b,0xdf05b2e1912b2b93,0xcd001b1e01b00b61,0xab94e05b00cd3b3b,0xb93e30e7babeb9bb,0xbbbeb9bb9bb9bb93,0xeb3b3beb1e7b9ebe,0x93b93e3a8febbbeb,0xbecec5e3bb9bb9bb,0x5d1df17113becbb3,0x13316b6b70e7b76b,0x771170b171e07337,0x711711100e61df07,0x1abab70edb7ab177,0x124b4b2117889188,0x7771170b771e1711,0xab2b112b00f61df0,0xb91881abab70edb7,0x73e124b4b21171b1,0x71df07771170b7,0xc91df0b4bcf74440,0x1df004eb4443b444,0xdf44daf0b47464c8,0x640b0b71e4644171,0x46bed1df0b474646,0xb1df1146b6b40e7b,0x64476640b72e4640,0x42020201e2024647,0x33040522523e020,0x91f0e0b600671df4,0xb1e3b0b3b646aa76,0x3b3b6ad7f7aaa1e0,0x71df6971df6eb3b6,0xa7a7871df660b667,0x3ba76a67aa7a3af7,0x60b60b3b3b660b2e,0x300f60b363639f0b,0x66006776003b0b44,0x71df116eb3b60e7b,0x766b71df6633366a,0x6771e6d7f070776a,0x3b0b1b1b2e677600,0x110b0b332f70b737,0x3b7b77b4e72b12b7,0x773337766777beb7,0x4485f7117600617f,0x66006113036bba4f,0x600667b07b6064c,0x1ba71002e1000333,0x1e0b1e3b0b3b61b6,0xa7a7610f0e0b6aaa,0x6a77a6a76a67a7a7,0xe3b63b3b660b2e3b,0x6e1f0b60b60b6eb0,0xb0b1b1b2e626f48f,0x776300f60b636003,0xb1e67762b02b6766,0x67767beb63b7b67,0x6363667761c1f160,0x5b6b1e3b6b6b0b5e,0xb00b00b5b5b42f0b,0xea480f0b4000b5b0,0xb3b0beb3baa60603,0xb014f92f0b66eb3,0xb6b34feaf63f0b00,0xb2bb200140040b03,0x71dfa48f0b00fafc,0xb9a0df7614feaf0f,0x40c3b781df0e3b43,0x46464581df4681df,0xb3b73bccf71e473b,0x43b3b43b3b476673,0x3bebeb46eb4eb4eb,0x74eb66ebeb3b663e,0x1df4bb40c3b47b44,0x47473b71e46464aa,0x661e46443b49a0df,0xf1e0466447744774,0xdf84fea1df2cb81d,0x44a2ca72e0404581,0xc02c7061dff51df7,0x81df4443b3b402c2,0x71df2e2c381df668,0x7fa81df84f981df7,0x4aa1dfbbfa1df14,0xb666764440040700,0x6462b1df663b1df0,0xa06670b744766064,0x3b66eb46091f0b66,0xb0b44600881df43b,0x1df66871df60b660,0xb591df3b3b6d76d8,0xf4eb44391df440c3,0xe46464981df4e81d,0x73bd5f74eb73b3b1,0x3b40e3b476673b3b,0x3beb4eb40b3b664e,0xb0c3b4740b660b0e,0xb46b6b44fb1df446,0xb73e46334ca1df4b,0x7746643b46d47473,0xf0046644772e4644,0x4ebfb7c1df0b691d,0xdf0bf881df4191df,0xa7a766d81df0ba81,0xb00e0b7bafaaf7,0x660b0b3b43b42e0b,0x1c48bfb1bf066000,0x1df3da1df1ba1df4,0xdf0400774004071b,0x1110410110444ec1,0x400466e042e04044,0x891df0004040064,0xaf04681dfbbfc1df,0x2b1df171df02c000,0xbc0700461df0704,0xb004971df6e0a0a0,0xdf00bf00bbe81df3,0xcd1df0b400060091,0x4433443433440044,0x40b4bcf474740b74,0x70462e4664070,0x3b40e3b43b4a12f7,0xdfb7f40c3b781df4,0x81df89f4fc1df891,0xb40b6daf4ea1dfb,0xdf747a4aaa3b1df6,0xf74447667aa7a661,0x591df43b43b4aa12,0xb71f43b3b43b3b46,0x791df57f66691df3,0x1df341df81fd91df,0x691f44f6a91dfb9,0xdf0040c4443b4440,0xa7a442b006464fa1,0x3b64412f07070044,0x47744664664773e4,0x111044be1df0404,0xe040040404004110,0x4e040468f00058f3,0x222020206046443b,0x50503e22e02121,0x4005521e02040040,0x2202222c2020068f,0xe01e53e202c2c002,0x522c42c2c22c1e41,0x22442bf4f91df55,0x27e01e23e0be2022,0x42e056e25e022202,0x1e41e03e40407c0,0x550b51e062e411fe,0xb00b050b002e5252,0x46002e52520b60e0,0xa6678f6e5f055064,0xbf745d443b44a88f,0xff91df04bf040003,0xaa0a40aa064642b,0xb3b4a0600a00a0a7,0xb465d43b00475d43,0x78fe5f76674443b3,0x62f060]) (by decide +kernel)
def n41_d7_6 := decStates xRoots6 wBank 9 48 [0x20315e0001018cf,0x7c780627c400627c,0x25780c0c4f0400c4,0x4af28004af0c80,0x11009dba70095e9b,0x4af020a802778b4,0x12bc0889009de2a0,0x4eb010100277a240,0x80133c040400,0x3b0095e0002004ef,0x9c0133d42012be,0x760004af27004af0,0x44c012bc002d0099,0x840267aec0257,0x170099e210095e,0x60048e0800002678,0x402009dcbc0095c9,0x38c0257038025703,0x9dc0300004ce,0xc025700c024700c,0x75e8349f000f49f0,0x42252069bb3c0693,0x29034db021481a6d,0x7a0d27c320d27c04,4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_6 : LevelN true n41_T 7 n41_d7_6 := n41_g7 (decHints n41_P 2032 [0x446b6b443b446ba4,0x42df0441e0c52df7,0x6464fe1df5b401,0x474088f4a0aa7a4a,0x471e45d443b44464,0x6f4e0f404661e0bc,0x11104404466403,0x4400464478e04411,0x240042e0642e040,0x25e02002520203e2,0x5004bf40052252e,0xe202044003bf4005,0x2e25e02002520203,0x5050058f4005225,0x22202044003bf40,0x1e2523e020020252,0xbc04500522004005,0xc2242e259e240400,0x1e52223b3e256e27,0xcbcb8a1df1e488f4,0x10412f1e45e5a5f,0x6b2b002b02c07041,0xf33ba1df046b7b7b,0xf2e0a02c11009a1d,0x1dfbbca1df00a71d,0xb67667443033e0da,0xb6b62b00f0b662b2,0x1ba1df6b7b7b67b6,0x60b0ba4633644461,0x1df6667b71df60b6,0x31310b746646761b,0x2f70b2b72b72b1e7,0x7c71df70b770b0b3,0x6b7b7b77b6b6b70b,0xb1df77400477733a,0xb02b040101047774,0x6b7b7b6b0061e02,0x4040064046334011,0xbb7b4bbbb4473b44,0x6446b46b4bb6647b,0x3444bb4463347444,0xf61b8bfb4c1df70b,0x2b772b72b78b8ba2,0x2d1df70b2b8b0b77,0x6b7b77b6b0b2e72b,0x49b76678b7b6b8b,0x447a4041c4007040,0xb6b006002b02b000,0xa2e040004647b6b7,0xb8bfb5c1dfe5f137,0x78b8b1a2f331b1b8,0xb6778f67111e70b,0x70b2e7caf70b118b,0x3371130e1b378b8b,0x8f5b7a7a78b8b007,0xb08b0b000b0b5b72,0x7c1df6c1df3e0b00,0xb8b8b6b8b6b0b0b,0x1fdb1df400668bfb,0x3764f6b1df066040,0x4420f1c48bfb1bf0,0x6a667147703f1400,0x16112b12b1106d9f,0x13113667b6b7b6b1,0x3718b00011103301,0xf5b12b112b110737,0x8b7b6b7b6b117150,0x44111e01131b1b37,0xc00445b5b1e0a474,0x64a403d1df44c044,0xb446b44ac1df44c6,0x642c4446446b46b3,0x2b02b00404400064,0xd1df402b00042b00,0x7b47b6b0060002b4,0x4633404647b6b46b,0x12b112b12b114000,0x12b4412b11202241,0xb647b6b7b6b11611,0x1b01b0443361b111,0x42e0404041101b,0xc1df4064e04b04b0,0x400446446b06b00e,0xb1401010e1b14040,0x112b12b1119b9b19,0xb11005a1df07772b,0x1171112b5d1df712,0xb7b6b9b6b7b77b6b,0x9b1b1b8b31b31b79,0xb1107773737171e0,0x711150f712b12b12,0x7fb7b6b7b6b1104f,0x3e02e1313775b1df,0x4083f47a4740b744,0xdd1df40b040b474,0xb446d1df40b664a4,0x4446446b46b3b446,0x6446448b1df079f0,0xb742b472b42b3e4,0x6442bed1df40b2b4,0xb6b46b7b47b6b476,0x6446447145f14647,0x4483f474740b7444,0xb66407040b4b04b,0x6446b46b44cd1df4,0x430e1b342e070444,0xa00bc074e043443,0xfd1dfcb048f000a,0xb6b06b1dbbbb1d3e,0xb1df1e04006b1df3,0x2c600bb1df19f8,0xa66aa00a4aa4044,0xd43b0044042e0404,0x10600c1df3b3b465,0x7a2e1a7a72b112b1,0x5e150fce11e0a01e,0xdf11e03b3b77ec3b,0xb7711771e05e12c1,0x6c73b3b73b7771b1,0x2e711a7776c3b7,0x7aa1a17a7a2e7aa7,0xb7a00a2e72b112ba,0x76c3b3b6c2e3b113,0xfa1a1aa3b000e3b7,0x10b0f171caf5c1d,0x37f771d1df0d1df1,0x7a770077d007d32f,0xb332b33a2e3a7a7a,0x5e63e31e3b6a1e62,0x2e31b331b35e61e3,0x47667a7a747a41e6,0x41ba71b44a4a7a7a,0xb43b3b460c43b43b,0x3b40c0c3b40e3b43,0x66c1df3b0c43b3b4,0xd1dfcbac1df422f6,0xbbc1df33f4a0fcbf,0x60b66d1df46afcbc,0x7d1df8d1df0b429f,0x1b0074aaa610fcb6,0xc443b4446447741b,0x447740cb03e43b40,0x74a4400466466466,0xc5e3b0c2e3bdea47,0xf96f0b0b7c1df3b0,0x41df60f0e1dfcc1d,0x7a40b70f0b9d1df6,0xb002b447667a0074,0xc43b004a4a0a0a42,0xb0c43b3b43b3b460,0x1bf3b43b03b03b43,0x1df00cb0dc1df060,0xdfd3f012f012f0ec,0x4600fcb6bd1dfad1,0x40b412f00b0cd1df,0x6b3b06b00a4a0a0a,0xb00220050faf0220,0xb001b1b01bbc7025,0xb0f71df2e06e1dfb,0xbbb50df1e05e1dfc,0xf2e03e1dfb50dfbb,0x3e013130015f4e1d,0x3227b7b22b002b05,0x1df555e064460023,0x121242650600557e,0x7b22b002b1e042e0,0x643e06336211227b,0x2bb222bb2bb20006,0x553e27bbbbb7b422,0xbb1e47e1df5bb333,0x11445552bb4bbbb2,0x233320005520200,0x116611553e060033,0x2110068f40420200,0x644bb5e040602024,0x2020212220121166,0x227b7b22b002b022,0x521e020011053352,0x2020213230130405,0x227b7b22b002b022,0x5521e0201e403302,0x40]) (by decide +kernel)
def n41_d7_7 := decStates xRoots6 wBank 9 48 [0x2a069be3c08834dd,0x101a6f8a81a4f810,0x536c0404069b6020,0x4cf508349f1e0101,0xf0040d36c000206,0xf9f0349f130349f,0x693c3f0693e3f069,0x20d279860d2790a0,0x1fd7a3f80c1a4f17,0x8522ec22522f678,0x7800a44f808a45d8,0x67a3f8647f000649,0x4f8011047811104f,0x18bf001189f02270,0x4fc947f230fe002,0x1824fa6c7f0031,0x3a4f810645dea07f,0xa14bd022f0bb003,0x6004293e174293e1,0x3fc887fd50ffa91f,0xf0225eeac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_7 : LevelN true n41_T 7 n41_d7_7 := n41_g7 (decHints n41_P 1785 [0xb4252bb2bb1e2bb2,0xb4bb7bbb7bbbbb2b,0xb533544552252e2b,0xf645fb2e48e1df4b,0xb1e60202761c686,0x7b20b60b2b0b2b0b,0x67d1e67b2eb27bfb,0x1c434365fbe5f61c,0x78f661e0761186f3,0xb0b60b0b110b0b66,0xc446113434366ebf,0x22521011d9f3361,0x61115555e1050510,0x210119e1df61336,0x12b12b1106000102,0x113113667b27b211,0x6b406b0066116336,0xf000242df3e04004,0x1b01ba400404ee1d,0x6443b00be1df45e0,0x14010610e4b10444,0x58f4004100224210,0x116614644bb5e100,0x6002020110441e16,0x112b12b11005a1df,0x667b2eb27bbb7b21,0x6116336113131eb6,0x2b1e105000303106,0x13557b27b21112b1,0x101644611161113,0x71df2e03bf03e11e,0xf4bbbb406fe11e06,0xbbbb468e1df4bb3c,0xf667d1e19e1df2e1,0x400202421110d9,0xe12b12b112e03bf4,0x4647b2427bbb7b22,0x61163362e161e11e,0xe11e22b112b11644,0x1e252e202fe16e22,0xb1e21212e21e55e1,0xe257e2116e22b112,0x5e01010101010101,0x332b3322e35e21e5,0xdf1e35e23e35e22b,0x1e45e30404070ae1,0xb222b22247e257e2,0x52223b3e256e27c2,0x1df0440be1df4050,0xb0004445e50cb0ce,0x889abdbdbab2b002,0x34b4b361b1b6999,0x69959de1df597e,0xab2b002b05005b50,0xb88691b1b9abdbdb,0x43e024b04b224995,0xbb7b1e04009905b6,0x98881e9ab99ab7b9,0x297b46b6b9de1df5,0xbbb49bb9bb7b7b99,0x422999495999592b,0x115b998899888990,0x5b911591e0909099,0x6990e1b911052999,0x91e090909191b1b9,0x1df0429991169699,0x6b226b04b4b000ee,0x1b0002e202505022,0x22520020002041b0,0x200ee1df40211205,0x5226b226b05b2c00,0xb1b41b0002e2021e,0x22c422c5b2c22c41,0xe1df45b220255225,0xbdbab2b902b0244f,0x901b1b9588999abd,0x200090902294b4b9,0x902b022999090959,0x88999abdbdbab2b,0x3394b4b9341b1b9,0x9990909592000909,0x63b23b27e057e022,0x60500644600056,0x227e01e204b04b0,0x25e022201e21b21b,0x5e21e03e25be202,0x43b456e00c1df6ae,0x60064460006663b,0x2c5b5b2c2c5b5b06,0xb6b0e2ccbb82dfcb,0x550f1df20026b3b3,0x222ccb002371df,0xf850df71b1b2c1b0,0xf4f1df850df84f84,0xcb002c6f1df0077,0xbb24b4b21b02012b,0xb1e09900990850df,0x1df92b2b9abdbdba,0xb0201b1b07af881f,0xdfbb850df222c4b4,0x99009902c0005f1,0x92b2b9abdbdbab1e,0x4b4b0371b1b70880,0x1df000dcbbdc33dc,0xb2e06b03b6bae07f,0xdf700e1b0020cb25,0x2b3e0ebbb0b0b071,0xb770b0b70e0b2b7,0x89abdbdb7dbabab7,0x24b4b211b1b19998,0x60dfeb0003e79977,0x82dfc82df00b2e01,0x52e06b03b6b1e0d,0xf700e1b0020cb25b,0xb1e0ebbb0b0bf61d,0xb70b770b770b0b70,0x9889abdbdb7dbaba,0xb4b211b1b192b2b7,0x918815b7e11e724,0x500202205b11771,0x6b1c1df400022202,0x5052e06b6b223b20,0x400e1b002227c202,0x102520002225218f,0x112c1df5b2e15b2e,0xb109111881115b1,0x82df2bb2205b110b,0x222bb2bb4bbbb22e,0x8857bbb77bab22ab,0x920e7bbb246b6b45,0x20224252bb252,0x4088233304b4b002,0x2000202242020252,0x5004b4b06b226b00,0xe1b00222a20250,0x2520002225218f4,0xbdbab22202002022,0x1b1588594b4b9abd,0x20252920e2b0211b,0x5b0b0b72b5b2b020,0xb1b3abdbdbab0b77,0x24b4b29911b1b131,0xb0b5b70e5b79977,0xb0b3c1df5b0b5b5b,0x5b1b35babdbdbab0,0xb5b5b11b1b131b1b,0xb0b24b4b295b0e2,0x20220e5b0b5b5b,0x4b3abdbdbab22202,0x241b1b414b4b134b,0xb02020252920e2b0,0xbb4bb7b77bbbbb2b,0x45522522ab2ab2bb,0xdf4bb58852bb2224,0x7b7b246b6b46baf1,0x42527b9bb2]) (by decide +kernel)
def n41_d7_8 := decStates xRoots6 wBank 9 48 [0x300896a1318044f5,0x6d44112f586112f4,0x10a8cf09810547,0x44e2a2fcb82a2fc0,0x4f84c545f838545f,0x7cbb388a8b71c0a8,0x27deb07f4f8fe564,0x19e274497e130222,0x13808087d8000404,0x4043ec1c02021f6,0x21d60001010cb098,0x31c008086d800040,0x44c042fce202021e,0x5f970085fb90085f,0x7e0013810df9f810,0x437c1c042fc6e042,0x60300010df0004c0,0x86f9ec000437,0x30213e290213e10,0x720435c06042fc,0x31b810fb1e010bb0,0x41c042ec6e042ec2,0x9810fb0004c086d,0x436d44042ec00,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_8 : LevelN true n41_T 7 n41_d7_8 := n41_g7 (decHints n41_P 1116 [0xb7b7b1e3bb3bb2e3,0xb0b2d83e32debbbe,0xeb08fe3bb2d2ebb0,0xfbebdb1ceb2debbb,0xebbbebeb0b0bebdb,0xd2ebb0b0b2d1e32d,0xbbbbbf1df1c0b0b2,0xbb0b2dbb0b2d2d1c,0x2ab222bb2bb41e92,0x2bb7b97b922522ab,0x6b458858cf1df5bb,0xbb42220e7bbb246b,0xab522774bb7b77b2,0x6b485851e2552ab2,0xf0bebfb42892846b,0x22df08b840df0bc5,0xf0b5b5bef1df5b0d,0xb6b3b5b8b6b7df1d,0xb8b778b8b5b8b6b8,0x8b8b40749b5b61e5,0x5b778b5b75b5b65b,0x4af2b9fbebfb7799,0x78bdcfaebfb78b1c,0xdf8b91c39fbeb3b7,0x70b2b0e0beb7bef1,0x6670b72b72b692df,0x66777b0c727b77b2,0x90b90b7774b4b2e7,0xf3f699969996775b,0xb390b5b5b69595b9,0xdf99847740b9930,0x698881e969989857,0x499496929094946f,0xb0b2b90b44ff1df4,0xdb9dbab47740b992,0xe4b1e969dbab9ab,0x4946924b4b9499b9,0x92b0b2b90b4408f4,0x9dbabdbab27740b9,0x941b1b954b4b9995,0xdc4229945924b4b,0x22df08b5bf20008c,0x2df5b5b012df5b0e,0x6be5f302df5b0b60,0xf5bf3e8b5b8b6b8b,0xe5b1b1b8b8b5b,0xb5b8b8b45bb32df4,0xb11f40f05b6009c5,0x8b8311365b902df5,0xa9fbebfb79402df7,0xb502df18b1e6f0b9,0xb602df1c5f0b3ebf,0x2dfa5b0e8b5bf8b8,0xdf502df5b5ba0b40,0xb660b28f5b0b412,0x8f60bb02df702df6,0xb5bf5e8b5bf3e8b7,0x1b8b1b2e8b5bf8b8,0x2df5b9b11f40f5b,0xdf68b6ad5b942df8,0x5b9c75b59f75bd02,0x12df008b5bf2e68c,0xb8b767766c02df75,0x61c001b1b2e8b668,0x8c8c77665b75b66,0xb8b2e68c05b075b1,0x76670b70b110b0b8,0x1e7440b11343731e,0x77a02df770011733,0x698869996775b90b,0xbd02df65b5b96999,0x979b1b1b898fb5b5,0xb1b398fbe02df918,0xb3d4c1df1e9370b2,0x93931c0b2b1b398f,0xc93202b4b3955b1e,0x50b00f82df0e5b31,0x97a31b398fb402df,0xfb5c1df9f02df113,0xdf311391ca31b398,0xf0b602df00b5b012,0x1df5a792df8bf02d,0x2cbcb28bfbebfb6c,0x4fa12df76f5bcb5b,0x8b05b812df702dfd,0xb255802df5b25b50,0x8b9c6902df5b5055,0xb0b51e0b00b00b0b,0x6ebfb0b0b3b43b40,0x66074477cbcb7006,0xa02df73d9d912df0,0x82df0b00b0b0070b,0x550e0ba0b0892dff,0xb23b2557c1df1e0b,0x40b0055ebfb0b0b3,0x51dfcbcb202df0b4,0x2df0b302df05506,0xb0bd0fb12df0b0bb,0x8fb51bf0992df000,0x1c02df20021c9cb9,0x57e038b03b5fb5f9,0x57e15e0c7f05b055,0x6188202256611155,0xbfb050592e1112df,0xb110b0b212df10be,0xb11331e70b770b90,0x7312df7700118870,0xf70b0b799110b0b7,0x330e0bebfb0b0bca,0x110b7881c0b110b,0xe0b412df512df0b0,0xbebfb3e0b5b5b001,0xfd6f812df55000b0,0xb0070b312df7212d,0x5e108c8c705f1ebf,0x591168822151155,0x1df65a12df5a50df,0x1e53e1df812df6b,0x5b5003e56625b250,0x68c9c612df6]) (by decide +kernel)
def n41_d7_9 := decStates xRoots6 wBank 9 48 [0x1f01158bb08010bb,0x713e002b136002b1,0xa127c00be26c00b,0x4f17fae1ff5a3f8e,0x769e1fcba9e2fc2e,0x71fc008427c04842,0x9c5f800044e33f5,0x2713e0009938df07,0x52de27c204e27c06,0x5808bf000b404678,0x65c0117e300117e5,0x33cd6022fc4e022f,0x7008ef0003804,0x40467800260233c,0x22bc00170119e001,0x44fa0c044fd000,0x119e000d008cf6e,0x4f000e40467800e2,0xc000233c8600011,0x119e0300008ef0,0x8fa080004678400,0x115e030111e2901,0x78022ecde022ec06,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_9 : LevelN true n41_T 7 n41_d7_9 := n41_g7 (decHints n41_P 1886 [0x82025156611555e1,0x911105118c18c058,0x984774930b31190b,0x1b89699898570df9,0x9991b1b91981b91b,0xf4429090946f6988,0xb5b00b020b44c12d,0x26b0b420b5b0b0b5,0x4b4b8b1e253e26b,0x541b41b08f45b1e2,0x2e4c12df45b1e21e,0xb0b0b5b2220b2202,0xb2e42220b221e55,0xdf41e21e57e256e2,0x8c221e51e21e4ff1,0xb0b0b5b5b00b020b,0x53e26b26b0b420b5,0x8f45b1e20558b1e2,0xb1e21e541b1b41b0,0xb22422e4d12df45,0x221e55b0b0b5b222,0xe256e20b2e42220b,0x1e4002df41e21e57,0x2b12b114221e51e2,0x3113777b27b201e1,0x771104b4b0733711,0x775b92b0b2b90b07,0x9dbab9abdb9dbab6,0xb95b99b90e2b1e96,0xb0b2b90b5b5b24b4,0xdbab60b0b5b90b92,0xb1e969dbab9abdb9,0x95b90e2b999b90e2,0x5b5b965b99624b4b,0x2df79024b0812b39,0x79023103ae1df29,0xbab1e09092b22b90,0x90e2b1e9bb9dbabd,0x290e2b995b1b1b90,0xb05b99380df0909,0x869996775b90b119,0x991b1b9119980e1b,0xb022df65b9011988,0x5b0b5b00b050b5b5,0xb4e56b56b0b5b50b,0xb1b5b25520005558,0x2df5b5b5505505b1,0x12b12b11005b5b02,0xb1b866dbabdbab2e,0x25b1b1b912b2b181,0x4e30df05b1124b4b,0xb5b222df40f22df0,0xb3b446b4122df4c5,0x4b00446445b46b46,0x45b440064640d5b4,0xeb3b7044065b00cc,0x3b222df2009009bb,0x4c224c472002ceb,0x2e2ac1df44c44552,0x2cb22fc5220c223b,0x4122df02002525,0x252223e020200044,0x40059bf0202520,0x4c04c4c00cc0422,0xc743b73b474c74c4,0xdf73e07667cb3e70,0x6b45bbe04c707422,0x4b04b1b4446446b0,0x40010e4b1041b4b,0x40105b010e1b1404,0xb8192d6b3bebfb71,0xb22df71b19c6f0b2,0x19c8f3a8392debfb,0xfb77999c22df71b1,0x4af0b2b8196b3beb,0x39ebfbd22df71b19,0x22df71b119dcf3a8,0xb196b3b2bb47999e,0xf22df101b19202b4,0xa5ba38f5ba05b0aa,0xb6c6c2e3baa0e5ba,0xc3b6b6c6b0e3b6b3,0xef1df00aa6c3b3b6,0x62df222df5af0b0b,0xdfaa01b01ba1b003,0xdf74f342df31f502,0xa32df442f66b22,0x22df116b3b6c3ba7,0x40041101b94f002,0xb6c3b6b06b6c3b9e,0xdfa1e0a0a0a6c3b3,0x60c22dff4f00602,0x62df4c20df0cbf04,0x2df4832df00b0b71,0x6b474032df4a4039,0x72e46446b46b3b44,0x776093f45bf72df4,0x5b742df40444f5f4,0x61e4132df66056f4,0x62df4960df444644,0x4632df40700b0b72,0xb472e46446b46b47,0x400e4b776493f45,0x1b1b40004406605b,0x775b0b990b90b444,0xdb81b98899969996,0xf45b1b95b1b691b8,0xb9930b390b45bf7,0x9898190df9987447,0x949ecf698881e969,0x44f7f44994969092,0x874470b9930b390b,0x1e9699898a82df99,0x69492949fcf69888,0xa7aaa44f7f449949,0x66492df6a6a6060a,0xb63b6b66b66b6677,0x60675b65b72e63,0x5b0022df65bc0f6,0xe0b4664006623f6,0x60b0b0600b60b0b7,0xb66b6677740df7eb,0xb65b1e63b63b6b66,0xbd02df65b6669b65,0x669b601b01b61b65,0x6677ce0664665b5b,0x6663b03b6b06b06b,0x9b1e060009b09b0,0x1d340df060405b6,0x40df440df70362df,0x470a32df07c32df4,0xb2e71d74340df7bb,0x674476b76b3b73b6,0x70004b4b0cc45b76,0x1b1d70d8f75b75b7,0x63ea0067677701b4,0xc0c3b4488f4a0406,0xe3b6b3b0c0c3e3b0,0x122df443b6b0c6b0,0xdf5b1e07c7cc32df,0x2df04b007c7ca32,0xbe4fcb0122df30f7,0x22df722df5b021fc,0xf741df841df05b06,0x332df0bdbf0b032d,0x3b0c3b44400680f6,0x1ba03dcb04b0006b,0xbb0041dbbbe01b00,0x43b6b06b1dbbbb1d,0x40060902df4042e0,0x9f132df000f1fcb0,0xe0b05b600532df4,0x1e6770b06060e0b7,0x6443b63b6b66b66b,0x22df65b1e67065b6,0x6444646c3f605b0a,0xa0a70aa0aa0aa06,0x3b7a70aa0a0700a0,0x70c3b3b003b70c0e,0xaaa70c0e3b73b3b7,0xa02df3d04b04b3e7,0xf3da42df0702f070,0xaa0aa0aa01e70d2,0x492dfa00a00a0aa,0x3b3b0c1e3b88f1ea,0x3b0c5e3b0c3b3b00,0xfb6f0b0bdf1dfaaa,0xdf0007ce32df322d,0xf52f00b0b02df302,0x9f013f0822df522d,0x3e00ba1f0b432dff,0xc3bbe1df3e04006,0x43b003b0c3b3b0c,0x1df2e0122df10101,0x11922df0c02df05,0x1ba0b00632df1e01,0x84e1313111ba001b,0x688614644848bb74,0x4041b1b19200211,0x4644bb7e100042df,0x11b1162022411661,0x242df0404111b1b,0]) (by decide +kernel)
def n41_d7_10 := decStates xRoots6 wBank 9 48 [0x11d61000008cb,0x3e4f8018047840,0xf97e030007cdf0,0x4061f2fc061f27c0,0x2d27c012927c3e3f,0x7e5c3f8f05a4d80c,0x262bd3a262fd403,0x4c578004c4790,0x7e4fec07f1c0989f,0x7cf87f001bc9f002,0x4002027c7e378fc7,0x5f800784f85c784f,0x147f09b94bf18394,0x65f96c7f0716cbf7,0xdc605fca07f1849,0x1813e00098c0df,0x217ebb1fc00302fc,0x4bf2e0fee41fc4ee,0x9c9f9f8fe27d8,0xd90fe001397e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_10 : LevelN true n41_T 7 n41_d7_10 := n41_g7 (decHints n41_P 1624 [0x2df01d40d30dfbb0,0x40cb0eaf0607034,0x1d4d30dfbb40a00a,0xf44d30dfbb461d47,0x667cb00441d4d30d,0x642df4661e400747,0x1f0dcb6ed00542df,0x1140044464475e0f,0x404400406400404,0x440222250df222e,0x42df225052e018f4,0x1b4001b43e25de2d,0x2050521b21b221e5,0x4c5b4c20204c4c7e,0x6b3b5b3b6b4c5b4c,0x5b8dfcfc8d5b6b5b,0xb200aa5b2b9f550e,0x42dfcb1e00e1b5b5,0xb5b622df5b5b05be,0x23bbc1df8a1df005,0xb00420a28dfc8dfc,0x5b05bcb722dfcbc,0x201b12b099bb6b3b,0x4c05bcb3d9024b4b,0x592df4c4c204c04c,0x8a1df4ccc1df2e4c,0x8d3b0c8d23bfc3b2,0x5202dfcbcb8dfcfc,0x2df3e0a44c4c95f5,0xcb04c4c822df4c52,0xdf004c4c0cbf42df,0x9bb23bce1dfdc1,0xcbcb90922df20021,0x9092b22b9005b00,0xdbab9abdb9dbab1e,0xe2b9997f88999bb9,0xf0909290e2b99090,0xb050b05b99e40d,0x56b0b5b50b5b0b5b,0x5b25520228b4e56b,0x22df5b5b1e501b1b,0x52002205b55b5ba,0x22bb54e2ec1df41e,0x1012002202202020,0xfe104b04b1100012,0x11e252e21e11e208,0x1e57e102e202e212,0xb7dbab2e12b12b11,0xb81b7666dbab7abd,0x4b4b2119b8891181,0xb1e100152df06662,0xabdb7dbab2e12b12,0x1b8181b4464dbab4,0x2119b88914111684,0x252df04044624b4b,0x19b9bbbebbb77100,0xb9b0b352df1112b,0x1166161e9b767767,0xe9b1b1b9b11bdb1b,0x9b9b0f50df9b0660,0xf70662df352df2e0,0xf552df00b060f61d,0xb009b5a1df60752d,0x50df5e9bf50df0e9,0x1b1e9bf50df9b9bf,0x6060e02df01b9b0,0xb70cd0dfbbf282df,0xe01e604b04b760e9,0xe9bbb69b69b9b77,0x11e016011b1b9b00,0xe64b4b04b0610e4b,0xe12b12b1109b6001,0x777b0c727b77b201,0x11733711313170b,0x652df077704b4b,0x7472b0b2b0b0b40b,0xdbab4abdb7dbab47,0x94466841b8481b64,0xb4b211b1b19b4b4b,0x20026e0201e46424,0x5051e25226b26b1e,0x4400f32df401e20,0xb252df401e20508b,0x6e020025201b1b01,0xe25226b26b1e2002,0x42df401e205051,0xf401e204b4b8b040,0x25201b1b01b252d,0xbdbab2e12b12b1e1,0x6111611181855dba,0xb110534b4b361b1b,0xabdb7dbab4e12b12,0x11b11b1e464dbab4,0x4b2241168864e16,0xc52df0404644624b,0x2f4bbbb40cfe12e0,0xe0bbbb46af1df477,0x76677e1112df2e11,0xe0b52df2e0a52df0,0x5226b26b0024e022,0x42df4020222051e2,0xf402201e20505001,0x25201b1b01bc52d,0xe25200204b4b0020,0xf408820220405202,0xb00020420200b52d,0x5226b26b00204b04,0x42df4020222051e2,0xf402201e20505002,0x25201b1b01bc52d,0x7b70b75f1b2debfb,0xb92b0b2b0b0b6eb,0xab7abdb7dbab0b77,0x4b21e72b92b977db,0xfbeb3b0d1df7724b,0xf0b1c180b10b2deb,0xb2b0b0bd52df0ba9,0xdf70b0b70b0b92b0,0xbdbfbdbab0b0b1d1,0xb0b2d0bfbdbabeba,0xb0b70ba9f2b92b90,0xb0b24b4b271c0e2,0xb22b002004bbf1df,0xf55dbabdbab3e092,0x61e02b92b955cf1d,0xb05250e2b0261b1b,0x37a81b371172debf,0x5000b2de52df75f,0x5b00b00e0be52df0,0xbfb3b6b3b6b3e0b,0x508bebfb0b0b2d,0x2cbcb2000bc22df0,0xb2d00ebf0b71b1b7,0x324b4b22cbcb2ebf,0xab4e12b12b11025f,0x818772d7fbdbabdb,0x724b4b271b1b72e1,0xb70b1bebfb07007,0xb770b7792b0b2b0b,0x7dbab7abdb7dbab0,0x27772b2b72b92b97,0xb1e90b0b7724b4b,0x70b2d1df70b0b70b,0xdbfbdbab0b7692df,0x92b90b0bdbabebab,0xe2b0b70b2b2b0b2b,0x4b0b0b24b4b271c0,0x440501e92920920,0x52dbabdbab222020,0xb402b2b0202b92b9,0xb02220e2b0241b1,0xf792df0e0b1e5b0b,0x3b6b3b6b1e0b892d,0xdf000505ebfb0b0b,0x2cbcb20050b0be22,0xfb3992df0071b1b7,0x1024b4b22cbcb2eb,0xbabdbab1e1715b11,0xb712b2b1e181877d,0x724b4b271b1]) (by decide +kernel)
def n41_d7_11 := decStates xRoots6 wBank 9 48 [0x4fd98fe0009cbcdf,0x3c003723c00131b9,0x64f83a605f8006e5,0x5c1c5f9ac7f001a,0x1f00038af000388f,0x7c0021099be00619,0x70005c266f884265,0xc424fa747f988f,0xf14cc89f080849f,0x28fe001293e00a11,0x6000a1be000a13e2,0xc285f80c284f80,0xa6f8008a4f8507f,0x185c9f228fe10001,0x7f950be100b93e0,0x361ff6a3fed05f6d,0x693e091fc000927f,0x6006391f341fc005,0x5113fb71fc012c27,0x4f840860033c00,0x308]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_11 : LevelN true n41_T 7 n41_d7_11 := n41_g7 (decHints n41_P 1952 [0x22b0047200cbeb3b,0x4abdb7dbab1e092b,0x86002b92b964dbab,0xae04240e2b020068,0x3b3b6c3b003b6c3b,0x1b0a0212dfa1e06c,0x9f07070e52df00,0xaa00a00a0aa0aa0,0x3ba70aa0a070a7,0x776c3b76c0e3b73b,0x1b776c0e3b73b3b,0x70312dff02df01ba,0xb3e70ad0df0782f0,0x3b3e79e01e704b04,0x11e011071b1b3b00,0x774b4b04b0710e4b,0xb42bbeb3b7d07700,0x5b24c062df200014,0x4c442224c255225b,0x26b3bfc26b3d1df4,0xf2005b05b225226b,0x227c24c21e54f22d,0xe920020000e1b442,0x222024d1df41e051,0x2dbab2abdbbbdbab,0xb005885202b92b95,0x702220e2b02000e2,0xdf24b3277248bb71,0xa00aa0aa0aa0262,0xa0a0a038faab61df,0x3b6c2e3b003baa0a,0xa1ba3b6c5e3b6c3b,0x2df012dfa01ba01b,0xf0222dfb3f00b041,0xdf0b0bd52df0bd0d,0x7c462dff52dfc01,0xe00b07f0b162df00,0xc3b3b6c6c3b3e074,0xf01b1ba1b3b003b6,0xf101011e0110512d,0xf5cf4b4b04b0062d,0x2200200a0b00262d,0x4b225226b26b0020,0x12120505001104b0,0xdf020001b1b04212,0x2cf0df02eb3b0a92,0x2bb92dfa6f47298f,0x2271df0df12eb7b,0xb12b11a6f3472027,0xab7abdb7dbab2e12,0x71131b31b70b77db,0x77724b4b21171b1b,0x7111711100562df0,0xbdbbbdbab115d1df,0xb1beb0e0bdbabeba,0x1b1b0b11131b31b0,0x24b4b2110e2b110b,0x220b00662df00e0b,0x44552a201a2df20b,0xc223b2e26d1df40b,0x2df266f0225c5220,0x65f42526cf98f403,0x2dfe20df444550b2,0x222a2df2b72df258,0x224e1df98f8b1df4,0x44132df5525b2252,0xdf45527f24252224,0x70b00b0b44f5f762,0x470b60b46600a2df,0xdf03e70c743b73b,0x66770b77a62df05f,0x20b227767766bf77,0x221e50b2e41e0b22,0x1e408f43e25de20b,0x1b21b221e51e21e5,0xc72df05682df4e2,0xd62df181df5371df,0xf5556b56b9b1df65,0xdf55b02021e5930d,0x6442df6232df5e62,0xdf0e1b66205255b6,0xdf655b5556bf6201,0x7af2bd72df2b5782,0x30dfab1df6281df5,0x30df59dbabdbab5c,0xc30df66998989599,0x524b4b261b1b6995,0x55250252050b655b,0x7d1df60b6650b0b5,0xf5556b56b3b5c56b,0x172df05b05b1e5b4,0xa50b25cb6332df5,0x56bf64cf0e1b6625,0xb23b8d1df555262e,0xcf420a255ceb5cc,0xba7f6a7fcb5cb0b5,0x1a2dfc92df0b00b0,0xe0b5d92df50b2550,0x23b5c3b2559d1df2,0xb0bb4f0beb3b0ceb,0xf01cf0202dfeb5c0,0xcbe9f272df0b432d,0x567f0b8bf0a40e0b,0x2a7f0e0b5cb0b55,0x55ccb23b5ad1df5,0xb5a7f6cb520028dc,0x555252b2522b50b0,0xb50bbd1df60b660b,0x55dbab5abdb5cdba,0x5cb5a7f191955b4f,0xe2b0b26dc0e2b66,0x2df05882df655525,0x1df65772dffaf0e7,0x2528b2e56b56bbb,0x66542df6532df0,0x25005561b1b62552,0xdf00cb55b2642df0,0xab2e12b12b116672,0x1611181855dbabdb,0x524b4b261b1b611,0x2a203a2df20b220b,0x54e2cd1df40b4455,0x4632df253f0225c,0x3a3265f422422020,0x202004b44b880b32,0x20040052022521e0,0x4b04b88022242022,0xb0b5b2220b2204b,0xb2e42220b221e55b,0xf41e21e57e256e20,0xdf4221e51e21e4f7,0x4477472b5b2b4982,0x91b965bdbabdbab6,0x249985b8645b991b,0x920b294424b5b4b2,0x220b221e590b0b92,0x29529222e90b2e42,0x4929295959292929,0x2b0042e21e51e249,0xdbabdbab642e02b0,0x4b84b001b91b905b,0x84b04b88491b1b48,0x242b2422b6640b04,0xbdb7dbab64477444,0x62b6471919dbab4a,0x44240e2b7247462b,0xdf0b1e25a2df20b2,0x2221e5c61df0ba92,0xb2e41e21a2df20b,0xb3b5c26b52dd1df4,0x2df05b05b2226b26,0x22505554832df2b7,0xcf0e1b442227c20b,0x6a2df20b24283f47,0x61df0bb92df0b1e2,0xd1df40b2e4221e5d,0xdbab52e2e3f20b2e,0xf1919dbab2abdb5c,0xe2b44252b52b52e3,0xb42220e2b0b24dc0,0x223a2df20b225520,0x5b2226b26b5271e4,0x3304b54b472005b0,0xf471b1b442323232,0x642e12b12b110283,0x16dbab4abdb7dbab,0x116486861111b11b,0xf72df0424b4b2,0x6605052e05500b5,0xfe50055500b500b6,0x501b601b6505001,0x2e02004b04b7e505,0x2052226b26b52002,0x2500500742df401e,0x1b1b01bf72df401e,0x7747d2b72b4dc020,0x11b66dbabdbab644,0x811b1b184b84b11b,0x22e0201e484b4b,0x22052226b26b52,0xf72df401e254b04b,0xbbcb8e0201b1b01b,0x612dfcb0041ecb,0xb762df1e01d70004,0x7f0cb00600672dfc,0xb1df65cb5ac1b04e,0xdf1e51e1df0cb0c,0x32df0056b56b5506,0x555020266842df69,0x4b1b61b4b1e0252,0x1b4b]) (by decide +kernel)
def n41_d7_12 := decStates xRoots6 wBank 9 19 [0x1f3d8009f598009f,0x58be821493e3b001,0x49f0800c9f308ff2,0x37a80bb3d8fe3b01,0x7a0037936005f936,0x127b70512f45a512,0x70e3278123f0001,0xc344f0ccba57]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_12 : LevelN true n41_T 7 n41_d7_12 := n41_g7 (decHints n41_P 776 [0xbcbcbbbcb02023e0,0x23e0712df3b6b06,0x500072dfcb862df2,0x1b4b1b4b04b05b00,0xdb1df65cb5ac1b0,0x6b56b1e52e1df0cb,0x6942df6b32df5b55,0x5b56520255525256,0xbbbcb5e01b4b1b4b,0x812df3b6b06bcbc,0x500972dfcb98f4e,0x1b4b1b4b04b0cb0,0x4cbcbbbcb7e01b,0x422df700912df3b,0xa62df1e0a42df700,0xb0cb00600872dfcb,0x550b55a044b04b04,0x65b61e55b0b0b5b5,0x5b0bfe50b550b65b,0xbae55b65b5bd32df,0x2b02b1e054b554,0x90650dbabdbab550,0xb1b4b05898500898,0xb4b04b1b1b5051b4,0x22fd1dfcb1e05001,0xcbcbbbcb5e1df3e0,0xcb00a12df3b202,0x72df2200e42dfcb0,0x7c1e0500772dfcb1,0xcb00a0aa04007c0,0xe1dfcb1e04a2df00,0xbbbcb5e1df00cb00,0x1e0b12df3b202cbc,0xb272df1e0f42dfcb,0xc07c1e0500a72dfc,0xb1c65ac0cba04007,0xdbab555cb1c2bcb2,0x5b518186661cdbab,0x651b4b1b4b558181,0x3111b4b5b4b1b1b5,0x644848bb7484e131,0x1620021168861444,0x182df0404461411,0x225052e02220b220,0x56e20b404402220b,0x82df41e205057e2,0x20221e5251e20440,0xb225052e02220b2,0xe256e20b40440222,0x40182df41e205057,0xb990221e5251e204,0x2bbbb4559927bbb7,0x82bb22bb552ebbb2,0x41e2bb2246b6b258,0x6eebecbbebbb0eeb,0x7b7bbb5eebbbebbb,0x2eb6b6beb7b88eb8,0xf2256e2ebeb2bbbb,0xf092df1e5ae27a2d,0xa2df22acff6fe92d,0x1e51e4392df42222,0x1a2df221e5222522,0x56e242235f2e4222,0x2df1e58e28a2df22,0x1e41af69ff92df19,0x225225e5222e3f22,0x44e2e3f22fbf2e42,0xb773b5e63e31e3b2,0x3e3f77e3f5e61e33,0x43e62666e3f602fe,0xf1e34006e43e3400,0xf00404044070292d,0x3e33e4be3400050d,0x5e53b04fe5440044,0xf1e6492df61e5c9f,0x58cfd1f4a2df592d,0xdf2e562e5d92df5e,0x6050df1e625551a2]) (by decide +kernel)
def n41_d7 : List (List Nat) := (((n41_d7_0 ++ (n41_d7_1 ++ n41_d7_2)) ++ (n41_d7_3 ++ (n41_d7_4 ++ n41_d7_5))) ++ ((n41_d7_6 ++ (n41_d7_7 ++ n41_d7_8)) ++ ((n41_d7_9 ++ n41_d7_10) ++ (n41_d7_11 ++ n41_d7_12))))
theorem n41_l7 : LevelN true n41_T 7 n41_d7 := (LevelN_append (LevelN_append (LevelN_append n41_l7_0 (LevelN_append n41_l7_1 n41_l7_2)) (LevelN_append n41_l7_3 (LevelN_append n41_l7_4 n41_l7_5))) (LevelN_append (LevelN_append n41_l7_6 (LevelN_append n41_l7_7 n41_l7_8)) (LevelN_append (LevelN_append n41_l7_9 n41_l7_10) (LevelN_append n41_l7_11 n41_l7_12))))
def n41_x7 := toC16 n41_d7
set_option maxHeartbeats 0 in
theorem n41_len7 : 595 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 595) (nx := n41_x7) hs n41_cfg n41_l7 n41_len7 rfl
def n41_d8_0 := decStates xRoots6 wBank 9 48 [0x1f238c49f00b088f,0x93e0c1893e07189,0x3127c023123c163,0x68624f84c624f81,0x3f0003c9f1c8c49f,0xb09f078fe00079,0x4b70137cbf160fe0,0x2397e242397e0723,0x2e4d2fc004727c04,0x9b13fb91fc9a3f8,0x17e244317e6e1fc0,0x3a1fc008627c0486,0x38fe014395f371ff,0xbfa18fe0da193e8,0x5deec7fa20fe40a2,0x1cbb0401cbd1201c,0x10397e0b0396e0c0,0x41a0727c02072bc0,0x5b8100e5f8440e5e,0x101cbf0201c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_0 : LevelN true n41_T 8 n41_d8_0 := n41_g8 (decHints n41_P 3538 [0xbc09e1dfabc0abca,0xa7caabc0bc2e0bc0,0x2e0aa0aa02ea002e,0x1f3b3b003beda0aa,0x464b000b0bd1e3b7,0x454b64b0bf0df6,0x56052e0506000b06,0x656b500650b60055,0xb65b6b6b65653b3b,0x65b1b51b5b650008,0x6052e00b500b0b0,0x55655b0050b6065b,0x5b61e065b655b565,0xb0004b055b5605b0,0x9b06b6e09b08fe04,0x1b0008b2e06b000,0xbb2e9b0afe09b01b,0x9b1e09b063e01e9b,0xa04fe04b0004b01e,0x1e06b03b0006b1e0,0x1b01b0a0006000fd,0x5ba1e3bec3b0bfe0,0xa5b5ba5e081f0a5b,0xa0a00464b0464b0,0x6a14f66062e06060,0x6b4e3b6b6b0b3b66,0xaa0000b0b1e0fd0b,0xe0aa0aa0aa1b61b6,0xfaaa0a6a0600663,0xb3b660b3b3b003b6,0x60a006000ba66a3,0xbc00abca0aaa01e6,0xe01e6ba0a09e1dfa,0xa1e6b0e1bbc0bc2,0x2e00e6ba6b6b2ea0,0xd0f3b6e6b60fa0aa,0xb09c0612df0000b0,0xc045b4b0464b01e8,0x8b9c8b606008c008,0x13f000e8b410df0e,0xd1f00fd5b0044f,0xbd0f2e8b0b06081f,0xdf8e8b6b0e8b6b8,0xe8b000665b1e8b41,0x5b6008b8b1b8b1b0,0xb0004bce07e8b006,0xb0006b0dfe0a5e04,0x1ea1e3b6c3b3b06,0x600091f6e0d1f1e,0x1ea001b01b0a00,0xb06052e050600a06,0x50aa0555464b0454,0x6606a6660063e0a,0x6b56555653b005a6,0x653b63b56b5656b6,0x6500f0f600500665,0xb56656561e060600,0x4b03fe0651b61,0x5556510fe051e04b,0x3b06b0006b06b06,0x56069e060065653b,0xfa5b001b01b06056,0x2a2c70f5b712df36,0x2226b23b5b3bcb6b,0xbfc2dff4f1e5ad5b,0x44b4be7f5b1d21fc,0xac24b5b1b1b0d41b,0xc74f5b0d2ac350df,0xd8fcb216f552c5b2,0x6f2c40d42c90f2cb,0xdf5250d25b2ac22,0x24220d2350df2235,0x2206fd2f5503f5b4,0xdc4f5b2f2f221fcb,0x25520d5b0d44d4f0,0x812df00de7f45456,0x201e5226b226b0cb,0x24b1b1b41b4b4b01,0x4b4b5b4b4bcb1b1b,0x1f420cb22ac1b1b2,0x50df229522cbcb2c,0x220229552e20d293,0x5bcb22244e4f43d2,0x24220225522551e2,0x12df64f2b92e7f24,0xb9db9ab92b080f99,0xf8985c2f9229ab9d,0x1b91b04b90d2dfab,0x4b94be7f01b94b5b,0x350dfbb91b1b0d2,0xd4054f05090090d9,0xf20e7f0234f2c00,0x49350df5950d2e9e,0xe2f090a0f9292949,0x29e7f0290d0900d9,0xd2200254562b1f,0x5255a1f555a520d0,0x5ad56b23b2e56b6b,0x54b1e52225510f55,0x5f10df524b51b51b,0xe5cd0df0b09f0b52,0x6f6464652519f521,0x525225525525252d,0x652529f522e52522,0x6525255226644cbf,0x2b520f5552b563e5,0x2dbdb55db5abab52,0x5222551515c2f5ab,0x551b24b51b51b54b,0xdf521b1b524b54b,0x5e8f0bf8f0b525f1,0x20df5205f646461e,0x5255255252525252,0xdf5264461e51e252,0x555221e565525220,0x6b190b1265552252,0x998b996b6b993b99,0xc099a72df5b9698b,0x30b390bc72df499c,0x90df9986775b0b99,0x5f69881e96998988,0xb995b96959695b92,0x61df1885b5b07f65,0xe81e37e818e8388d,0x800fe38883885e14,0xb15b1e07cf05e19e,0x5b5b3b3b5b6b1e18,0xb1b5b118b15b6b6b,0x311350f05b2e05b1,0x1915b88111815b8,0x5b5b3e15b665e101,0x6b993b996b190b10,0x91b1b81b1b98986b,0x90e1b99118b998b9,0xf499cc099a72df5b,0xb0b9930b390bb72d,0x9898190df9986775,0x91183f698881e969,0xf65b195b16119590,0x5a5550b5555b5b35,0x556b6b1e53b5556b,0xe5ee2df55521e58b,0x51b51b555bd2df21,0x5b0b0b5b5550b556,0xb65b65b65550b3e5,0x5f5b2e57cf07fe50,0x7dc367e55b65b5b3,0x4b884b1202282283,0x22dc8820e4b781e4,0x2295229292774207,0x424201e272552220,0x12dfdc2b941e2522,0xb9db9ab92b015f9a,0xb789804b9229ab9d,0x2df5b1b91b4f6f94,0x6f24b94b51f089cd,0x53f90f70dfbb9885,0x70b8f40dc0509009,0x95f0df2051f021cf,0x949f70df59579f2e,0x9fbf09045f929294,0x6293f2951f029090,0x51f0066f22002545,0x9ab92b6690b62b92,0x61b98b69ab9db9db,0xb1b91b5b891b6898,0x2664b94b4b662985,0xb90b90e0b9dd2df,0x660b65b65b2e690b,0x5b9669662e96660b,0x5b69669669696969,0x4e65b5b6696965b9,0x2a2220b2225b665b,0xe26b6b1e23b2226b,0xdf1e24f2dfe92df1,0xf42e2522f52dfe52,0x51e0b2220b22ec2d,0xe20b2e42220b221e,0x48bf41e21e57e256,0x2b44221e5252e21e,0x4db4ab22b4ebf444,0x4441414f6f4ab2db,0x841e24b41b51b54b,0xdf42821b1b441b4,0xcf0b201df0b42487,0x6bf4267f2e465560,0x2426525424242424,0x6bf421e465561e24,0x2425652544564424,0xf048182244455f24,0x6b1001110808771d,0x4111006b6b443b44,0x441b1b400651df0,0x4068800080483003,0x41e06645e024b4b2,0xb446b140b1040004,0x92df748986b6b443,0x82df149f7f94848d,0x1b1b400b52df9418,0x40b0b730b340b444,0x44848470df748477,0x200a6f6788866446,0x4060404406624b4b,0x2a2220b2224465f4,0xe26b6b1e23b2226b,0xdf1e25f2dff92df1,0xb1e20e4bd52dfc52,0x221b21b4e21b21b1,0xe0b2220b22ec2df4,0xb2e42220b221e51,0x5f41e21e57e256e2,0xe4b1e52252e21e46,0x2ab22b2220b22b20,0xf2121222ab2db2db,0x1b24b24b21b2832d,0x20b2e2821b21b282,0x220b2e41e51e0b22,0x21e41e55e259e20b,0x13242e251e21e51e,0x1e3ab1db1db1ab13,0x9c2df11b11b11131,0x108fe3214b14b111,0x1e0eb0b0beb3e31e,0x1e027f05e35e11e3,0xb16b1ae1df111a11,0xdf13133e16b17b17,0xa71a1011101114e1,0x11e0a01e71a2e1a7,0xb775cf3b7e189fee,0x1e05e13cf11e03b3,0xe1ab1db1db1ab1e1,0x111a111b2df18183,0x6c3b0efe1214b14b,0x2f11e07aa73b3b77,0x111e0a2e01e7be17,0xb17b111702df1112,0x14111513133e1217,0xe2122e11e2121411,0x252e206fe102e202,0xdb1ab1e11e55e11e,0x11518183e1ab1db1,0xcfe1211411b11b1,0x1e21e5be15e252e2,0x9b9b8370b3202e20,0x9b78b8b78b8b7668,0x1619b0b5665992df,0x6161762e9b6779b7,0xe9b60069b69b9b66,0xb12b2e12b19b9b60,0x18b2e1ab1db1db1a,0xfe1214b14b1119b1,0x11e01e9bbb2e9b0c,0xb11e09b2e01e9b9e,0x1db1db1ab12b2e12,0x411b11b11152e1ab,0x15e252e20cfe1211,0xb811205e21e5129e,0x1118b9e1811b11b1,0x1e181801fe11b11b,0xbb2e9b09fe10119b,0x9b2e01e9b1e01e9b,0x3ab87b87b8ab81e0,0xb111811e82b2e32b,0x13c13c1119b16b16,0x32e83e300fe83882,0x8105e19b12e818ae,0x3332b1e31e09b05e,0xe13135e13131e12b,0x5e1e1f1383383131,0xeb0b0beb0cfe310,0xb3331e063f05e31e,0x333132b3132b32b2,0xe31e85e11e81182b,0xfbe383338be31381,0x80b818183e357f47,0x105e162f10808eb,0xf71e1aa1e11e022f,0x6b7b7b6b2b332b88,0x1b1b11b1b1e13133,0x839b01013e1df9b1,0x8832e1e1f1789b9b,0xf5e32e0b0f00b333,0x11e9b3e39b9b3347,0x1e303e177f9b1333,0x111a1112e040f09b,0xb16b12b2e32b33bf,0x111311e36b17b17,0x9beb0b9b39b30111,0xe096f01e31e185f1,0x31e13e357f02fe31,0x3101e12e3131e03e,0x2e32b3211101111e,0x11e3217b17b1112b,0x303302df11141113,0xe0b0f01e302e11e0,0xb5653e31e106fe31,0x2e31e111f12e313e,0xdb8db8ab87b2e37b,0x6b0e9b831f1e8ab8,0xbb6dbb259b9b6b9b,0x2e83e3888388256d,0x9b2e831f00fe8ae3,0x70dfbbd70dfbb53e,0xb51e887f2e89b85d,0xdf18b14e81e351e9,0xe3884e3830101342,0xf888bb1e831f3e82,0x2f3e81e01c9b9b30,0xf808085b8c0f0110,0x8db1e81183113082,0x131131831185e188,0x1131131131131131,0xb85b818189898113,0x95b95b98880808b,0xb3f0105e152f109,0x16616b19b6b1e11e,0x1101019b1b1b1911,0x9b8bbbb9b88e1313,0x19bbb9b9b119b9b8,0x2f11e0119b8830f,0x101119b1161152f,0xc9f09b1]) (by decide +kernel)
def n41_d8_1 := decStates xRoots6 wBank 9 48 [0x3f1301cbf0101cbb,0x393e170397e40039,0x727c00072fc000,0x680e5b8cc0e578e,0x2c5fef07f0981cbb,0x427d6a3f8587f010,0x416242fcd83f800d,0x5f834484f8044857,0x10bf02090bb02090,0x71217e021215ea11,0x434242ff7a242fc2,0x282f6723f8e0484f,0x4505f82c505f820,0x5068a09f008a0af0,0x17e041417e111417,0x2827c5a2827c0428,0x4c5057800504f85c,0x45f9e87f011e8bf1,0x11c05f9887f0218,0x105e810105eb807f,0x168]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_1 : LevelN true n41_T 8 n41_d8_1 := n41_g8 (decHints n41_P 3470 [0xf6669b19b1a111a1,0xb1b11b9b18b52f02,0x9b1090df9b101019,0x61e1f71c8fb9f19b,0xb19b9b162f0b192f,0x9b11f0117f0177f9,0x90df5e9b090df9b,0x19b868679b002e9b,0xb60061e9b61e0611,0x10e9b0095f97f9b9,0xf11b9b1119b19b2e,0x10101e19b111342d,0x8bbbb9b84e13131e,0x9b19b9bbb9b9b89b,0x2e19b6111818189b,0xa2f1e0119b8830f0,0x3e81e30086f09b9b,0xf1b1b11b1b9b19b1,0x1b9b9b8c0f8b8b30,0x5665992df9ba2f0e,0x889b3e82e383e383,0x888c0f166616130f,0x850058889b669b9b,0x213e81e39b9b89b8,0x802204b4b14b4b01,0x3832200e4b026040,0x108887f3e82e383e,0x688801fbf5010,0x6888659b580009af,0xf0d12df0a0058088,0xb59b09b9b6b0a027,0x9f208bb3f82f5506,0xe9b02510f09e2df5,0xf9b86f9b1b01b1b0,0x9b50e50df9b0a92d,0xb6f5063f004af00,0xf5046fe6f022f0b,0xb00540f9b09b9b0b,0xdf55e50df5559b59,0x82f9b59b559b5e50,0xfdcf0557cf550b3f,0x95f9bc9f9b006fd2,0x9b59b1e59b09b9b0,0x18b0006b056b4e05,0x220101fe2df5012,0x220b92df9b00e1b0,0x3e02204b4b04b4b0,0x858bb558554e0303,0xf501010500050055,0x9af2e097f9b01e2,0x5005005858509af0,0xb1112b2e32b353e0,0xa111311e30c17b17,0x4b14b111c92df111,0xeb3e31e1008fe301,0xf12e3131e0eb0b0b,0xe0c5f05e3105e117,0x17b16b12b2e32b31,0x11b111311e36b17b,0xfe3011101119b11b,0xe9b3e31e13e39b02,0x5e19b12e3131e01,0x3332b31e09b05e31,0x8883885e1815e82b,0x8101fe89e38383e3,0xf05e8105e192f13e,0x12b333132b31e0b6,0x132b2b833832b31e,0x1e100fe315e35e13,0x131e0eb0b0beb3e3,0x3105e1c6f1383383,0x2b2e02b2e04af05e,0x4b0ab2db0db0ab2,0xb01b0002224b0808,0x2224b04b012501,0x20202020002ee020,0x27e01e2525255255,0x522200221e5022e0,0x6b6b9b137f712000,0x1b9b8666b3b9b79b,0xb1b1991b9b19b11b,0xf79b690df40049b1,0x79becf70b0b70b6a,0x9b690df79b9bd9f7,0xf6961af799b9b72e,0xb923f7967769b725,0xa5f79b779b9b71e9,0xcfe12df72b0b9b9b,0xbabab9b9b2b742f2,0x9bdbdb690df9bdb9,0x71b9b89b861b9bab,0x1b9b1b9b19b8b1af,0x9b264b74b7269b9b,0x1df0b0e9b690df9b,0xb6f9f60b5af0b64,0x41df769cf2e9bfcf,0xb690df6e9bacf678,0x83f66341df33f5e9,0x1df63e9b67762e9b,0x32b33e9ba6f66674,0xab8db8db8ab82b2e,0x11b111882b82b3e8,0x4b14b111692df11b,0xe31e83e388838821,0x8105e16cf106fe89,0x22df2221e0e9f05e,0x1e23b2226b2a2220,0x522252221d226b6b,0x150df22c82df42e2,0x229bf225052e0222,0x7e256e2c3f404402,0xd3f42f2f2e20505,0xb10221e5251e2044,0x1dbdb11ab12b2e12,0x518183e1abab11db,0x252e20cfe1211411,0x2e201e21e5de15e,0x81df0b1331331e12,0x11187b7b82b112b2,0x6b0b160101a10b88,0xb10b2e16b1e3b6b,0x162e11e071b1b711,0xe10b3b0b1194f72e,0x112b12b2b1e10a64,0xb1e1ae1df1112b1a,0xb6b6b7b6b7b0e6b2,0x1ed1df13131110e1,0x11e6b0e1b0111011,0x6b6b1e0a01e71a3e,0x6b3e194f8e10e6b1,0x5e12af11e6b3b6e,0x2e12b1211101111e,0x33e1217b17b1112b,0xe0101a11002df131,0x8fe11e0a3e02e11,0xc7f11e43b3b465d4,0x18b83113644647e1,0x1918b8811165b18,0x18b8b6b8b6bbe101,0x1b8b1115bbb8b8b1,0x8b1e15b111e08b1b,0x18b8b10108b11f3f,0xb18b1172f1122df1,0xf8b8b8185b1665b8,0xf8b108c18c018bf3,0xb111c118b8b1d80d,0xaf8b18b8b10b1615,0xf6e8bc7f0176f012,0xb8b8b1115e8bd80d,0x1e8b6005b8b1b8b1,0x8b18b2e13e8b6006,0x18b1e15b2e185b1,0x78b8b6b8b6b9e101,0xb1111b1b11b8b18b,0xb4e18b1e08b1b1b8,0xdb0e1b1e6b3e12e8,0xe6b16b6b06e10e1b,0x9e6bbb6b6b04fe10,0x979790e1b1e6bbb,0x30031e05e1f3f109,0xed2df40121008048,0xb220406880220101,0x2e01011e024b4b04,0x1e0610106446b46b,0x441e0441b1b41e04,0xb883e1815b831130,0x9e101015b18b5b15,0x5b3b6b5b6b5b6b66,0x1b11b8b5b2e15b3b,0x1b0e5b115b1111b1,0x5b2e0a8f05b5b1b,0x811187b7b82b112b,0x62df61881881e168,0x1e16164e10101618,0x63b63b6b66b66b66,0x1b61165e1b2f62e1,0x2b2e12b1061e061b,0x133e13b17b17b111,0x14b111a11062df13,0xc3b1e1006fe1014b,0xf11e07aa73b3b770,0xe01e71e101a7e176,0xab22b2e02b2e0a2,0xb01b04b0ab2db0db,0x1e2408080004b01,0x2221b1b001b01,0x420202020002ce02,0x27e01e242426525,0xf242200254540200,0x7b17b1ab1220000a,0x10e3c2b2e12b1ab1,0x16b16b1115181811,0x252e22e1213c13c4,0x6e12e3cbe11e3c1e,0xe3c23c1e52e3c13c,0xc1331331e11e3c22,0xb7b82b112b181df1,0x1501616158811187,0x4463e12bb5bb5225,0x511124b4b04b2256,0x2e15511f51df62e1,0xdf71e1aa1e105050,0xb7b7b6b2b112b591,0xb11b1b1e16331116,0x4214011e1df411b1,0x4b2241165561e124,0xe14411611124b4b0,0x4644604e11e4641,0xf111a1112e0baf04,0x16b12b2e12b1491d,0xf13133e16b17b17b,0x4bbbb4141011dd1d,0x61df073f667d1e1,0xf47e1f51dfce11e0,0x7e11e0bbbb46d5,0x2b12b2b1e11e0aaf,0xe1702df1112b1211,0xe4b217b17b1112b1,0x1114111513131110,0x2e2123e11e20e4b4,0xe252e206fe102e20,0x222df27b21e55e11,0xd22ab2e2ab27b222,0xb26b222528282226,0x1ebb22228f2e2426,0x6e2dd22d5f2e41e5,0x2dd2e21e41e55e25,0x3113242e251e21e5,0x818c1151f1c18158,0x52529e191618b158,0xb94b22964461111e,0x50501e16151124b4,0x11d7d16b146b1e10,0x41b1b11b11161611,0x44242bbbb429e191,0xb94b229116556146,0x40401e14111624b4,0xb0e4b7e100461df0,0xe908fe146e10e4bd,0x4b29295292291e11,0xe10292290292290e,0x4b4e2322df221e55,0x28282e282882220e,0x1e0222970df2244e,0x405050222561df22,0x93f6e25ae2aaf404,0xe20e4b0404050522,0x222422df2221e542,0x2220e4b6b2e26b2a,0x21b21b1b1e252225,0x82df4221b21b1b4e,0x52e0222f60df22c,0x40440222661df225,0xe205057e256e2baf,0x440461df422b1f2,0x12b10e4b1e5251e2,0x6b17b17b16b12b2e,0x1b11b111613133e1,0x62e47e14de101141,0xe407e142e11e01e4,0x6b14711e042e0401,0x641b111b4b006b44,0xf9941b1b41b11064,0x3f73f7018f04490d,0x242490df74247747,0x9022900655644644,0xf446499044066cc0,0x2522df22b244961d,0xab2db2db2ab22b22,0x82221b24b24b21b2,0xe2421b21b2125282,0x5052e0222490df2,0x259e2cc2238f4044,0x2cc1e2040405055e,0xc5b3242e251e21e5,0x5b1b8b8b88b8b831,0x998b88188b18b188,0x5b0b1c5b8b1c5005,0x1c2e8b0e1c8b5b1c,0xb98bdaf8b91c0e5b,0x5b5b65b65b75b8b8,0x1c5b78b9371df8b9,0xf7722df5b2b70e8b,0x8bdb8bab8b2b5b41,0xb8b1b8b85bab8bdb,0x8b1b8b1b8b1788b1,0x4b74b5b268bdaf0e,0xe8b1a0df8b8b25b,0x8b0b660b5b0b1c5b,0x67671df76071df2e,0x8b1a0df6e8b171df,0x1e8b7af8b1c5b66e,0x61e8bfaf8b65b75b,0x8558351c33e8b1e,0x588188518c1584b0,0xc01c051c9968b8b5,0x2e525251c1c60e1,0x5509c09022964460,0x2b265559c5959660,0xb2ab22b222822df2,0x4b24b2282ab2db2d,0x22524b24b2128822,0xf90df2e2421b21b2,0xdf404405052e0222,0x55e259e29c22871,0x1e5229c2e2040405,0x8ab8388242e251e2,0x2b300fe87b8ab87b,0xe89e31e85e32b333,0xb8b6b96b8b8b9811,0x913e8253c93c0298,0x818c98c198b1918b,0x97b9ab90223e8b5e,0x952922991197b9ab,0x92b1022b11e3c292,0xe3c0010010102e12,0x29028982290e3c22,0x9193c13c026b96b2,0xe3c1e513e3c19191,0x1e3c22]) (by decide +kernel)
def n41_d8_2 := decStates xRoots6 wBank 9 48 [0x3f061f0bf0b820bd,0x6054bf3e0fe043e1,0x6020a97e010a95e0,0x710fe0d7113e151f,0x76040617e110617a,0x42fc040c2fc080c2,0x184f85c185f9001,0x9830be00030bf00,0x689fa28fe01a295e,0x60082cbe5d0fe0d5,0x17e020597e010595,0xb2fc000b27c5a0b,0x40c578040c47800,0x7000189f068189f0,0x4402568187f030b,0x2f02004af02004bf,0x95e2d0097e02009,0x6012fc80012bc5a0,0x24785c025785,0x1f290349f00004af,0x146069]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_2 : LevelN true n41_T 8 n41_d8_2 := n41_g8 (decHints n41_P 3840 [0xb8ab87b8ab2e8388,0x332b3332b2e3be87,0x2122232e3c3e31e8,0x2e3c04041e81253f,0x8426b26b22283c82,0x8331e3c23c883c8e,0x3133397b7b9e5f39,0x19193109095b95b9,0x33191919191313e3,0x9983905b1317e313,0xb98b91313332b338,0x96e3eaf91e359095,0x95b95b91311e31e,0xb5b91c5b913331c9,0x9db9db9ab93eaf35,0x91b5b04f9311e3ab,0xb94b029622df5b1b,0x3e3911908fe321c4,0x912e3fb909fb95b9,0xff71df5e31919191,0x8f191b195bfd0048,0x39a19ec990e7b997,0x1911090911791df3,0x911191e1919a1119,0xf05b11193b98e191,0xae81dfa11100681d,0x7b7b3b3b6b7ce1df,0xaa6b6ba81df3b7b7,0xd1df73737c71df7a,0x3d1df71e0581df72,0xe7aa111a1a7a7aaa,0x7a00881df981dfa2,0x7a11a11a1aa1aa1a,0x13ba01a01781dfa1,0xe3b77b81df3b3b1,0x71d81dfc81df3b00,0x6ba97007101085f1,0x992b116b6b993b99,0xa19a49091117969a,0xa775ba9a91391df9,0x7999799ec993b999,0x195b179790911179,0x1dfa5b5b091df75b,0xdb9dbdb3b9ab9a39,0x8704f9aa9ababec9,0x4b029111c12df789,0xa11a1a91aa1274b9,0x1a01a71a5b1a1711,0x93b3b97ec99119a0,0x1910bf93b909795b,0x5b71919119119e1f,0x91df8afa7700775b,0x2df022111a5ba001,0x2201e27b27b22280,0x2202220222023232,0xe211691df1211e20,0x10102e122102108,0x101e253e21120010,0x9ab90221e5101010,0x98229029ab9db9db,0x1e1021b91b229028,0x10010102e129102,0x2922991192210210,0x9191919292929295,0xb205e21e51191191,0x9ec9ec9ab97b68f7,0xc9338383330e7bab,0xbb29ecbb6b96b3be,0xdfec0e7b2bb6d96d,0x1fe7b68f4e7b5a1,0xbb9eb93b90e7b1e9,0x9bb9bb93b93e3ec9,0xbecbb3becec5e3bb,0x32b82b3338918313,0x1318881e32b32b88,0x5f932b3319191919,0x3e32bf13332b32be,0x9311e391197b97b9,0x913133309095b95b,0x932bf305b1919191,0x32b3832b82b33191,0xdf1910bf91383833,0x2b4e318c98c19f12,0xe900fe32b3f91df3,0x3fb909fb95b93e31,0x5e31c9095b95b931,0xb81f00891df991df,0x1b2ba916b916b115,0x9a112b12b1b1b12b,0x19191110e1b19191,0xe12b12b78f912b11,0x3b97bec997b97b96,0x190909115af33919,0xbf00a91df05b1911,0x104f793383b3b834,0xb1b7388317166916,0x2b334bf333577571,0x19337b97b92e32b3,0xc91df3335b3319,0x8bb0830aa35b330b,0x12115f7910122933,0x200e4b0204073883,0x92e32b32b3303332,0x331919337b97b,0x1e30cf5b5bc91df3,0xb5ba58f00d91df30,0x5baa06b03b5b3b06,0x5bb12df055b5048f,0x5b2070f5bae2df02,0x5b1b0191dfa681df,0xa0aa0aa0a01b1ba,0xaa0aa0a0a0aa058f,0xc3b5b005baa0a5b0,0xba5b5ba3bec5e3be,0x5b63f05b0891df5,0xf0a5b0a91df5b05b,0x5ba0bcd0df0bb91d,0xf006b3b06b2e0a5b,0xcb9101229050f71d,0x1b01b8af7012180f,0x4b4b04b4b022001b,0xec4e02b02b3e0220,0x7becec97b3b7b93b,0x19190991df3b003b,0x1df3e8f3c91df3e0,0xb5b3e05b000b00d9,0xb6e1331db3e2b1e7,0xf10e2b9e7b68f6e7,0x34bf6e1338e1332b,0xe31e058f0303035b,0x7b3b6b7de1df30b1,0x10bc71df76b3b7b7,0x7aa1df73a30b0b17,0x7a7a7a73a30b7070,0x4fe37a77a7a3e3a,0x1e33b773b3e31e3b,0x3bab7362e37d777d,0x10b04f7ab3bdb7db,0x4b7261e3a30b0b17,0xe31e3b08fe3264b7,0x76671e3677676673,0x1e36a66a67e36776,0x27b27b222902df32,0x223239f1df21212e,0xa1df3e2323422242,0x2fe343e23e3222b,0x4041e31e23e31e2,0xb2db2db2ab2322e3,0x323312df2121222a,0x20bfe3421b21b222,0x204041e35e23e31e,0x3241e27e322214f2,0x7b37b831b31b1b83,0x331b1e30e2b1e31e,0x3a7a71e7b3e31b1b,0xa77a60e2ba383833,0x47f2e3de7b32e7b6,0x7694f7a6a6ea1df7,0xb1df1b1dfa69e367,0xb33a660fd7fa6a60,0xb1e31e7b37b31b31,0xa781df1e7b1e30e2,0x1dfda1dfa2e3a89f,0x7b32e7baedd7faca,0xd7ffa1df57f2e35e,0xb0b661e3f51dfd7f,0x304f90b6b1e3b6b6,0xb939342f37f0b30b,0xb1b7110b90b10b10,0xaaa2ba2baa400471,0x8aaea1df7aa76161,0x3b0b7b8eb87b3b7b,0xcf0becf8880b0b66,0x62f0b110b500511f,0xa2b1df3b1dfa1661,0x2959bb5bb529505a,0x6119119393000303,0x2b02b0024b4b2644,0x800fa1df61e01510,0x8880500557b87b,0x1e5051002e105050,0xf0b6b53e3b6b6b0b,0xaaa0b0b27f0e0b48,0x1b6aa25a1f0e0b25,0x5554ea5aaa5aa1b6,0xaaa6a6aaa5aaa55a,0x550b53b53b50b1df,0xba5655eb53b553b5,0x4b1df522f0b50b50,0xe5aa662b1dfa516f,0xb6b555a14f656561,0xf71df6b3b53b56,0x20f50b353225000b,0x4b0b22561b1b6323,0x505a2254b4b0b4b,0x1b1df6a6652ba2b5,0xb8587b57b8555aa5,0xb1df154f15001e57,0xe58585514f14f563,0xbca514f060655001,0xe3b0f1dfa1c1dfaa,0xfb1df481df5b1df2,0xb0b9a1df7b1df75f,0xea881df5ea9b1df0,0xb1df2e3bca1df05f,0x6f0b0bcb1df1e3ba,0x1f1dfa2c1dfa0009,0xdf47b47b7b3b46b4,0x10581df46b6b6b1,0xa1df40d1df8b1df1,0xe4aa41d1df63436a,0x67aa00981df747a1,0xaa0a4bc0a00a076,0xa0da1dfa06a2e0a4,0xb1df43b004a0a0a0,0xbc0bc03b43b3b46b,0xb1df0060db1df3b4,0xdf4061df0bc0bc0e,0xa2e20b4bc0bc00c1,0x27b27b7b1e2a02df,0x8f1df21212225d22,0xe2a2202252323222,0x224c1df222dc1df8,0x1df41e2422522252,0x405052e0222a226c,0x405051e256e2a404,0x2a221e504403c1df,0x226b6b1e23b2226b,0x22112df2223a2df2,0x2512df42e2522252,0x2a2221e51ea222a2,0x56e2a2e42a2fc1df,0x1e53e25d2223b2e2,0xf42290f2ec1df222,0x5225252221e4ac1d,0x22afc1dfabc4221e,0x1df2cc1df25d223b,0xaa2a6c1df452525c,0xb2aa4a4aa553ea2a,0x42423b5255d23b23,0xaa44cafab0f551bf,0xbdb22ab27c225456,0x121222abab22db2d,0x2252828222212df2,0x405052e0222a2e20,0xe258e2a2a222a404,0x20440bc1df405059,0x52221e522bc2bc22,0x7b22bc242242e252,0xf3bb81df1e6b7b6b,0xb1dfbb1df1e33b5c,0xb3ce7b3b71f6d3ba,0x31e6b0e7b1e6b3e7,0xe3d5f6d6d4d1df1e,0xa04f9788b8b838b1,0xbf97a9a41f1c7a0b,0xb333883972f1710,0x32b3359c00b01bf5,0x7b6b1e38b8b4e32b,0xdf31331e8b337b6b,0x1b1b8b6d1df8b5d1,0x4071df8b1c1b1b8b,0xdf8b9d1df1333400,0xe3772af8b18b1ad1,0xb8bbd1dfcd1df8b1,0xb0b8b38b38bd0f08,0xa0bc71dfb71df8bf,0x1dfc81dfa0ba3f1c,0xb1df1e30b3cf11d8,0xb4e30bbd00cb1dfd,0xb6b8b02fe32b3332,0xb118b7bfb6b8b7bf,0x311e3fb8b08b3e3f,0xf1c1e08d1df7d1df,0x4a0df1013e3871d,0xe6b0e1b1e314a0df,0x172b1e12ba2b7a71,0xfbc1dfa2e7aa111a,0xe6ba6b6ba7a00ca,0x1ce1dfbe1dfaa2b1,0xa17a11a11a1a7a2b,0xb0e6ba01a01ea1df,0xb6e6b7b2e6b7b3b7,0x76d1df70e1b1e6b3,0x1e00e1df79cf7373,0x71ad1df9d1df38f7,0x49047007101077f1,0x691192943e029494,0x24b4b04b22411655,0x144016002b02b00,0x1e4647b6b7b6b00,0xb1b00e1df4003340,0x11010110001b1b01,0xe02e1df046446100,0x581df04bbbb4043,0xdf04c667d0110a2e,0x2b10010011e0eb1,0x1df01002e1002b10,0xb07b06b0001001fa,0x464d1df401107b06,0x30308d1df5e0bbbb,0x1100011101011100,0x3a7a71e6b0e1b1e0,0x3332b38332b82b33,0x36b6b6a77a6a3838,0xe1df6332b2e30e6b,0xe6b7b4e6bce32b3d,0x1df71e6b32e6b7b0,0x67761e3170b6166d,0xb606066e1df60e1b,0x40b0078448341e30,0x883224ebf47a4722,0x3324b4b74b224333,0xb6b1e3442e32b32b,0x4071712e4337b6b7,0xb1b46e1df4430470,0x305e367f441b1b41,0x3434bc0407e1df44,0xaa1df40b007470b4,0xc1df41e3a449f7a7,0x2b3332b8e34bc000,0xb47b46b4bb004be3,0xd1df440043e37b46,0xbc001e3101cf7108,0xe1b3305e303aaf00,0x4b8ea191dfa1e6b0,0xea0e6ba6b6ba4baa,0xdfee1dfaaa0b1df6,0x6b6b3b6e6b1ea0f1,0xf0b0bbd1df0e6b3b,0xf26f8e1dffd1df40,0x1b0bd6f0b5e1dfc3,0x67aa008af71e6b0e,0x4b002b4b2b7a476,0xa44b4ba04ba0a42b,0xa06a2e00e6ba6b6b,0xffe1dfaa2b01b1df,0xa0a0a0a4a2b01f1d,0x3b7b0e6b3b6e6ba0,0xd1df5e6b7b2e6b7b,0xfc1f100e1df4060c,0xbc0bc02e1df01034,0x5f6366e1df4baf0,0xb4bc0bc07e1df434,0x113e20001110e1b0,0x204c1df20202121,0x222b14b04b02b10,0xf03030002e27b07b,0x4f1df00040003f1d,0x101011011021001,0x5f1df20112001001,0x16f1df04242bb525,0x45601017f1df0010,0x23002002e2301e35,0x34b32b30020522e3,0x227b07b0222b34b,0x50003230010100,0x523e3020204fe350,0x1e31e01e352]) (by decide +kernel)
def n41_d8_3 := decStates xRoots6 wBank 9 48 [0x3d088349d440349f,0x697e040693e11069,0x40d2fc040d27c080,0xf01a4f8b41a4f80,0x1f0b8349f200349f,0x7d187f290fe00069,0xfe9c17d103fa205,0x783f8c87f608fec4,0x40897a851ff7c3fa,0x426112f45a112f40,0x5f8e0224e85c225e,0x28bf010a8bf020a8,0x702224bf150fe401,0x10bb01010bf448f,0x270217e2d0217e02,0x7c80042fc26042fc,0x5f800084f85c085,0x10af1c0109f0001,0x1302176390216e33,0x561fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_3 : LevelN true n41_T 8 n41_d8_3 := n41_g8 (decHints n41_P 3710 [0x20002024202423e0,0xdf42200420042000,0xb04b02b0422006c1,0x227b07b0222b04,0x1e2403032e01010,0x6525420202ce0200,0xbdd7b54545e04242,0x35f1df2af1df2e27,0x2fe7b5d4245d21e,0xe342420e7b5d25d2,0x27b27b1e35d445d1,0x2922df222ab2e2ab,0x233838333d02df22,0x209fe7b426b26b22,0x9e20e7b1e20e7bdd,0x22dd2dd2221e41e3,0x539c3224242229e3,0x1df1000250025050,0x1bf51e36f1df01ff,0x3332b4e3412df050,0xb257bfb2500fe32b,0xfb5653e3fb1157bf,0x6cf1dfbf1df311e3,0xdf13e3171df1c464,0xe3c7f161ef1dfdf1,0x2520002928508301,0xdf901252df109090,0x1e308b8b53883e02,0x7b2339c04e32b32b,0x44631335005337b2,0x254b4b04b4b02256,0x9c009c0100613332,0x404acc050051e31,0x1202df1000240024,0x3c1df404047f1df0,0x1a41aa1a0a40cafa,0x11a11a1aa2b1aa2b,0xb7b3b24aa1a41a16,0x1147b3b5d5d247b3,0x7d4e43b3b465d43b,0x1acfd9f3636cf1df,0xf161ef1dfdf1df11,0xb006446114441111,0x902420002926b406,0x2df901982df1090,0xb01bbc1df400404f,0x2e02b02b001101b1,0x427b3b7b201cc001,0x16336044004647b2,0x244b4b04b4b02241,0x4400410101401062,0x4e20e4ba040008f0,0xdf12122b1e12b22b,0x122102108e211592,0x2222b1802df2022b,0xb2220010010102e1,0x1e253e21127b2227,0x222023232220e4b,0x11e5101010100222,0x2e1691df1211e210,0x1df20020ba1df210,0xb14b12bae10020dc,0x7b1117b12ce14b12,0x14242bb525af1df2,0x1202df2e1ff1df1e,0xdf1e13131402df2e,0x611a41e1502df602,0x6256562e5363545,0x8e36454651e30625,0x3b53b59e32b3332b,0x5453e37b6257b625,0x1e3166616cf1df64,0xe4b3345e3436446,0x2b3332224a2df3e2,0x38383332b38332b8,0x2df2332b8e343e2,0xb2227b4e2ae32b39,0x125f0df214e23e37,0x242220e4b04041e3,0x2e26b20e4b1e3422,0x2df2225a2df2226b,0xb2a2225222522201,0xb2e22b21b222b1b2,0x2a22512df4221b21,0xdf2a22b25052e022,0x2a404402222b2a02,0x5d2227b27b22256e,0xf2122205051e27b2,0x3222044008f412e0,0xb02b10e4b1e53252,0xdb9db9ab92b14b94,0x2df0898009229ab9,0xc02df01b91b009b0,0x2b2b024b94b112b1,0x101011011091001,0x9119021001001001,0x94949bb595d02df9,0xdf90191e02df9292,0x6211911290191f02,0x12df22002545,0xab22b34b34b32b32,0x101000ab2db0db0,0xb3501b01b0003230,0xe32b2b334b34b332,0xe252523e302020af,0x2e30200021e01e31,0xb04b002000523e32,0x1df44042e0404004,0xa062e0a40aa0a6c,0xb465d43b004aa0a4,0xa060412df1e43b3,0x4b04b02b0644604,0xab2db0db0ab22b,0x1e2408082e01010,0x2b021b1b001b002b,0x22e02ce0200022b,0x4242426525420202,0x4022e025e0420202,0x2df242421e042545,0xaa00e4b2421e051,0xaaa0a4a0a062e0a4,0x4042e040409e1df,0x3b004a7c1df40a4a,0x12df1e43b3b465d4,0x32b36446040a0606,0x1db1ab10cfe32b33,0x32b383832b3ab1db,0x8a1df11b11b11131,0x3e31e1214b14b111,0x1e3131e0eb0b0beb,0x31e0b12df05e35e1,0x13e3e90dfbb33313,0xb1db1db1ab103fe3,0x2b3332b383832b3a,0x8f11b11b111332b3,0xe31e1214b14b1118,0x11e31e0eb0b0beb3,0xb11e0d12df05e35e,0xdb1ab0dfe12b1112,0x11b11b12b1ab1db1,0x11381df18181112b,0x3b1e1214b14b111a,0xe075b5b73b3b77ec,0x75b5b7be1f12df11,0x1dfa0afe11e0a2e0,0xab1db1db1ab4e1ae,0x2b11b1b111b12b11,0xb1e1281df1818111,0xb14b111a112b12b2,0xba1e3bec3b1e1214,0xbe1122df11e0a5b5,0x2b11e0a2e0a5b5ba,0x1db1ab0bfe12b111,0xb14b14b12b1ab1db,0xb11b111518181112,0x5e252e21e1211411,0x1202e201e21e5be1,0xdb1ab1702df20efe,0x14b14b12b1ab1db1,0x11181df18181112b,0xb1e1591df11b11b1,0x2df21e12112b12b2,0xe11e24242bb52522,0x22000322df25456b,0x38883882000422df,0x31e8385e37b3337b,0xe8db8ab8db8ab89e,0xb96b8b8b9831f03f,0x256d96d1c298b8b6,0x8b8b98b8b931f3e8,0x853a0df93a0df1c9,0x2926f2df293e8b5e,0xb9297b2c22df27b9,0x24d1df2e41e59bbb,0x29ab929ab9222dd2,0x22922929295221e9,0xb229528982296d29,0x9495959222426b96,0x45e21e522292dd24,0xb68f7b7b68f9e7b2,0xbabeb6cebbbebde7,0xb0e7b6c6cabeb6cb,0xb6cebbbebeb3b3be,0x2ebb3b3b6c3e30e7,0x3383b22df3a22df3,0x6b3b6b3b6c6c3388,0xb6dbb6dbb2bb6cbb,0xb6cbb3b6c6c5e32b,0xb3337b2e38883883,0xab2e89e31e838337,0xf222ae8db8ab8db8,0x87f2e82279f2d22d,0x222828222dd221e4,0x1e28828e8426b26b,0x7b1e0cdd04fe7b24,0xc1e32e0c3b3b0c0e,0x3dd6d6ddd0c3b3b0,0xc0c3b0c0c1e3dd2e,0x3542df392a0df3b0,0x9e22df90b132df99,0x98bf1df3d5d1df8b,0x92a0df3e989861f9,0x9341df33f96991b9,0xb8b930f99959098b,0x99696979daf8b998,0x19a90df8b8b978b9,0x90b232df991272df,0xb3b996b7d778b0b9,0x8b99680df1e96b96,0xf8b99b9699899799,0x9532df699949097a,0xb97969798b91af79,0xb8b8bf22df78b998,0x778b7667730b38b0,0x8b98b88b83b78b86,0xb9b719b76668b8b9,0x696665665faf8b79,0xe8b1e68b68b8b76,0x98b680df8b98b8b6,0xb4b2df032df2b98b,0x90b332df904f92b0,0x66d1df2e8b0b660b,0xab9cf1df67432df7,0xb8bab9db680dfdb9,0xdf8b98b8b2e9db9a,0x98b98b98b98b9680,0x98bdaf8b9b1af766,0x930f969264b94b72,0x1e61e8b69798b98b,0x642df390a0df3e8b,0x9932df90a32df993,0x3e989853d7d1df5b,0x8b900945f994b995,0x95b9490999595b9,0xc595b9995922999c,0x292670df295b5999,0x9292b26b2df22b9,0x8d1df40440505090,0xab9db9ab92229c22,0x92929529222e9db9,0x1b22902251f29292,0x9090909222421b9,0x45e21e5222929c29,0x391372df19290df2,0x90be32df993942df,0x6bdf1df3d9d1df8b,0x3e989861f99896b9,0xb91b1b88b99290df,0xe1b9911998981b1,0x8881e949097af8b9,0x1590911341df33f9,0x8b198b152f02f196,0xb32df3d8b6979f3f,0xb98b290df8b98b8b,0x2df99a0bc32dfa98,0x60b0bf90b552dfd3,0xdf76ad1df2e8b0b6,0xdf3e9ef1df67142,0xdf8b98b8b998b929,0x98b98b98b98b9290,0x2f02f891b91b1b89,0xf8b1b91b8b8b99b5,0x8242df696979371d,0xc798bf3f8b23f789,0x8b8b1e61e8b68c98,0x902e8bf32df042df,0x1e91e09093039101,0xb94b4b8299599898,0x95b94911998984b4,0x88998c992290e4b9,0x9190111098b90098,0xeaf94e305199c010,0xeb3e393f91df9333,0xb3e3fb8fb8fbebfb,0xf1c0b0b132df1312,0x383833381c00a32d,0xa0df1c1cc32df11e,0x1c8b8b442df38835,0x2b3313f742df5005,0xb1e3132bf12e32b3,0x818fb11eb7beb7be,0x1caa332df314e3fb,0xb1e32df1312e31e0,0x1842df3883101010,0x3830a42df101018b,0xb91b1b0e8b99e8be,0xb8b8b8c0f19b11b1,0x195665faf8b1c0e1,0x8b8bc0f888166966,0x88b8850058888b66,0xc2299e8be3838b8b,0x6801214b4b94b4b1,0x5192250e4b1c2644,0x60888145f59852df,0x68b8b580559c51c6,0x8b61f8b8b65801e8,0xb7b2df742dfa5b0e,0xdfa42df5b48f5ba0,0x550b891df5b0b652,0x50bf42dfb42df50b,0x6b8bbd1df2e8b1bf,0xb8b61f8e8b6b0e8b,0x3f82f5554e8b61f8,0xbbe2dfc42df259bb,0xb1b8b1b0e8b25ad5,0xf82f555152df58b8,0xf5b952dfd42df5b3,0x32df8bb32df8b503,0x8b9c2e8b1e52e8bf,0x71df08b2df08b61f,0x52df3991df752dff,0x50b9c5cd1df8b530,0xf58b858b8b6b8b6b,0x2900552e8b88b861,0x25c2f592f2df51c2,0x4b9c2258b1b1b8b2,0x905502254b4b5b4b,0xb3d1a0f59a52df51,0x9c59c58b8b042df8,0x8b01e5858559c55b,0xb3332b4e38b9c03e,0x7bfb0ceb9c02fe32,0xe3fb11eb7bfb0ceb,0x3fb00ebfb0b0bfb3,0xba0b432df3d311e,0x4b09c3d671df1ca,0x42df3d13e39c1c4b,0x18c08c1076f10b11,0xb9c00e42df9c5e3,0x38bbe32b3332b4e3,0x8b6b8b7b8b6b8b3e,0x35e8b3e38b118b7b,0x8b1b8b1b0e8b311e,0x8b13e3461e045b8b,0x5f0b5f108b18b18b,0x38883883e8b5e31b,0x1df08fe89e31e87e,0x95b95b9d61df8c6,0x52df05e85e181809,0x3332b332b4e31e01,0xebfbebfbebde32bf,0xbfb0b0bfb3e3fb11,0xbe22df311e3fb00e,0x331c00932df1c0b0,0xb1452df352df3838,0x5e318c08c1072f10,0xbd1f00652df752df,0x32b3332b38883880,0xb8db8ab89e31e87e,0x884b84b0afe8db8a,0x61df5b1b91b4f7f9,0xf95e8224b94b029f,0x29651df04940b52d,0x52df25e8228c98c0,0x29c00c]) (by decide +kernel)
def n41_d8_4 := decStates xRoots6 wBank 9 48 [0x7fbf1fe763f9587b,0x701138bf420fea11,0x8bf270fe002713,0x130117e0e0117e2d,0x7c34022fc2e022fc,0x4478e4045f9c4045,0x89f00008af0000,0x2f000b49f600fe38,0x78987fe00fe33169,0xfe6f1ff843ff047,0x7f180fe131817e3c,0x78dc7f098dcbf138,0x17ec31ff863f8387,0x1327c2e132fc8013,0x424f800265f800,0x43f8e0804f8847f0,0x2882e5f9742e5fd0,0x7f1985caf0005c9f,0xe20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_4 : LevelN true n41_T 8 n41_d8_4 := n41_g8 (decHints n41_P 4055 [0x89e31e81e3888388,0xe61df44632df04fe,0xcd52df25e828c8c2,0x521a80df5129c8c8,0xe1181df52b1552b1,0x1dd1df616415152,0xb5ab2db5ab25219c,0x252525525525112d,0x5111854b14b1851e,0xb04b022551b51b56,0x5121416115115224,0x522200221e5150,0x2b3332b388838826,0x8db8ab89e31e85e3,0x81b81b06fe8db8ab,0x98b8b1b91b8b8b98,0x8b93e8254b94b1c2,0x9480df1c98b8b98b,0x8b13e8b5e85480df,0xdf72b18b8b1e80df,0x2e1281df5b2b19b2,0xd1df8b18b8b10b16,0xb002df01062df01e,0xbdb8bab8bdb8bab8,0x6e8be80df3e8b118,0xe8b11185b1b11b18,0xb025b8b8b1b8b1b0,0x8b115b118b264b04,0x60063e8b101018b1,0x3332b38883883e8b,0xb8ab89e31e85e32b,0x2b2b07fe8db8ab8d,0x1b5b162df98182b8,0x94b029b61df5b1b9,0x91662df914e8254b,0x80df9380df19b2f1,0xf0f00762df55e813,0x991472df19590df5,0x6b47744c990a62df,0x50df1e96b96b3b99,0x90d994b99699299d,0x969599949009696,0x41e949692299cc09,0x3e2d50df224498f4,0xb62df5b22a20c2df,0x22c62df221e55b4c,0xb2226b2fd1df2e42,0xd9e258e26b26b23,0x50af42e252225222,0x498f42e2d62df21e,0xdf294221e51e21e,0xb21c2df22b9292d5,0x4044050509009292,0x9ab9222cc220e1df,0xe9db9ab2ab9db2db,0x2929292929529222,0x222022528982290d,0x5229cc2909090909,0x101910190245e21e,0x6b9299bb9992e099,0x91b4b1b2996996b9,0x16959991b91b4b4b,0x909992290e4b991,0x90109110090e1b99,0xaa00f62df0419011,0x9aa9a391df9a1a91,0xe3baabe1df7aa799,0xc6b0e3b6b3b6c6c2,0xf2b11aa3b6c3b6b6,0xdf1116af0b0b232d,0x1b11ba1b18f00a62,0xf1aa1b9fd32dfaa1,0x10e1ba737f66072d,0x72df672dfa400411,0xb3b8e12b12b11aa5,0x16b7b6c6c3b7b3b7,0x2dfa1a1a3b6c3b6b,0x111e011641df3333,0x172df1a111e32dfa,0x10101110e1b17161,0x34a70df00772df0a,0x441710b0b732c2df,0xb4848670df748477,0xdf47229446446b46,0x88866224f6f496e2,0x40e4b7200741df67,0x47044066191922,0xdf4440064441b1b4,0x1aa72ba2baa44972,0x87b77b867766a616,0x3b6b66b66b667b87,0x69f9f678881e63b6,0x8cf67889886162df,0xf6992f6116500511,0x116616cf6191662d,0x2df66400461b1b61,0xb0b730b30b0b66d7,0xeb867760b1610b60,0xb66b667878990df7,0x2df69663b63b6b66,0x665679b69b688953,0x11b61b69242df695,0xb2e69976669b611b,0x6e72df66400411b1,0x8bb7eb8ae1313116,0x13b6b16b16b66787,0x119b19b6886163b,0x61916119b1e1611e,0xf72df06101011b1b,0xdfa0e6b7bf6b6b00,0xdf091dfa3c2df572,0x91dfaa772dfaa191,0xdfa2b1dfad72dfaa,0xafac1dfa682df182,0xb7bf9e6b7bf6b6bc,0xdf0e1b0e6b7bf6b6,0x8fa5f07fe72dff22,0xfd3f4bcc4b082df9,0x5ff72dff32dfb32d,0xf382df98f95fc9f3,0x2dfd3fd4fc4fa82d,0xb6b8bfcbf482df87,0xdf672df00e6b7bf6,0x600a00a08af704c2,0x82df282df03b1df0,0xa0cc0a0bc1df407,0xbf9e6b7bf6b6b08f,0xe1b8e6b7bf6b6b7,0x4b04b4bcc747667,0xb4bcc04bcc098f41,0x60042df3d961df44,0x4f3db82df10497f0,0xcc0cc0f62df010e,0x972df44664461df,0xaa10e1b65f4cc0cc,0x1a1a72b1aa2b1aa1,0xca0a71aa1a1711a1,0x3b3b7b3b7b3b3b7c,0xc3b3b113b7b70c0c,0xb003b7aa73b3b770,0xf73737432df7aaa3,0x4b04b0cc7111841d,0x17f171142df3dcc7,0x7cc101cc011aaa11,0x582dfcca77002e,0x2b1421980df41a7a,0x152e1591df42b144,0x1cc011e1df414416,0x12db4ab2db4ab242,0x41e2424265254241,0x585641b44b14b11b,0x1b401b0242111448,0x421141141516221b,0x226004254541cc01,0xdf1e2400c82df24,0xe022a25c2df3e217,0x40222492df225052,0x6b2226b22e1df404,0x252220e4b7e258e2,0x2121b21b1b1e2522,0x5050af4221b21b2e,0x40f62df411e21220,0x10010e4b1e51e204,0x2e1002b1002b100,0xb06b000100140001,0x462e401107b06b07,0xb04000303045e01e,0x1401010111001b01,0x2e01e41100011010,0x22b2e12210211e04,0x10010101222b10,0xdb2ab22112221021,0x14b6e252e2db2ab2,0x10010101b14b21b,0x282822211211210,0x1e5111021b21b222,0x9b1d90df9b1205e2,0xc2df892df2b2e19b,0x9b10b16188f72b1a,0x92df013e1df9b19b,0x9b9b119b302df01c,0xb9bdbd90dfdb9bab,0xdf2e9bdb9bab9ba,0x811b9b9b004e9bd9,0x9b161342df811b9b,0xb9b8b71010119b11,0xb0261119b9b1b9b1,0xe9b992df9b264b04,0xdfb92df9b9b60061,0x38883880e9b00a92,0xe31e8332b3332b4e,0x8db8ab8db8ab2e89,0xb888105e19b105fe,0x11b11b19b1881b81,0xb05e8114b14b1211,0x22b2e12210211e09,0x10010101222b10,0xdb2ab22112221021,0x14b8e252e2db2ab2,0x1010108124b2828,0xb24b222112221121,0x111021b21b222024,0x8388202e201e21e5,0xe8332b3332b6e388,0x8ab8db8ab6e89e31,0x111882df107fe8db,0x4b88811011121114,0xb11b1792df1884b8,0x7e8114b14b121111,0x12bae12000f92df2,0x1ab03fe14b12b14b,0x25922df2db1ab1db,0x2df1e11e24242bb5,0xdf23e1982df2e125,0x181810a2df3e1592,0x11b12a2df1a2df1e,0x14b12b2b1e11b1b1,0x4a2df254562b14b1,0xe320005a2df22000,0xbeb3e31332b32b12,0xdf3bbfb11eb7beb7,0xe32b32b32b2e3a22,0xaa7a2df318331311,0xda2df1311e31e01c,0xe30ea2df101010b1,0x1eb02fe32b3332b8,0xbabebdbfbabebfb1,0xb2e3b22df32d3dbf,0x383fb00ebfb0b0bf,0x172df12e32b3832b,0x6a2df313101010b1,0xf1c1b0b1b0b8a2df,0x1c4b04b02ba2df39,0xfa2df0b2df5e32,0xeaf33e5f8e30b91f,0xbabebfb11eb00fe3,0xfb3e3dbfbabebdbf,0xb383fb00ebfb0b0b,0x1372df12e32b3832,0x32b32b333101010b,0xb1b0b3b2df2b2df3,0xb025b2df41f1c1b0,0xf8b2df5e321c4b04,0x2b3e10b44f007b2d,0x3b7b3b7b3b4e12b1,0x3b6c3b113b7b6c6c,0x11352dfa112b12b1,0x1a9f337a2df1b1a1,0x1a1e171da2df1e01,0x100cb2df0a101011,0xaa2b11a11a1aa1aa,0x1a71aa1a171a72b1,0x3bab73b113ba01a0,0xb7ab6cab3bdb3bdb,0xb7aa73b3b776c3bd,0xb11ba2b11b73b003,0x6f171452df842df2,0xa2df7101011a117c,0x27111c01df787878,0xa77002e7274b04b0,0x1a7a00db2dfeb2df,0xa78f1a11aa1aa1aa,0xa1aaa1a1a1391dfa,0x13ba01a01ce1dfaa,0xbdb3bdb3bab3b3b1,0xb6c3bdb3bab6cab3,0xa1ba3b003b1ea1e3,0x42dfa2b11ba2b11b,0x11ac8f10b1552df9,0xa2df9a2df101011a,0x1ea42f32f80b80ba,0x2fb2df1112b12b2b,0x2df1ea299f4b04b0,0x2df4c2dfaa0b002c,0x2e1221021aaa003c,0x10101222b1022b,0xab22112221021001,0x6e252e2db2ab2db2,0x10102b14b22b14b,0x2828222112112101,0xe5111021b21b2220,0x1101021001205e21,0x1001001010122201,0x112802df2021002,0x2df2db0ab2db0ab2,0xb01e24242bb525c2,0x1010102b14b02b14,0x80ca2df011011210,0x1b01b0bb2df00080,0x1112b12b2b002200,0x5c2df220025456,0xb32b4bf34bf2e320,0x3b7b3b3b83b82e32,0x3310b1332df1e37b,0xb1618a2df77a2df,0x571b1b7388317166,0xb007c2df333a577,0xb32b0302e3aa3a33,0xbeb7bebbb8082e32,0x1220003310101e37,0x738831214cf7010,0x2df302200e4b0204,0xdf301e3201dfaa7c,0xa0aa0aa0aa008c2,0xaa0a0a058fa058f,0x3b3b003baa0aa0aa,0x3b6c0e3b6b03b06b,0x42dfaa01ea3b6c5e,0x2df4af00b0652dfa,0xaa0772dfa074f0b6,0x50b50fa2dfea2df0,0xce2df02ab2df27f0,0xfacb2dfa20bbff1f,0xfa01b1baa1b0db2d,0xe01ea0b09f0b6c2d,0x3b6b06b4e02b02b8,0x6c3b7b3b7b3b3b6c,0x52df003b003b7b6c,0x500b2df3e0101007,0x1ad0dfcb01012200,0x1b1b01beb2df7012,0x204b4b04b4b02200,0x8c2df3f8f37c2df2,0xdf22a3e0a000b00,0xdf0b6c2df0b22282,0xf2df20e2df222b91,0xc2df221e522a2a28,0xb2e25e1df2e4222b,0x54e26b26b23b2226,0x22cf0df25e2dfae2,0xdf4222cc2df221e5,0x55f42e25221e4872,0xdf224221e52e252,0xdf0b7c2df0b22282,0x2df21e2df22b2c91,0x2e41e5222b22b29f,0x2ab5e2f5f226e1df,0xe2db2ab2ab2db2db,0xe512df0df218e252,0x42252e2f5f221e41,0xe3244e25221e5222,0xb32b3af2df6332b8,0x67b63b71e3b6be32,0x773b76673e37b73b,0x3170b616432df73b,0xa3f5f77f5f76671e,0xb64b74b6f5f71e3,0x3886a76a73e3a1e3,0x8332b3332b2e3888,0xab8db8ab2e89e31e,0x144414f7f4be8db8,0x4b81b824421e41e8,0x41b42428881b84b8,0x2df2429e8221b1b4,0x2333224e322444ec,0x22828333e22e3443,0x33227070362df270,0x84b84b33342422b3,0x8830e4b381e43233,0xe21e030321012042,0x220512101e282853,0x2424251f0201e202,0x80404222084b84b2,0x60df22028820e4b0,0x1df0b8c2df0b2228,0xe522a22e2df222d9,0xdf2e42229d2df221,0x4e26b2226b2e27e1,0x52266f27e2dfae25,0x2df4222ad2df221e,0xb1b82220e4b1e497,0x221b21b2e2821b21,0x4b1e581e282255f4,0x3bf2df4332b8e30e,0x40043e345e32b32b,0x43e37b46b47b46b4,0x310b8f410444002e,0x34007c004040441e,0x8e3441b41b44430,0xe388838844004433,0x8be32b3332b31e81,0x9e8db8ab8db8ab8e,0xf221e41269f21222,0xb84b81b84b82226b,0x88421b21b2227e81,0x241e28]) (by decide +kernel)
def n41_d8_5 := decStates xRoots6 wBank 9 24 [0x7e831fd062fd007f,0x23ff187f718ffc51,0x1fd8e3f800344f97,0x649f510ffc81ff8e,0x30017e030013e001,0x420002fc200027c0,0x317c522fd04004f,0x69bc7b080fe031fc,0x1447]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_5 : LevelN true n41_T 8 n41_d8_5 := n41_g8 (decHints n41_P 1831 [0x32b31e81e3888388,0x8db8ab8e8be32b33,0x1b5b8b5bbe8db8ab,0x5ba72df5b1b5b65b,0x8881b855b655b65b,0xb5bbd2df265ce81b,0x5665b65254b4b664,0x89e31e81e3888388,0x72df256f51f204fe,0x4bd2df25e850f44b,0xe81e3888388bcf42,0xb8e8de32b3332b31,0x222de8db8ab8db8a,0x22204044b251f24b,0xb8884b82251f251f,0x88421b21b222be84,0x3888388224242228,0xbe32b3332b33e81e,0xe8db8ab8db8ab8e8,0x1e6166616162df69,0x2b81b82b81b85665,0xe65254b64b625ae8,0xe1df64e3600fe351,0xe3b1e3af2df6333d,0xdb6ab6db6ab63e31,0x6616262df61e35e6,0xb31b32b31b35e616,0x332b32b2b3388e32,0x883e6264b64b6268,0x3332b31e81e38883,0xab8db8ab8e8be32b,0x12dbf212229e8db8,0xb8222280df220404,0x2227e82b84b82b84,0x3241e2888421b21b,0xe3bf2df4333200fe,0x23e3bb202902df28,0x4242dbbbab2db7ab,0x562df462df1e31e2,0xdf0204071015f710,0x2b34b3561df20280,0x4fd2df77e32b34b3,0xb2b3383ebf71b41b,0xf002e2df28332b32,0xa51ea555a552280d,0xe5cf2df5a555a3e5,0x5556b56b8e5a2e61,0xdf5b6fce53b5556b,0x2df61e5e9f2e5762,0x56522e529e51e6d7,0x388838861e51b51b,0xbe32b3332b31e81e,0xe8db8ab8db8ab8e8,0x16116111b6111b6b,0xce81b8881b810101,0x2df565254b04b025,0xb1112bce1556004e,0x1db1ab13e600fe12,0x5e1611e01e6db1ab,0x1e6811b1811b6e16,0x121811b11b1811e0,0x83881e060114b14b,0x2b3332b31e81e388,0xb8ab8db8ab8e8be3,0x10114b2114b29e8d,0x4b8884b811211210,0x888021b21b2229e8,0x12b1112bce1201e2,0x1bb525d22df200fe,0x24242db1ab1db1ab,0xb2e129e1852df11e,0x20025456814b1814,0x81111b11b13e2df1,0x7e2df2814b14b1,0x50552e05500b5020,0xb500b05050a00b,0xb5e50050b6066055,0xe53b5556b0506b56,0x559b050555152df8,0x9e50660f72df6050,0x4e2df6552055502,0xaa2000501b1b551b,0xa2aa2a2a1e53ea2a,0xdfaaa4a4aafc1df2,0x250c23b23b1e2ee1,0xc3b20e3b23b23b5,0x1e3b6b242423b20c,0xb42df3b3b6b0c6b2,0x2dfcbc62df2e6f55,0x82dfa9bf2d8fcb0f,0xbd82dfe82dfaa441,0x7f3af70fcbce2dfc,0xb219f50b5bc2df2b,0x51d2df2d2df54560,0x1ea0e7c455a1fcb5,0x4b7c4b7c1ba1b44b,0x442220222552a1b4,0xe27c7c2e2fe1df4a,0xb26b20c223b22251,0xf2cb03e26b26b3b3,0xc20cb0f82df4282d,0x225521e5255227c7,0x1b41b4ba222b0200,0xb227c24241b4b04b,0x24b4b7c4b4b7c1b1,0x1d20950dfbb21b1b,0x2dfcb24b1df052e0,0x1d01d40ec1df200f,0xa0ce2df0a08e1df,0x5251d2bb2022f1df,0x21d2950df22950df,0xbcb6b23b06b24242,0xcf050952dfd42df3,0xd2221fcb2d62df2d,0xd40a82df1d382df1,0x9f55cc2df1e21d01,0x6d2df7d2df545622,0xf0dcb0005510f050,0x1b04b8e2df4bcb21,0x2101201b1d1b44b0,0x22bb2225220023e0,0x222052e26b26b21d,0x2e200b82df401210,0x200250052551e200,0xb1b4b04b220d0202,0xb1b22020201b01b4,0x1b1b24b4b04b4b01,0x521e51e0b5250b52,0xe5a50b646465250b,0x52255255252520b2,0x2556b56b25252252,0xf625521e53b5556b,0xe5392df56644482d,0x5652255252e51df2,0x1b54b1e56552221e,0xc2e3b08fea1b54b5,0x42df1ea3b0c5e3b0,0x2dfe62dfc5f0b0be,0xa582dfa051df9dde,0xbbd0df0bdc2df1e,0xacf2df9ea0e4b1ea,0x3bfc1dfaa0f1df8e,0xc1e3b1ea1e3b0c2e,0xa46f0b0bf42df3b0,0x2df092df1ea682df,0x3d2df1eaccf00f1f,0x4b7caa4ba0b01f0b,0x50552e0a20aa2a7c,0x21f1dfaaa07c4a0a,0x2df2a27c07c02a1e,0x23b5250c23b202a0,0xb2db3bdb3bab2424,0x27c23b2db3bab0ca,0xdfa050052df3b27c,0x92df192df0a40782,0x492df21080fcb102,0x5456661df27c07c0,0xfcb855d2df4d2df,0x27c07c09d2df2852,0x4b02b7c2b44b7c0b,0x7c07c007c0a22b00,0x2b2b7c01b1ba2a2,0x12b03fe11ba22b7c,0x2bb5251d29e12b11,0x2db1ab1db1ab1424,0x7e11d3e1a52df11e,0x818d2df154562e12,0xb12000ad2df28111,0xd211b14b11b14b14,0x114b11b1b1120001,0xe81e38883881b14b,0x413f2df04fe89e31,0x5f2df27e810121,0xa1df2e7b0eab29af,0xf2dfeb9e7b32e7b5,0xe7bdb7b971dfeb7,0xfeb6a0dfeb1e6bdb,0xf2df1e6b3883a71d,0x6b28f6a0df6a0df6,0x3e6b838386b8]) (by decide +kernel)
def n41_d8 : List (List Nat) := ((n41_d8_0 ++ (n41_d8_1 ++ n41_d8_2)) ++ (n41_d8_3 ++ (n41_d8_4 ++ n41_d8_5)))
theorem n41_l8 : LevelN true n41_T 8 n41_d8 := (LevelN_append (LevelN_append n41_l8_0 (LevelN_append n41_l8_1 n41_l8_2)) (LevelN_append n41_l8_3 (LevelN_append n41_l8_4 n41_l8_5)))
def n41_x8 := toC16 n41_d8
set_option maxHeartbeats 0 in
theorem n41_len8 : 264 = n41_d8.length := by decide +kernel
def n41_d9_0 := decStates xRoots6 wBank 9 27 [0x7fc91fc8e3f8c45f,0x3f8907f038fe861,0x58fe0c1fc103e8a,0x7c1a2f8046f008fe,0x7f020fe111f41a3,0x401fc263f8b47f01,0x78e47f0d0fe171fc,0xde3817c003f8005,0x33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l9_0 : LevelN true n41_T 9 n41_d9_0 := levelStep_fast (nl := 264) (nx := n41_x8) (decHints n41_P 1967 [0xb4b1bce4b6cf4b4b,0xfa0e6b500df6b6b1,0xe1b81fad1fafda13,0xe1b500df6e6b60f2,0x5e1bbd71ff0fd0f1,0xb88ab82b888382b8,0xdf88abab88db8dbd,0x91df81b81b3e8b90,0x1df884b84b4b1e8a,0x1e3888388b91dfc9,0xf8a1f05fe89e31e8,0x8551f51f501f6620,0x382b8571f66ad55e,0xb8dbdb88ab82b888,0x8181df888abab88d,0x881b81e1bc61df88,0x8388991df84b84b8,0x84e32e1b1e81e388,0xbf51e1b5e81e1b7e,0xb1e82e1b81b56bf6,0xab82b888382b83e1,0x8abab88db8dbdb88,0xf1e80b1df381df1e,0x1b8880e4b18f961d,0x884b84b491df81b8,0xe4b3e31e81e38883,0x4b1f1e81e4bbe832,0x4b84b1e81e4bf2f4,0x8cf12b31e4b16f3e,0xb1dbbbab82b390f1,0xdff1f21f888ab8d,0xdf1b11b9b64f1b9,0x4b14b003f1eafbd,0xf83c90dfbb8281df,0x8f83d4f1319f13c4,0x74f309f9b3e4f38f,0x818abf03cbf03f4f,0xb8c90df888d8f8bb,0x8f1f21fbb8089b89,0xb1ad0dfbbf8a1f88,0xf19af09af10a0f19,0x5f808e8f89b8cd0d,0x3f12b19bbd00d6f0,0xdb6bab6b2b1c1f1d,0x64f10e1bab6bdb6b,0x1bd61df83f81893f,0x4b14b025f11b35f,0x6bc80df6b6bf71df,0x7f153f11a11a10e,0x9f011cf01f6f2e1b,0x6b1e1bc80df6e6b6,0xa0f101f17cfbcf1e,0xe1b10102e1b35f1b,0x2b13e1bf2f00fbf1,0xab12b1e0f1051df1,0x3f10e4bab2db1db2,0x425f1b61df581850,0x4cf4bc71df41b11b,0x179f21780dfbb14b,0x56f167f4145f152e,0x2bb112b8f2e4b66f,0x242780df525bf0df,0xdf151cf0df1e4b4,0x562e4b4cf4b141df,0x4b0cf2e4b8bf4b54,0x5eab7b6eab0edb1e,0x6bc4f8837f02fe2b,0xb86b79f3c3c32f1e,0xf2b3e6b83c842f86,0xdb7bdb7bab7b2b22,0x8375fa9f0e2bab7b,0xa1b172f89fe9f183,0x4b04b1a3f0c3f11b,0x1fe2b22f6e2b9bf1,0xf39f9e7b41f2e7b0,0x101a1e1fd4f13385,0x2f30347f3a363f10,0x7b2b82bafd0057f6,0xbdb7b7bdb7babab3,0x390f33375f3ab7bd,0x31b31b3b0f30e2b3,0xe2b334b34b340f33,0x3e2b31f11f7e2b8a,0x4f383839e7b32e7b,0xf14f30f07faa87fe,0x52f8383838345f14,0xb1b2ba81f14fa02f,0xb7bdb7bdb7bab7b2,0xfaaac1faaa72faa,0x95faa0e2baa8383b,0x2baa4b4baa4bab9f,0xe2b1b1b1e2b11fce,0xb7b1b1e7b6b2e7b6,0xb74f3317f2e7b2e1,0xbc86ff6f2e1ba2f1,0xf32e1be6f1b56fbc,0xb6fc6f1b1b3bc3c5,0xb2b1b1b60fbc1e1b,0xfa26fa5cf1e7b2b1,0xedbcac0f82fa3396,0x2e7b3e2b31fce2ba,0xff4f3392f5e7b97f,0x3bc346f66fbcbc59,0x33f99f1e7b2b4b2b,0x3f4af3377fc8f34f,0x2b841dfdcfaab9fb,0xf5e7b5af2e7b02fe,0xf69faaacfabf33fc,0xb7b2b4b2b3a3341d,0x3f2ab7bdb7bdb7ba,0x41df0e0f2481df0a,0x2741df0838340f26,0xe2bf9f01b21b095f,0xf2e7b0e2b4b4b09f,0x7b2e4b7b4b5e7bec,0x3f4b0401af0339cf,0x5f4b3436b8f2e4b2,0xa2e4b6af4b32e4ba,0xf7b0eab1b1dfabab,0xb7b37b87b41f7bc7,0x6fdd7b97f6b7b6b6,0xedb1eab5afecf7b7,0xe6bd8f8894f5eab0,0x86bbf0dfdddd2af1,0xf83e6b8dd8f3f86b,0xf2b337f83b90df61,0x1df2b3781dff51d,0x9f338f061df375fc,0x661df8b3388385f3,0x3561df9c392f17f3,0xb8db61fab8fcf9cf,0xf861f861f8db61fa,0x8b88b8b90df88894,0xf1f21f88861f89c8,0xb8b50f651dfc90df,0x7f0af65fa6f1b8b1,0x82cf27f4b9c4b9cb,0xf3aff1f21f88828f,0x51df7cfbcf8b8bcc,0x8b8d5fcf0df1e9ce,0xbaf461df89c8aaf8,0xdf6b6b8bd0f9c8b,0xdf371df2ba0e6bf8,0xafaa72f3cf2baa81,0x87fa671dfae1faa7,0xab71dfccaa2f2e1b,0xdfdb6bab6bacf1af,0xb6bab6bab6bdbf80,0x6b1e1bf80df6e6bd,0x71df50fb2f0e1b1e,0x5f1bdbf15f880f87,0xbcc171dff61df1b3,0x3af55f201df4bcc4,0xdfbbf20f871dfccf,0xcccdaf35f3e1bad0,0xcccfaf1e1bdf0dfc,0x1dfa71df1b1bb1fc,0x20b80dfbb22e1b97,0x22b0c81df02b232f,0x48f4030f052e0a3f,0xb223f2e4b59f86f0,0x2bb202db2ab2db2a,0xb4242b80df5252af,0x229f08280b7f24e4,0xf0df01b21b0171df,0x50e51df4b4cf4b5,0x4564cf3e4b040daf,0x9e2b1e4b04f2e4b5,0x7bde2b22f2b2b22f,0xdb7bab7bdb7bab2e,0x1df0e2b9e7bc7f7b,0xa17af19f13338f06,0x3681df581df10101,0x81df881df90f1838,0x81df0c1f11ba1b19,0xd81dfe0f14b04b1b,0x91df303e81df3a3,0x80df6b8a13f000bf,0x63f3d81df36b86b5,0x3b0f0b2b368f62b3,0xdff5f3e6f2e1b388,0x6b86b8341df63391,0xb8db6bab8db6bab8,0x6b81e1b580df8886,0x2f64bf650fa8f6b8,0xd0df88d5f64f36fd,0xe1b6f5ff5f61e1bc,0xf64b64b68af61b81,0x83e1b868683e1b54,0x342f83770df670df,0x91df2b347f3e81df,0x3388340f22b32bf5,0xe4b46fc5f3891df4,0x670df8670df8a5f2,0xf3f8db2ab8db2ab8,0x1e4b4848770df888,0x2f5a1df691dfb7f2,0xfe8f88aaf03f29dc,0x4b8bf2e4bfbf44fa,0xe2f41b21b48af20e,0x4b83e4b84864b84b,0x2b8de2b1e4b791df,0x2e7b82e7b9e2b82b,0xb7bab7bdb7bab8ab,0x8f8f2e85e7bdb7bd,0x671df49f2e8e61df,0x280df280df553f66,0x1b8d91df6e80e2b5,0xb84b8f91df8881b8,0x3885d1f66e5f5884,0x8882b832e81e3888,0xb8ab8ab8e8ae382b,0x28f6e8db8db8ab8d,0x61871df8c90df3e8,0xb81b878f9e810101,0x5884b84b858f8881,0xdf6b6b5f0f003bf,0xfa57fa0bfa0e6be1,0xada1df88fa02fae5,0xe6bb6f2e1bb9fc9f,0xbe10df6b6be10df6,0xfad3bfbaf1e1b0e6,0xf91f9a1df071dfd6,0x1df1e1b971df1beb,0xe1b06f70fba1df19,0x6be10df6b6b1b4b2,0xf55a62fa091dfa0e,0xaea1df8a1df2b252,0xa4bc6f2e1b95f22b,0xe10df6e6b6af2e4b,0xbdbe10dfdb6bab6b,0xb1e1bdb6bab6bab6,0x55461df6b2e4b6b4,0xdfaa1df171df205f,0xf1b25f210f44ffa1,0xe4b04f4b1e1ba71d,0x8200f5858af20cf2,0xf2e4b791df4b1e1b,0x1b4b4b6e1b4b1b16,0x6f2e7b4b04fe2b1b,0x33561df1e4b5e7b7,0xe4b1cfaab71dfcbf,0x1df2e4b3a3391df1,0x3e2b1bde2b1e4bca,0x7b1e1b1e7b6b2e7b,0x3e1b09f33661df1e,0xdf1e1b67f7c7c48f,0x3e1b37c3891]) n41_cfg n41_l8 n41_len8 rfl (by decide +kernel)
def n41_d9 : List (List Nat) := n41_d9_0
theorem n41_l9 : LevelN true n41_T 9 n41_d9 := n41_l9_0
def n41_x9 := toC16 n41_d9
set_option maxHeartbeats 0 in
theorem n41_len9 : 27 = n41_d9.length := by decide +kernel
def n41_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l10_0 : LevelN true n41_T 10 n41_d10_0 := levelStep_fast (nl := 27) (nx := n41_x9) (decHints n41_P 54 [0x1f2b20f2b13f2edb,0x1f1b2bf0f2b9d2bd,0xf2f4b2b44f91f2bb,0xb00f2edb10f70f2b,0xf81f71fd2f80f9ed,0x4b4b01f60f1b1ba1,0x4bc2fbd1b1badd0f,0xed4b1b06fe2ffd4b,0x1b]) n41_cfg n41_l9 n41_len9 rfl (by decide +kernel)
def n41_d10 : List (List Nat) := n41_d10_0
theorem n41_l10 : LevelN true n41_T 10 n41_d10 := n41_l10_0
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 11 := lowSearch n41_B n41_l10 (by decide +kernel)

def raw : Nat := 17341869026630939135
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n41_T) (V := 13) (p0 := 0) (p1 := 48) (p2 := 49) (p3 := 57)
    (by decide +kernel) (by decide +kernel) n41_B n41_L h hlt

end PEqualNP.Outside.V_meta_129102__k13

theorem PEqualNP.Outside.V_meta_129102__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341869026630939135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341869026630939135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129102__k13.upper, PEqualNP.Outside.V_meta_129102__k13.lower⟩
