import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133837__k13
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xff00ff00ff00ff00
def Jb : Nat := 0xffff0000ffff0000
def Jc : Nat := 0xffffffff00000000
def Jd : Nat := 0xaaaaaaaaaaaaaaaa
def Je : Nat := 0xcccccccccccccccc
def Jf : Nat := 0xf0f0f0f0f0f0f0f0
def Jg : Nat := 0xcccccccc00000000
def Jh : Nat := 0xa0a0a0a0a0a0a0a0
def Ji : Nat := 0xffffff00ffffff00
def Jj : Nat := 0xffaaffaaffaaffaa
def Jk : Nat := 0xffffaaaaffffaaaa
def Jl : Nat := 0xffccffccff00ff00
def Jm : Nat := 0x00ff00ff00000000
def Jn : Nat := 0xffffa0a0ffffa0a0
def Jo : Nat := 0x0000ffaa0000ffaa
def Jp : Nat := 0x0000ff000000ff00
def Jq : Nat := 0x00ff00aa00ff00aa
def Jr : Nat := 0xffffccccffff0000
def Js : Nat := 0x00cc00cc00cc00cc
def Jt : Nat := 0x3333333300000000
def Ju : Nat := 0x0000ffff00000000
def Jv : Nat := 0x33003300ff00ff00
def Jw : Nat := 0xececececa0a0a0a0
def Jx : Nat := 0x5500550055005500
def Jy : Nat := 0xffffffaaffffffaa
def Jz : Nat := 0xf0f0a0a0f0f0a0a0
def JA : Nat := 0x0000aaaa0000aaaa
def JB : Nat := 0xcc00cc00cc00cc00
def JC : Nat := 0xff00ff0000000000
def JD : Nat := 1095216660480
def JE : Nat := 0xff00aa00ff00aa00
def JF : Nat := 0xffffff0000000000
def JG : Nat := 0x0000cccc0000cccc
def JH : Nat := 0x30303030f0f0f0f0
def JI : Nat := 0x5555550055555500
def JJ : Nat := 0x0000cccc00000000
def JK : Nat := 0x0000f0f00000f0f0
def JL : Nat := 0x0000ffcc0000ff00
def JM : Nat := 0xfcfcfcfcfcfcfcfc
def JN : Nat := 876173328588
def JO : Nat := 0x00cc00cc00000000
def JP : Nat := 0x33332222ffffaaaa
def JQ : Nat := 0xaaaaaaaa00000000
def JR : Nat := 0xcccccc00cccccc00
def JS : Nat := 0xfff0fff0fff0fff0
def JT : Nat := 0xffff333300000000
def JU : Nat := 0xffffff3300000000
def JV : Nat := 0x33333300ffffff00
def JW : Nat := 0xffffffccffffff00
def JX : Nat := 0x00aa00aa00aa00aa
def JY : Nat := 0x8888888888888888
def JZ : Nat := 0xffaaffaaff00ff00
def J0 : Nat := 730144440490
def J1 : Nat := 0xeeeeeeeeaaaaaaaa
def J2 : Nat := 0xffff5500ffff5500
def J3 : Nat := 0x0000ecec0000a0a0
def J4 : Nat := 0x00ee00ee00aa00aa
def J5 : Nat := 0x33223322ffaaffaa
def J6 : Nat := 0xaaaaffaaaaaaffaa
def J7 : Nat := 0xddccddcc55005500
def J8 : Nat := 0xffff00ff00000000
def J9 : Nat := 0xffff00ffffff0000
def Ka : Nat := 0xffffa0a000000000
def Kb : Nat := 0x5f005f005f005f00
def Kc : Nat := 0xa0eca0eca0eca0ec
def Kd : Nat := 0xccccffcc0000ff00
def Ke : Nat := 0xffff5f00ffff5f00
def Kf : Nat := 0x00f000f000f000f0
def Kg : Nat := 0x00ff00aa00000000
def Kh : Nat := 0x0f000f000f000f00
def Ki : Nat := 0xecececec00000000
def Kj : Nat := 0xf000f000f000f000
def Kk : Nat := 0xffffececffffa0a0
def Kl : Nat := 0x00005f0000005f00
def Km : Nat := 0x33332020ffffa0a0
def Kn : Nat := 0x5550555055505550
def Ko : Nat := 0xaa00aa00aa00aa00
def Kp : Nat := 0xf030f030f030f030
def Kq : Nat := 0xff00ffccff00ffcc
def Kr : Nat := 0xffa0ffa0ffa0ffa0
def Ks : Nat := 0xffff3300ffffff00
def Kt : Nat := 0xffffcc00ffffcc00
def Ku : Nat := 0xffffff00ffff0000
def Kv : Nat := 0xffffffa0ffffffa0
def Kw : Nat := 0x33ff33ff00000000
def Kx : Nat := 0xaaaaaa00aaaaaa00
def Ky : Nat := 0xcc00cc0000000000
def Kz : Nat := 0xec00ec00a000a000
def KA : Nat := 0xee00ee00aa00aa00
def KB : Nat := 0xff00aa00ffffaaaa
def KC : Nat := 0xff33ff3300000000
def KD : Nat := 0xffccaa88ff00aa00
def KE : Nat := 0xffff00aaffff00aa
def KF : Nat := 0xffffcc00ffff0000
def KG : Nat := 0x0033002200ff00aa
def KH : Nat := 0x00cc4ccc00cc4ccc
def KI : Nat := 0x00ff5fff00000000
def KJ : Nat := 0x4444444444444444
def KK : Nat := 0xcccc00cccccc00cc
def KL : Nat := 0xfcfcececf0f0a0a0
def KM : Nat := 0xff000000ff000000
def KN : Nat := 0xff00a000ff00a000
def KO : Nat := 0xff00ffaaff00ffaa
def KP : Nat := 0xff33ff22ffffffaa
def KQ : Nat := 0xff88ff88ff88ff88
def KR : Nat := 0xffcceeccff00aa00
def KS : Nat := 0xffffffa000000000
def KT : Nat := 0x0000a0a00000a0a0
def KU : Nat := 0x0000a0ec0000a0ec
def KV : Nat := 0x0000ffaa0000ff00
def KW : Nat := 0x00cc008800cc0088
def KX : Nat := 0x00fc00fc00fc00fc
def KY : Nat := 0x00ff00a000ff00a0
def KZ : Nat := 0x00ff00aaffffaaaa
def K0 : Nat := 0x0ff00ff00ff00ff0
def K1 : Nat := 0x33ff22aa33ff22aa
def K2 : Nat := 0xa0a0ececa0a0a0a0
def K3 : Nat := 0xaaaaffaa0000ff00
def K4 : Nat := 0xb0b0b0b0b0b0b0b0
def K5 : Nat := 0xbbaabbaaffaaffaa
def K6 : Nat := 0xcccc8080cccc8080
def K7 : Nat := 0xcccccc80cccccc80
def K8 : Nat := 0xccff88aa00ff00aa
def K9 : Nat := 0xff00ffccff00ff00
def Qa : Nat := 0xff33aa22ff33aa22
def Qb : Nat := 0xffff00ccffff00cc
def Qc : Nat := 0xffffaa00ffffaa00
def Qd : Nat := 0xffffaaaa00000000
def Qe : Nat := 0xffffff33ff00ff00
def Qf : Nat := 0xffffffaaff00ff00
def Qg : Nat := 0xffffffaaffffff00
def Qh : Nat := 0x000033220000ffaa
def Qi : Nat := 0x000055aa000055aa
def Qj : Nat := 0x0000ff880000ff88
def Qk : Nat := 0x0000ffee0000ffaa
def Ql : Nat := 0x00cc00cccccccccc
def Qm : Nat := 0x00ec00ec00a000a0
def Qn : Nat := 0x30302020f0f0a0a0
def Qo : Nat := 0x33333322ffffffaa
def Qp : Nat := 0x5544554455005500
def Qq : Nat := 0x5555555500000000
def Qr : Nat := 0xa0a0a0a0f0f0f0f0
def Qs : Nat := 0xa0eca0eca0a0a0a0
def Qt : Nat := 0xcc00cc00cccccccc
def Qu : Nat := 0xf0a0f0a0f0a0f0a0
def Qv : Nat := 0xfc00fc00fc00fc00
def Qw : Nat := 0xffeeffeeffaaffaa
def Qx : Nat := 0x0000cc000000cc00
def Qy : Nat := 0x0000ddcc00005500
def Qz : Nat := 0x0000eeee0000aaaa
def QA : Nat := 0x0000ff0000000000
def QB : Nat := 0x0000ffa00000ffa0
def QC : Nat := 0x00ff55ff00000000
def QD : Nat := 0x00ffccff00000000
def QE : Nat := 0x0300030003000300
def QF : Nat := 0x0a0a0a0a0a0a0a0a
def QG : Nat := 0x0c0c0c0c0c0c0c0c
def QH : Nat := 0x0f005f000f005f00
def QI : Nat := 0x0f0f00000f0f0000
def QJ : Nat := 0x130013005f005f00
def QK : Nat := 0x3030303030303030
def QL : Nat := 0x33cc33ccff00ff00
def QN : Nat := 0x33ff33aa33ff33aa
def QO : Nat := 0x33ff33ffff00ff00
def QP : Nat := 0x5050505050505050
def QQ : Nat := 0x55005500ff00ff00
def QR : Nat := 0x5500ddcc55005500
def QS : Nat := 0x55555500ffffff00
def QT : Nat := 0x555555aa555555aa
def QU : Nat := 0x55aa55aa55aa55aa
def QV : Nat := 0x5f5f5f005f5f5f00
def QW : Nat := 0x7700770077007700
def QX : Nat := 0x7777770077777700
def QY : Nat := 0x8888ff888888ff88
def QZ : Nat := 0xa0a0a0eca0a0a0ec
def Q0 : Nat := 0xa0f0a0f0a0f0a0f0
def Q1 : Nat := 0xaaaa00aaaaaa00aa
def Q2 : Nat := 0xaaffaaff00000000
def Q3 : Nat := 0xaaffaaffaaaaaaaa
def Q4 : Nat := 0xbbaabbaaff00ff00
def Q5 : Nat := 0xcccc8888cccc8888
def Q6 : Nat := 0xcccccc88ffffffaa
def Q7 : Nat := 0xccffccee00ff00aa
def Q8 : Nat := 0xccffccff00000000
def Q9 : Nat := 0xec00ec00a0a0a0a0
def Va : Nat := 0xeca0eca0a0a0a0a0
def Vb : Nat := 0xeeaaeeaaeeaaeeaa
def Vc : Nat := 0xeeeeeeeeeeeeeeee
def Vd : Nat := 0xff003300ff003300
def Ve : Nat := 0xff005500ff005500
def Vf : Nat := 0xffaa3322ffaaffaa
def Vg : Nat := 0xffaaffaa00000000
def Vh : Nat := 0xffaaffaaaaaaaaaa
def Vi : Nat := 0xffccccccffcccccc
def Vj : Nat := 0xffccff88ffccff88
def Vk : Nat := 0xfff0ffa0fff0ffa0
def Vl : Nat := 0xffff3030fffff0f0
def Vm : Nat := 0xffff3322ffffffaa
def Vn : Nat := 0xffff8888ffff8888
def Vo : Nat := 0xffffaaaaffff0000
def Vp : Nat := 0xffffddccffff5500
def Vq : Nat := 0xffffec00ffffa000
def Vr : Nat := 0xfffff0f0fffff0f0
def Vs : Nat := 0xffffff88ffffff88
def Vt : Nat := 0xffffffa0ff00ff00

def s0_T : Nat := 0x1818181818181818
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s0_d_2 : List (List Nat) := [[QF,QP,Je],[QG,QK,Jd],[0x2a2a2a2a2a2a2a2a,Je,Jf],[0x3232323232323232,Jd,Jf],[0x4c4c4c4c4c4c4c4c,Jd,Jf],[0x5454545454545454,Je,Jf],[JY,Vc,Jf],[0xa8a8a8a8a8a8a8a8,Je,Jf],[Jd,K4,Je],[Jd,0xc8c8c8c8c8c8c8c8,Jf],[Jd,Je,0xd0d0d0d0d0d0d0d0],[Jd,Je,0xf2f2f2f2f2f2f2f2],[Jd,Je,0xf4f4f4f4f4f4f4f4],[Jd,0xecececececececec,Jf],[Je,0xeaeaeaeaeaeaeaea,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[QF,Jd,Je,Jf],[QG,Jd,Je,Jf],[0x2222222222222222,Jd,Je,Jf],[QK,Jd,Je,Jf],[KJ,Jd,Je,Jf],[QP,Jd,Je,Jf],[JY,Jd,Je,Jf],[Jh,Jd,Je,Jf],[Jd,0xc0c0c0c0c0c0c0c0,Je,Jf],[Jd,Je,Vc,Jf],[Jd,Je,Jf,0xfafafafafafafafa],[Jd,Je,Jf,JM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 19 [0x52b2081b1a0b104b,1732846395]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[Jd,Je,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 13 [0x0410b860a753921b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x07b007b007b007b0
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (4369,3,[2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (8738,3,[2,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(52428,5,[0,2,3],false),(4369,3,[2,3],false),(8738,3,[2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(2,1,2),(3,1,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[]),(0,[(1,1,2),(0,3,0)]),(0,[(1,1,2),(2,3,0)]),(0,[(0,1,2),(3,3,0)]),(0,[(0,1,2),(1,3,0)])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[4,5,7,8,9,10],[0,1,2,3,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [16,32,128,256,512,1024]
def s2_QM : List Nat := [1,2,4,8,64,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 12 12 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,15,16,1,14,4,5,6,12,13,19,20,3,7,24],[25,8,9,10,11,17,18,21,22,23,26,27]]
def s2_d_3 : List (List Nat) := [[Kf,K0,Jd,Je],[Kh,K0,Jd,Je],[K0,Jd,Je,Jf],[K0,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 4 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[Kf,Kh,Jd,Je],[Kf,Kh,Jd,Je,Jf],[Kf,Kh,Jd,Je,Ja],[Kf,Jd,Je,Kj,Ja],[Kf,Jd,Je,Jf,JS],[0x0aaa0aaa0aaa0aaa,Je,Kj,Jf,Ja],[0x0ccc0ccc0ccc0ccc,Jd,Kj,Jf,Ja],[Kh,Jd,Je,Kj,Jf],[Kh,Jd,Je,Ja,JS],[Kn,Je,Jf,Ja,JS],[0xaaa0aaa0aaa0aaa0,Je,Jf,Ja,JS],[Jd,0xccc0ccc0ccc0ccc0,Jf,Ja,JS],[Jd,Je,Kj,Jf,JS],[Jd,Je,Kj,Ja,JS],[Je,Kj,Jf,0xfaaafaaafaaafaaa,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 4) (nx := s2_x_3) (decHints s2_P 25 [0x2b01408b1252ba93,0x001259b106b07b10]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 15 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Kf,Jd,Je,Jf,Ja],[Kh,Jd,Je,Jf,Ja],[Jd,Je,Kj,Jf,Ja],[Jd,Je,Jf,Ja,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 15) (nx := s2_x_4) (decHints s2_P 64 [0x95a328436280100c,0xa1b0b760b41b7010,0x80bb61ab0fb10695,0x1db040b25b4b70b2,0xb71b35b4b4ebcb10,897]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 4 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[Jd,Je,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 4) (nx := s2_x_5) (decHints s2_P 15 [0x9253b101010103b3,10]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 1 = s2_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 0xacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[Jd,Je,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x01ac01ac01ac01ac
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (255,3,[0,1,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1285,3,[1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(13107,5,[0,2,3],false),(255,3,[0,1,2],false),(1285,3,[1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,1,2)]),(0,[(1,0,2)]),(0,[(3,1,2)]),(0,[(1,1,2),(2,3,0)]),(0,[(3,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,256]
def s4_QM : List Nat := [1,2,16,64,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 8 8 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,8,2,9,1,10,11,13,3,12,14,4,5,15,6,7]]
def s4_d_2 : List (List Nat) := [[KX,Kn,JM],[Kn,Qv,JM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[KX,QE,Jd,Jf],[KX,Jd,JM,JS],[Kn,JM,Ja],[Kn,JM,Ja,JS],[0x5554555455545554,Jf,JM,Ja],[Jd,Qv,JM,JS],[Jf,JM,0xfeaafeaafeaafeaa,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 6 [3223573]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 7 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[KX,Jd,Jf,JM,Ja],[QE,Jd,Jf,JM,Ja],[Kn,Je,Jf,Ja],[Kn,Je,Jf,Ja,JS],[Jd,Jf,Qv,JM,Ja],[Jd,Jf,JM,Ja,0xfffcfffcfffcfffc],[Jd,JM,Ja,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 7) (nx := s4_x_3) (decHints s4_P 24 [0x04a6503b0113802b,289732041623]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 7 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Kh,Jd,Je,Jf,Ja],[Jx,Jd,Je,Jf,Ja],[Jd,Je,Jf,Ja,Jj],[Jd,Je,Jf,Ja,JS],[Jd,Jf,JM,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 7) (nx := s4_x_4) (decHints s4_P 35 [0x0204b0202021b02b,0x208a085600b0200b,830054464]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 5 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[Jd,Je,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 5) (nx := s4_x_5) (decHints s4_P 10 [94644686919]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 1 = s4_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[Jd,Je,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x88b088b088b088b0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,32,128,2048,32768]
def s6_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_3 : List (List Nat) := [[Kf,Jd,Je,Ja],[JY,Je,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Jd,Je,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 5 [131380]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 0x000788b0000788b0
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (13369548,5,[0,2,4],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (168430090,5,[1,3,4],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (202116108,5,[0,3,4],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (2228258,3,[2,4],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(16711935,7,[0,1,2,4],false),(2863311530,7,[1,2,3,4],false),(65535,5,[0,1,2,3],false),(13369548,5,[0,2,4],false),(168430090,5,[1,3,4],false),(202116108,5,[0,3,4],false),(2228258,3,[2,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,s7_s_3,s7_s_4,s7_s_5,s7_s_6,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(4,[]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[]),(2,[(0,0,1)]),(5,[(1,0,2)]),(3,[]),(2,[]),(1,[]),(5,[(3,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,7,11,15,16,17,18],[0,1,2,3,6,8,9,10,12,13,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,128,2048,32768,65536,131072,262144]
def s7_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 12 12 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,8,7,2,6,12,3,9,11,4,5,10,13,14,15],[16,17]]
def s7_d_6 : List (List Nat) := [[JG,JY,Jf,Ja,Jb],[0x7777000077770000,JY,Je,Jf,Ja,Jb],[JY,Je,Jf,Ja,Jb,Vn]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 30 [0x9050909350102106,0x0003030303503050]) s7_cfg (LevelN_nil true s7_T 5) rfl rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 3 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[JG,Jd,Je,Jf,Ja,Jb],[QI,Jd,Je,Jf,Ja,Jb],[JY,Je,Jf,Ja,Jb],[Jd,0xcccc0000cccc0000,Je,Jf,Ja,Jb],[Jd,Je,Jf,Ja,Jb,Vr]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 3) (nx := s7_x_6) (decHints s7_P 47 [0x181401202602104b,0x2b3b011b71871417,0x1a14101021021624,424]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 5 = s7_d_7.length := rfl
def s7_d_8 : List (List Nat) := [[Jd,Je,Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 5) (nx := s7_x_7) (decHints s7_P 12 [0x5b10b64b213b1b6b,2859]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_x_8 := toC16 s7_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_8 : 1 = s7_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 0x0777a2aa0777a2aa
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,11,15),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3435973836,7,[2,3,0,4],false) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(3435973836,7,[2,3,0,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,7,9,13,15,16,17,18,20,21,22,24,25,26],[0,2,4,6,8,10,11,12,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,128,512,8192,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s8_QM : List Nat := [1,4,16,64,256,1024,2048,4096,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1]]
def s8_d_7 : List (List Nat) := [[Jd,Je,Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1]) s8_cfg (LevelN_nil true s8_T 6) rfl rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 1 = s8_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 8 := lowSearch s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 0x0007f0aa0007f0aa
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3435973836,7,[2,0,3,4],false) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(3435973836,7,[2,0,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,7,12,13,14,15,16,17,18],[0,2,4,6,8,9,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,128,4096,8192,16384,32768,65536,131072,262144]
def s9_QM : List Nat := [1,4,16,64,256,512,1024,2048,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_7 : List (List Nat) := [[Jd,Je,Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0x07a207a207a207a2
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(52428,5,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,32,128,256,512,1024]
def s10_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_5 : List (List Nat) := [[Jd,Je,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 0x01a801a801a801a8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(13107,5,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,256]
def s11_QM : List Nat := [1,2,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_5 : List (List Nat) := [[Jd,Je,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x0007f0a20007f0a2
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3435973836,6,[2,0,3,4],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (13369548,5,[0,2,4],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (1145324612,5,[2,3,4],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (983055,3,[4,0,1],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (572662306,3,[4,3,2],true) := mkSlice (w := 1) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(16711935,6,[0,1,2,4],false),(3435973836,6,[2,0,3,4],false),(13369548,5,[0,2,4],false),(286331153,5,[2,3,4],false),(1145324612,5,[2,3,4],false),(13107,3,[2,0,3],false),(983055,3,[4,0,1],false),(572662306,3,[4,3,2],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,s12_s_3,s12_s_4,s12_s_5,s12_s_6,s12_s_7,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(5,[]),(0,[(1,2,3)]),(3,[(2,0,2)]),(2,[]),(7,[]),(0,[(3,2,3)]),(3,[(1,0,2)]),(1,[(3,0,3)]),(3,[(0,0,2)]),(1,[(1,0,3)]),(1,[(0,0,3),(1,4,2)]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,5,7,12,13,14,15,16,17,18],[0,2,3,4,6,8,9,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,32,128,4096,8192,16384,32768,65536,131072,262144]
def s12_QM : List Nat := [1,4,8,16,64,256,512,1024,2048,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 14 14 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,3,8,4,10,9,14,5,6,7,11,15,16,12],[13,17,18]]
def s12_d_5 : List (List Nat) := [[Jd,Je,Jf,0xfff0ff00fff0ff00,Jb],[Je,Jf,0xfafaaaaafafaaaaa,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 8 [2685422360]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 2 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[JK,Jd,Je,Jf,Ja,Jb],[QI,Jd,Je,Jf,Ja,Jb],[Jd,Je,0xf0f00000f0f00000,Jf,Ja,Jb],[Jd,Je,Jf,Ja,Jb,Vr]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 2) (nx := s12_x_5) (decHints s12_P 58 [0xa20105053052053b,0x61017170b710b412,0x01013806206062b0,0x031010341b41b434]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 4 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[Jd,Je,Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 4) (nx := s12_x_6) (decHints s12_P 10 [0x02b86b3b95b2927b]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 0xa8c8a8c8a8c8a8c8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1]]
def s13_d_4 : List (List Nat) := [[Jd,Je,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 0xaaecfcecaaecfcec
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(858993459,5,[0,2,3,4],false),(251662080,3,[0,1,4],false),(252641280,3,[0,1,3],false),(855651072,3,[0,2,4],false),(1347440720,3,[1,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,s14_s_2,s14_s_3,s14_s_4,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,4,8,9,16,17,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s14_QM : List Nat := [1,2,16,256,512,65536,131072,1048576,16777216,67108864,268435456,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,2,5,3,4,6,7,8,9,10]]
def s14_d_4 : List (List Nat) := [[Jx,Jd,Je,Jf,KM],[Jd,Je,KM,Ja,0xfff0f0f0fff0f0f0],[Jd,Jf,KM,Ja,Vi],[Jd,Jf,Ja,Vi,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[Jp,Jd,Je,Jf,Ja],[Jx,Jd,Je,Jf,Ja,Jb],[0x5555000055550000,Jd,Je,Jf,Ja,Jb],[Jd,Je,Jf,KM,Ja],[Jd,Je,Jf,KM,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 16 [0x0218056731023109]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 5 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[Jd,Je,Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 5) (nx := s14_x_5) (decHints s14_P 15 [0x013890547026124a]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1 = s14_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 0x8888b0f08888b0f0
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,0,4),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(4278255360,5,[0,1,2,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,12,13,15,19,23,27,31],[0,1,2,3,8,9,10,11,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,4096,8192,32768,524288,8388608,134217728,2147483648]
def s15_QM : List Nat := [1,2,4,8,256,512,1024,2048,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_5 : List (List Nat) := [[Jd,Je,Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def stop_T : Nat := 0x00cc138a00005faa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,37,39),(2,9,13),(3,0,8),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[1,5,0,4,3],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,8,[0,2,1,5,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,5,4,3],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,2,1,4,3],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,4,2,5,1],true) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (264913582878960,7,[1,5,0,3],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (13889313184910721216,7,[5,0,4,3],false) := mkSlice (w := 6) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (71777214294589695,6,[1,5,0,2,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (281470681743360,6,[0,2,1,3],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (187647121205930,5,[3,2,5,1],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (67555025218437360,5,[1,5,0,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (264913582817280,5,[0,1,3],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (289360691352306692,5,[4,5,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (361700864106168320,5,[1,4,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4629771061636907072,5,[4,5,3],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (5787213825698693120,5,[1,4,3],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (16557098926080,3,[0,3,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (56294136348672,3,[3,0,2],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (187647121162240,3,[3,2,1],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3377751260921868,3,[5,0,4],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4222189075169280,3,[1,0,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (45036683478958240,3,[4,5,1],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (578721382704613384,3,[3,4,5],true) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (723401728212336640,3,[3,4,1],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (12336,3,[0,3],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (49344,3,[0,3],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[1,5,0,4,3],false),(281470681808895,8,[0,2,1,5,3],false),(14757395258967641292,8,[0,2,5,4,3],false),(18446744069414584320,8,[0,2,1,4,3],false),(12297829382473034410,7,[3,4,2,5,1],true),(264913582878960,7,[1,5,0,3],false),(13889313184910721216,7,[5,0,4,3],false),(71777214294589695,6,[1,5,0,2,4],false),(281470681743360,6,[0,2,1,3],false),(187647121205930,5,[3,2,5,1],true),(67555025218437360,5,[1,5,0,4],false),(264913582817280,5,[0,1,3],false),(289360691352306692,5,[4,5,3],false),(361700864106168320,5,[1,4,3],false),(4629771061636907072,5,[4,5,3],false),(5787213825698693120,5,[1,4,3],false),(16557098926080,3,[0,3,1],false),(56294136348672,3,[3,0,2],false),(187647121162240,3,[3,2,1],true),(3377751260921868,3,[5,0,4],false),(4222189075169280,3,[1,0,4],false),(45036683478958240,3,[4,5,1],true),(578721382704613384,3,[3,4,5],true),(723401728212336640,3,[3,4,1],true),(12336,3,[0,3],false),(49344,3,[0,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(24,[]),(13,[]),(21,[]),(9,[]),(14,[]),(11,[]),(20,[]),(18,[]),(12,[(1,0,2)]),(25,[]),(4,[(0,3,4)]),(5,[]),(13,[(1,1,2)]),(13,[(1,0,2)]),(10,[]),(4,[]),(12,[(3,0,2)]),(13,[(2,1,2)]),(19,[]),(5,[(2,2,3)]),(12,[]),(13,[(2,0,2)]),(13,[(3,1,2)]),(4,[(2,3,4)]),(6,[]),(4,[(0,3,4),(1,5,1)]),(16,[]),(13,[(3,0,2)]),(8,[(1,2,3)]),(13,[(2,0,1)]),(4,[(3,0,3),(0,3,4)]),(1,[(0,0,4)]),(13,[(1,0,1)]),(8,[(2,0,3)]),(2,[(1,3,4)]),(8,[(0,0,3)]),(3,[]),(4,[(3,0,3)]),(12,[(2,0,2)]),(4,[(3,0,4)]),(22,[]),(8,[(2,0,3),(0,0,1)]),(8,[(3,2,3)]),(2,[(1,2,4)]),(17,[]),(5,[(1,2,3)]),(4,[(0,3,4),(1,5,2)]),(6,[(1,1,2)]),(15,[]),(3,[(3,2,4)]),(5,[(3,2,3)]),(12,[(1,1,2)]),(2,[(3,3,4)]),(13,[(1,0,2),(2,3,1)]),(0,[(0,0,1),(1,5,4)]),(12,[(1,0,2),(0,3,1)]),(13,[(0,0,2)]),(13,[(1,1,2),(2,3,0)]),(13,[(3,0,1)]),(10,[(0,0,1)]),(3,[(2,2,4)]),(1,[(2,0,4),(0,0,4)]),(2,[(1,0,3),(0,5,4)]),(0,[]),(3,[(0,2,4)]),(2,[(1,3,4),(2,5,2)]),(2,[(1,0,3),(2,5,4)]),(0,[(0,0,1),(3,2,4),(1,6,5)]),(3,[(1,2,4)]),(0,[(0,0,1),(1,2,4),(3,5,6)]),(13,[(2,0,1),(1,3,2)]),(11,[(3,0,2)]),(0,[(1,2,4)]),(12,[(1,0,2),(2,3,1)]),(13,[(1,0,2),(0,3,1)]),(2,[(1,0,4),(2,5,2)]),(0,[(0,0,1),(3,5,4)]),(0,[(0,0,1)]),(5,[(2,2,3),(3,2,3)]),(13,[(2,0,2),(3,0,2)]),(2,[(3,2,4)]),(7,[(2,2,4)]),(0,[(2,1,4),(0,0,1)]),(0,[(0,0,1),(1,2,3),(2,6,4)]),(23,[]),(2,[(1,0,2),(2,5,4)]),(0,[(0,0,1),(1,5,2),(2,6,4)]),(13,[(0,0,2),(1,3,1)]),(3,[(0,2,4),(1,5,3)]),(1,[(2,0,4),(0,0,1),(1,6,4)]),(0,[(0,0,1),(1,2,3),(0,6,4)]),(3,[(1,0,3),(2,5,2),(1,6,4)]),(0,[(2,1,4)]),(0,[(0,1,4)]),(8,[(0,0,1),(1,4,2)]),(0,[(1,2,3),(0,5,4)]),(11,[(1,0,2)]),(0,[(3,2,4)]),(13,[(2,0,1),(3,3,2)]),(3,[(0,2,4),(1,5,0)]),(0,[(1,2,3),(0,0,1),(0,5,4),(1,6,7)]),(3,[(1,0,3),(2,5,2)]),(3,[(1,0,3),(2,5,2),(3,6,4)]),(3,[(1,0,3),(1,2,3),(2,5,2)]),(3,[(1,0,3),(1,2,3),(2,5,2),(1,7,4)]),(0,[(1,2,4),(0,2,4),(1,6,3),(2,5,7)]),(0,[(0,0,1),(1,5,2),(1,5,4)]),(6,[(1,1,2),(3,4,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,9,10,11,12,14,33,35,39,40,41,44,50,51,54,55],[0,2,4,6,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,36,37,38,42,43,45,46,47,48,49,52,53,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,16384,8589934592,34359738368,549755813888,1099511627776,2199023255552,17592186044416,1125899906842624,2251799813685248,18014398509481984,36028797018963968]
def stop_QM : List Nat := [1,4,16,64,8192,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,17179869184,68719476736,137438953472,274877906944,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 108 108 17592186044415 20 44 17592186044416 (ofL [17592186044417,268435456,72057594037932032,1099511627776,16777216,4503599627370752,68719476736,1048576,281474976710672,4294967296,65536,17592186044417,268435456,72057594037932032]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,4,5,6,3,8,9,7,12,10,14,13,16,15],[18,11,19,22,21,17,20,27,45,48,26,28,50,25,30,32],[29,23,39,24,33,37,38,59,35,31,42,56,44,34,96,40],[51,47,110,117,127,36,43,114,116,121,124,111,118,125,171,199],[52,115,119,123,126,41,113,166,46,71,108,109,120,142,147,149],[169,94,112,122,131,132,145,146,177,183,184,185,192,197,222,245],[49,58,64,68,130,152,155,168,170,179,188,190,201,202,204,263],[265,271,53,60,66,128,129,137,138,139,141,143,144,153,154,156],[176,181,194,200,203,230,247,248,249,54,133,135,136,148,151,164],[167,172,174,175,187,189,195,198,207,210,213,215,221,224,228,229],[232,233,237,239,244,252,253,254,269,272,274,55,57,62,134,140],[150,157,165,178,180,182,186,191,206,208,212,214,223,225,226,238],[240,251,256,261,267,268,270,273,284,317,158,161,173,193,209,216],[220,227,231,235,243,246,250,257,262,264,266,275,276,295,310,313],[316,318,319,320,321,61,83,159,162,163,196,205,211,217,219,234],[236,242,255,258,259,286,294,305,314,315,323,330,356,363,379,431],[432,600,65,67,69,72,80,81,160,241,260]]
def stop_d_4 : List (List Nat) := [[J0,KH,Jn,Ji,Jc],[J0,KI,Je,Jn,Ji],[JD,Jo,Jh,Jg,Ja],[KU,Jo,Je,Ja,Jc],[J3,Jo,Jg,Ja,Jc],[J3,Jo,Je,Ja,Jc],[Jo,Ju,Jg,Jw,Ja],[Jo,Jm,Jh,Jg,Ji],[Jo,Jm,Jg,Ja,Jn],[Jo,Jt,Jh,Ja,JF],[Jo,Jh,Jg,Ja,JT],[Jo,Jh,Je,Ja,JU],[Jo,Jg,Ja,Ka,Jn],[Jq,Jh,Jl,Jr,Jc],[Jq,Jw,Jl,Jb,Jc],[Jq,Jz,Jl,Jr,Jc],[Jq,KL,Jl,Jb,Jc],[Jm,Jg,Jj,Jn,Ji],[Jm,Jg,Jn,Ji,Jy],[Jm,Jw,Jj,Jl,Jb],[Jd,Jg,Ki,Ja,Vq],[Jd,Kz,Ki,Jl,Jb],[Jd,Q9,Jw,Jl,Jb],[Jg,Kz,Ki,Jj,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [245519]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 24 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[J0,Je,KN,Jn,Ji,Jc],[JN,Jo,Jh,Je,Ja,Jc],[JD,Jo,Jh,Je,Ja,Jc],[JD,Jo,Jd,Jg,Jf,Ja],[JD,Qo,Jd,Jf,Ja,Jb],[JD,Jh,Jg,Ja,Jj,Jb],[JD,Jh,Jg,Ja,Jb,Jy],[JD,Jd,Jg,Ja,Jn,Ji],[Qh,Ju,Jd,Jg,Jf,Ja],[Kl,Jd,Jg,Ja,Jb,Ka],[KU,Je,Ja,Jj,Jb,Jc],[JA,KH,Ja,Jn,Jc],[JA,KI,Je,Ja,Jn],[JA,K7,Ja,Jn,Jc],[JA,Je,Ja,Jn,KS],[JJ,Jo,Jh,Jg,Ja,Jc],[JJ,Jo,Jh,Je,Ja,Jc],[JG,Jo,Js,Jh,Ja,Jc],[JG,Jo,Jh,Jg,Ja,Jc],[J3,Jd,Jg,Ja,Kk,Jc],[J3,Jd,Ja,Jl,Jb,Jc],[J3,Jg,Ja,Jj,Jb,Jc],[J3,Je,Ja,Jj,Jb,Jc],[KV,Jd,Jg,Jf,Ja,Ji],[Jo,Ju,Jm,Jh,Je,Ja],[Jo,Ju,Jh,Jg,Je,Ja],[Jo,Ju,Jh,Jg,Ja],[Jo,Js,Jh,Je,Ji,Jc],[Jo,Js,Je,Ja,Jn,Jc],[Jo,Jm,Jh,Jg,Ja,Jb],[Jo,Jm,Jh,Je,Ji,Jc],[Jo,Jm,Jd,Jg,Jf,Ji],[Jo,Jm,Je,Ja,Jn,Jc],[Jo,Jt,Jh,Ja,Ji,Jc],[Jo,Jt,Jd,Jf,Ja,JF],[Jo,Jt,Ja,Jn,Jc],[Jo,Jh,JB,Je,Ji,Jc],[Jo,Jh,JR,Je,Ja,Jc],[Jo,Jh,Jg,Ja,Ji,Jc],[Jo,Jh,Je,JC,Ji,Jc],[Jo,Jh,Je,Ja,Kq,Jc],[Jo,Jh,Je,Ja,JT,Jc],[Jo,Jh,Je,Ja,Ke,Jc],[Jo,Jh,Je,Ja,Kt,Jc],[Jo,Jh,Je,Ja,JF,Jc],[Jo,Jh,Je,Ja,Ku,Jc],[Jo,Kc,Je,Ja,Jb,Jc],[Jo,Jd,Jg,Jf,Ja,JT],[Jo,Jd,Je,Jf,Ja,JU],[Jo,K6,Je,Ja,Jn,Jc],[Jo,Jg,Je,Ja,Jn,Jc],[Jo,Jg,Jw,Ja,Jb,Jc],[Jo,Jg,Ja,Jn,Jc],[Jo,Je,Jw,Ja,Jb,Jc],[Jo,Je,Ja,Ka,Jn,Jc],[Qk,Jm,Jd,Jg,Jf,Jl],[Ju,Jh,Jd,Ja,Jl,Jr],[Ju,Jh,Jg,Ja,Jj,Jr],[Ju,Jd,J7,Jf,Ja,Jr],[Ju,Jd,Jw,Ja,Jl,Jb],[Ju,Jg,Jw,Ja,Jj,Jb],[KG,Jf,Ja,Jk,Jr,Jc],[JO,Jw,Ja,Jj,Jb,Jc],[Js,Je,Jj,Jn,Ji,Jc],[Js,Je,Jn,Ji,Jy,Jc],[KH,Jd,Jn,Ji,Jc],[Qm,Jd,Jw,Jl,Jb,Jc],[Qm,Jg,Jw,Jj,Jb,Jc],[Kg,Jq,Jh,Jg,Ja,Jb],[Kg,Jq,Jg,Jz,Ja,Jb],[Jq,Jm,Jh,Jg,Ja,Jb],[Jq,Jm,Jg,Jz,Ja,Jb],[Jq,Jv,JP,Jf,Jb,Jc],[Jq,Jv,Jh,Jg,Jb,Jc],[Jq,Jv,Jg,Jz,Jb,Jc],[Jq,JP,Jf,Ja,Jr,Jc],[Jq,Jh,Jg,Ja,Jr,Jc],[Jq,Jh,Jg,Jl,Jb,Jc],[Jq,Jh,Je,Ja,Jr,Jc],[Jq,Jh,Je,Jl,Jb,Jc],[Jq,Jd,Jf,Jl,Jr,Jc],[Jq,Jg,Jw,Ja,Jb,Jc],[Jq,Jg,Jz,Ja,Jr,Jc],[Jq,Jg,Jz,Jl,Jb,Jc],[Jq,Jg,Jf,KB,Ja,Jb],[Jq,Jg,KL,Ja,Jb,Jc],[Jq,Je,Jz,Ja,Jr,Jc],[Jq,Je,Jz,Jl,Jb,Jc],[Jq,Jf,Jl,Jk,Jr,Jc],[Jm,J5,Jd,Jf,Jl,Jb],[Jm,Qo,Jd,Jf,Jb,Ji],[Jm,Jh,Jg,Jj,Jl,Jb],[Jm,Jh,Jg,Jj,Jb,Ji],[Jm,Jh,Jg,Jb,Ji,Jy],[Jm,Jd,Jg,Ja,Jn,Ji],[Jm,Jd,Jg,Jn,Ji],[Jm,Jd,Jw,Ja,Jl,Jb],[Jm,Jd,Jw,Jl,Jb],[Jm,Jg,Jw,Ja,Jj,Jb],[Jm,Jg,Ja,Jj,Jb,Jn],[Jm,Je,Jj,Jn,Ji,Jc],[Jm,Je,Jn,Ji,Jy,Jc],[KI,Jd,Je,Jn,Ji],[QJ,Jd,Jg,Ki,Ja,Jb],[Qn,JP,Ja,Jk,Jr,Jc],[Jv,Km,Jd,Ja,Jb,Jc],[Km,Jd,Jg,Ja,Ji,Jc],[Km,Jd,Je,Ja,Ji,Jc],[Km,Jg,Ja,Jj,Jb,Jc],[Km,Je,Ja,Jj,Jb,Jc],[JV,Jd,Jg,Ja,Jn,Jc],[JV,Jd,Je,Ja,Jn,Jc],[0x33333320ffffffa0,Jd,Ja,Jb,Jn,Jc],[Jt,Jh,Ja,Jj,Jb,JF],[Jt,Jh,Ja,Jb,JF,Jy],[Jt,Jd,Ja,Jn,JF,Ji],[Jt,Ja,Jj,Jn,Ji,Jc],[Jt,Ja,Jn,Ji,Jy,Jc],[QN,Jh,Je,Jb,Ji,Jc],[QO,Jd,K5,Jg,Jf,Jb],[Jh,Jd,Jg,Ja,Jb,Qe],[Jh,Jg,K8,Ja,Jb,Jc],[Jh,Jg,Ja,Jj,Jb,JT],[Jh,Je,Ja,Jj,Jb,JU],[Jh,Je,Ja,Jb,JU,Jy],[Jh,Ja,Jl,Jk,Jr,Jc],[K2,Jd,Ja,Jl,Jb,Jc],[K2,Jg,Ja,Jj,Jb,Jc],[Qs,Jg,Ja,Jj,Jb,Jc],[Kc,Jg,Ja,Jj,Jb,Jc],[Jd,0xcccccc80ffffffa0,Ja,Jb,Jn,Jc],[Jd,Q6,Jf,Ja,Jb,JF],[Jd,Jg,Kz,Ki,Ja,Jb],[Jd,Jg,Q9,Jw,Ja,Jb],[Jd,Jg,Jw,Ja,0xffecffecff00ff00,Jb],[Jd,Jg,Jw,Ja,Vq,Jc],[Jd,Jg,Ja,Jb,Jn,Vt],[Jd,Jg,Ja,J9,Jn],[Jd,Jg,Ja,Ks,Jn,Jc],[Jd,Jg,Ja,Ka,Jn,Ji],[Jd,Jg,Ja,Jn,JW,Jc],[Jd,Jg,Ja,Kk,Ji,Jc],[Jd,Je,Ja,Jb,Ke,KS],[Jd,Je,Ja,Jn,Ji,JU],[Jd,Je,Ja,Jn,JW,Jc],[Jd,Kd,Jw,Ja,Jb,Jc],[Jd,Kz,Jw,Jl,Jb,Jc],[Jd,Ki,Jw,Ja,Jl,Jb],[Jd,Jf,Ja,KD,Jr,Jc],[Jd,Ja,Jl,Jb,Kk,Jc],[Jd,Ja,Jl,Jn,Jr,Jc],[Jg,K8,Jz,Ja,Jb,Jc],[Jg,Kz,Jw,Jj,Jb,Jc],[Jg,Ki,Jw,Ja,Jj,Jb],[Jg,Ja,Jj,Jb,Ka,Jn],[Jg,Ja,Jj,Jb,Kk,Jc],[Jg,Ja,Jj,Jn,Jr,Jc],[Jg,Ja,Jj,Jn,Ji,Jc],[Jg,Ja,Jn,Ji,Jy,Jc],[Je,Ja,Jj,Jn,Jr,Jc],[Jw,Ja,Jj,Jl,Jb,Jc],[Jw,Ja,Jl,Jb,Jk,Jc],[Jz,Ja,Jl,Jk,Jr,Jc],[Jf,JE,Jl,Jk,Jr,Jc],[Jf,Ja,KP,Jk,Jr,Jc],[Jf,Ja,KD,Jk,Jr,Jc],[Jf,Ja,KR,Jk,Jr,Jc],[KL,Ja,Jl,Jb,Jk,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 24) (nx := stop_x_4) (decHints stop_P 166 [0x0f01ff0fe40dfa1f,0x020200f8ba41e7d7,0xf71f010f10f20202,0x60fdd7d8bcd7d9b0,0x7d60f93b8d8ddd0e,0x3b70f10f00f8d10f,0xf11fdd93b91cd71f,0x289bcd73f11f3bb0,0xfeded81fed090f0f,0xd80ffd80ffd80f81,0x0fa60f90f60f20f9,0x2f02b9d0a90f0fb2,0x90f620fdd20f59d9,0x0940df4102b01f20,0xfa8d8d17f940df01,0xed70f70f10f529a0,0xa092fa3fb3f91f70,0x7f010a0a01015a3f,0x1f191f01b3fb3f00,0x0fa0f20f1e0f11f9,0x860df80f081f9d99,253]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 168 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[J0,Jp,Jh,Je,Ja,Ji,Jc],[J0,Je,Ja,Jn,Ji,Jc],[JN,Jo,Jd,Je,Jf,Ja,Jc],[JN,Jh,Je,Ja,Jj,Jb,Jc],[JN,Jh,Je,Ja,Jb,Jy,Jc],[JN,Jd,Je,Ja,Jn,Ji,Jc],[1022202216618,Jd,Jg,Jf,Ja,Jb,Jc],[JD,Jp,Jd,Jg,Jf,Ja,Ji],[JD,Jo,Jd,Je,Jf,Ja,Jc],[JD,Jx,Jd,Jg,Jf,Ja,Jb],[JD,JI,Jd,Jg,Jf,Ja,Jb],[JD,Jh,Jd,Jg,Ja,Jb],[JD,Jh,Jd,Jg,Ja,Jb,Ji],[JD,Jh,Je,Ja,Jj,Jb,Jc],[JD,Jh,Je,Ja,Jb,Jy,Jc],[JD,Jd,Jg,Jf,Ja,Jj,Jb],[JD,Jd,Jg,Jf,Ja,Jb,Jy],[JD,Jd,Je,Ja,Jn,Ji,Jc],[Qh,Jd,Jg,Jf,Ja,Jb,Jc],[Qh,Jd,Je,Jf,Ja,Jb,Jc],[Qi,QU,Je,Jf,Ja,Jb,Jc],[Qi,Je,Jf,Ja,Jb,Qc,Jc],[Qi,Je,Jf,Ja,Jb,Jc],[Kl,JA,Je,Ja,Jn,Jc],[Kl,Jt,Jd,Ja,Jb,Jn,Jc],[Kl,Jd,Jg,Ja,Jb,Jn,Jc],[Kl,Jd,Je,Ja,Jb,Ka,Jc],[KU,Kc,Jd,Je,Ja,Jb,Jc],[KU,Jd,Je,Ja,Jb,Jc],[JA,JL,Jg,Jf,Ja,Jl,Jc],[JA,JL,Jg,Jf,Ja,Jc],[JA,JL,Je,Jf,Ja,Jl,Jc],[JA,JL,Je,Jf,Ja,Jc],[JA,KY,Je,Ja,Jn,Jc],[JA,Jv,Jf,Ja,Jl,Jb,Jc],[JA,Je,KN,Ja,Jn,Jc],[JA,Je,Ja,Jn,Kv,Jc],[JJ,Jo,Jd,Jg,Jf,Ja,Jc],[JJ,Jo,Jd,Je,Jf,Ja,Jc],[JJ,Jh,Jd,Ja,Jl,Jb,Jc],[JJ,Jh,Jg,Ja,Jj,Jb,Jc],[JJ,Jh,Je,Ja,Jj,Jb,Jc],[JJ,Jd,J7,Jf,Ja,Jb,Jc],[JG,Jo,Js,Jd,Jf,Ja,Jc],[JG,Jo,Jh,Je,Ja,Jc],[JG,Jo,Jd,Jg,Jf,Ja,Jc],[JG,Js,Jh,Ja,Jj,Jb,Jc],[JG,Jh,Jd,Ja,Jl,Jb,Jc],[JG,Jh,Jg,Ja,Jj,Jb,Jc],[JG,Jd,J7,Jf,Ja,Jb,Jc],[Qy,Jd,Jg,Jf,Ja,Jb,Jc],[Qy,Jd,Je,Jf,Ja,Jb,Jc],[J3,Jd,Jg,Jw,Ja,Jb,Jc],[J3,Jd,Jg,Ja,Jb,Jc],[J3,Jd,Je,Jw,Ja,Jb,Jc],[J3,Jd,Je,Ja,Jb,Jc],[Qz,Jp,Jd,Jg,Jf,Ja,Jc],[Jp,J4,Jd,Jg,Jf,Jb,Jc],[Jp,Jm,Jh,Jd,Jg,Jb],[Jp,Jm,Jd,J6,Jg,Jf,Jb],[Jp,Jm,Jd,Jg,Jf,Jj,Jb],[Jp,Jm,Jd,Jg,Jf,Ji],[Jp,Jt,Jd,Jf,Ja,JF,Ji],[Jp,JQ,Jd,Jg,Jf,Ja,Ji],[Jp,Jd,K3,Jg,Jf,Ja,Jb],[Jp,Jd,Jg,Jw,Ja,Jb,Jc],[Jp,Jd,Jg,Jf,Ja,JZ,Jb],[Jp,Jd,Je,Jf,Ja,Ji,JU],[Qj,Jd,Je,Jf,Ja,Ji,Jc],[QB,Jd,Je,Ja,Jn,Jc],[KV,Jd,Jg,Jf,Ja,Jb],[KV,Jd,Je,Jf,Ja,Ji,Jc],[Jo,Ju,Jm,Jd,Je,Jf,Ja],[Jo,Ju,Jh,Je,Ja,Jc],[Jo,Ju,Jd,Jg,Je,Jf,Ja],[Jo,Ju,Jd,Jg,Jf,Ja],[Jo,Js,Jh,Je,Ja,Jb,Jc],[Jo,Js,Jd,Je,Jf,Ji,Jc],[Jo,Jm,Jh,Je,Ja,Jb,Jc],[Jo,Jm,Jd,Jg,Jf,Ja,Jb],[Jo,Jm,Jd,Je,Jf,Ji,Jc],[Jo,Jt,Jh,Ja,Jb,Jc],[Jo,Jt,Jd,Jf,Ja,Ji,Jc],[Jo,Kb,Jh,Je,Ja,Jb,Jc],[Jo,Jh,JB,Je,Ja,Jb,Jc],[Jo,Jh,Jg,Je,Ja,Jb,Jc],[Jo,Jh,Jg,Ja,Jb,Jc],[Jo,Jh,Je,JC,Ja,Jb,Jc],[Jo,Jh,Je,Ja,Jn,Jc],[Jo,Jh,Je,Ja,Ji,Jc],[Jo,Kx,Je,Jf,Ja,Ji,Jc],[Jo,Jd,JB,Je,Jf,Ji,Jc],[Jo,Jd,JR,Je,Jf,Ja,Jc],[Jo,Jd,Jg,Jf,Ja,Ji,Jc],[Jo,Jd,Je,Jf,JC,Ji,Jc],[Jo,Jd,Je,Jf,Ja,Kq,Jc],[Jo,Jd,Je,Jf,Ja,JT,Jc],[Jo,Jd,Je,Jf,Ja,Kt,Jc],[Jo,Jd,Je,Jf,Ja,JF,Jc],[Jo,Jd,Je,Jf,Ja,Ku,Jc],[Jo,Je,Jf,Ja,Qc,Jc],[Jo,Je,Ja,Jn,Jc],[JL,Jh,Jd,Jg,Ja,Jb,Jc],[JL,Jh,Jd,Je,Ja,Jb,Jc],[JL,Jd,Jg,Jf,Ja,Ji,Jc],[JL,Jd,Jg,Jf,Ja,JW,Jc],[JL,Jd,Je,Jf,Ja,Ji,Jc],[JL,Jd,Je,Jf,Ja,JW,Jc],[JL,Jd,Jf,Ja,Jl,Jr,Jc],[Qk,Jd,Jg,Jf,Ja,Jl,Jc],[Qk,Jd,Je,Jf,Ja,Jl,Jc],[Ju,J4,Jd,Jg,Jf,Ja,Jb],[Ju,Jm,Jh,Je,Ja,Jj,Jb],[Ju,Jv,Jh,Jd,Jg,Ja,Jb],[Ju,Jv,Jd,Jf,Ja,Jl,Jb],[Ju,J5,Jd,Jg,Jf,Ja,Jb],[Ju,Jx,Jd,Jg,Jf,Ja,Jr],[Ju,Jh,Jd,Jg,Ja,Jl,Jb],[Ju,Jh,Jd,Jg,Ja,Jr],[Ju,Jh,Jd,Je,Ja,Jl,Jb],[Ju,Jh,Jg,Je,Ja,Jj,Jb],[Ju,Jh,Jg,Ja,Jj,Jb],[Ju,Jd,Jg,J7,Jf,Ja,Jb],[Ju,Jd,Jg,Jw,Ja,Jb],[Ju,Jd,Jg,KA,Jf,Ja,Jb],[Ju,Jd,Jg,Jf,Ja,Jj,Jr],[Ju,Jd,Je,J7,Jf,Ja,Jb],[Ju,Jd,Jf,Ja,Jl,Jr],[KG,Jd,Jg,Jf,Ja,Jb,Jc],[KG,Jd,Je,Jf,Ja,Jb,Jc],[KG,Jg,Jf,Ja,Jb,Jk,Jc],[KG,Je,Jf,Ja,Jb,Jk,Jc],[JX,Je,Ja,Jn,Ji,Jc],[KW,Jq,Jh,Je,Ja,Jb,Jc],[KW,Jq,Je,Jz,Ja,Jb,Jc],[JO,J5,Jd,Jf,Ja,Jb,Jc],[JO,Jh,Jg,Ja,Jj,Jb,Jc],[JO,Jh,Je,Ja,Jj,Jb,Jc],[JO,Jd,Jw,Ja,Jb,Jc],[Js,Jq,Jh,Je,Ja,Jb,Jc],[Js,Jq,Je,Jz,Ja,Jb,Jc],[Js,J5,Jd,Jf,Ja,Jb,Jc],[Js,Jh,Jg,Ja,Jj,Jb,Jc],[Js,Jh,Je,Jj,Jb,Ji,Jc],[Js,Jh,Je,Jb,Ji,Jy,Jc],[Js,Jd,Je,Ja,Jn,Ji,Jc],[Js,Jd,Je,Jn,Ji,Jc],[Js,Jd,Jw,Ja,Jb,Jc],[Js,Je,Ja,Jj,Jb,Jn,Jc],[KH,Jh,Jd,Ja,Jb,Jc],[KH,Jd,Ja,Jb,Jn,Jc],[Qm,Jd,Jg,Jw,Ja,Jb,Jc],[0x00ee00ee00000000,J4,Jd,Jg,Jf,Ja,Jb],[J4,Jm,Jd,Jg,Jf,Ja,Jb],[J4,Jv,Jd,Jg,Jf,Jb,Jc],[J4,Jd,Jg,Jf,Jl,Jb,Jc],[J4,Jd,Jg,Jf,Jb,Ji,Jc],[J4,Jd,Je,Jf,Jl,Jb,Jc],[KY,Jd,Je,Jn,Ji,Jc],[Kg,Jq,Jh,Je,Ja,Jb,Jc],[Kg,Jq,Jd,Jg,Jf,Ja,Jb],[Kg,Jq,Jg,Jf,Ja,Jb,Jk],[Kg,Jq,Je,Jz,Ja,Jb,Jc],[Jq,Jm,Jh,Je,Ja,Jb,Jc],[Jq,Jm,Jd,Jg,Jf,Ja,Jb],[Jq,Jm,Jg,Jf,Ja,Jb,Jk],[Jq,Jm,Je,Jz,Ja,Jb,Jc],[Jq,QH,Je,Jz,Jb,Jc],[Jq,JH,Jg,Ja,Jb,Jk,Jc],[Jq,JH,Je,Ja,Jb,Jk,Jc],[Jq,Jv,Jd,Jg,Jf,Jb,Jc],[Jq,Jv,Jg,Jf,Jb,Jk,Jc],[Jq,JP,Jg,Jf,Ja,Jb,Jc],[Jq,JP,Je,Jf,Ja,Jb,Jc],[Jq,Jt,Jh,Ja,Jb,Jc],[Jq,Jt,Jz,Ja,Jb,Jc],[Jq,Jt,Jf,JE,Ja,Jb,Jc],[Jq,Kb,Jh,Je,Jb,Jc],[Jq,Jh,Jg,Je,Ja,Jb,Jc],[Jq,Jh,Jg,Ja,Jb,Jc],[Jq,Jh,Je,Kr,Jb,Jc],[Jq,Jd,Jg,Jf,Ja,Jr,Jc],[Jq,Jd,Jg,Jf,Jl,Jb,Jc],[Jq,Jd,Je,Jf,Ja,Jr,Jc],[Jq,Jd,Je,Jf,Jl,Jb,Jc],[Jq,Jg,Je,Jz,Ja,Jb,Jc],[Jq,Jg,Jz,Ja,Jb,Jc],[Jq,Jg,Jf,JE,Ja,Jb,Jc],[Jq,Jg,Jf,Ja,Jk,Jr,Jc],[Jq,Jg,Jf,Jl,Jb,Jk,Jc],[Jq,Je,Kp,Ja,Jb,Jk,Jc],[Jq,Je,0xf030f070f030f070,Ja,Jb,Jk,Jc],[Jq,Je,Jz,Vk,Jb,Jc],[Jq,Je,Jf,KB,Ja,Jb,Jc],[Jq,Je,Jf,Ja,Qa,Jb,Jc],[Jq,Je,Jf,Ja,Jk,Jr,Jc],[Jq,Je,Jf,Jl,Jb,Jk,Jc],[KZ,Jh,Je,Ja,Jb,Jc],[KZ,Je,Jz,Ja,Jb,Jc],[Jm,Jv,Jh,Jd,Jg,Jb],[Jm,Jv,Jd,K5,Jg,Jf,Jb],[Jm,Jv,Jd,Jg,Jf,Jj,Jb],[Jm,Jv,Jd,Jf,Jl,Jb],[Jm,J5,Jd,Jg,Jf,Ja,Jb],[Jm,J5,Jd,Je,Jf,Ja,Jb],[Jm,Jx,Jd,Jg,Jf,Jl,Jb],[Jm,Jx,Jd,Jg,Jf,Jb,Ji],[Jm,Qp,Jd,Jg,Jf,Jl,Jb],[Jm,JI,Jd,Jg,Jf,Jb,Ji],[Jm,Jh,Jd,Jg,Ja,Jl,Jb],[Jm,Jh,Jd,Jg,Ja,Jb,Ji],[Jm,Jh,Jd,Jg,Jl,Jb],[Jm,Jh,Jd,Jg,Jb,Ji],[Jm,Jh,Jg,Je,Ja,Jj,Jb],[Jm,Jh,Jg,Ja,Jj,Jb],[Jm,Jh,Jg,Ja,Jb,Jk],[Jm,Jh,Je,Jj,Jb,Ji,Jc],[Jm,Jh,Je,Jb,Ji,Jy,Jc],[Jm,Jd,Jg,J7,Jf,Ja,Jb],[Jm,Jd,Jg,Jw,Ja,Jb],[Jm,Jd,Jg,Jf,Ja,Jb,J2],[Jm,Jd,Jg,Jf,Jj,Jl,Jb],[Jm,Jd,Jg,Jf,Jj,Jb,Ji],[Jm,Jd,Jg,Jf,Jl,Qw,Jb],[Jm,Jd,Jg,Jf,Jb,Ji,Jy],[Jm,Jd,Jg,Ja,Jb,Jn],[Jm,Jd,Je,Jw,Ja,Jb],[Jm,Jd,Je,Ja,Jn,Ji,Jc],[Jm,Jd,Je,Jn,Ji,Jc],[Jm,Jg,Jz,Ja,Jb,Jk],[Jm,Jg,Jf,JE,Ja,Jb,Jk],[Jm,Je,Ja,Jj,Jb,Jn,Jc],[QC,Jg,Jf,JE,Ja,Jb,Jk],[KI,Jh,Jd,Je,Ja,Jb],[KI,Jd,Je,Ja,Jb,Jn],[QD,Jh,Jd,Je,Ja,Jb],[QJ,Jd,Jg,Jw,Ja,Jb,Jc],[Qn,JP,Jg,Ja,Jb,Jk,Jc],[Qn,JP,Je,Ja,Jb,Jk,Jc],[JH,JV,Jd,Ja,Jb,Ji,Jc],[JH,JV,Jd,Ja,Jb,Jc],[JH,Jg,JE,Ja,Jb,Jk,Jc],[JH,Je,JE,Ja,Jb,Jk,Jc],[0x33002200ff00aa00,Jg,Jf,Ja,Jb,Jk,Jc],[Jv,JP,Jd,Jf,Ja,Jb,Jc],[Jv,JP,Jf,Ja,Jb,Jk,Jc],[Jv,QO,Jd,Jg,Jf,Jb],[Jv,Jh,Jg,Ja,Jb,Jk,Jc],[Jv,JQ,Jd,Jf,Ja,Jl,Jb],[Jv,Jd,Q4,Jg,Jf,Ja,Jb],[Jv,Jd,Jg,Jw,Ja,Jb,Jc],[Jv,Jd,Jg,Jf,Ja,JZ,Jb],[Jv,Jd,Jg,Ja,Jb,Jn,Jc],[Jv,Jg,Jz,Ja,Jb,Jk,Jc],[Jv,Jg,Jf,JE,Jb,Jk,Jc],[Jv,Jf,Ja,Jl,Jb,Jk,Jc],[0x33223322ff00ff00,Jd,Jg,Jf,Ja,JZ,Jb],[J5,Jd,Jf,Ja,Jl,Jb,Jc],[Km,Jd,Jg,Ja,Jb,Jc],[Km,Jd,Je,Ja,Jb,Jc],[JP,Jf,Ja,Jk,Jr,Jc],[JV,Jh,Jd,Jg,Ja,Jb,Jc],[JV,Jh,Jd,Je,Ja,Jb,Jc],[JV,Jd,Jf,Ja,Jl,Jb,Jc],[JV,Jd,Jf,Ja,Jb,JW,Jc],[JV,Jd,Jf,Ja,Jr,Ji,Jc],[Qo,Jd,Jf,Ja,Jb,Ji,Jc],[Jt,Jx,Jd,Jf,Ja,Jb,JF],[Jt,JI,Jd,Jf,Ja,Jb,JF],[Jt,Jh,Jd,Ja,Jb,JF],[Jt,Jh,Jd,Ja,Jb,JF,Ji],[Jt,Jh,Ja,Jj,Jb,Ji,Jc],[Jt,Jh,Ja,Jb,Ji,Jy,Jc],[Jt,Jd,Jf,Ja,Jj,Jb,JF],[Jt,Jd,Jf,Ja,Jb,JF,Jy],[Jt,Jd,Ja,Jb,Jn,Kv,Jc],[Jt,Jd,Ja,Jn,Ji,Jc],[Jt,Ja,Jj,Jb,Jn,Jc],[QL,Jd,Jf,Ja,Jl,Jb,Jc],[QL,Jd,Jf,Ja,Jb,Jc],[K1,Jh,Je,Ja,Jb,Jc],[K1,Je,Jz,Ja,Jb,Jc],[QN,Jd,Je,Jf,Jb,Ji,Jc],[Kw,Jh,Jd,Jg,Ja,Jb],[Kw,Jd,Jg,Jf,Ja,Jj,Jb],[Jx,Jd,Jg,Jf,Ja,Jb,JT],[Jx,Jd,Je,Jf,Ja,Jb,JU],[0x550055aa550055aa,Je,Jf,Ja,Jb,Ji,Jc],[QR,Jd,Jg,Jf,Ja,Jb,Jc],[QR,Jd,Je,Jf,Ja,Jb,Jc],[JI,Jd,Je,Jf,Ja,Jb,JU],[QT,Je,Jf,Ja,Jb,Ji,Jc],[QT,Je,Jf,Ja,Jb,Jc],[0x55ff55aa55ff55aa,Je,Jf,Ja,Jb,Ji,Jc],[Jh,Jd,K7,Ja,Jb,Ji,Jc],[Jh,Jd,K7,Ja,Jb,Jc],[Jh,Jd,Jg,Kd,Ja,Jb,Jc],[Jh,Jd,Jg,Ja,K9,Jb,Jc],[Jh,Jd,Jg,Ja,KC,Jb],[Jh,Jd,Jg,Ja,Jb,J8],[Jh,Jd,Jg,Ja,Jb,J9],[Jh,Jd,Jg,Ja,Jb,Ks,Jc],[Jh,Jd,Jg,Ja,Jb,JT],[Jh,Jd,Jg,Ja,Jb,JW,Jc],[Jh,Jd,Jg,Ja,KF,Jc],[Jh,Jd,Jg,Ja,Jr,Ji,Jc],[Jh,Jd,Je,Kd,Ja,Jb,Jc],[Jh,Jd,Je,Ja,K9,Jb,Jc],[Jh,Jd,Je,Ja,Jb,Ks,Jc],[Jh,Jd,Je,Ja,Jb,Ji,JU],[Jh,Jd,Je,Ja,Jb,Ji,KS],[Jh,Jd,Je,Ja,Jb,JU],[Jh,Jd,Je,Ja,Jb,Qe,Jc],[Jh,Jd,Je,Ja,Jb,KS],[Jh,Jd,Je,Ja,Jb,JW,Jc],[Jh,Jd,Je,Ja,KF,Jc],[Jh,Jd,Je,Ja,Jr,Ji,Jc],[Jh,Jd,Ja,Jl,Jb,Jr,Jc],[Jh,JB,Je,Jj,Jb,Ji,Jc],[Jh,JB,Je,Jb,Ji,Jy,Jc],[Jh,JR,Je,Ja,Jj,Jb,Jc],[Jh,JR,Je,Ja,Jb,Jy,Jc],[Jh,Jg,Ja,Jj,Jl,Jb,Jc],[Jh,Jg,Ja,Jj,Jb,Jr,Jc],[Jh,Jg,Ja,Jj,Jb,Ji,Jc],[Jh,Jg,Ja,Jl,Jb,Jk,Jc],[Jh,Jg,Ja,Jb,Ji,Jy,Jc],[Jh,Jg,Ja,Jk,Jr,Jc],[Jh,Je,JC,Jj,Jb,Ji,Jc],[Jh,Je,JC,Jb,Ji,Jy,Jc],[Jh,Je,Ja,Kq,Jj,Jb,Jc],[Jh,Je,Ja,Jj,Jl,Jb,Jc],[Jh,Je,Ja,Jj,Jb,JT,Jc],[Jh,Je,Ja,Jj,Jb,Ke,Jc],[Jh,Je,Ja,Jj,Jb,Kt,Jc],[Jh,Je,Ja,Jj,Jb,Jr,Jc],[Jh,Je,Ja,Jj,Jb,JF,Jc],[Jh,Je,Ja,Jj,Jb,Ku,Jc],[Jh,Je,Ja,Jl,Jb,Jk,Jc],[Jh,Je,Ja,Jb,Ke,Jy,Jc],[Jh,Je,Ja,Jb,JF,Jy,Jc],[Jh,Je,Ja,KE,Ji,Jc],[Jh,Je,Ja,Jk,Jr,Jc],[QZ,Jd,Je,Ja,Jb,Ji,Jc],[QZ,Jd,Je,Ja,Jb,Jc],[K2,Jd,Jg,Ja,Jb,Jc],[K2,Jd,Je,Ja,Jb,Jc],[Qs,Jd,Jg,Ja,Jb,Jc],[Qs,Jd,Je,Ja,Jb,Jc],[Kc,Jd,Jg,Ja,Jb,Jc],[Kc,Jd,Je,Ja,Jb,Ji,Jc],[Kc,Je,Ja,Jj,Jb,Jc],[Kc,Je,Ja,Jb,Jk,Jc],[Jd,K3,Jg,Jf,Ja,Jb],[Jd,J6,Jg,Jf,Ja,Jb,J8],[Jd,Q4,Jg,Jf,Ja,Jb],[Jd,K5,Jg,Q8,Jf,Ja,Jb],[Jd,JB,Je,Jn,Ji,Jc],[Jd,K6,Je,Ja,Jn,Ji,Jc],[Jd,JR,Je,Ja,Jn,Ji,Jc],[Jd,K7,Ja,Jb,Jn,Jc],[Jd,Q6,Jf,Ja,Jb,Ji,Jc],[Jd,Jg,Je,Ja,Jn,Ji,Jc],[Jd,Jg,Kd,Jf,Ja,Ji,Jc],[Jd,Jg,K8,Jf,Ja,Jb,Jc],[Jd,Jg,Q7,Jf,Ja,Jb,Jc],[Jd,Jg,Kz,Jw,Ja,Jb,Jc],[Jd,Jg,Va,Ja,Jb,Jc],[Jd,Jg,Ki,Jw,Ja,Jb],[Jd,Jg,Jw,Ja,Jl,Jb,Jc],[Jd,Jg,Jw,Ja,0xffecffecffa0ffa0,Jb,Jc],[Jd,Jg,Jw,Ja,Jb,Kk,Jc],[Jd,Jg,Jw,Ja,Jb,Ji,Jc],[Jd,Jg,KA,Jf,Jl,Jb,Jc],[Jd,Jg,KA,Jf,Jb,Ji,Jc],[Jd,Jg,0xee00ee00aaaaaaaa,Jf,Ja,Jb],[Jd,Jg,0xeeee00eeaaaa00aa,Jf,Ja,Jb,Jc],[Jd,Jg,0xeeeeee00aaaaaa00,Jf,Ja,Jb,Jc],[Jd,Jg,Jf,JE,Jl,Jb,Jc],[Jd,Jg,Jf,KB,Ja,Jb],[Jd,Jg,Jf,Ja,KP,Jb,Jc],[Jd,Jg,Jf,Ja,KC,Jj,Jb],[Jd,Jg,Jf,Ja,Vf,Jb,Jc],[Jd,Jg,Jf,Ja,JZ,Jl,Jb],[Jd,Jg,Jf,Ja,JZ,Jb,Ji],[Jd,Jg,Jf,Ja,Jj,Jb,J8],[Jd,Jg,Jf,Ja,Jj,Jb,J9],[Jd,Jg,Jf,Ja,Jj,Jb,JT],[Jd,Jg,Jf,Ja,Jj,KF,Jc],[Jd,Jg,Jf,Ja,KD,Jb,Jc],[Jd,Jg,Jf,Ja,KR,Jb,Jc],[Jd,Jg,Jf,Ja,Jb,0xffff00eeffff00aa,Jc],[Jd,Jg,Jf,Ja,Jb,Vm,Jc],[Jd,Jg,Jf,Ja,Jb,Vp,Jc],[Jd,Jg,Jf,Ja,Jb,0xffffee00ffffaa00,Jc],[Jd,Jg,Jf,Ja,Jb,Ji,Qg],[Jd,Jg,Jf,Ja,Jb,Qe],[Jd,Jg,Jf,Ja,Jb,Qf],[Jd,Jg,Jf,Ja,Jb,Qg],[Jd,Jg,Jf,Ja,J9,Ji],[Jd,Jg,Jf,Ja,J2,Jr,Jc],[Jd,Jg,Ja,Jl,Jb,Jn,Jc],[Jd,Jg,Ja,Jb,Ka,Jn],[Jd,Jg,Ja,Jb,Jn,Kk,Jc],[Jd,Jg,Ja,Jb,Jn,Kv,Jc],[Jd,Jg,Ja,Jb,Kk,Jc],[Jd,Jg,Ja,Jn,Jr,Jc],[Jd,Jg,Ja,Jn,Ji,Jc],[Jd,Je,Kd,Jf,Ja,Ji,Jc],[Jd,Je,Va,Ja,Jb,Jc],[Jd,Je,0xececa0ecececa0ec,Ja,Jb,Jc],[Jd,Je,Jw,Ja,Jl,Jb,Jc],[Jd,Je,Jw,Ja,Jb,Ji,Jc],[Jd,Je,KA,Jf,Jl,Jb,Jc],[Jd,Je,Jf,JE,Jl,Jb,Jc],[Jd,Je,Jf,Ja,KP,Jb,Jc],[Jd,Je,Jf,Ja,Vf,Jb,Jc],[Jd,Je,Jf,Ja,Jj,Jb,JU],[Jd,Je,Jf,Ja,KD,Jb,Jc],[Jd,Je,Jf,Ja,KR,Jb,Jc],[Jd,Je,Jf,Ja,Jb,Vm,Jc],[Jd,Je,Jf,Ja,Jb,Vp,Jc],[Jd,Je,Jf,Ja,Jb,JU,Jy],[Jd,Je,Jf,Ja,J2,Jr,Jc],[Jd,Je,KN,Jn,Ji,Jc],[Jd,Je,JC,Jn,Ji,Jc],[Jd,Je,Ja,0xff33a020ff33a020,Jb,Jc],[Jd,Je,Ja,Kr,Jb,Ke,Jc],[Jd,Je,Ja,0xffccff80ffccff80,Jb,Jn,Jc],[Jd,Je,Ja,Jl,Jb,Jn,Jc],[Jd,Je,Ja,Jb,Ke,Kv,Jc],[Jd,Je,Ja,Jb,Jn,KS],[Jd,Je,Ja,Jb,Jn,Vt,Jc],[Jd,Je,Ja,Jb,0xffffa0ecffffa0ec,Jc],[Jd,Je,Ja,Jb,Kk,Jc],[Jd,Je,Ja,J9,Jn,Jc],[Jd,Je,Ja,Ke,Jn,Jc],[Jd,Je,Ja,0xffffa000ffffa000,Jn,Ji,Jc],[Jd,Je,Ja,Ka,Jn,Ji,Jc],[Jd,Je,Ja,Jn,Kt,Jc],[Jd,Je,Ja,Jn,Jr,Jc],[Jd,Je,Ja,Jn,JF,Ji,Jc],[Jd,Je,Ja,Jn,Ku,Jc],[Jd,J7,Jf,Ja,Jb,Jr,Jc],[Jd,Jw,Ja,Jl,Jb,Jc],[Jd,Jf,Ja,0xffcc3300ff00ff00,Jl,Jb,Jc],[Jd,Jf,Ja,Jl,Jb,Ks,Jc],[Jd,Jf,Ja,Jl,Jk,Jr,Jc],[Jd,Jf,Ja,Jl,KF,Jc],[Jd,Jf,Ja,Jl,Jr,Ji,Jc],[0xcc00dd0000005500,Jg,Jf,Ja,Jb,Jk,Jc],[K6,Je,Ja,Jj,Jb,Jn,Jc],[Jg,Je,Jw,Ja,Jj,Jb,Jc],[Jg,Je,Ja,Jj,Jb,Jn,Jc],[Jg,K8,Jf,Ja,Jb,Jk,Jc],[Jg,Q7,Jf,Ja,Jb,Jk,Jc],[Jg,Jw,Ja,Jj,Jb,Jc],[Jg,Jw,Ja,Jb,Jk,Jc],[Jg,J1,Jf,Ja,JZ,Jb],[Jg,Jz,Ja,Jl,Jb,Jk,Jc],[Jg,Jz,Ja,Jk,Jr,Jc],[Jg,Jf,JE,Ja,Jk,Jr,Jc],[Jg,Jf,JE,Jl,Jb,Jk,Jc],[Jg,Jf,KB,Ja,Jb,Jk],[Jg,Jf,Ja,KP,Jb,Jk,Jc],[Jg,Jf,Ja,JZ,Jb,Jk],[Jg,Jf,Ja,KD,Jb,Jk,Jc],[Jg,Jf,Ja,KR,Jb,Jk,Jc],[Jg,Jf,Ja,Jb,Jk,Qf],[Jg,KL,Ja,Jb,Jk,Jc],[Jg,Ja,Jj,Jb,Jn,Jc],[Je,Jw,Ja,Jj,Jb,Jc],[Je,Jw,Ja,Jb,Jk,Jc],[Je,0xf030a020f030a020,Ja,Qa,Jb,Jk,Jc],[Je,0xf030b030f030b030,JE,Ja,Jb,Jk,Jc],[Je,Kp,JE,Ja,Jb,Jk,Jc],[Je,Jz,Ja,Jl,Jb,Jk,Jc],[Je,Jz,Ja,Jk,Jr,Jc],[Je,Jf,JE,Ja,Jk,Jr,Jc],[Je,Jf,JE,Jl,Jb,Jk,Jc],[Je,Jf,Ja,KP,Jb,Jk,Jc],[Je,Jf,Ja,KD,Jb,Jk,Jc],[Je,Jf,Ja,KR,Jb,Jk,Jc],[Je,Jf,Ja,Jb,0xffff55aaffff55aa,Jc],[Je,Jf,Ja,KE,J2,Jc],[Je,0xf0fca0ecf0fca0ec,Ja,Jb,Jk,Jc],[Je,KL,Ja,Jb,Jk,Jc],[Je,Ja,KO,Jn,Jc],[Je,Ja,Jj,Jb,Ka,Jn,Jc],[Je,Ja,Jj,Jn,Ji,Jc],[Je,Ja,Jn,Ji,Jy,Jc],[Jf,Ja,Jl,Jk,Jr,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 168) (nx := stop_x_5) (decHints stop_P 1894 [0x2a2a7bf0fa7261af,0xfa201f79f101f44f,0xddc0768fa2801f56,0x0ab0f043a0a000f7,0xdcd7db0facd60f54,0xa71f0cd700f0b0f7,0x01dd2c1060fa00f4,0xbdb268b2960df22c,0xa93b798b28b28b23,0xc0710f2028d8d8b0,0x2ab073f00c073f00,0x32127b26102ab2bc,0x211ffb1270ffb032,0x981fa2a7ed27dbfb,0x189f04bffd80fb2f,0x6220ffd3b280fa4f,0x20f3b41ffd01f25f,0x4f20f3d90fb2f90f,0xd1073f073f0190fa,0x61fb3f5c9d061f09,0xc92f20205c0a3f5c,0xc50505050905c085,0x5010b6f1d0f5050c,0x03b903b0128b2150,0x9fd268ba1f91f91f,0xddf4fa1f37ff4f7d,0x34f8b3d937f8b00f,0x05f05f20f15f01f6,0x8ba1fd3fc3f47f7d,0xfe3f3cc3f00f8beb,0xf3d8b3b93b9e3fd3,0x3257f21ff3ff3f04,0xf8f3b09f14f635f2,0xf98b9f4f3b90ffd9,0x3b80f93bdcf98bca,0x624f2137fc3f9c1f,0x8b28b3b8b23b231f,0x01fb1f05f14f2626,0x2fd3f31f3df3fc1f,0xfe3fc1fb1f14f7da,0xfb2f41f625f31f00,0x6168b24f21fa2f35,0xff8f3b267f15f3b2,0xdaf47f9204f3b9dc,0xf973f073f073f012,0x190a1f90973f4dea,0x5f5d4cc0f0dd4190,0x3045f4c77f0445f5,0xf77f91c2fb0f9f4f,0x061f01c0f037f9a0,0x7f04055f161fc2f1,0xf10145f00cdd84c7,0xab24dab2a62a7251,0xd2f5b15bff40df4d,0xb09bd2f02b05129b,0xdfab2ab209b09b09,0x30f69b25b376ff40,0x2730f5b05f65f05f,0x2852070765f06fb0,0x05015f30f5b20203,0x109b19ffb270ffb2,0x2062fb09b975f85f,0x54f09ab54f92fb7b,0xb9c87fd1fd1f12f9,0x2e2fe2f12f9c87fa,0xf0ab0ab2ab2e40df,0xe1f97faba7f97f64,0xbbc90a0fabbc9ab0,0x2ab2bce40df2a0fa,0xab90bc6b7f295fab,0x4f02fabbafa5f54f,0x287fa0fbca0ff1f6,0x2ff2ff1f0950dfab,0xb5fab295fb7ff2f0,0x9fd1fab90bc674f2,0xbbca0f03fa7fc7f2,0x51f0e2fa0fabbafa,0x7ffaf003fe1ffaf4,0xb12f950df2ab2abc,0xa0f90b5f274f480a,0x0505cc50d0569f05,0xb5a02b0a02b22f05,0xc84f23fa540f33f2,0x94f0a050bf02b513,0x7fb0f5a32350a13f,0xc584f140f5d5f3cd,0xfa87f3c03c43c3f3,0x3f13f39fd3f84fe7,0x7f101ecf02bcc5dd,0x503c050bf33f010d,0x4fa02b22f0140f0c,0xfaeaf022f2be3f08,0x2f013e3f4ac5f013,0x94f23f0101d5ffb4,0x223fe7fa08020201,0x0494f0a39f04fb01,0x3c91e2f3c03c4bb4,0x2052fb47fe7fd5f5,0xf0850e5ffb211ffb,0xf170d0f1bfbb2bd0,0x17f017f017f010f7,0x97f09090101017f0,0x564f046f9050569f,0xcb04a9f19502bd0f,0xb01a7f09bf950f5f,0xb049f62f0fb22f05,0xbf62f8fb08ff5f0f,0xc51fe6ff7f06f802,0x02c0760dfe1f2c02,0x40dfad0df17f0419,0x5f03bf940df61209,0xf0a16f0a0a071f9c,0xf16ff3f26fa32f18,0x016fa32ff3fa0f28,0x7121f0a32f86f21f,0xf7426fa71053d48f,0x4f926f1318fafb28,0xc0505055b501e0f0,0x050505d38f06060c,0x07f0101007f01d5c,0x0df01b6f020726a6,0x4509b015b0101064,0x9f05014542f4505d,0x6f014a4f5c01019a,0x0750df050501c4f3,0xf07f2640df02cd4f,0xf79f0a2a28056f68,0xa6f020236f821007,0x66fc9f8bf02c2085,0x1f314f38f14f245f,0xfe9f3140fa8fb1fb,0xf84f53f3177f2c43,0x002f66fd6fb0fac1,0xd9c1f13fa0ff9f01,0x4f1f2c02c066f40c,0x5f31fa0f31f202c0,0x5f257f7241fa4f12,0x1a2f16f2c1298f33,0xfe40df6295f124f2,0x08a7ba71a2f32f57,0xc020722c04b7f2c8,0x05c04bf5c61f89f5,0xb09b05bf9b05c202,0x7209b3076f9b0209,0x32034f25b76f10f2,0x50cb9040503b03b9,0x2fb72028fb0723cb,0x201986f072ed0207,0x6f010703bfa6f06f,0x99fc6ffcf9b01014,0x00d050d0558f061f,0xf06bf107bf1088f1,0xd62f050105d1bf58,0x01d4f01d0f104c09,0x7fdc053c0901050d,0x109b05b10b50df01,0x4f4050591f702b5b,0x0df1d051db2f05ca,0x02c017f0cc078fa4,0x77cf01cc0750df01,0x9011d01d136f91f0,0x0590797cf9090a90,0x2b01c4f0c9f8bf2b,0xfb96fb4f04101d9f,0x04c04c5cfb04c38d,0x1f43f4c0a559f09a,0x04cd4f0fb0c9f4c6,0xfb08bf4c4e9f4c9d,0xa4a53f040104c4f0,0x0dfc4f08fd4f0f9f,0xfb4f94f23fafb7ad,0x8201205d02081b60,0xdf44f007f79f0101,0x07f056f102c07a40,0xc19ffb0f0f2144f0,0x05b40fb0a2e5ffb1,0xa6f05d0725705b02,0xa0a281f02b9f572b,0x61f20202a96f303d,0xa1c2142f01520202,0x70b4f147fb127bfb,0x081498f4c602728b,0x1018fa240104a6f8,0x6f2ba8fc0f2c02a2,0x7bfa3fc9f75fc6fd,0x55f2b5d0bf33f2b0,0x50578f0f2f0c66f0,0x2660df01da050cc0,0xbf2698f367fb60df,0xa8f109bf101f8f32,0xd0f85ffcf3d0fd2f,0xd0fd7f188fb3f43f,0x10d0f0d6fc2f1caf,0xaf09010301a5fd0f,0x402cb8f01c7fb8f0,0x63ff6f02c0403f2c,0xc012f3c043c63f04,0x108b0b50df01e6f3,0xfa40df0c8f93c910,0x1450df901f6f460d,0x0f10d0f00af193c9,0x43f9e9f10a0129fd,0x0fdcfd5f953f349f,0x09f92f212d9f919e,0xc808b5f0d0f0261f,0x8b0181d82c0474f2,0x1f20206a26aa40df,0xfd9f161213d0f026,0x6f53f30f21e0f2da,0xff9f65f217e7f262,0x0b8f2a39f27b2628,0xc51fc8f00cfaf63f,3072]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 492 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[J0,Jp,Jd,Je,Jf,Ja,Ji,Jc],[J0,Jx,Je,Jf,Ja,Jb,Ji,Jc],[J0,JI,Je,Jf,Ja,Jb,Ji,Jc],[J0,JI,Je,Jf,Ja,Jb,Jc],[J0,Jh,Je,Ja,Jb,Ji,Jc],[JN,Jp,Jd,Je,Jf,Ja,Ji,Jc],[JN,Jx,Jd,Je,Jf,Ja,Jb,Jc],[JN,JI,Jd,Je,Jf,Ja,Jb,Jc],[JN,Jh,Jd,Je,Ja,Jb,Ji,Jc],[JN,Jh,Jd,Je,Ja,Jb,Jc],[JN,Jd,Je,Jf,Ja,Jj,Jb,Jc],[JN,Jd,Je,Jf,Ja,Jb,Jy,Jc],[JD,Jp,Jd,Je,Jf,Ja,Ji,Jc],[JD,Jx,Jd,Je,Jf,Ja,Jb,Jc],[JD,JI,Jd,Je,Jf,Ja,Jb,Jc],[JD,Jh,Jd,Je,Ja,Jb,Ji,Jc],[JD,Jh,Jd,Je,Ja,Jb,Jc],[JD,Jd,Jg,Jf,Ja,Jb],[JD,Jd,Jg,Jf,Ja,Jb,Ji],[JD,Jd,Je,Jf,Ja,Jj,Jb,Jc],[JD,Jd,Je,Jf,Ja,Jb,Jy,Jc],[0x000033000000ff00,Jd,Jg,Jf,Ja,Jb,Jc],[0x00004c4c00004c4c,Jd,Je,Ja,Jb,Jn,Jc],[0x00005500ff00ff00,Je,Jf,Ja,Jb,Jk,Jc],[Kl,Jh,Jd,Je,Ja,Jb,Jc],[Kl,Jd,Je,Ja,Jb,Jn,Jc],[0x00005f5f00000000,Jd,Je,Ja,Jb,Jn,Jc],[KT,Je,Ja,KO,Jb,Jc],[KT,Je,Ja,Jj,Jb,Jc],[JA,Jm,Jg,Jf,Ja,Jb],[JA,Jv,Jg,Jf,Ja,Jb,Jc],[JA,Jv,Je,Jf,Ja,Jb,Jc],[JA,Jg,Jf,Ja,Jl,Jb,Jc],[JA,Je,Jf,Ja,Jl,Jb,Jc],[JA,Je,Ja,Jn,Jc],[Qx,Jh,Jd,Je,Ja,Jb,Jc],[JJ,Jx,Jd,Jg,Jf,Ja,Jb,Jc],[JJ,Jx,Jd,Je,Jf,Ja,Jb,Jc],[JJ,Jh,Jd,Jg,Ja,Jb,Jc],[JJ,Jh,Jd,Je,Ja,Jb,Jc],[JJ,Jd,Jg,Jf,Ja,Jj,Jb,Jc],[JJ,Jd,Je,Jf,Ja,Jj,Jb,Jc],[JJ,Jd,Jf,Ja,Jl,Jb,Jc],[JG,Jo,Jd,Je,Jf,Ja,Jc],[JG,Js,Jx,Jd,Jf,Ja,Jb,Jc],[JG,Js,Jh,Jd,Ja,Jb,Jc],[JG,Js,Jd,Jf,Ja,Jj,Jb,Jc],[JG,Jx,Jd,Jg,Jf,Ja,Jb,Jc],[JG,Jh,Jd,Jg,Ja,Jb,Jc],[JG,Jh,Je,Ja,Jj,Jb,Jc],[JG,Jd,Jg,Jf,Ja,Jj,Jb,Jc],[JG,Jd,Jf,Ja,Jl,Jb,Jc],[Qz,Jd,Jg,Jf,Ja,Jb,Jc],[JK,Jm,Jd,Jg,Ja,Jb],[JK,Jv,Jd,Jg,Ja,Jb,Jc],[JK,Jv,Jd,Je,Ja,Jb,Jc],[JK,Jd,Jg,Ja,Jl,Jb,Jc],[JK,Jd,Je,Ja,Jl,Jb,Jc],[QA,Jh,Jd,Je,Ja,Jb,Jc],[Jp,JX,Jh,Je,Ja,Jb,Jc],[Jp,Js,Jh,Jd,Je,Jb,Jc],[Jp,Js,Jd,J6,Je,Jf,Jb,Jc],[Jp,Js,Jd,Je,Jf,Jj,Jb,Jc],[Jp,Js,Jd,Je,Jf,Ji,Jc],[Jp,Jm,Jh,Jd,Je,Jb,Jc],[Jp,Jm,Jd,J6,Je,Jf,Jb,Jc],[Jp,Jm,Jd,Jg,Jf,Ja,Jb],[Jp,Jm,Jd,Jg,Jf,Jb],[Jp,Jm,Jd,Je,Jf,Jj,Jb,Jc],[Jp,Jm,Jd,Je,Jf,Ji,Jc],[Jp,JH,Jd,Jg,Ja,Jb,Jc],[Jp,JH,Jd,Je,Ja,Jb,Jc],[Jp,0x3030f0303030f030,Jd,Je,Ja,Jb,Jc],[Jp,Jt,Jh,Jd,Ja,Jb,Jc],[Jp,Jt,Jd,J6,Jf,Ja,Jb,Jc],[Jp,Jt,Jd,Jf,Ja,Jj,Jb,Jc],[Jp,Jt,Jd,Jf,Ja,Ji,Jc],[Jp,JY,Jd,Je,Jf,Ja,Ji,Jc],[Jp,QY,Jd,Je,Jf,Ja,Jb,Jc],[Jp,Jh,Q1,Je,Ja,Jb,Jc],[Jp,Jh,Jd,JB,Je,Jb,Jc],[Jp,Jh,Jd,Jg,Je,Ja,Jb,Jc],[Jp,Jh,Jd,Jg,Ja,Jb,Jc],[Jp,Jh,Jd,Je,JC,Jb,Jc],[Jp,Jh,Jd,Je,Ja,Ji,Jc],[Jp,Jh,J6,Je,Ja,Jb,Jc],[Jp,Jh,Je,Ja,Jj,Jb,Jc],[Jp,Qr,Jd,Je,Ja,Jb,Jc],[Jp,0xa0a0f0a0a0a0f0a0,Jd,Je,Ja,Jb,Jc],[Jp,Kx,Jd,Je,Jf,Ja,Ji,Jc],[Jp,JQ,Jd,Jg,Jf,Ja,Jb],[Jp,JQ,Jd,Je,Jf,Ja,Ji,Jc],[Jp,Jd,K3,Je,Jf,Ja,Jb,Jc],[Jp,Jd,J6,Jg,Jf,Ja,Jb,Jc],[Jp,Jd,K4,Je,Ja,Jb,Jc],[Jp,Jd,JR,Je,Jf,Ja,Ji,Jc],[Jp,Jd,Jg,Je,Jf,Ja,Ji,Jc],[Jp,Jd,Jg,Kd,Jf,Ja,Jb,Jc],[Jp,Jd,Jg,J1,Jf,Ja,Jb,Jc],[Jp,Jd,Jg,Jf,Ja,Jj,Jb,Jc],[Jp,Jd,Jg,Jf,Ja,Jl,Jb,Jc],[Jp,Jd,Jg,Jf,Ja,Jb,J8],[Jp,Jd,Jg,Jf,Ja,Ji,Jc],[Jp,Jd,Je,Kd,Jf,Ja,Jb,Jc],[Jp,Jd,Je,Kp,Ja,Jb,Jc],[Jp,Jd,Je,Qu,Ja,Jb,Jc],[Jp,Jd,Je,Jf,Ja,KQ,Jb,Jc],[Jp,Jd,Je,Jf,Ja,JZ,Jb,Jc],[Jp,Jd,Je,Jf,Ja,Jl,Jb,Jc],[Jp,Jd,Je,Jf,Ja,JF,Ji,Jc],[Qj,Jd,Je,Jf,Ja,KQ,Jb,Jc],[Qj,Jd,Je,Jf,Ja,Jb,Jc],[QB,Jh,Jd,Je,Ja,Jb,Jc],[KV,Jd,Je,Jf,Ja,Jb,Jc],[Jo,Ju,Jd,Je,Jf,Ja,Jc],[Jo,Js,Jd,Je,Jf,Ja,Jb,Jc],[Jo,Jm,Jd,Je,Jf,Ja,Jb,Jc],[Jo,Jt,Jd,Jf,Ja,Jb,Jc],[Jo,Jh,Je,Ja,Jb,Jc],[Jo,Ko,Je,Jf,Ja,Jb,Jc],[Jo,Jd,JB,Je,Jf,Ja,Jb,Jc],[Jo,Jd,Jg,Je,Jf,Ja,Jb,Jc],[Jo,Jd,Jg,Jf,Ja,Jb,Jc],[Jo,Jd,Je,Jf,JC,Ja,Jb,Jc],[Jo,Jd,Je,Jf,Ja,Ji,Jc],[JL,Jd,Jg,Jf,Ja,Jl,Jb,Jc],[JL,Jd,Jg,Jf,Ja,Jb,Jc],[JL,Jd,Je,Jf,Ja,Jl,Jb,Jc],[JL,Jd,Je,Jf,Ja,Jb,Jc],[Ju,Jm,Jx,Jd,Je,Jf,Ja,Jb],[Ju,Jm,Jh,Jd,Je,Ja,Jb],[Ju,Jm,Jd,Je,Jf,Ja,Jj,Jb],[Ju,JH,Jd,Jg,Ja,Jb],[Ju,Jv,Jd,Jg,Jf,Ja,Jb],[Ju,Jx,Jd,Jg,Je,Jf,Ja,Jb],[Ju,Jx,Jd,Jg,Jf,Ja,Jb],[Ju,Jh,Jd,Jg,Je,Ja,Jb],[Ju,Jh,Jd,Jg,Ja,Jb],[Ju,Jh,Je,Ja,Jj,Jb,Jc],[Ju,Jd,Jg,Je,Jf,Ja,Jj,Jb],[Ju,Jd,Jg,J1,Jf,Ja,Jb],[Ju,Jd,Jg,Jf,Ja,Jj,Jb],[Ju,Jd,Jg,Jf,Ja,Jl,Jb],[Ju,Jd,Jg,Jf,Ja,Jr],[Ju,Jd,Je,Jf,Ja,Jl,Jb],[JX,JI,Je,Jf,Ja,Jb,Ji,Jc],[JX,Jh,Je,Ja,Jb,Ji,Jc],[JX,Je,Jf,Ja,Jb,J2,Jc],[JX,Je,Ja,Jb,Jn,Jc],[KW,Jq,Jd,Je,Jf,Ja,Jb,Jc],[KW,Jq,Je,Jf,Ja,Jb,Jk,Jc],[JO,Jv,Jd,Jf,Ja,Jb,Jc],[JO,Jx,Jd,Jg,Jf,Ja,Jb,Jc],[JO,Jx,Jd,Je,Jf,Ja,Jb,Jc],[JO,Jh,Jd,Jg,Ja,Jb,Jc],[JO,Jh,Jd,Je,Ja,Jb,Jc],[JO,Jd,Jg,Jf,Ja,Jj,Jb,Jc],[JO,Jd,Je,Jf,Ja,Jj,Jb,Jc],[Js,Jq,Jd,Je,Jf,Ja,Jb,Jc],[Js,Jq,Je,Jf,Ja,Jb,Jk,Jc],[Js,Jx,Jd,Jg,Jf,Ja,Jb,Jc],[Js,Jx,Jd,Je,Jf,Jb,Ji,Jc],[Js,JI,Jd,Je,Jf,Jb,Ji,Jc],[Js,Jh,Jd,JB,Ja,Jb,Jc],[Js,Jh,Jd,Jg,Ja,Jb,Jc],[Js,Jh,Jd,Je,Ja,Jb,Ji,Jc],[Js,Jh,Jd,Je,Jb,Ji,Jc],[Js,Jh,Je,Ja,Jj,Jb,Jc],[Js,Jh,Je,Ja,Jb,Jk,Jc],[Js,Kc,Jd,Je,Ja,Jb,Jc],[Js,Jd,Jg,Jf,Ja,Jj,Jb,Jc],[Js,Jd,Je,Jf,Ja,Jb,J2,Jc],[Js,Jd,Je,Jf,Jj,Jb,Ji,Jc],[Js,Jd,Je,Jf,Jb,Ji,Jy,Jc],[Js,Jd,Je,Ja,Jb,Jn,Jc],[Js,Je,Jz,Ja,Jb,Jk,Jc],[Js,Je,Jf,JE,Ja,Jb,Jk,Jc],[Ql,Jh,Jd,Je,Ja,Jb,Jc],[Ql,Jd,Je,Jf,Ja,Jj,Jb,Jc],[0x00cc44cc00cc44cc,Je,Jf,JE,Ja,Jb,Jk,Jc],[J4,Jd,Jg,Je,Jf,Ja,Jb,Jc],[J4,Jd,Jg,Jf,Ja,Jb,Jc],[KY,Jh,Jd,Je,Ja,Jb,Jc],[KY,Jd,Je,Ja,Jb,Jn,Jc],[Kg,Jq,Jd,Je,Jf,Ja,Jb,Jc],[Kg,Jq,Je,Jf,Ja,Jb,Jk,Jc],[Jq,Jm,Jd,Je,Jf,Ja,Jb,Jc],[Jq,Jm,Je,Jf,Ja,Jb,Jk,Jc],[Jq,Jt,Jd,Jf,Ja,Jb,Jc],[Jq,Jt,Jf,Ja,Jb,Jk,Jc],[Jq,Jh,Je,Ja,Jb,Jc],[Jq,Ko,Je,Jf,Ja,Jb,Jc],[Jq,Jd,Jg,Je,Jf,Ja,Jb,Jc],[Jq,Jd,Jg,Jf,Ja,Jb,Jc],[Jq,Jg,Je,Jf,Ja,Jb,Jk,Jc],[Jq,Jg,Jf,Ja,Jb,Jk,Jc],[Jq,Je,Jz,Ja,Jb,Jc],[Jq,Je,Jf,JE,Ja,Jb,Jc],[KZ,Jd,Je,Jf,Ja,Jb,Jc],[KZ,Je,Jf,Ja,Jb,Jk,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 492) (nx := stop_x_6) (decHints stop_P 1951 [0xab72b81dff0f66cf,0x67091df6726f81df,0x761c1df7b7646a61,0xf3baf0f7ba701f7b,0x12bc085f48527af0,0x70e81dfa270a81df,0x0f1a1df45b83c1df,0x804c1df7070771fb,0xc320700f3a1df010,0x27d0700fd02df10b,0xd07071f212df9727,0x0fa08da060fdc1d7,0x0a011fa81f20f541,0x0f00c0170f0aed04,0x1df042d708d80fa7,0x60f010ffda11f4bf,0x2dd080fedaab260f,0x519add0afd8081fa,0x0cc05cc5050fc50c,0x9020320323203232,0x8b23b23b5723bdb5,0x022df1c20301cdb2,0x1ff4f3b91f1c2012,0xb20120120237f52a,0xdb1613352df6161f,0xcb0101db16136161,0xcb21f0cb021fcbfc,0xc2b0cb08ccf08cb0,0xc3f02b21f21f02b0,0xe3f82b802b02bd3f,0x14f04f1352df347f,0x3b205b3b65f3f91f,0x7f981df1ccc81df0,0x5c0812d81df05c05,0x05591df05c1df5c0,0x031f4025f5ca91df,0x2f91df06c1df5c04,0xf9013904085c41f0,0xf05c25ffe1dfae1d,0x41fc02df201324b1,0x31f922df05c1f05c,0xd94f63600c00c00c,0xb6a2f3b6333fc1f7,0x03060bb3224f35f3,0xb34f8020334f0302,0x67f981df50835f0b,0x3a91df80805c85c0,0xdf263040b2f3444f,0xb1df141f3600f6b1,0xa2f644f3634f3638,0x4f0bb44ffe1df890,0xcd9505cb2f80c542,0x0945f0900b5c95c0,0xcb05cb05014010eb,0x581b05cb050cb050,0xb02b0502b0c2b02b,0x8b6582b502b02b02,0xb27b6575b604505b,0x03b05b0205b57b53,0x05b05b040283b05b,0x155f405c0f040205,0x8b05450f3b45013c,0x8b55f551f4505c2f,0x50240c2f5c0f51f0,0x5040504508b451f0,0x05753b4505753b04,0x54543b453b6c5b05,0x2f455b059c505159,0x5653b27b575b63bd,0x030e91df210b05b6,0xf58b0b503b03b201,0xf8b791df5450491d,0xc0f5953b03b45419,0x655bf0f262042624,0xb5655b652565b3b5,0xb656255b25627b25,0x653b65623b020423,0x30f0dc1df65f3b65,0xc530f30f03b75f04,0xf8b05ec1df8b65fc,0x42402df020565b55,0x400c7d1df0505b05,0x7fcc504e1df95190,0xde1df19c50445f07,0x1df50402b05c2f05,0x1df4505054508bec,0x50c5b0530f45057d,0x753b402df060f51f,0x62653b25623b0505,0x8b4dd2f0cc575f05,0x3bdb53b54f08b4d0,0x03b5db5d1fdb58b2,0xbddc1f96e2f87f09,0x8097fe1fa7f964f8,0xf1f7d63bdb3b6070,0x3b61019c02f35f7c,0xf2f95fac8bb7fdd6,0xf8b3b913d193b97f,0x3b6161b603f96ca5,0x8b39ffaf6c7f3bdb,0xf29fa2f6f1f3b12f,0xbb5f22f6a5f3b974,0x1692fccf64f6b7f8,0xf68b3be7f6ccf3b2,0xf60bf12f253b8bcc,0xf3b61010309d6040,0xb24fc1f93bdb0b29,0x13d190f9098ba7f3,0xb3d90b74f8b98b09,0xf95f13f3d3bb1f98,0xd5f28bb5f9c3d1e1,0xfccf22fdb6db23f6,0x3f7d84f02f40f6c5,0x0ddd7ff2f23f03f1,0x00cf5f49fc3f00c5,0x73fe5f00cf5f0191,0xf0500cf7f00cd3f0,0xf1bf06f012106fe3,0x4241eb208f47f073,0x59f4020159f01020,0xfc010eb043497f01,0x6f032f1910fc0cb0,0x0f10804bf30432f1,0x91eb0a4f8d97909e,0x1843041926f1e0f1,0x434180869f036f14,0x8f0446f1479f170f,0x929341f1438f16f2,0x59f97b46f36f91ed,0x7f018936f1d0364f,0xf01019190904901a,0x193d080f973bf956,0x166f18f901eb946f,0xd00c02be1f93d1eb,0x32f32f0919128f0b,0x26f66f4c38f0489f,0x2191df80869f89f0,0x8f7b761c1df7b267,0x2df626a2a627ba75,0xdb1276af42df6205,0xb231258f7b13417b,0x1df23ecf204dab2a,0x6bf093fe21df4db2,0xdf050cc050381df5,0x05b132b0cc050f40,0xf9b09b0122b9b09b,0x09b691df02b07c1d,0x9b0509b096f9ba9f,0x42f082b08c1df9b0,0xf9e1df9b2b39809b,0x329b09b09b99f096,0x271d09b8042f9b2b,0x1df232b4f08ab2ab,0x5b132bc4fe21dfa2,0x52532707069b09b0,0x1df0359c1df9b020,0x02030b9f37bf0269,0xb6f705b7ac1df09b,0x070605b07037c68f,0xc1df5b0707a6fc6f,0x5b142f00f5b6321b,0xb9f34f37c5b78f1b,0xdf30f1f7c9b5b68f,0x7c0206d07c032cc1,0xb90205b0305b3b4f,0xbd4f0b9f9e1dfbbe,0x7c705b71b9b09b0b,0x70602f07068f75b0,0x203231d02f070a6f,0x8f0612dffb0d12df,0x3c6fb6f030203037,0x0bb207c0152dfbb0,0x60df742df23c4f7c,0x02b5b805b085b9bb,0x9b23642df205b05b,0x550df253f9b21010,0xfcd3f1df00b9b09b,0xf9b650df9b0b9bfc,0xb650df550dfd9f43,0xb7b3bf88f77fe9f9,0xfb6fb2ab2fb2bc6f,0xf3f7b2fbab7b2301,0xc9ab2ab2f9f7b2fb,0xf2d21df9a8f98f09,0x6f63fab20abb8fd6,0xff6fc8fd21df29ce,0xdfabbc9c6cab6c93,0x9c4d0193f9c6ca11,0x6cab9c93f9c6cd8f,0x7bab6cd8f9cb11df,0x2ab98f7b0b2ecfbc,0xb7bd11df021df2bc,0x11dfabf7bb4fbc2a,0xa0f27ba11dfbcabf,0x20aafabaaf21663f,0xab2abfab2103076f,0xb93f6321df2421df,0x19ab5bf9d1df0ab0,0xbf11dfab0baba8f0,0x1df221dfabbafab0,0xabbafbc9c121df61,0xf2103086f20e6f9c,0xf6f21df031df511d,0x2df0521df93f911d,0xb2af9c0bbaf48f33,0x1df1afbaf9c0d6f0,0x0b9c821df711df92,0xbf0bab9c93f811df,0xc8f9c0b2af9cbafb,0xab7b2bc6bf0b9c0b,0xfbc2bc2abb8f7b0b,0xbcabbbf521df7bc4,0x7b0afc21df2b11df,0xfaaf6f6fa0f27bab,0x20aaf2aafabd8f2a,0x20231df2020cbf20,171]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jm,JH,Jd,Jg,Ja,Jb],[Jm,Jv,Jd,Jg,Jf,Ja,Jb],[Jm,Jv,Jd,Jg,Jf,Jb],[Jm,Jx,Jd,Jg,Je,Jf,Ja,Jb],[Jm,Jx,Jd,Jg,Jf,Ja,Jb],[Jm,Jx,Jd,Je,Jf,Jb,Ji,Jc],[Jm,JI,Jd,Je,Jf,Jb,Ji,Jc],[Jm,Jh,Jd,Jg,Je,Ja,Jb],[Jm,Jh,Jd,Jg,Ja,Jb],[Jm,Jh,Jd,Je,JC,Ja,Jb],[Jm,Jh,Jd,Je,Ja,Jb,Ji,Jc],[Jm,Jh,Jd,Je,Jb,Ji,Jc],[Jm,Jh,Je,Ja,Jj,Jb,Jc],[Jm,Jh,Je,Ja,Jb,Jk,Jc],[Jm,Jd,Q3,Jg,Jf,Ja,Jb],[Jm,Jd,Jg,Je,Jf,Ja,Jj,Jb],[Jm,Jd,Jg,J1,Jf,Ja,Jb],[Jm,Jd,Jg,Jf,Ja,Jj,Jb],[Jm,Jd,Jg,Jf,Ja,Jl,Jb],[Jm,Jd,Jg,Jf,Ja,Jb,Jk],[Jm,Jd,Jg,Jf,Ja,Jb,Ji],[Jm,Jd,Jg,Jf,Jl,Jb],[Jm,Jd,Jg,Jf,Jb,Ji],[Jm,Jd,Je,Jf,Ja,Jb,J2,Jc],[Jm,Jd,Je,Jf,Jj,Jb,Ji,Jc],[Jm,Jd,Je,Jf,Jb,Ji,Jy,Jc],[Jm,Jd,Je,Ja,Jb,Jn,Jc],[Jm,Jg,Jf,Ja,Jb,Jk],[Jm,Je,Jz,Ja,Jb,Jk,Jc],[Jm,Je,Jf,JE,Ja,Jb,Jk,Jc],[QC,Je,Jf,JE,Ja,Jb,Jk,Jc],[QD,Jd,Je,Jf,Ja,Jb],[QH,Je,Jz,Ja,Jb,Jk,Jc],[JH,Jv,Jd,Jg,Ja,Jb,Jc],[JH,Jv,Jd,Je,Ja,Jb,Jc],[JH,Jd,Jg,Ja,Jl,Jb,Jc],[JH,Jd,Jg,Ja,Jb,Ji,Jc],[JH,Jd,Je,Ja,Jl,Jb,Jc],[JH,Jd,Je,Ja,Jb,Ji,Jc],[JH,Jg,Ja,Jb,Jk,Jc],[JH,Je,Ja,Jb,Jk,Jc],[Jv,Jh,Jd,Jg,Je,Ja,Jb,Jc],[Jv,Jh,Jd,Jg,Ja,Jb,Jc],[Jv,Jh,Jd,Je,Ja,Jb,Jc],[Jv,JQ,Jd,Jg,Jf,Ja,Jb],[Jv,Jd,K5,Jg,Jf,Ja,Jb,Jc],[Jv,Jd,Jg,Q8,Jf,Ja,Jb],[Jv,Jd,Jg,J1,Jf,Ja,Jb,Jc],[Jv,Jd,Jg,Jf,Ja,Jj,Jb,Jc],[Jv,Jd,Jg,Jf,Ja,Jl,Jb,Jc],[Jv,Jd,Jg,Jf,Ja,Jb,Ks,Jc],[Jv,Jd,Jg,Jf,Ja,Jb,Jk,Jc],[Jv,Jd,Jg,Jf,Ja,Jb,Ji,Jc],[Jv,Jd,Je,Jf,Ja,Jl,Jb,Jc],[Jv,Jd,Jf,Ja,Jl,Jb,Jc],[Jv,Jg,Jf,Ja,Jb,Jk,Jc],[Jv,Je,Jf,Ja,Jb,Jk,Jc],[0x3300770033007700,Je,Jf,Ja,Jb,Jk,Jc],[J5,Jd,Jg,Je,Jf,Ja,Jb,Jc],[J5,Jd,Jg,Jf,Ja,Jb,Jc],[J5,Jd,Je,Jf,Ja,Jb,Jc],[JP,Jd,Jg,Jf,Ja,Jb,Jc],[JP,Jd,Je,Jf,Ja,Jb,Jc],[JP,Jg,Jf,Ja,Jb,Jk,Jc],[JP,Je,Jf,Ja,Jb,Jk,Jc],[JV,Jd,Jg,Jf,Ja,Jb,Ji,Jc],[JV,Jd,Jg,Jf,Ja,Jb,Jc],[JV,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JV,Jd,Je,Jf,Ja,Jb,Jc],[Jt,Jx,Jd,Jf,Ja,Jb,Ji,Jc],[Jt,JI,Jd,Jf,Ja,Jb,Ji,Jc],[Jt,Jh,Jd,Ja,Jb,Ji,Jc],[Jt,Jh,Ja,Jj,Jb,Jc],[Jt,Jh,Ja,Jb,Jk,Jc],[Jt,Jd,Jf,JE,Ja,Jb,Jc],[Jt,Jd,Jf,Ja,Jj,Jb,Ji,Jc],[Jt,Jd,Jf,Ja,Jb,J2,Jc],[Jt,Jd,Jf,Ja,Jb,JF],[Jt,Jd,Jf,Ja,Jb,JF,Ji],[Jt,Jd,Jf,Ja,Jb,Ji,Jy,Jc],[Jt,Jd,Ja,Jb,Jn,Jc],[Jt,Jz,Ja,Jb,Jk,Jc],[Jt,Jf,JE,Ja,Jb,Jk,Jc],[K1,Jd,Je,Jf,Ja,Jb,Jc],[K1,Je,Jf,Ja,Jb,Jk,Jc],[Kw,Jh,Jd,Je,Ja,Jb,Jc],[Kw,Jd,Jg,Jf,Ja,Jb],[Kw,Jd,Je,Jf,Ja,Jj,Jb,Jc],[Jx,Jd,JR,Je,Jf,Ja,Jb,Jc],[Jx,Jd,Jg,Jf,Ja,Jl,Jb,Jc],[Jx,Jd,Jg,Jf,Ja,Jb,Jr,Jc],[Jx,Jd,Jg,Jf,Ja,Jb,Ji,Jc],[Jx,Jd,Je,Jf,Ja,Kq,Jb,Jc],[Jx,Jd,Je,Jf,Ja,Jl,Jb,Jc],[Jx,Jd,Je,Jf,Ja,Jb,JT,Jc],[Jx,Jd,Je,Jf,Ja,Jb,Jr,Jc],[Jx,Jd,Je,Jf,Ja,Jb,JF,Jc],[Jx,Je,Jf,Ja,Jb,KE,Jc],[QQ,Je,Jf,Ja,Jb,Jk,Jc],[Qp,Jd,Jg,Jf,Ja,Jl,Jb,Jc],[Qp,Jd,Je,Jf,Ja,Jl,Jb,Jc],[JI,Jd,JB,Je,Jf,Jb,Ji,Jc],[JI,Jd,JR,Je,Jf,Ja,Jb,Jc],[JI,Jd,Jg,Jf,Ja,Jb,Ji,Jc],[JI,Jd,Je,Jf,JC,Jb,Ji,Jc],[JI,Jd,Je,Jf,Ja,Jb,JF,Jc],[QS,Jd,Je,Jf,Ja,Jb,Ji,Jc],[QS,Jd,Je,Jf,Ja,Jb,Jc],[QU,Je,Jf,Ja,Jb,Jc],[Kb,Jh,Jd,Je,Ja,Jb,Ke,Jc],[Kb,Jh,Jd,Je,Ja,Jb,Ji,Jc],[Kb,Jh,Je,Ja,Jj,Jb,Jc],[Kb,Jh,Je,Ja,Jb,Jk,Jc],[Kb,Jd,Je,Ja,Kr,Jb,Jc],[Kb,Jd,Je,Ja,Jb,Jn,Jc],[QV,Jh,Jd,Je,Ja,Jb,Ji,Jc],[QV,Jh,Jd,Je,Ja,Jb,Jc],[QW,Je,Jf,Ja,Jb,Jk,Jc],[QX,Jd,Je,Jf,Ja,Jb,Ji,Jc],[QX,Jd,Je,Jf,Ja,Jb,Jc],[QY,Jd,Je,Jf,Ja,Jb,Jc],[Jh,0xa0a0ffa0a0a0ffa0,Jd,Je,Ja,Jb,Jc],[Jh,Jd,Ky,Jg,Ja,Jb,Jc],[Jh,Jd,Ky,Je,Ja,Jb,Jc],[Jh,Jd,JB,Jg,Ja,Jb,Jc],[Jh,Jd,JB,Je,Ja,Jb,Ji,Jc],[Jh,Jd,JB,Je,Jb,Ji,Jc],[Jh,Jd,Qt,Je,Ja,Jb,Jc],[Jh,Jd,KK,Je,Ja,Jb,Jc],[Jh,Jd,JR,Je,Ja,Jb,Ji,Jc],[Jh,Jd,JR,Je,Ja,Jb,Jc],[Jh,Jd,Jg,Je,Ja,Jl,Jb,Jc],[Jh,Jd,Jg,Je,Ja,Jb,Ji,Jc],[Jh,Jd,Jg,Ja,Jl,Jb,Jc],[Jh,Jd,Jg,Ja,Jb,Jr,Jc],[Jh,Jd,Jg,Ja,Jb,Ji,Jc],[Jh,Jd,Je,Vd,Ja,Jb,Jc],[Jh,Jd,Je,KN,Ja,Jb,Jc],[Jh,Jd,Je,JC,Ja,Jb,Ji,Jc],[Jh,Jd,Je,JC,Jb,Ji,Jc],[Jh,Jd,Je,Ja,Kq,Jb,Jc],[Jh,Jd,Je,Ja,KC,Jb,Jc],[Jh,Jd,Je,Ja,Kr,Jb,Ji,Jc],[Jh,Jd,Je,Ja,Jl,Jb,Jc],[Jh,Jd,Je,Ja,Jb,Qb,Jc],[Jh,Jd,Je,Ja,Jb,J8,Jc],[Jh,Jd,Je,Ja,Jb,J9,Jc],[Jh,Jd,Je,Ja,Jb,JT,Jc],[Jh,Jd,Je,Ja,Jb,Ke,Jc],[Jh,Jd,Je,Ja,Jb,Kt,Jc],[Jh,Jd,Je,Ja,Jb,Jr,Jc],[Jh,Jd,Je,Ja,Jb,JF,Ji,Jc],[Jh,Jd,Je,Ja,Jb,JF,Jc],[Jh,Jd,Je,Ja,Jb,Ku,Jc],[Jh,Jd,Je,Ja,Jb,Ji,Kv,Jc],[Jh,Jd,Je,Ja,Jb,Kv,Jc],[Jh,Jd,Je,Ja,Jn,Ji,Jc],[Jh,JB,Je,Vb,Ja,Jb,Jc],[Jh,JB,Je,Ja,Jj,Jb,Jc],[Jh,JB,Je,Ja,Jb,Jk,Jc],[Jh,Jg,Je,Ja,Jj,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 492) (nx := stop_x_6) (decHints stop_P 1769 [0x72f5010eb01016cf,0xcb050513c10cb0cb,0x61df03af505531df,0x1df3af0cb431df52,0xdf3c8d5310805d33,0x3c0841df51eb0641,0x0dbf5eb4af5eb3c1,0x01530355afa0dbfa,0x0209af181e41df81,0x891df01030301808,0xdfd41df741df170f,0xdf57afe8f0fbf241,0x24c0f58af6af0331,0x41dff41dfa050105,0xa060104056af1ac4,0xaf0a541df0051df4,0xbed561542f32a058,0xf241df9af1351df1,0x4059f1b7fac5441d,0x01263facfbf042ac,0x9af30eb1013c0101,0x3c010183c831df01,0x01013c13c013e1df,0xee1df1351088f3c5,0x1eb3c241df13c80f,0x1df3c0531df941df,0xf3c0c2f0cf1eb173,0x8f02b02b5bd52b95,0x3c13c4af941df2be,0x7e1df3c01303af50,0x1013c13c1fbf03c0,0x1df4542dae6f3c50,0x3c10dbf0cfa6afbf,0x2b7af0551f0503c1,0xa8af3af0ebfb41df,0x1dc551f05afc41df,0xf441dfa5841df0ac,0x80541dfa0af2f00c,0xf01014f2f0ac41df,0x1351df0fb206f12d,0x1dff41dfd41df010,0x51dfb32df0104105,0xc4101c8f3c251df1,0x12f6fac04151df0a,0x2451df1ac251df90,0xb21c2bb082751df0,0xb0af2bb1c21211cd,0x050cb050cb05cb0c,0xb02b02b5085b05cb,0xdf0a0a02b02b0502,0x2b045045c51dfb51,0x50580a0782b502b0,0x1af450dfd51df010,0xf4de51df01410a01,0x0cb20cb2b0b1511d,0x91df52b5cb0b505b,0x1df5661df035cb49,0xf55b505cb361df86,0xdf215bcb616f331d,0xb55bcb2cb23560a1,0x501cffc1df561dfc,0xfcb51cf0cb761df0,0xd1df431df5050d1d,0x90cb05050fcbd530,0xd5050d9fcc50cb2b,0x5ccbd05531df0530,0x50fc5a22df0505b0,0x61df08d1df951910,0xfcc5061df0fc0cb3,0xb08504051d50611d,0xcc5bdcca22df0205,0xf505cc51cf21f2cf,0x51df02cf32f55b3a,0x1df2cf0fc232df9f,0x11dfa61df961df16,0x2028202fc0cb0fc7,0x9cf10cb93b202020,0xcb9cfcb0bb40dfcb,0x0bb40df90f4f1df0,0x999fd61dfcb9cfcb,0xf731dfcb9cfb40df,0x012df0cb9cfcb918,0xb9d4fb40dfcb0b9d,0x62f90831dfcb9cfc,0x0b62f05bf8e1df50,0x862f061df00b062f,0x0b076fb02df2062f,0x1df01951df98062f,0xfe22df48fc32dff5,0x071df161df00b062,0x60df811df0b00b09,0x51df0b560df00b05,0x62f086fc42df201a,0x05062f911df0b080,0x71df571dfb51df04,0x471df1910fc07cf4,0x0fc0171df17f0fc0,0xfc07cf371dfc51df,0x83210fc07cf08020,0xcf08fc271df80fc0,0x0771df19ab70fc07,0x081df4a7871dfa97,0x547c71df6c143cf7,0xc13971df4a71df50,0xf6c193cf5181df16,0x5b1a11df6c4139a5,0xdc6cdc5dc5956c0b,0x1dfab03f3d7913cf,0x09757e0f96c797d7,0x771dfd71dfa971df,0x71dfe71dfaa71df0,0xdf5d1df7d2fd2f48,0xe71df03f9c079c71,0xdf416d181df13409,0xbeba1ff71dffb081,0x0b27f1b11df6c41b,0xc6cd8fdc6cdc0101,0xdf20206cdcd8f6cd,0xbc20581df2020481,0x781df08505100d1d,0x1df0d781df010102,0x2f0881df505d0588,0x02b9b2b012707077,0x1df4c0722df314af,0x132c01d5f1df54cf,0x8ddbf190dca0326f,0x1d05c089b2b07bc0,0x312df4c08981df10,0x01eb2c01d112df24,0x2df61771df320dca,0x939321ebf42df205,0x22b04debf2b902b0,0x5afa90a07270702b,0x0871dfa20a0a010f,0x92fa3ff42df26307,0x1df712df11b1eb31,0x72ab2db12720279b,0x123169b1df215b12,0xc2311cdb21c3c7f2,0x712df151d11df211,0xf1c23db25b213215,0xb12131c12162022d,0x27a1c27db272725d,0x3b08b070a2020a27,0x5cc5db5db3bdb1b0,0x050d0b00d01bd1df,0x1df04c91df0cb00d,0x201502df200d0578,0x0867a1df0cb050d6,0x10300d0530b03032,0xdf76200d05781df0,0x1d1df021b0bc2aa1,0x05800d20807ba1df,0xb3b03b602df5b081,0xdf763d1df0205b05,0x1df7602070708da1,0x02b702df070260ca,0xdf802df7105d2b02,0xdf068a1df010b6d1,0x2b010703271df6a1,0xfdf1df822dfdd1df,0x1df50501b1dfea1d,0x7afe8f2b05d31f9a,0xf2b5d2be5fb91df4,0xdf04c202df44c028,0x4c3b1df44cf4c102,0xb91dfd91df09a1df,0x0e1dfa30138f0405,0xdf0b145cfa302df4,0x91df04d91df0a2b1,0x8af6af4547171dfb,0x8512625270f11f45,0xb2652751df818586,0xc9f5035bfb512625,0xfa62fb551df51fb1,0x512df0202ab24b1d,0x1df8bc5040a5b1df,0x809b5b05b878bc6b,0x21209b09b691df01,0xdf912df5d2751db7,0xf5d2b5d5eb1df7b1,0xf2b1bf6a1df02bb2,0x5b05b1d12df5b069,0x505791df050505b0,0x5891df0505f12df4,0xf01085c48b1df5c0,0xf705c024a1dfa91d,0x12dfa022df1c712d,0xa7fb1df61c9b1dfa,0x1df7322df07a2072,0xdf04c072076020ab,0xb1df4ce12df02422,0xa1df4084c2c1df4b,0x6522df0406a1df28,0xfa040a71df0c1dfa,0x4971df0a6020cb1d,0x20db1dfa622df420,0x1df7672720420a60,0xb2db242a1df57b29,0xfa23b2a7391df27d,0x2a72a27272745a1d,0xb1df2352050305a6,0x12f25aa1df35756a,0xf32020481df26030,0x132df0b342df032d,0x1df60b42f7b1df21,0xf390bb9f35341fbb,0x6f129f0b9af13144,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jh,Jg,Je,Ja,Jb,Jk,Jc],[Jh,Jg,Ja,Jj,Jb,Jc],[Jh,Jg,Ja,Jb,Jk,Jc],[Jh,Je,JC,Ja,Vh,Jb,Jc],[Jh,Je,JC,Ja,Jj,Jb,Jc],[Jh,Je,JC,Ja,Jb,Jk,Jc],[Jh,Je,Ja,KO,Jb,Jc],[Jh,Je,Ja,Kr,Jb,Jk,Jc],[Jh,Je,Ja,Jj,Jb,Jn,Jc],[Jh,Je,Ja,Jj,Jb,Ji,Jc],[Jh,Je,Ja,Jb,KE,Jc],[Jh,Je,Ja,Jb,Ji,Jy,Jc],[Qr,Jd,Je,Ja,Jb,Ji,Jc],[0xa0a0a0f0a0a0a0f0,Jd,Je,Ja,Jb,Ji,Jc],[Kc,Jd,Je,Ja,Jb,Jc],[Q0,Jd,Je,Ja,Jb,Ji,Jc],[Ko,Je,Jf,Ja,Jb,Ji,Jy,Jc],[Kx,Je,Jf,Ja,Jj,Jb,Ji,Jc],[Kx,Je,Jf,Ja,Jb,Ji,Jy,Jc],[Kx,Je,Jf,Ja,Jb,Jy,Jc],[JQ,Jd,Jg,Jf,Ja,Jl,Jb],[JQ,Jd,Jg,Jf,Ja,Jb,Ji],[JQ,Jg,J1,Jf,Ja,Jb],[JQ,Jg,Jf,Ja,Jb,Jk],[Jd,K3,Je,Jf,Ja,Jb,Jc],[Jd,J6,KK,Je,Jf,Ja,Jb,Jc],[Jd,J6,Je,Jf,Ja,Jb,J8,Jc],[Jd,Q2,Jg,Jf,Ja,Jb],[Jd,K4,Je,Ja,Jb,Ji,Jc],[Jd,0xbb00bb00ff00ff00,Jg,Jf,Ja,Jb,Jc],[Jd,Ky,Jg,Jf,Ja,Jj,Jb,Jc],[Jd,Ky,Jf,Ja,Jl,Jb,Jc],[Jd,JB,Jg,Jf,Ja,Jj,Jb,Jc],[Jd,JB,Je,Jf,Jj,Jb,Ji,Jc],[Jd,JB,Je,Jf,Jb,Ji,Jy,Jc],[Jd,JB,Je,Ja,Jb,Jn,Jc],[Jd,JB,Jf,Ja,Jl,Jb,Jc],[Jd,Qt,Je,Jf,Ja,Jj,Jb,Jc],[Jd,KK,Je,Jf,Ja,Jj,Jb,Jc],[Jd,K6,Je,Ja,Jb,Jn,Jc],[Jd,JR,Je,Jf,Ja,Jj,Jb,Jc],[Jd,JR,Je,Jf,Ja,Jb,Jy,Jc],[Jd,0xcccccc88cccccc88,Jf,Ja,Jb,Ji,Jc],[Jd,Jg,Je,J7,Jf,Ja,Jb,Jc],[Jd,Jg,Je,Jw,Ja,Jb,Jc],[Jd,Jg,Je,KA,Jf,Ja,Jb,Jc],[Jd,Jg,Je,Jf,JE,Ja,Jb,Jc],[Jd,Jg,Je,Jf,Ja,Jb,J2,Jc],[Jd,Jg,Je,Ja,Jb,Jn,Jc],[Jd,Jg,Kd,Jf,Ja,Jb,Jc],[Jd,Jg,J7,Jf,Ja,Jb,Jc],[Jd,Jg,Jw,Ja,Jb,Jc],[Jd,Jg,KA,Jf,Ja,Jb,Jc],[Jd,Jg,J1,Jf,Ja,Jl,Jb,Jc],[Jd,Jg,J1,Jf,Ja,Jb,Ji,Jc],[Jd,Jg,Jf,0xff003300ff00ff00,Ja,Jb,Jc],[Jd,Jg,Jf,JE,Ja,Jb,Jc],[Jd,Jg,Jf,Ja,K9,Jb,Jc],[Jd,Jg,Jf,Ja,KC,Jb],[Jd,Jg,Jf,Ja,0xff44ff44ff00ff00,Jb,Jc],[Jd,Jg,Jf,Ja,Vg,Jb],[Jd,Jg,Jf,Ja,JZ,Jb],[Jd,Jg,Jf,Ja,Jj,Jl,Jb,Jc],[Jd,Jg,Jf,Ja,Jj,Jb,Jr,Jc],[Jd,Jg,Jf,Ja,Jj,Jb,Ji,Jc],[Jd,Jg,Jf,Ja,Jl,Qw,Jb,Jc],[Jd,Jg,Jf,Ja,Jl,Jb,Jk,Jc],[Jd,Jg,Jf,Ja,Jl,Jb,Ji,Jc],[Jd,Jg,Jf,Ja,Jl,Jb,JW,Jc],[Jd,Jg,Jf,Ja,Jb,J8],[Jd,Jg,Jf,Ja,Jb,J9],[Jd,Jg,Jf,Ja,Jb,Ks,Jc],[Jd,Jg,Jf,Ja,Jb,JT],[Jd,Jg,Jf,Ja,Jb,J2,Jc],[Jd,Jg,Jf,Ja,Jb,Qd],[Jd,Jg,Jf,Ja,Jb,Vo],[Jd,Jg,Jf,Ja,Jb,Ji,Jy,Jc],[Jd,Jg,Jf,Ja,Jb,Ji,JW,Jc],[Jd,Jg,Jf,Ja,Jb,JW,Jc],[Jd,Jg,Jf,Ja,Jk,Jr,Jc],[Jd,Jg,Jf,Ja,KF,Jc],[Jd,Jg,Jf,Ja,Jr,Ji,Jc],[Jd,Jg,Ja,Jb,Vl,Jc],[Jd,Jg,Ja,Jb,Jn,Jc],[Jd,Je,Kd,Jf,Ja,Jb,Jc],[Jd,Je,J7,Jf,Ja,Jb,Jc],[Jd,Je,Jw,Ja,Jb,Jc],[Jd,Je,J1,Jf,Ja,Jl,Jb,Jc],[Jd,Je,Kp,Ja,Jb,Ji,Jc],[Jd,Je,Qu,Ja,Jb,Ji,Jc],[Jd,Je,0xf0f0f030f0f0f030,Ja,Jb,Ji,Jc],[Jd,Je,0xf0f0f0a0f0f0f0a0,Ja,Jb,Ji,Jc],[Jd,Je,Jf,KB,Ja,Jb,Jc],[Jd,Je,Jf,JC,Jj,Jb,Ji,Jc],[Jd,Je,Jf,JC,Jb,Ji,Jy,Jc],[Jd,Je,Jf,Ja,K9,Jb,Jc],[Jd,Je,Jf,Ja,Kq,Jj,Jb,Jc],[Jd,Je,Jf,Ja,Qa,Jb,Jc],[Jd,Je,Jf,Ja,KC,Jj,Jb,Jc],[Jd,Je,Jf,Ja,KQ,Jb,Ji,Jc],[Jd,Je,Jf,Ja,JZ,Jb,Ji,Jc],[Jd,Je,Jf,Ja,Jj,Jl,Jb,Jc],[Jd,Je,Jf,Ja,Jj,Jb,Qb,Jc],[Jd,Je,Jf,Ja,Jj,Jb,J8,Jc],[Jd,Je,Jf,Ja,Jj,Jb,J9,Jc],[Jd,Je,Jf,Ja,Jj,Jb,JT,Jc],[Jd,Je,Jf,Ja,Jj,Jb,Kt,Jc],[Jd,Je,Jf,Ja,Jj,Jb,Jr,Jc],[Jd,Je,Jf,Ja,Jj,Jb,JF,Jc],[Jd,Je,Jf,Ja,Jj,Jb,Ku,Jc],[Jd,Je,Jf,Ja,Vj,Jb,Jc],[Jd,Je,Jf,Ja,Jl,Qw,Jb,Jc],[Jd,Je,Jf,Ja,Jl,Jb,Jk,Jc],[Jd,Je,Jf,Ja,Jl,Jb,Ji,Jc],[Jd,Je,Jf,Ja,Jl,Jb,JW,Jc],[Jd,Je,Jf,Ja,Jb,Ks,Jc],[Jd,Je,Jf,Ja,Jb,0xffff5500ffffff00,Jc],[Jd,Je,Jf,Ja,Jb,0xffff7700ffff7700,Jc],[Jd,Je,Jf,Ja,Jb,JF,Jy,Jc],[Jd,Je,Jf,Ja,Jb,Ji,JU],[Jd,Je,Jf,Ja,Jb,Ji,Vs,Jc],[Jd,Je,Jf,Ja,Jb,Ji,0xffffffaa00000000],[Jd,Je,Jf,Ja,Jb,Ji,Qg,Jc],[Jd,Je,Jf,Ja,Jb,Ji,JW,Jc],[Jd,Je,Jf,Ja,Jb,JU],[Jd,Je,Jf,Ja,Jb,Qe,Jc],[Jd,Je,Jf,Ja,Jb,Vs,Jc],[Jd,Je,Jf,Ja,Jb,Qf,Jc],[Jd,Je,Jf,Ja,Jb,Qg,Jc],[Jd,Je,Jf,Ja,Jb,JW,Jc],[Jd,Je,Jf,Ja,KE,Ji,Jc],[Jd,Je,Jf,Ja,Qb,Ji,Jc],[Jd,Je,Jf,Ja,J9,Ji,Jc],[Jd,Je,Jf,Ja,Jk,Jr,Jc],[Jd,Je,Jf,Ja,KF,Jc],[Jd,Je,Jf,Ja,Jr,Ji,Jc],[Jd,Je,KN,Ja,Jb,Jn,Jc],[Jd,Je,JC,Ja,Jb,Jn,Jc],[Jd,Je,Ja,Kr,Jb,Jn,Jc],[Jd,Je,Ja,Jb,Vl,Jc],[Jd,Je,Ja,Jb,Ka,Jn,Jc],[Jd,Je,Ja,Jb,Jn,Kv,Jc],[Jd,Je,Ja,Jb,0xffffa0a0fffff0f0,Jc],[Jd,Je,Ja,Jb,0xffffa0f0ffffa0f0,Jc],[Jd,Je,Ja,Jb,0xffffb0b0ffffb0b0,Jc],[Jd,Je,Ja,Jb,0xfffff030fffff030,Jc],[Jd,Je,Ja,Jb,0xfffff0a0fffff0a0,Jc],[Jd,Je,Ja,Jn,Ji,Jc],[Jd,Jf,Ja,Jl,Jb,Jr,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 492) (nx := stop_x_6) (decHints stop_P 1619 [0xdf0341442df016cf,0x0300b62c1df02eb1,0xf10301abf0b310b8,0x1df5242df10b432d,0x5325f4cf90b96fea,0x174f0b241df195cf,0x1b1df014532df46f,0xb430b43b1df361df,0x5b20b4fbf1f11df0,0xdb1df215b2020101,0x010b5f214b1df256,0x2df61612020cbf26,0x1df213db26161335,0x131211c23142db02,0x2df621b121cfaf62,0xdf68faa1df212155,0x6263cf5cf00f7ca1,0xf2722f441df4b1df,0x1df7b137bed1cb1d,0x727652df6217b61c,0xa1dfa6fba1df61c2,0xc71df2b1df671f7d,0x41df5b1df7b67b62,0x681f0c1dfa22f625,0x6a767671ba202067,0x05fd12df203a2a62,0x1dfbc1df329b015f,0x9b0ac1df29c1dfcc,0xa2a61ba761b61b60,0x81dfccfaaf191df6,0xfaaff81df21c5f6b,0xab6a091df6764dc5,0x2b0bdbe1df02b6a6,0xdfce1df041cf1cf0,0xf30f0707af1df7f1,0x00b00b632df00b30,0x0df10b0100bd32df,0xb03b5bdc1df03b45,0x1ec1df404053b1b3,0xcb0cb0b028206040,0x90f1dfcb35190cb0,0x1df50500d05881df,0x0ccc22df0381df28,0x500d05881dfcb505,0xfba1df40f07aa1df,0x323621d40f07681d,0xf0202026322df032,0x5b505cb508051d1d,0x22df36d83b03b012,0xfb02fb2812df030f,0x070bc7ca1df2d1df,0xd84f0703da1df84f,0x05d2b8cf20202061,0x702df010032df15d,0xf529b01038030182,0x02df52015b9b902d,0xb0127f03a02df50f,0x2df01c312df7e0f0,0x0132df1010703911,0x422df02912df0341,0xf61dffb0e12df206,0x046d1df380303030,0x050c0491df919101,0xb0b00c7d1df00c05,0x22df52b8cf52b0b2,0xdf49b2b8cf5d57f7,0xf2b8cf5d0bf8f5f1,0x2df432df1a4f641d,0xa9f822dfdd1df053,0xed1dfad1df3661df,0xfd1df61f851df9bf,0xd1df109fdcf102df,0x1df119f0e1df61fc,0xc00d0b50d0b79f74,0x46f1df55b1e1df5c,0x56f2e1df5cc0cc0d,0x1e1df02ba60df091,0xa0190102b052b43f,0xd95e1dfe9f2e1df0,0x60df919cc501040c,0xb0fc0fc05fc50502,0x2f1df5cc0bdc5950,0xccdc5cc5b6e1df50,0x0df0591dfdcccdc0,0xf00c00c00c091964,0x0105b9e1df9b691d,0x30102b02b02b0b03,0xdf01d32df632df30,0x61df0bd9761dfbe1,0x5fce1df91310bcfc,0x91ea1df87faf1df7,0x941dfe4f2bd61df0,0x13d4c2c4cf32b02b,0xcf366f4c090f902c,0x2b40113f0cf3da95,0xf43f02bd61df980f,0xdf2b2bf04d2bb41d,0x2df0c02b919101b1,0xf221df6e1df02bb2,0xd22df2b05bf91f1d,0xdf02b04f7f371df0,0x91df02b00cf5f371,0xdf010105de1df8b7,0xdf0105ee1df8b891,0xc09191991df01bf1,0x0fc50fc05a22df0f,0x81dffe1df5ca91df,0xfa90ba98f1df0109,0xf1df0e0fcf1dfae0,0x1841df9a5ae0f795,0x3041019f1df04109,0xdf09a2b1dfaf1df0,0x913fc41df9c0a671,0x00cf7f471df040fd,0xf00c09191b91df04,0x02c00cf5f00c471d,0x4c02c4c2c4c3b1df,0x2c04c02cb22df040,0x91df02c0104121df,0x0df050f1df750dfc,0xdf0850dfc22df085,0x1dfd22df0402cd91,0x101410405041d557,0xf1df01414242df10,0x1df04202df861dfd,0x43e61dffb102dfff,0x1f4f002dffb302df,0xf2121ef1df4d41df,0xb0b402df8580e91d,0x8cf2b67f5d52b0b2,0xf2bcaf112df69b2b,0x2df342df14bf2b8c,0xfe12df20217bf344,0x161f802df23eafda,0x3f902df02b2e41df,0xb0585070a07022b5,0x070a0a2a62676a7d,0xa2a62676a7db0585,0x1dfdc057e1df05ac,0x805b1dfa23f1ba4b,0xf0f91df4023f9c0a,0xc216b1df0212640d,0xb0205b05b94f820b,0xe1df5b015b05b015,0xe1df54f0302b9b09,0xb8027b1df1e2f07c,0xb01205b2b02be4f2,0xee1df5040de1df53,0xf0fe1df8b1df5c40,0x0bf07ab1df401d33,0x02c13d4cbb1df2c7,0x3dad71dfcb1df9d2,0xd5f3ddb1dfa01d7f,0xf05d092b020207ab,0xeb1df2bad0df0153,0x1dfa02df02b21210,0xf0bd076f2e02df42,0xb21210a1df06f808,0x0a0791b090201b01,0x0ae71df80c1df01b,0xf07f01a1df401d7f,0x5f85f80e81df212d,0xdf702020654f0708,0xdf08f0809e2f07f1,0xa81dfd02df07f3a1,0xf1df8021d14a1df0,0x070a4d1d01d011d8,0x9690a9f1df80904d,0xa1df96907af1df80,0xc1df206f80212106,0x0205b05ba7ba7271,0xdf02c0404bf1df05,0x084c02c4c2c4c2c1,0x40104321df2c04c8,0xf0850df0827a1df0,0x02041d28082c8a1d,0x20323204ffb21262,0x1dffb126212fb8bf,0x162fb2412dffb265,0xdf4202622df42012,0x0213212db1212512,0x452df03012d1fdb2,0xf222dfef1df04101,0xb2fb1037ffb2c12d,0xf3234d1df20214fd,0x1f2db72f71df002d,0xb706212b12df02ad,0x603010611b1bb1c1,0xf552df271fbdb1bb,0x101f7652df276b58,0xfc6fb6f71d1df2a2,0xdfb0f3d1df722d1d,0x2081df74302df6d1,0x4512df26f9f412df,0x1122df051dff41df,0x4522df24222df272,0xdfb22df09a1df20f,0x0c1d5d22df00c752,0x0000089f00c549f0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[JB,Je,Jz,Ja,Jb,Jk,Jc],[Jg,Je,Jz,Ja,Jb,Jk,Jc],[Jg,Je,Jf,JE,Ja,Jb,Jk,Jc],[Jg,0xeeaaeeaaaaaaaaaa,Jf,Ja,Jb,Jc],[Jg,Jz,Ja,Jb,Jk,Jc],[Jg,Jf,JE,Ja,Jb,Jk,Jc],[Jg,Jf,Ja,Jl,Jb,Jk,Jc],[Jg,Jf,Ja,Jb,Qd,Jk],[Jg,Jf,Ja,Jk,Jr,Jc],[Je,Kp,Ja,Jb,Jk,Jc],[Je,Jz,JC,Ja,Jb,Jk,Jc],[Je,Jz,Ja,Vk,Jb,Jk,Jc],[Je,Jf,KB,Ja,Jb,Jk,Jc],[Je,Jf,Ja,Qa,Jb,Jk,Jc],[Je,Jf,Ja,KQ,Jb,Jk,Jc],[Je,Jf,Ja,JZ,Jb,Jk,Jc],[Je,Jf,Ja,Jj,Jb,Qc,Jc],[Je,Jf,Ja,Vj,Jb,Jk,Jc],[Je,Jf,Ja,Jl,Jb,Jk,Jc],[Je,Jf,Ja,Jb,Jk,Qf,Jc],[Je,Jf,Ja,Jk,Jr,Jc],[Je,Ja,Jj,Jb,Jn,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 492) (nx := stop_x_6) (decHints stop_P 294 [0x20581df260bb26cf,0x842df0252df10320,0x8080bb0b6942df02,0x01521df0b136d10b,0xdf0e51dfa50df103,0x06a42dfb42df2e42,0x0df00b00b0127f03,0xf732df0142df1036,0x416d0b4832df961d,0xb4151df1bbf0b4bb,0x32df0d51dfa50df0,0xa61dfa32dff51dff,0xca50df27fdc932df,0xb2afdc0ba50df0bd,0x2af0bdc0451dfdc0,0xcf00bdc0b251dfdc,0xdf732df752df2cf2,0xe32df00c921dfa32,0x00b00c02b00c48f9,0xf752df0100b042df,0x2c932df832df071d,0xdf010401040821df,0x0eb201a21df4d742,0x121bb2020231df26,0x32df0132dbc21df2,0xd21dfac0450dfacb,0x7c01542df028ac02,0xc4d07c0e21df7c03,0x93d32df1304d04d7,0xfb3fe7f61213199c,0xd04d7c4d02020192,0x2df842df80c80704,0x86f2d42df031dfb4,0x1450df042df802b0,0xdf942df808209090,0x401040f21df2ca42,0x2df32f22df678f32,0xf6181df31242df13,0xc39f6351df12552d,0x00002452df916191]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 532 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[J0,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JN,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JN,Jd,Je,Jf,Ja,Jb,Jc],[JD,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JD,Jd,Je,Jf,Ja,Jb,Jc],[KT,JA,Je,Ja,Jb,Jc],[KT,Jd,Je,Ja,Jb,Jc],[JA,Js,Je,Jf,Ja,Jb,Jc],[JA,Jm,Je,Jf,Ja,Jb,Jc],[JA,Jt,Jf,Ja,Jb,Jc],[JA,Jx,Je,Jf,Ja,Jb,Jc],[JA,Jh,Je,Ja,Jb,Jc],[JA,JB,Je,Jf,Ja,Jb,Jc],[JA,Jg,Je,Jf,Ja,Jb,Jc],[JA,Jg,Jf,Ja,Jb,Jc],[JA,Je,Jf,Ve,Ja,Jb,Jc],[JA,Je,Jf,JC,Ja,Jb,Jc],[JA,Je,Jf,Ja,KO,Jb,Jc],[JA,Je,Jf,Ja,Jj,Jb,Jc],[JA,Je,Jf,Ja,Jk,Jc],[Qx,Jd,Je,Jf,Ja,Jb,Jc],[JJ,Jd,Jg,Jf,Ja,Jb,Jc],[JJ,Jd,Je,Jf,Ja,Jb,Jc],[JG,Js,Jd,Jf,Ja,Jb,Jc],[JG,Jx,Jd,Je,Jf,Ja,Jb,Jc],[JG,Jh,Jd,Je,Ja,Jb,Jc],[JG,Jd,Jg,Jf,Ja,Jb,Jc],[JG,Jd,Je,Jf,Ja,Jj,Jb,Jc],[JK,Js,Jd,Je,Ja,Jb,Jc],[JK,Jm,Jd,Je,Ja,Jb,Jc],[JK,Jt,Jd,Ja,Jb,Jc],[JK,Jx,Jd,Je,Ja,Jb,Jc],[JK,Jd,JB,Je,Ja,Jb,Jc],[JK,Jd,Jg,Je,Ja,Jb,Jc],[JK,Jd,Jg,Ja,Jb,Jc],[JK,Jd,Je,JC,Ja,Jb,Jc],[JK,Jd,Je,Ja,Jj,Jb,Jc],[QA,Jd,Je,Jf,Ja,Jb,Jc],[Jp,JX,Jd,Je,Jf,Ja,Jb,Jc],[Jp,Js,Jd,Je,Jf,Ja,Jb,Jc],[Jp,Js,Jd,Je,Jf,Jb,Jc],[Jp,Jm,Jd,Je,Jf,Ja,Jb,Jc],[Jp,Jm,Jd,Je,Jf,Jb,Jc],[Jp,Jt,Jd,Jf,Ja,Jb,Jc],[Jp,KJ,Jd,Je,Jf,Ja,Jb,Jc],[Jp,Qq,Jd,Je,Jf,Ja,Jb,Jc],[Jp,JY,Jd,Je,Jf,Ja,Jb,Jc],[Jp,Jh,Jd,Je,Ja,Jb,Jc],[Jp,Q1,Jd,Je,Jf,Ja,Jb,Jc],[Jp,JQ,Jd,Je,Jf,Ja,Jb,Jc],[Jp,Jd,J6,Je,Jf,Ja,Jb,Jc],[Jp,Jd,JB,Je,Jf,Jb,Jc],[Jp,Jd,KK,Je,Jf,Ja,Jb,Jc],[Jp,Jd,Jg,Je,Jf,Ja,Jb,Jc],[Jp,Jd,Jg,Jf,Ja,Jb,Jc],[Jp,Jd,Je,Jf,JC,Jb,Jc],[Jp,Jd,Je,Jf,Ja,Jj,Jb,Jc],[Jp,Jd,Je,Jf,Ja,Jb,J8,Jc],[Jp,Jd,Je,Jf,Ja,Ji,Jc],[Jo,Jd,Je,Jf,Ja,Jb,Jc],[Ju,Jm,Jd,Je,Jf,Ja,Jb],[Ju,Jx,Jd,Je,Jf,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1013 [0x6752df7b767082df,0xa00f7d77b01f71fa,0x4076af0f3baf0f7b,0xf04076cf08f22df0,0x2d060f70f7ddc42d,0x081030106b0fb0f0,0x0cd10f78d152df01,0xa80f04952df04076,0x11f11f90f081fa3f,0xed9dafd00c010604,0x6b05f121f6b120f0,0xb136b15f16b16b13,0x3f0101030bb40316,0x11c130b16436d14c,0xf6b16bbd1df11c13,0x40103030316b1321,0x104bb803e3ff3f01,0xc3f43d3f47f01eb4,0x01611c131eb31c16,0xb161313605f10101,0x41db161313615f1d,0x04f080106014b313,0xdf0104100b050f02,0xc1fd12dfc02dfe02,0x0457f04014f25f5c,0xf01b432df0104106,0x040408b1f41f5c31,0x0a2f34f324f0301b,0x091df5b360608686,0x30636291df1b1fcd,0x2f36a2f3636046bb,0xd00c1df804f06bbb,0xdf8431f03cb1df88,0x24f36b67f36b37c1,0x0180b80406b44f36,0xff8f344fd12df808,0x2df23604caf030b2,0x41f3868606010f53,0x634f3667f3e32df1,0x4035f6db3dbf8fbb,0x0bb0bb030bb3bb40,0xb31409f010101eb1,0x1611cbb61c11c41b,0xb030bb3bb161bb1c,0xeaf77f030131430b,0x1418c14eb04bb808,0x1b109f4bbdaf45f0,0xbb61db15f1010101,0x0f00c010601db161,0x8b723b1b3b60402c,0x7b8b3b255f8b7b28,0xb50f1b37c388b7b2,0xb05b0f7f5b45b201,0x30f01b01b01bd2f3,0xf30f01b03b51f1b8,0x05201b0501ac14c2,0xf0575f0554f8b054,0x01bd1f08b19f54d1,0x6ca7f3b50f85f65f,0x64f450ff1f43b6c5,0x0f63b0f1f45e1f3b,0x0203b023f243b025,0x2060b5f24042068b,0x08b1b02ca1dfb7f0,0x02f03b0208f3b02f,0x9f23ba1fda1df23b,0xb3b04f2195f264b2,0x4c0f212f6b4b1df5,0x25b8b6b5b45c1df5,0xff2f5b8b6b55f74f,0x64f3b403fa5f6bc2,0x3b6465fc7f512f6b,0xf8b7b63b8b723b1b,0x84f8b627b8b3b295,0x040f43b1b02de1df,0xb40fc5f043b0206f,0xf9262ee1df3b23b1,0xaf1b680629f2fe1d,0x26a7f13f51f2406f,0xf2f01b31b319f1b6,0x05b01b03bee1df1b,0x1b02050f97f0405b,0x02922df1bf010b10,0x0803b20433f0801b,0x8080249fe2f04a5f,0x50b13f8b033f450f,0x3f5602df0bf08b0b,0x8ba12df39fe5f40b,0xf45d5f8b03f40d7f,0xf450f05e7f087fc5,0xf041b11b85f75fe5,0x27b2bf1df3261bc7,0x2f2674f2c32df126,0xbf5f6e1fd5f3b20d,0xe1df5040654f262d,0x39f050541b4508bf,0x2f25b02f541b4045,0xb2440ff0f22f26b1,0xf33fb0f5b94f30f1,0xfd1f1b6bf1f5b4e5,0xdb163b06db11f42b,0x9f4b38fdb68b063b,0x6f35f618f36f3b66,0xf56fdb28f3b9a4f4,0x01b0432f626f8b79,0x0f6076f86f148f01,0x8ed92e0f3b1f606e,0xf6bf91606e0f1eb0,487321]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Ju,Jh,Jd,Je,Ja,Jb,Jc],[Ju,Jd,Jg,Je,Jf,Ja,Jb],[Ju,Jd,Jg,Jf,Ja,Jb],[Ju,Jd,Je,Jf,Ja,Jj,Jb,Jc],[JX,Jx,Je,Jf,Ja,Jb,Jc],[JX,Jh,Je,Ja,Jb,Jc],[JX,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JX,Je,Jf,Ja,Jb,Jk,Jc],[JO,Jd,Jg,Jf,Ja,Jb,Jc],[JO,Jd,Je,Jf,Ja,Jb,Jc],[Js,Jx,Jd,Je,Jf,Ja,Jb,Jc],[Js,Jh,Jd,Je,Ja,Jb,Jc],[Js,Jd,0xaaeeaaeeaaeeaaee,Je,Jf,Ja,Jb,Jc],[Js,Jd,JB,Jf,Ja,Jb,Jc],[Js,Jd,Jg,Jf,Ja,Jb,Jc],[Js,Jd,Je,Kp,Ja,Jb,Jc],[Js,Jd,Je,Jf,Ja,Jj,Jb,Jc],[Js,Jd,Je,Jf,Ja,Jb,Jk,Jc],[Js,Jd,Je,Jf,Ja,Jb,Ji,Jc],[Js,Jd,Je,Jf,Jb,Ji,Jc],[Js,Je,Jf,Ja,Jb,Jk,Jc],[Ql,Jd,Je,Jf,Ja,Jb,Jc],[Jq,Jd,Je,Jf,Ja,Jb,Jc],[Jq,Je,Jf,Ja,Jb,Jk,Jc],[Jm,Jx,Jd,Je,Jf,Ja,Jb,Jc],[Jm,Jh,Jd,Je,Ja,Jb,Jc],[Jm,Jd,Q3,Je,Jf,Ja,Jb,Jc],[Jm,Jd,Jg,Je,Jf,Ja,Jb],[Jm,Jd,Jg,Jf,Ja,Jb],[Jm,Jd,Je,Jf,JC,Ja,Jb],[Jm,Jd,Je,Jf,Ja,Jj,Jb,Jc],[Jm,Jd,Je,Jf,Ja,Jb,Jk,Jc],[Jm,Jd,Je,Jf,Ja,Jb,Ji,Jc],[Jm,Jd,Je,Jf,Jb,Ji,Jc],[Jm,Je,Jf,Ja,Jb,Jk,Jc],[JH,Jd,Jg,Je,Ja,Jb,Jc],[JH,Jd,Jg,Ja,Jb,Jc],[JH,Jd,Je,Ja,Jb,Jc],[Jv,Jd,Jg,Je,Jf,Ja,Jb,Jc],[Jv,Jd,Jg,Jf,Ja,Jb,Jc],[Jv,Jd,Je,Jf,Ja,Jb,Jc],[Jt,Jx,Jd,Jf,Ja,Jb,Jc],[Jt,Jh,Jd,Ja,Jb,Jc],[Jt,Jd,Jf,Ja,Jj,Jb,Jc],[Jt,Jd,Jf,Ja,Jb,Jk,Jc],[Jt,Jd,Jf,Ja,Jb,Ji,Jc],[Jt,Jf,Ja,Jb,Jk,Jc],[Kw,Jd,Je,Jf,Ja,Jb,Jc],[0x4444444400000000,Jd,Jg,Jf,Ja,Jb,Jc],[KJ,Jd,Jg,Jf,Ja,Jb,Jc],[KJ,Jd,Je,Jf,Ja,Jb,Ji,Jc],[Jx,Jd,Jg,Je,Jf,Ja,Jb,Jc],[Jx,Jd,Jg,Jf,Ja,Jb,Jc],[Jx,Jd,Je,Jf,Ja,Jb,Ji,Jc],[QQ,Jd,Je,Jf,Ja,Jb,Jc],[JI,Jd,Je,Jf,Ja,Jb,Ji,Jc],[Qq,Jd,Je,Jf,Ja,Jb,Ji,Jc],[Kb,Jh,Jd,Je,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1232 [0xdc0f4331f41082df,0x96f80804a9f16b1f,0xf0804304148f42f4,0x808a6f06bfb4f196,0x42f40c4f120f4341,0xfb9f058f499fd4f1,0xd923d341f1468fec,0xb4f8606a9f13d609,0x32f9db86f1ebd4f1,0x91df30b70a1df1b1,0x4b11b1eb37bf4b15,0xfc6f7b178ffd1df3,0x7b6752df7b267155,0xa74bb6f77b1bc6fa,0x14b17b0b3a2a627b,0x00b014b1b27b1eb3,0xff02df0e4f010401,0xf083f0fcfe9f9bd9,0xbd01030106083f9b,0xb38088f53f9b43f0,0xb35b188fcd5b6bb1,0xc37c09b0711df1bb,0xbd6f5ba8fa2f3237,0x063f3e1df511df39,0x9b43f068d4c1df06,0x0afa11df31c1df5b,0x8f5be6f24f63f1af,0xbb32309b0c2ff6fc,0x03010203bb7c37c0,0x4083f100b030263f,0x1df3e6ff02df0310,0xb083f01b030a8f61,0xb3237c0bb0bb030b,0x2df53f10fb32df9b,0xbb07c3237c0af373,0x811dfbb3611df34f,0xc09b018f7c09bd2f,0x632df7c060bb3237,0x2037c37c31af07c0,0x07603f9f7c1b0bb0,0x2d046cf07d22df04,0xc30d6f811df7c8f0,0x0f01b02d02d07c37,0xf911df7f6f0401b3,0x372df0430f02d0b8,0x11df06d772df0603,0x010603098f7cd8fb,0xbabf9bd11df083f3,0x9fb21df4b083f801,0x21df7b0b7b02bc0c,0xba21df7b4b02ab04,0xfbc27b4b7bb21df4,0xabd21dfc21df7bf9,0xbbf9c27b821df93f,0xb7b0b7b0293f08bf,0x7b029c0521dfcbf4,0xe21df4b7b98f93f2,0xb921df93f9cf21df,0x2cbf4b7b031df4b7,0x8f14b7b4b7b2af9c,0xf51eb08aced56538,0x31dfebac1514b41d,0xf0176f4af5831df7,0x1df043b1df030343,0xafe41dfe8f16fd6c,0x55af1ebf80809af8,0x8fe8f1465f7af6af,0xdf0eb101ac010104,0xf080103030102241,0x801b0731dffbf1eb,0x0308c010241df180,0xf20fb12df01250df,0xf15af250df01441d,0xdf741df831df541d,0x31df250df4c3ff41,0x31df941df641df04,0x1df009f250df3af5,0xe8f0185f75f0cf84,0xaf1df53f35ac0102,0xac8af129dd32df61,0xeb541df1fbf8ac01,0x6fac01254fc41df1,0xac060101ac86f102,0x1ac19af0ac0132df,0xbfac501741df01ac,0x0952df454076012b,0xac104afc41dfa6af,0x54d1f05841df0ac1,0xfd41dfa7af06b040,0xf060104d1f0cf0db,0xdf051dff41df672d,0x103141402afac151,0x808651df951df030,0x1df722df141010bb,0x4bb551df751df0b5,0x8f431df187f851df,0xf41bbc51df062df5,0x961df10b1e2fa51d,0xf080cb2052f080bd,0x1df0c40df52fd51d,0x2f0bcf808961df65,0xcb0b50b161dfcb05,0x0dfe4fa61df561df,0x3f5c12df661df0c4,0xfcb8c261df52ffcb,0xbe51dfc40df0361d,0xf2cf761dfcb51cfc,0x40df061df52ffcd3,0x61df561df0551dfc,0x5dafc40dfbcf9bfa,0xf531df52ffc861df,0x2fbcf11b61becf3a,0xbbcf52f6842df1b5,0xfcbc61df20f51df1,0xb52f01bbcf52f2e3,0xdf6c146c0b30eaf1,0x1df5136c16c10081,0xc71df481df131997,0xf13164f3cf4d71df,0xff71df91316cc71d,0x1df13128f6c3d1e1,0xf6c41416c16c14d7,0x3cf42d1821dfe71d,0x1df74971dff71df7,0xf1f46ca71df76c38,0x46d181df281dff1f,0x21df6c681df581df,0xf072f01010604149,0xdf085b81df0d981d,0xf012df01eb01ba81,0x01eb010301032f1d,0x0470107010310303,0x62d070707071f1df,0x22df002df0b02820,0x02df0b1300b80b0a,0xf21eb0b10b00b144,0xb1f391df688f191d,0xdf131b2f39a8f353,0xeb0702df0b6bf731,0x1df00b10e12df0b1,0xd81df51eb0b10b0f,0x1eb314fe81df9fcf,0x99f831df19f81df5,0x0ec64e1df1b1c076,0xd6f1b2101f61b604,0x1dff81dfcd3c81df,0x491df4af1b621c97,0x1df16942df1b3ed5,0xc61c07601b1eb369,0x6f604071c72e1df1,0xdfb8f991df00f7db,0x71dfb91df60f7a91,0xdf2dbfc91df921ca,0xa1e1df04081fad91,0x1df1020206a0a0a0,0xa1df1c34b3a1df5a,0xdf311ca1f28c1df1,0xdf3a1df16a1df5a1,0x0011c2a1df2134a1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[QW,Jd,Je,Jf,Ja,Jb,Jc],[JY,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JY,Je,Jf,Ja,Jb,Jk,Jc],[0x88cc88cc88cc88cc,Jd,Je,Jf,Ja,Jb,Jc],[Jh,Jd,JB,Je,Ja,Jb,Jc],[Jh,Jd,Jg,Je,Ja,Jb,Jc],[Jh,Jd,Jg,Ja,Jb,Jc],[Jh,Jd,Je,JC,Ja,Jb,Jc],[Jh,Jd,Je,Ja,Kr,Jb,Jc],[Jh,Jd,Je,Ja,Jb,Jn,Jc],[Jh,Jd,Je,Ja,Jb,Ji,Jc],[Jh,Je,Ja,Jj,Jb,Jc],[Jh,Je,Ja,Jb,Jk,Jc],[Qr,Jd,Je,Ja,Jb,Jc],[Q0,Jd,Je,Ja,Jb,Jc],[Ko,Jd,Je,Jf,Ja,Jb,Ji,Jc],[Ko,Je,Jf,Ja,Jj,Jb,Jc],[Ko,Je,Jf,Ja,Jb,Jk,Jc],[Kx,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JQ,Jd,Jg,Jf,Ja,Jb],[JQ,Jd,Je,Jf,Ja,Jb,Ji,Jc],[JQ,Je,Jf,Ja,Jb,Jk,Jc],[Jd,Q2,Je,Jf,Ja,Jb,Jc],[Jd,K4,Je,Ja,Jb,Jc],[Jd,Ky,Jg,Jf,Ja,Jb,Jc],[Jd,Ky,Je,Jf,Ja,Jb,Jc],[Jd,JB,Jg,Jf,Ja,Jb,Jc],[Jd,JB,Je,Vb,Jf,Ja,Jb,Jc],[Jd,JB,Je,Jf,Ja,Jj,Jb,Jc],[Jd,JB,Je,Jf,Ja,Jb,Jk,Jc],[Jd,JB,Je,Jf,Ja,Jb,Ji,Jc],[Jd,JB,Je,Jf,Jb,Ji,Jc],[Jd,Qt,Je,Jf,Ja,Jb,Jc],[Jd,0xcc88cc88cc88cc88,Je,Jf,Ja,Jb,Jc],[Jd,KK,Je,Jf,Ja,Jb,Jc],[Jd,Q5,Je,Jf,Ja,Jb,Jc],[Jd,JR,Je,Jf,Ja,Jb,Ji,Jc],[Jd,JR,Je,Jf,Ja,Jb,Jc],[Jd,Jg,Je,J1,Jf,Ja,Jb,Jc],[Jd,Jg,Je,Jf,Ja,Jj,Jb,Jc],[Jd,Jg,Je,Jf,Ja,Jl,Jb,Jc],[Jd,Jg,Je,Jf,Ja,Jb,Jk,Jc],[Jd,Jg,Je,Jf,Ja,Jb,Ji,Jc],[Jd,Jg,J1,Jf,Ja,Jb,Jc],[Jd,Jg,Jf,Ja,Jj,Jb,Jc],[Jd,Jg,Jf,Ja,Jl,Jb,Jc],[Jd,Jg,Jf,Ja,Jb,Jk,Jc],[Jd,Jg,Jf,Ja,Jb,Jr,Jc],[Jd,Jg,Jf,Ja,Jb,Ji,Jc],[Jd,Je,Kp,Ja,Jb,Jc],[Jd,Je,Qu,Ja,Jb,Jc],[Jd,Je,Jz,Ja,Jb,Jc],[Jd,Je,Jf,Vd,Ja,Jb,Jc],[Jd,Je,Jf,Ve,Ja,Jb,Jc],[Jd,Je,Jf,JE,Ja,Jb,Jc],[Jd,Je,Jf,JC,Ja,Vh,Jb,Jc],[Jd,Je,Jf,JC,Ja,Jj,Jb,Jc],[Jd,Je,Jf,JC,Ja,Jb,Jk,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 1219 [0xf16a42df1b3082df,0x32df711b1eb39a1d,0xdf352dfd42df01b8,0x2f070a07ba1dfaa1,0x4b9a1df872df02f0,0x301b03034b14b010,0x1df34b1d1df8f1df,0x1df06063f3d1df2d,0x1df00d4cf2604f9c,0xf1b1df25cf63f398,0x02df100d0f2f2b1d,0x4d1df502dfb22df1,0xdf7b1df4cf05d1df,0xf51dfd51df43f3c1,0xf5cf3631fac1df06,0xf8b1df43444f34e6,0xdf802df96febf1a5,0x1df7d1df6d1df822,0x4e51dfd9f9b1dfea,0xfbb1df43c1fab1df,0xdfe52df42f5af103,0xad1df9d1df14b8d1,0x105b3d11df034cf0,0x2e8f16c0fdc1df04,0xf10c7ffb1dfeb1df,0x52df5a1df5a1dfe8,0x21cd1df3acf1acff,0x5fc1df265db2c1df,0x1dff52df341db59f,0x136b16bdd1df166a,0x1dfdb1df20d1df6b,0x1df741221dfa1ffc,0xdf0d1df6b2a1df2c,0xdffc1dfec1dfa862,0x7ed1df678a1df7a1,0x74b0e1df676b6c6f,0x2b1df1b1dfa6171f,0xdf5b1df6bf6fc8f7,0x1df8b1df8ddd76b1,0xb1df12f6b3cf74bb,0xf6b7af6af4fb1dfe,0x80f4cc1dfbc1df12,0xdf4b3a1df1acf3fd,0xf72dfdd1df14b160,0x4b0af32d1df1615f,0x16d1df4d1df67f36,0xf74fed1df6c71df3,0xf1638f4b8af19d1d,0x16b4a1dfcd1df3a9,0x1df4b6b1af33d1df,0x6bd71df317d1df5d,0x9af1ad1dfa21df4b,0xf61bb4b362df14b4,0x14b462df1b5f1e1d,0x67164e1df1b1bb4b,0x75e1df4bec1ba6ec,0x1df4b1ba2a61beca,0x4b11b131a72df30a,0xeb314b1ec0b3169f,0xc1c71b21df4bec31,0x7e1df7ec6e1dfa6e,0xba22fec7eca8e1df,0xdf212df38c1a22f3,0xf01ce1dfbe1df022,0xe1df413061df9e1d,0x2df01b932df0c5fa,0x91dfe91df552dff4,0x40f40fae1df0707f,0xf00c691df972df04,0xdf0106014b01ce1d,0x01562df34b01b0f1,0x2df00b0a23f1f1df,0x1df0dea1df0101d6,0x052f0104072f053f,0xf1dfa81df04522df,0xcf0100d4b06072f4,0x84b52df01b103024,0x1df35cf030b072f0,0x81df0103072f055f,0x1df207072f9f1dfa,0xd1df203bb030301d,0x1df126f32df23232,0xdfbb35f1dfbb27b8,0x6205036f200d26f1,0x060303203d1df203,0x320bb03030781df2,0xb6f1df71b1df0760,0x1b01b08070232301,0xdf7f1df72b1df020,0x3b1df0801b080991,0x030872f85af1df0d,0xf3b4b1df03b60303,0x050f1b10301bbf1d,0x301b342df034b01b,0x1df705b1df2d0760,0x02d070840a91dfef,0xf02d07694f94f02d,0x0c81dfdf1df76b1d,0x01eb010b0702d084,0xf0bb8030182c22df,0xb0130021df0b202d,0x2df21eb0b4d1df10,0xe61df0b00b053fa3,0xf341f042df6071df,0x930b00b611df5f1d,0xf0b0fbf13bb1f8f3,0x80c22df2bb4f1046,0x82f00b10b17b1df0,0xdf961df951df0e4f,0xd882f8082f01b961,0x00b8010b0bd0bd0b,0x014010b10b15d1df,0x0606a52df02542df,0x380b03030271df0b,0x01c21df0b302df01,0xb18b1df080760103,0x42dfa51df0400b10,0x052df04c52df01b6,0x8871df771df652df,0x3f033f42d80802d0,0xbe1dfeb0b10b1043,0xeb13361dfa02df01,0xf0b0121df902df0b,0xd7fb02df91eb8cdc,0xd1df10bc4f441df1,0x312df3f1df1eb0b6,0xf61df0b00b1cfe9f,0xf91eb1325f412df9,0xb3d541df1d5f512d,0xf2bd4f112df1a4f0,0xf2b9b1dfe4f0a02d,0x0b612dfd81df312d,0x712df2b0b791df2b,0x1df82f0c47f072df,0x4f1df0751dfe4f9e,0xf561dfa61df561df,0x57f962df0a61df52,0x7f812df045fe4fbd,0x0c941df641df82fe,0x4bf66f322df912df,0xb10b0b9f82fbd82f,0x0b10b10b17d1df40,0x1df712df01ce1df4,0x171df0b04422df76,0x21dfd02df0b41eb3,0xf12df10b4741df1d,0x1df412df4cab1df0,0xc0b272df422df0e8,0xdf0108c962df0404,0x68f04b3f322df622,0xbb1df40b02dfa301,0x2dfa4f81df512dfa,0x1df40bb91dfa0b12,0x1df812df0851dfae,0xdf222df04622df86,0x42d671df571df322,0x0fe5f0cf841dfe5f,0x62df1372dfbb20f9,0x1bb4b1f7fd22df06,0xb1f5fe22df6762df,0xdf816b16b1bb4b14,0x0f81b8481b126cb1,0x1c1b646351df8185,0x61b4b1611c131eb3,0xec1b01b31b4bec1b,0xdf27f5d02df302df,0x5dc1bec1bec1be71,0x01b8d1df12ec5ec0,0x29d1df10201011b1,0xdf211b1820abf321,0x021232df2ac26242,0x1620ad1df10179f2,0x231df2060eb10120,1052704]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jd,Je,Jf,JC,Ja,Jb,Ji,Jc],[Jd,Je,Jf,JC,Jb,Ji,Jc],[Jd,Je,Jf,Ja,KO,Jb,Jc],[Jd,Je,Jf,Ja,Kq,Jb,Jc],[Jd,Je,Jf,Ja,KC,Jb,Jc],[Jd,Je,Jf,Ja,KQ,Jb,Jc],[Jd,Je,Jf,Ja,Vg,Jb,Jc],[Jd,Je,Jf,Ja,JZ,Jb,Jc],[Jd,Je,Jf,Ja,Jj,Jb,Ji,Jc],[Jd,Je,Jf,Ja,Jl,Jb,Jc],[Jd,Je,Jf,Ja,Jb,KE,Jc],[Jd,Je,Jf,Ja,Jb,Qb,Jc],[Jd,Je,Jf,Ja,Jb,J8,Jc],[Jd,Je,Jf,Ja,Jb,J9,Jc],[Jd,Je,Jf,Ja,Jb,JT,Jc],[Jd,Je,Jf,Ja,Jb,J2,Jc],[Jd,Je,Jf,Ja,Jb,Vn,Jc],[Jd,Je,Jf,Ja,Jb,Qc,Jc],[Jd,Je,Jf,Ja,Jb,Qd,Jc],[Jd,Je,Jf,Ja,Jb,Vo,Jc],[Jd,Je,Jf,Ja,Jb,Kt,Jc],[Jd,Je,Jf,Ja,Jb,Jr,Jc],[Jd,Je,Jf,Ja,Jb,JF,Ji,Jc],[Jd,Je,Jf,Ja,Jb,JF,Jc],[Jd,Je,Jf,Ja,Jb,Ku,Jc],[Jd,Je,Jf,Ja,Jb,Ji,Jy,Jc],[Jd,Je,Ja,Jb,Jn,Jc],[JB,Je,Jf,Ja,Jb,Jk,Jc],[Q5,Je,Jf,Ja,Jb,Jk,Jc],[Jg,Je,Jf,Ja,Jb,Jk,Jc],[Jg,Jf,Ja,Jb,Jk,Jc],[Je,Jz,Ja,Jb,Jk,Jc],[Je,Jf,JE,Ja,Jb,Jk,Jc],[Je,Jf,JC,Ja,Jb,Jk,Jc],[Je,Jf,Ja,Jb,Qd,Jk,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 532) (nx := stop_x_7) (decHints stop_P 652 [0xfa0760eb1df082df,0x1b040212101b232d,0xf332dfafb1df0204,0xd1df101b00c0c91d,0xdf81db161313646b,0x8091df532dfbc0c1,0x32df9b1c1df82d86,0xf02df01809b605b7,0xeb872df3883f083f,0xdf4d0a08f832df01,0x060163bfad0df352,0x1972df38101112df,0x06f932df013212df,0xdb61616f552df909,0x616e1df61b6ed1df,0x1df760811df6f1df,0x6f71df512df10fdf,0x2dfdb267bdbe22df,0x027db56f6c41df23,0xe4fbd9d1142df204,0x91dfa32df2b3c1df,0xb6891df2b6442df1,0x0cf3fc72df542df2,0xfbd82f9f1dfbd82f,0x42df077fe4f82fca,0xdf742df0c82f49f6,0x1a6f82f5bf89f652,0x37b17b591dffd1df,0x1df017b6752df7b1,0x03b605bb32df3b4c,0x5c1df050f6cf0103,0x2df08b605c32df8b,0xdf8b6c1df01b04a1,0xdfb12df08b605d32,0x32df5c7c1df04952,0xdf01085c60291dfe,0xf4b0401b252dfd12,0x36711df71b76167b,0xf79e12df402df606,0x671c1b1c161c081d,0x16d10616b41dfa1b,0x72df101b352df06d,0xec1bec1eb3ec1eca,0x1b452dff12df0416,0xf03022df04101640,0x2df79c1df01b552d,0x2d81b02d07601bf3,0x1df042df4cac1df0,0x4c6e72dfa52df039,0x652dfc52df010408,0xdfa076bc1df0401b,0x281df040d91dfb42,0xc1df04042bf042bf,0x0a60491df142dfac,0xfadc1df04181df04,0xb6041b0a601b242d,0xe1df65e1df0e1dfd,0x911df7f1df8e1df7,0xff1df6070f7ef1df,0xdb381df122df2d67,0xf7b67b62db032df6,0xfa56f62d41df332d,0x46e42df06a3fb42d,0x16b678f1f72df630,0x11df38f1df121f6b,0x02df92f3cf1df6ba,0xf6b481df31822df5,0x4f262dfd52df862d,0x41df1e52df321dff,0x603037f162df416e,0x62df06d06d881df0,0x3d61dfb72df0302a,0xb0304b04b06d06d0,0x61dfc72dfc51df06,0x8471df0604e72dfc,0xfb62df06d80b06d0,0x40104e21df0bc62d,0xdf2cf072df0b51df,0xf46d371df0b04272,0xf21df0bf62dfe62d,0xfbb172df41f41df4,0x2df4b6bb11dfa62d,0xf581dfbb1e62dfb6,0x4b6b16b451df572d,0x051df1472df031df,0x1df27f02f50df4b4,0xbecd8f27f227f0f1,0x27fdcf62dfc62df4,0xdf4becf50df681df,0xdc02cbf4bec0bf50,0xdc2cbf4bec0251df,0xdf04bec4bec151df,0x1042331df0601472,0xd72df04b172df040,429832583455]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 213 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[JA,Jd,Je,Jf,Ja,Jb,Jc],[JA,Je,Jf,Ja,Jb,Jc],[JG,Jd,Je,Jf,Ja,Jb,Jc],[JK,Jd,Je,Ja,Jb,Jc],[Jp,Jd,Je,Jf,Ja,Jb,Jc],[Ju,Jd,Je,Jf,Ja,Jb,Jc],[JX,Jd,Je,Jf,Ja,Jb,Jc],[Js,Jd,Je,Jf,Ja,Jb,Jc],[Jm,Jd,Je,Jf,Ja,Jb,Jc],[Jt,Jd,Jf,Ja,Jb,Jc],[KJ,Jd,Je,Jf,Ja,Jb,Jc],[Jx,Jd,Je,Jf,Ja,Jb,Jc],[Qq,Jd,Je,Jf,Ja,Jb,Jc],[JY,Jd,Je,Jf,Ja,Jb,Jc],[Jh,Jd,Je,Ja,Jb,Jc],[Ko,Jd,Je,Jf,Ja,Jb,Jc],[JQ,Jd,Je,Jf,Ja,Jb,Jc],[Jd,JB,Je,Jf,Ja,Jb,Jc],[Jd,Jg,Je,Jf,Ja,Jb,Jc],[Jd,Jg,Jf,Ja,Jb,Jc],[Jd,Je,Jf,JC,Ja,Jb,Jc],[Jd,Je,Jf,Ja,Jj,Jb,Jc],[Jd,Je,Jf,Ja,Jb,Jk,Jc],[Jd,Je,Jf,Ja,Jb,Ji,Jc],[Je,Jf,Ja,Jb,Jk,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 213) (nx := stop_x_8) (decHints stop_P 815 [0xdf021df18ccd39af,0x90f16b70f316b911,0x0f316b1319d6b10f,0xeb9d6b80f20f16bb,0x3181fed6b60f11f3,0x4b04b83dd4fd6b8d,0x7d0121df8a3f06b3,0x1df8492f03811df8,0x6ba1f05f3f4f8cc2,0x6b37f8c491f8c840,0xbe3f14fbbcd6b040,0xff3f6b15fbb47f16,0x3f404f6bd3fbb121,0x44f4b1b4bf8f11bc,0xbd9fdcf50fa3f1b1,0x1df77f4b1f1bc0f6,0xb2f6ba2f50f34fa2,0x4f467f6bc1f45f1b,0x5f31f50fcaf1b6b2,0x35f50f4daf09f6b2,0x7f41f4eaf1bc0f6b,0x1fb1f4392f44b415,0x451f19f1d2f40807,0xb3c2f65f430f8080,0xf75f85f14821df14,0x31c1f54f7b1eb3d1,0x2fe1f8c34b04ba7f,0x7d921df040511df0,0x8c221df083fe2f04,0x03f95f97fb7f364f,0x91f8ce1f083f060f,0x31fa5ff2f015ff1f,0x4b04bfaf1083f25f,0x50dffcf0303e2f01,0x0fad471fb21df04c,0x84f1b5fc50df0804,0x08040dd33f13f74f,0x3fc50dfc5fad22f8,0xad57f41f94f23f4c,0x1f7f8cad8cc2f40f,0xd48d49f08f1bff5f,0x3ad35f06f4d3f8ca,0x4b3434b34b68f36b,0x9f0bb3bf34b314b4,0xb79f4b8c4b01a2f5,0xb4d21df4b6bf14b6,0x1b310f75fb9f4b44,0x132f16fa1f3697f3,0x8f1be3f160df1bf3,0x34b51f1674f11b61,0xb1414b14becf16b1,0x38f61eb803014b14,0xdf36f321df3ad24f,0x46f01eba4f314e21,0x76f69f5bf36b134f,0x86f4b316bcd831df,0x70f158f4b14b85f1,0xf4f36b64f356f16b,0x48f6bf7f314bf66f,0xd2f16bb5f189fb2f,0x2f96f14f21df14b3,0xdf31ec99f1b1eb34,0xb3d4f14cbf26f521,0xbf3167fc4f41b4fe,0x78f356f8c4b034b7,0x72f011f4afc9f31b,0x3f231df0408ce1f0,0x8c2bf072fb6f1b4a,0xbf8bf1b47fc6fe1f,0x14bf9f1072f0caf9,0x98f166f3bf8c14b0,0xcad34edebfd6f16f,0xafa8fb6f0d5f0bf8,0x31df04e5fe7fe2f2,0x8c4f1fc6f8c492f3,0x09fb8f4f3f8c137f,0xd0df63f130f22fad,0x32fe6f1d40df4bfa,0xfb4fad481f5aff6f,0x87fc8fa6fd7fd40d,0x40df8cb3f0af439f,0xc5faddaf1af421fd,0xf189fd50df08065f,0x1bd8f14b014bb11d,0x6f040fd7afd11df1,0x0dfad80803c7f03b,0xad4b1f3af0404fd5,0xeaff11dfabf1b40f,0x4b86facf4b40fad0,0xf4bb7f78f390f96f,0x31e6f98f05f36388,0xacf611df4bacff5f,0xf1d8f45fbbf6114f,0xb1421df55f4bdb84,0xf6b4b6da4f19f164,0x9d6b14d1f42f4b58,0x6b95fc9f34b4d4f3,0xf31f6fd6f8c43f4b,0xf4b6b711df4b6b08,0x13f1d11df12fa11d,0x2d46f4b1031df4b4,0x4fbbf99f48f6b59f,0xf4b731df1a9f18f5,0xb38f4c4f4b28f1f0,0xba5ff2f2d9bf8bf6,0x8f7d01f2d53fe9f6,0xfc0f6b06f2d41afb,0x6b94f23f4f11dfab,0x0f4531df431dfc0f,0xbf6b03f4af6d71f0,0x9f6d45afebf6d4bd,0xaf29f4b6afe8f6b4,0x04b48af9d6b33f47]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jd,Je,Jf,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 40 [0xff30df10f8cedf4f,0xf6b70fcdb3f80f81,0xfadfd01ff0fa1f92,0x7d8c6b60f20f8c11,0xf30df8d8cad9d90f,0xada3f71f91f6b00f,47507663837]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18389301695034138709
def wit : Circuit := ⟨[⟨.or, [2,4]⟩,⟨.or, [4,5]⟩,⟨.or, [0,4]⟩,⟨.and, [8,6]⟩,⟨.or, [3,8]⟩,⟨.and, [1,5]⟩,⟨.or, [11,9]⟩,⟨.not, [11]⟩,⟨.and, [13,7]⟩,⟨.or, [14,3]⟩,⟨.and, [15,12]⟩,⟨.not, [10]⟩,⟨.or, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 17) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133837__k13

theorem PEqualNP.Outside.V_meta_133837__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389301695034138709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389301695034138709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133837__k13.upper, PEqualNP.Outside.V_meta_133837__k13.lower⟩
