import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127362__k13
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
def w0 : Nat := 0x2a002a
def w1 : Nat := 0x800080
def w2 : Nat := 0x880088
def w3 : Nat := 0xaa00aa
def w4 : Nat := 0xc000c0
def w5 : Nat := 0xcc00cc
def w6 : Nat := 0xea00ea
def w7 : Nat := 0xf000f0
def w8 : Nat := 0x2a2a2a2a
def w9 : Nat := 0x3f2a3f2a
def w10 : Nat := 0x80808080
def w11 : Nat := 0x88888888
def w12 : Nat := 0xaaaaaaaa
def w13 : Nat := 0xbf00bf00
def w14 : Nat := 0xbfbf8c8c
def w15 : Nat := 0xc0c0c0c0
def w16 : Nat := 0xcc44cc44
def w17 : Nat := 0xcc88cc88
def w18 : Nat := 0xcccccccc
def w19 : Nat := 0xeaeaeaea
def w20 : Nat := 0xff00ff00
def w21 : Nat := 0xff2aff2a
def w22 : Nat := 0xff3fcc0c
def w23 : Nat := 0xff40ff40
def w24 : Nat := 0xff44ff44
def w25 : Nat := 0xff80ff80
def w26 : Nat := 0xff88ff88
def w27 : Nat := 0xffaaff88
def w28 : Nat := 0xffaaffaa
def w29 : Nat := 0xffbfff8c
def w30 : Nat := 0xffc0ffc0
def w31 : Nat := 0xa0a00000a0a
def w32 : Nat := 0xc0c00000c0c
def w33 : Nat := 0x222200002222
def w34 : Nat := 0x888800008888
def w35 : Nat := 0xaaaa0000aaaa
def w36 : Nat := 0xcccc0000cccc
def w37 : Nat := 0xf0f00000f0f0
def w38 : Nat := 0xfcfc0000fcfc
def w39 : Nat := 0xffff000000aa
def w40 : Nat := 0xffff0000aaaa
def w41 : Nat := 0x2a002a002a002a
def w42 : Nat := 0x3f003f002a002a
def w43 : Nat := 0x80008000800080
def w44 : Nat := 0x88008800880088
def w45 : Nat := 0xa000a000a000a0
def w46 : Nat := 0xaa00aa00aa00aa
def w47 : Nat := 0xbf008c00bf008c
def w48 : Nat := 0xc000c000c000c0
def w49 : Nat := 0xc033f3008022a2
def w50 : Nat := 0xcc00cc00880088
def w51 : Nat := 0xcc00cc00cc00cc
def w52 : Nat := 0xea00ea00ea00ea
def w53 : Nat := 0xee00ee00ee00ee
def w54 : Nat := 0xf000f000f000f0
def w55 : Nat := 0xff000000ff0000
def w56 : Nat := 0xff00cc00aa0088
def w57 : Nat := 0xff00ff002a002a
def w58 : Nat := 0xff00ff00800080
def w59 : Nat := 0xff00ff00880088
def w60 : Nat := 0xff00ff00aa00aa
def w61 : Nat := 0xff00ff00c000c0
def w62 : Nat := 0x202020202020202
def w63 : Nat := 0x808080808080808
def w64 : Nat := 0xa0a0a0a0a0a0a0a
def w65 : Nat := 0xa0a0a0a2a2a2a2a
def w66 : Nat := 0xa2a0a2a0a2a0a2a
def w67 : Nat := 0xc0c0c0c0c040c04
def w68 : Nat := 0xc0c0c0c0c0c0c0c
def w69 : Nat := 0xc0c0c0c0c8c0c8c
def w70 : Nat := 0xc0c0c0c0ccc0ccc
def w71 : Nat := 0xf0f0c0c0f0f0c0c
def w72 : Nat := 0x2222202022222020
def w73 : Nat := 0x2222222222222222
def w74 : Nat := 0x2222222222aa22aa
def w75 : Nat := 0x22222a2a22222a2a
def w76 : Nat := 0x2a2a08082a2a0808
def w77 : Nat := 0x2a2a2a2a2a002a00
def w78 : Nat := 0x2a2a2a2a2a2a2a2a
def w79 : Nat := 0x2a2a2a2a2aaa2aaa
def w80 : Nat := 0x2a2a2a2a2aea2aea
def w81 : Nat := 0x3030303030303030
def w82 : Nat := 0x3030303030b030b0
def w83 : Nat := 0x3030303030f030f0
def w84 : Nat := 0x3300330033003300
def w85 : Nat := 0x33003f0033003f00
def w86 : Nat := 0x3333000033330000
def w87 : Nat := 0x3333020233330202
def w88 : Nat := 0x33330c0c33330c0c
def w89 : Nat := 0x3333303033333030
def w90 : Nat := 0x3333333300880088
def w91 : Nat := 0x3333333300cc00cc
def w92 : Nat := 0x33333c3c33333c3c
def w93 : Nat := 0x3f003f003f2a3f2a
def w94 : Nat := 0x3f2a3f2a3f2a3f2a
def w95 : Nat := 0x3f3f00003f3f0000
def w96 : Nat := 0x3f3f0c0c3f3f0c0c
def w97 : Nat := 0x3f3f0c0c3fff0ccc
def w98 : Nat := 0x3f3f0c0cbfbf8c8c
def w99 : Nat := 0x3f3f3f3f002a002a
def w100 : Nat := 0x3f3f3f3f00c000c0
def w101 : Nat := 0x3f3f3f3f0c8c0c8c
def w102 : Nat := 0x3f3f3f3f2a2a2a2a
def w103 : Nat := 0x3f3f3f3f3f003f00
def w104 : Nat := 0x3f3f3f3f3f2a3f2a
def w105 : Nat := 0x3f3f3f3f3fc03fc0
def w106 : Nat := 0x3fbf0c8c3fbf0c8c
def w107 : Nat := 0x4040404040404040
def w108 : Nat := 0x4040404040c040c0
def w109 : Nat := 0x4040404040ea40ea
def w110 : Nat := 0x40404040ff40ff40
def w111 : Nat := 0x4444444444444444
def w112 : Nat := 0x4444444444cc44cc
def w113 : Nat := 0x44444c4c44444c4c
def w114 : Nat := 0x4c4c4c4c4ccc4ccc
def w115 : Nat := 0x5040504050405040
def w116 : Nat := 0x5050505040404040
def w117 : Nat := 0x5050505050505050
def w118 : Nat := 0x5515440455154404
def w119 : Nat := 0x5540554055405540
def w120 : Nat := 0x5555000055550000
def w121 : Nat := 0x5555444455154404
def w122 : Nat := 0x5555444455554444
def w123 : Nat := 0x5555555540404040
def w124 : Nat := 0x5555555555005500
def w125 : Nat := 0x5555555555154404
def w126 : Nat := 0x5555555555aa55aa
def w127 : Nat := 0x555555556a6a6a6a
def w128 : Nat := 0x556a556a556a556a
def w129 : Nat := 0x6a6a6a6a6a6a6a6a
def w130 : Nat := 0x7070707070707070
def w131 : Nat := 0x7070707070f070f0
def w132 : Nat := 0x7700770077007700
def w133 : Nat := 0x7777707077777070
def w134 : Nat := 0x7777777777007700
def w135 : Nat := 0x7f2a7f2a7f2a7f2a
def w136 : Nat := 0x7f407f407f407f40
def w137 : Nat := 0x7f6a7f6a7f6a7f6a
def w138 : Nat := 0x7f7f00007f7f0000
def w139 : Nat := 0x7f7f4c4c7f7f4c4c
def w140 : Nat := 0x7f7f4c4c7fff4ccc
def w141 : Nat := 0x7f7f6e6e7f7f6e6e
def w142 : Nat := 0x7f7f7f7f2a2a2a2a
def w143 : Nat := 0x7f7f7f7f40404040
def w144 : Nat := 0x7f7f7f7f6a6a6a6a
def w145 : Nat := 0x7f7f7f7f7f007f00
def w146 : Nat := 0x7f7f7f7f7f2a7f2a
def w147 : Nat := 0x7f7f7f7f7f407f40
def w148 : Nat := 0x8080808080008000
def w149 : Nat := 0x80808080802a802a
def w150 : Nat := 0x8080808080808080
def w151 : Nat := 0x8080808080aa80aa
def w152 : Nat := 0x8080808080c080c0
def w153 : Nat := 0x8080808080ea80ea
def w154 : Nat := 0x8080808080f080f0
def w155 : Nat := 0x8080a2a28080a2a2
def w156 : Nat := 0x8888808088888080
def w157 : Nat := 0x8888888888008800
def w158 : Nat := 0x8888888888888888
def w159 : Nat := 0x8888888888cc88cc
def w160 : Nat := 0x88888a8a88888a8a
def w161 : Nat := 0x8a8a8a8a8a8a8a8a
def w162 : Nat := 0x8c8c8c8c008c008c
def w163 : Nat := 0x8c8c8c8c8c0c8c0c
def w164 : Nat := 0x8c8c8c8c8c8c8c8c
def w165 : Nat := 0xa080a080a080a080
def w166 : Nat := 0xa0a0a0a080808080
def w167 : Nat := 0xa0a0a0a0a000a000
def w168 : Nat := 0xa0a0a0a0a0a0a0a0
def w169 : Nat := 0xa0a0a0a0a0f0a0f0
def w170 : Nat := 0xa0a0f0f0a0a0f0f0
def w171 : Nat := 0xa2a2a2a2a2a2a2a2
def w172 : Nat := 0xa8a8a8a8a8a8a8a8
def w173 : Nat := 0xaa00aa00aa00aa00
def w174 : Nat := 0xaa0aaa0aaa0aaa0a
def w175 : Nat := 0xaa2aaa2aaa2aaa2a
def w176 : Nat := 0xaa80aa80aa80aa80
def w177 : Nat := 0xaa88aa88aa88aa88
def w178 : Nat := 0xaaaa0000aaaa0000
def w179 : Nat := 0xaaaa2222aaaa2222
def w180 : Nat := 0xaaaa8888aa2a8808
def w181 : Nat := 0xaaaa8888aaaa8888
def w182 : Nat := 0xaaaaa0a0aaaaa0a0
def w183 : Nat := 0xaaaaa2a2aaaaa2a2
def w184 : Nat := 0xaaaaa8a8aaaaa8a8
def w185 : Nat := 0xaaaaaaaa2a2a2a2a
def w186 : Nat := 0xaaaaaaaa80808080
def w187 : Nat := 0xaaaaaaaa88888888
def w188 : Nat := 0xaaaaaaaaaa00aa00
def w189 : Nat := 0xaaaaaaaaaa22aa22
def w190 : Nat := 0xaaaaaaaaaa2aaa2a
def w191 : Nat := 0xaaaaaaaaaa80aa80
def w192 : Nat := 0xaaaaaaaaaaaaaaaa
def w193 : Nat := 0xaaaaaaaaaaeaaaea
def w194 : Nat := 0xaaaaaaaabf00bf00
def w195 : Nat := 0xaeaeaeaeaeaeaeae
def w196 : Nat := 0xb0b0b0b0b030b030
def w197 : Nat := 0xb0b0b0b0b0b0b0b0
def w198 : Nat := 0xb3b38080b3b38080
def w199 : Nat := 0xbabababababababa
def w200 : Nat := 0xbbbbbababbbbbaba
def w201 : Nat := 0xbbbbbbbbbb00bb00
def w202 : Nat := 0xbf158c04bf158c04
def w203 : Nat := 0xbfbf8080bfbf8080
def w204 : Nat := 0xbfbf8c8c00bf008c
def w205 : Nat := 0xbfbf8c8cbf3f8c0c
def w206 : Nat := 0xbfbf8c8cbfaa8c88
def w207 : Nat := 0xbfbf8c8cbfbf8c8c
def w208 : Nat := 0xbfbfbfbfbf00bf00
def w209 : Nat := 0xbfbfbfbfbfaabfaa
def w210 : Nat := 0xc040c040c040c040
def w211 : Nat := 0xc080c080c080c080
def w212 : Nat := 0xc0c0c0c040404040
def w213 : Nat := 0xc0c0c0c080808080
def w214 : Nat := 0xc0c0c0c0c000c000
def w215 : Nat := 0xc0c0c0c0c040c040
def w216 : Nat := 0xc0c0c0c0c080c080
def w217 : Nat := 0xc0c0c0c0c0c0c0c0
def w218 : Nat := 0xc0c0c0c0c0c8c0c8
def w219 : Nat := 0xc0c0c0c0c0eac0ea
def w220 : Nat := 0xc0c0c0c0eaeaeaea
def w221 : Nat := 0xc0eac0eac0eac0ea
def w222 : Nat := 0xc0ffc0ffc0eac0ea
def w223 : Nat := 0xc4c4c4c4c4c4c4c4
def w224 : Nat := 0xcc00cc00cc44cc44
def w225 : Nat := 0xcc00cc00cc88cc88
def w226 : Nat := 0xcc44cc44cc44cc44
def w227 : Nat := 0xcc88cc88cc88cc88
def w228 : Nat := 0xccccc0c0ccccc0c0
def w229 : Nat := 0xccccc4c4ccccc4c4
def w230 : Nat := 0xcccccccc00880088
def w231 : Nat := 0xcccccccc008c008c
def w232 : Nat := 0xcccccccc44444444
def w233 : Nat := 0xcccccccc88888888
def w234 : Nat := 0xcccccccccc00cc00
def w235 : Nat := 0xcccccccccc0ccc0c
def w236 : Nat := 0xcccccccccc44cc44
def w237 : Nat := 0xcccccccccc4ccc4c
def w238 : Nat := 0xcccccccccc88cc88
def w239 : Nat := 0xcccccccccccccccc
def w240 : Nat := 0xcccccececccccece
def w241 : Nat := 0xccff080accff080a
def w242 : Nat := 0xcececececececece
def w243 : Nat := 0xd0d0d0d0d050d050
def w244 : Nat := 0xd0d0d0d0d0d0d0d0
def w245 : Nat := 0xd5d5c4c4d5d5c4c4
def w246 : Nat := 0xd5d5d5d5d500d500
def w247 : Nat := 0xd5d5d5d5d5c0d5c0
def w248 : Nat := 0xdcdcdcdcdcdcdcdc
def w249 : Nat := 0xddddd0d0ddddd0d0
def w250 : Nat := 0xe0e0e0e0e0e0e0e0
def w251 : Nat := 0xeaeac8c8eaeac8c8
def w252 : Nat := 0xeaeaeaeaea00ea00
def w253 : Nat := 0xeaeaeaeaeac0eac0
def w254 : Nat := 0xeaeaeaeaeaeaeaea
def w255 : Nat := 0xeeeeececeeeeecec
def w256 : Nat := 0xeeeeeeeeeeaaeeaa
def w257 : Nat := 0xeeeeeeeeeeeeeeee
def w258 : Nat := 0xf000f000f000f000
def w259 : Nat := 0xf050f050f050f050
def w260 : Nat := 0xf0c0f0c0f040f040
def w261 : Nat := 0xf0c0f0c0f0c0f0c0
def w262 : Nat := 0xf0f05050f0f05050
def w263 : Nat := 0xf0f0c0c0f0f0c0c0
def w264 : Nat := 0xf0f0f0f0c040c040
def w265 : Nat := 0xf0f0f0f0c0c0c0c0
def w266 : Nat := 0xf0f0f0f0f040f040
def w267 : Nat := 0xf0f0f0f0f050f050
def w268 : Nat := 0xf0f0f0f0f070f070
def w269 : Nat := 0xf0f0f0f0f0f0f0f0
def w270 : Nat := 0xf0f0f0f0f0faf0fa
def w271 : Nat := 0xf0f0fcfcf0f0fcfc
def w272 : Nat := 0xf2f2f2f2f2f2f2f2
def w273 : Nat := 0xf300f300f300f300
def w274 : Nat := 0xf4f4f4f4f4f4f4f4
def w275 : Nat := 0xf8f8f8f8f8f8f8f8
def w276 : Nat := 0xfaeafaeafaeafaea
def w277 : Nat := 0xfafafafaeaeaeaea
def w278 : Nat := 0xfafafafafafafafa
def w279 : Nat := 0xfcfcfcfcfcfcfcfc
def w280 : Nat := 0xff003300ff003300
def w281 : Nat := 0xff00ff00ff00ff00
def w282 : Nat := 0xff00ff00ff2aff2a
def w283 : Nat := 0xff00ff00ff80ff80
def w284 : Nat := 0xff00ff00ff88ff88
def w285 : Nat := 0xff00ff00ffaaffaa
def w286 : Nat := 0xff00ff00ffc0ffc0
def w287 : Nat := 0xff2aff08ff2aff08
def w288 : Nat := 0xff2aff2aff2aff2a
def w289 : Nat := 0xff3fcc0caa2a8808
def w290 : Nat := 0xff3fcc0cff3fcc0c
def w291 : Nat := 0xff3fff3faa2aaa2a
def w292 : Nat := 0xff3fff3fff2aff2a
def w293 : Nat := 0xff40cc40ff40cc40
def w294 : Nat := 0xff40ff40ff40ff40
def w295 : Nat := 0xff44ff44ff44ff44
def w296 : Nat := 0xff50ff50ff40ff40
def w297 : Nat := 0xff55ff55c040c040
def w298 : Nat := 0xff55ff55ff40ff40
def w299 : Nat := 0xff6aff6aff6aff6a
def w300 : Nat := 0xff7fcc4cff7fcc4c
def w301 : Nat := 0xff80ff80ff80ff80
def w302 : Nat := 0xff88ff88ff88ff88
def w303 : Nat := 0xffa0ffa0ffa0ffa0
def w304 : Nat := 0xffaaffaa3f2a3f2a
def w305 : Nat := 0xffaaffaac080c080
def w306 : Nat := 0xffaaffaaff2aff2a
def w307 : Nat := 0xffaaffaaff80ff80
def w308 : Nat := 0xffaaffaaffaaffaa
def w309 : Nat := 0xffbfeeaeffbfeeae
def w310 : Nat := 0xffbfff8cffbfff8c
def w311 : Nat := 0xffc0ffc0aa80aa80
def w312 : Nat := 0xffc0ffc0ff40ff40
def w313 : Nat := 0xffc0ffc0ff80ff80
def w314 : Nat := 0xffc0ffc0ffc0ffc0
def w315 : Nat := 0xffccffccff44ff44
def w316 : Nat := 0xffccffccff88ff88
def w317 : Nat := 0xffccffccffccffcc
def w318 : Nat := 0xffeaffeaffeaffea
def w319 : Nat := 0xffff0000ffff0000
def w320 : Nat := 0xffff0000ffffcccc
def w321 : Nat := 0xffff00ccffff00cc
def w322 : Nat := 0xffff0202ffff0202
def w323 : Nat := 0xffff0a0affff0a0a
def w324 : Nat := 0xffff0c0cffff0c0c
def w325 : Nat := 0xffff2222ffff2222
def w326 : Nat := 0xffff4444ffff4444
def w327 : Nat := 0xffff8080ffff8080
def w328 : Nat := 0xffff8888ffff8888
def w329 : Nat := 0xffff8a8affff8a8a
def w330 : Nat := 0xffffaaaaffffaaaa
def w331 : Nat := 0xffffc0c0ffffc0c0
def w332 : Nat := 0xffffc4c4ffffc4c4
def w333 : Nat := 0xffffcccc002a0008
def w334 : Nat := 0xffffcccc003f000c
def w335 : Nat := 0xffffcccc007f004c
def w336 : Nat := 0xffffcccc00aa0088
def w337 : Nat := 0xffffcccc00bf008c
def w338 : Nat := 0xffffcccc00ea00c8
def w339 : Nat := 0xffffcccc2a2a0808
def w340 : Nat := 0xffffcccc3f3f0c0c
def w341 : Nat := 0xffffcccc7f7f4c4c
def w342 : Nat := 0xffffccccaa2a8808
def w343 : Nat := 0xffffccccaaaa8888
def w344 : Nat := 0xffffcccceaeac8c8
def w345 : Nat := 0xffffccccff2acc08
def w346 : Nat := 0xffffccccff2aff08
def w347 : Nat := 0xffffccccff3fcc0c
def w348 : Nat := 0xffffccccff7fcc4c
def w349 : Nat := 0xffffccccffaacc88
def w350 : Nat := 0xffffccccffffcccc
def w351 : Nat := 0xfffff0f0fffff0f0
def w352 : Nat := 0xfffffcfcfffffcfc
def w353 : Nat := 0xffffffccffaaff88
def w354 : Nat := 0xffffffff00000000
def w355 : Nat := 0xffffffff002a002a
def w356 : Nat := 0xffffffff00800080
def w357 : Nat := 0xffffffff00880088
def w358 : Nat := 0xffffffff00aa00aa
def w359 : Nat := 0xffffffff00c000c0
def w360 : Nat := 0xffffffff00ea00ea
def w361 : Nat := 0xffffffff2a2a0808
def w362 : Nat := 0xffffffff2a2a2a2a
def w363 : Nat := 0xffffffff3f2a3f2a
def w364 : Nat := 0xffffffff40404040
def w365 : Nat := 0xffffffff44444444
def w366 : Nat := 0xffffffff6a6a6a6a
def w367 : Nat := 0xffffffff80808080
def w368 : Nat := 0xffffffff80aa80aa
def w369 : Nat := 0xffffffff80c080c0
def w370 : Nat := 0xffffffff80f080f0
def w371 : Nat := 0xffffffff88888888
def w372 : Nat := 0xffffffffaa2aaa2a
def w373 : Nat := 0xffffffffaa80aa80
def w374 : Nat := 0xffffffffaaaaaaaa
def w375 : Nat := 0xffffffffbfaa8c88
def w376 : Nat := 0xffffffffbfbf8c8c
def w377 : Nat := 0xffffffffc000c000
def w378 : Nat := 0xffffffffc040c040
def w379 : Nat := 0xffffffffc080c080
def w380 : Nat := 0xffffffffc0c0c0c0
def w381 : Nat := 0xffffffffc0eac0ea
def w382 : Nat := 0xffffffffcc00cc00
def w383 : Nat := 0xffffffffcc44cc44
def w384 : Nat := 0xffffffffcc88cc88
def w385 : Nat := 0xffffffffcccccccc
def w386 : Nat := 0xffffffffeaeaeaea
def w387 : Nat := 0xffffffffff00ff00
def w388 : Nat := 0xffffffffff2aff08
def w389 : Nat := 0xffffffffff2aff2a
def w390 : Nat := 0xffffffffff3fcc0c
def w391 : Nat := 0xffffffffff40cc40
def w392 : Nat := 0xffffffffff40ff40
def w393 : Nat := 0xffffffffff44ff44
def w394 : Nat := 0xffffffffff80ff80
def w395 : Nat := 0xffffffffff88ff88
def w396 : Nat := 0xffffffffffaacc88
def w397 : Nat := 0xffffffffffaaffaa
def w398 : Nat := 0xffffffffffc0ffc0

def s0_T : Nat := 14612714913291487946
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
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
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 18081665458258246382
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6,7,9,11,12,13,14,15],[0,4,8,10])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 18052954572540410504
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,7,9,11,12,13,14,15],[0,1,2,4,5,6,8,10])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12319784765669026552
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6,7,9,11,13,15],[0,1,2,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 18422810974037407992
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(1229782938247303441,3,[2,3,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
  · exact s5_s_2
  · exact s5_s_3
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,17,19,21,23,24,25,26,27,28,29,30,31],[0,1,2,8,9,10,16,18,20,22])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 (Nat.pow 2 10 - 1) 22 10 (Nat.pow 2 10) (mkRep 10 22) (Nat.pow 2 220 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[4,0,1,2,5,3]]
def s5_d_3 : List (List Nat) := [[w55,w192,w239,w351]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w55,w192,w239,w269,w319],[w192,w239,w281,w319,w351]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 2 [0x0]) s5_cfg (s5_l_3) s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 2 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w192,w239,w269,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 2) (nx := s5_x_4) (decHints s5_P 10 [0x52413221e1]) s5_cfg (s5_l_4) s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 5642533481369980494
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 7378697629483820646
def s7_R : List Nat := [0,1]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w192,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8536140394893047414
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x1e0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 5797910039372386422
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(2,[(1,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,4,5,6,12,14],[0,3,7,8,9,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,5,4,2,3,6]]
def s10_d_3 : List (List Nat) := [[w53,w192,w239,w269],[w192,w239,w272,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w73,w192,w239,w269,w281],[w192,w239,w257,w269,w281],[w192,w239,w278,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 8 [0x55003102]) s10_cfg (s10_l_3) s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 15 [0x1e01e10e06004324,0x7e1]) s10_cfg (s10_l_4) s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 8246779703540740722
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 15625477333024561368
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 10198556973810093448
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,8,10,11,15],[0,1,2,4,5,6,9,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 8825501086245354106
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1e0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 2484336052408033914
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],true),(71777214294589695,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(0,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,9,13],[0,2,7,8,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,4,5,3,6,2]]
def s15_d_3 : List (List Nat) := [[w164,w192,w269,w281],[w192,w239,w269,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w117,w192,w239,w269,w281],[w158,w192,w269,w281],[w168,w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 8 [0x13440020]) s15_cfg (s15_l_3) s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 14 [0x15e01e126651e030,0x3e]) s15_cfg (s15_l_4) s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9185794554077020026
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s9_B s9_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s16_s_0
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,8,9,10,11,12,13,14],[0,2,7,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x5e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 1 = s16_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 8584564003683073914
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s17_s_0
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,8,9,10,11,12,13,14,17,21,24,25,26,28,29,30],[0,2,7,15,16,18,19,20,22,23,27,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 (Nat.pow 2 12 - 1) 20 12 (Nat.pow 2 12) (mkRep 12 20) (Nat.pow 2 240 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w192,w239,w269,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x1cfe0]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 1 = s17_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 9114861777597660798
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def s18_d_2 : List (List Nat) := [[w158,w257,w269],[w161,w239,w269],[w164,w192,w269],[w168,w239,w278],[w171,w239,w269],[w192,w197,w239],[w192,w217,w279],[w192,w223,w269],[w192,w239,w244],[w192,w239,w272],[w192,w239,w274],[w192,w242,w269],[w192,w248,w269],[w195,w239,w269],[w199,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 15 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w64,w192,w239,w269],[w68,w192,w239,w269],[w73,w192,w239,w269],[w81,w192,w239,w269],[w111,w192,w239,w269],[w117,w192,w239,w269],[w158,w192,w239,w269],[w168,w192,w239,w269],[w192,w217,w239,w269],[w192,w239,w257,w269],[w192,w239,w269,w278],[w192,w239,w269,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 15) (nx := s18_x_2) (decHints s18_P 18 [0xb3ba982b7651b43,0x210210]) s18_cfg (s18_l_2) s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 12 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 12) (nx := s18_x_3) (decHints s18_P 12 [0x1837a09450b62]) s18_cfg (s18_l_3) s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 8610450922633328510
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,8,9,10,12,13,14],[0,7,11,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0xbfe0]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 1 = s19_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 8391460049216894068
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s21_T : Nat := 8425237561826112748
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,10,12,13,14],[0,1,4,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x8fe0]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 1 = s21_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 13310591802206107832
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_2 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 3 := lowSearch s22_B s22_l_2 (by decide +kernel)

def s23_T : Nat := 8970181431921507452
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w192,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1e0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 4934894592206849148
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,3,[0,1,3],true),(71777214294589695,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(0,0,1)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,10,14],[0,1,7,8,9,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,4,5,1,3,6,2]]
def s24_d_3 : List (List Nat) := [[w161,w239,w269,w281],[w192,w239,w269,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w81,w192,w239,w269,w281],[w158,w239,w269,w281],[w192,w217,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 8 [0x32440010]) s24_cfg (s24_l_3) s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 3 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 10 [0x7e316659e020]) s24_cfg (s24_l_4) s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 9114298819054173820
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s25_B s18_B s18_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,5,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[(2,2,1)]),(1,[]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,5,6,9,10,11,12,13,14],[0,1,7,8,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 6 6 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[1,2,0,3,4,5]]
def s25_d_5 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 12 [0x10e00e13e0543be2]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 8594133061971771004
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (1080880403494997760,5,[0,1,4],false) := mkSlice (w := 8) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (67555025218437360,3,[0,1,4],true) := mkSlice (w := 4) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (280375465148160,5,[0,1,2],false) := mkSlice (w := 8) s26_B s18_B s18_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(1229782938247303441,3,[2,3,4],false),(723401728380766730,3,[1,3,4],false),(187647121205930,4,[1,2,3],false),(1080880403494997760,5,[0,1,4],false),(67555025218437360,3,[0,1,4],true),(1085086035472220160,3,[0,1,3],false),(17361376567555522560,3,[0,1,3],false),(280375465148160,5,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
  · exact s26_s_3
  · exact s26_s_4
  · exact s26_s_5
  · exact s26_s_6
  · exact s26_s_7
  · exact s26_s_8
  · exact s26_s_9
  · exact s26_s_10
  · exact s26_s_11
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(11,[]),(8,[]),(6,[]),(9,[]),(7,[]),(7,[(0,0,1)]),(10,[]),(1,[]),(11,[(0,0,1)]),(11,[(2,0,1)]),(0,[]),(7,[(2,0,1)]),(11,[(0,1,2)]),(11,[(2,2,1)]),(2,[(0,0,1)]),(11,[(0,0,2)]),(2,[]),(7,[(2,1,2)]),(1,[(2,3,1)]),(7,[(1,1,2)]),(0,[(2,2,0)]),(3,[(1,1,2)]),(11,[(2,1,2)]),(2,[(1,2,3)]),(0,[(1,0,1)]),(7,[(1,0,2)]),(2,[(2,0,1)]),(1,[(0,1,3)]),(0,[(2,0,1)]),(5,[]),(3,[(2,2,1),(2,0,4)]),(11,[(2,2,1),(2,0,3)]),(0,[(1,0,2)]),(2,[(2,2,3)]),(2,[(1,1,3)]),(3,[(2,1,2)]),(2,[(2,0,3)]),(11,[(2,1,2),(2,0,3)]),(1,[(0,0,3)]),(0,[(2,2,0),(1,1,3)]),(11,[(0,1,2),(1,1,2)]),(1,[(2,3,1),(2,0,4)]),(0,[(2,2,0),(1,0,3),(1,1,3)]),(0,[(2,2,0),(2,1,3)]),(0,[(2,2,0),(1,0,3)]),(2,[(1,1,3),(1,2,3)]),(1,[(2,0,1),(2,3,4)]),(11,[(1,1,2)]),(11,[(2,0,2)]),(0,[(2,1,3),(1,0,2)]),(0,[(1,1,3),(1,0,2)]),(11,[(2,0,2),(2,1,3)]),(11,[(2,0,2),(1,1,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,4,5,6,9,10,11,12,13,14,18,22,24,25,26,28,29,30],[0,1,7,8,15,16,17,19,20,21,23,27,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 54 54 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,4,1,3,6,7,5,9,8,10,15,13,21,11,12],[14,22,58,19,70,65,31,72,54,56,59,67,17,66,55,60],[71,20,18,57,61,62,64,68,30,25,27,16,23,74,63,24],[28,82,78,90,75,36,69,26,128,103,105,76,84,102,100,32],[40,38,73,41,79,81,33,83,89,91,92,29,42,134,135,132],[104,119,80,110,129,130,77,93,87,94,88,106,97,96,101,111],[112,39,114,113,123,122,125,120,124,86,43,46,47,127,126,116],[115,117,37,34,44,35,107,108,109,98,136,99,131,95,85,121],[118,50,51,52,53,49,45,133,48]]
def s26_d_4 : List (List Nat) := [[w37,w84,w192,w239,w325],[w37,w158,w239,w281,w325],[w84,w89,w192,w350,w351],[w84,w160,w239,w319,w351],[w84,w192,w228,w350,w351],[w84,w192,w239,w328,w351],[w85,w192,w228,w350,w351],[w85,w192,w239,w331,w351],[w87,w192,w239,w281,w351],[w88,w192,w228,w281,w351],[w89,w160,w281,w350,w351],[w89,w182,w192,w281,w350],[w89,w183,w239,w281,w319],[w89,w192,w228,w281,w350],[w89,w200,w281,w350,w351],[w92,w192,w228,w281,w319],[w92,w192,w239,w281,w319],[w132,w192,w239,w328,w351],[w158,w239,w281,w323,w351],[w160,w239,w281,w329,w351],[w160,w239,w281,w350,w351],[w192,w239,w241,w269,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 7 [0x140f40f223f2f]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 22 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w31,w89,w192,w239,w281,w319],[w31,w158,w239,w281,w319,w351],[w32,w89,w192,w239,w281,w319],[w37,w73,w84,w192,w239,w319],[w37,w73,w158,w239,w281,w319],[w37,w73,w192,w239,w281,w325],[w37,w84,w158,w192,w239,w319],[w37,w132,w158,w192,w239,w319],[w37,w192,w239,w281,w325],[w38,w84,w192,w239,w269,w319],[w38,w192,w239,w281,w351],[w64,w89,w192,w239,w281,w319],[w64,w158,w239,w281,w319,w351],[w68,w89,w192,w239,w281,w319],[w72,w192,w239,w281,w319,w351],[w73,w84,w192,w239,w319,w351],[w73,w158,w239,w281,w319,w351],[w73,w182,w239,w281,w319,w351],[w73,w192,w239,w281,w350,w351],[w75,w192,w239,w281,w319,w351],[w84,w89,w192,w239,w269,w319],[w84,w89,w192,w239,w319,w351],[w84,w158,w192,w239,w319,w351],[w84,w182,w192,w239,w319,w351],[w84,w192,w228,w239,w319,w351],[w84,w192,w239,w269,w319,w323],[w84,w192,w239,w269,w319,w324],[w84,w192,w239,w269,w319,w325],[w84,w192,w239,w269,w319,w328],[w84,w192,w239,w269,w350,w351],[w84,w192,w239,w350,w351],[w85,w192,w228,w239,w319,w351],[w87,w192,w239,w269,w281,w319],[w89,w160,w239,w269,w281,w319],[w89,w160,w239,w281,w319,w351],[w89,w182,w192,w239,w281,w319],[w89,w192,w228,w239,w281,w319],[w89,w192,w239,w281,w350,w351],[w89,w192,w281,w350,w351],[w89,w200,w239,w269,w281,w319],[w89,w200,w239,w281,w319,w351],[w113,w192,w239,w281,w319,w351],[w132,w158,w192,w239,w319,w351],[w132,w192,w239,w269,w319,w328],[w133,w192,w239,w269,w281,w319],[w133,w192,w239,w281,w319,w351],[w156,w192,w239,w281,w319,w351],[w158,w192,w239,w281,w328,w351],[w158,w192,w239,w281,w350,w351],[w158,w239,w269,w272,w281,w319],[w158,w239,w269,w281,w319,w323],[w158,w239,w269,w281,w319,w325],[w160,w192,w239,w281,w319,w351],[w160,w239,w269,w281,w319],[w160,w239,w269,w281,w319,w351],[w160,w239,w281,w319,w351],[w171,w192,w239,w281,w319,w351],[w172,w192,w239,w281,w319,w351],[w181,w192,w239,w281,w350,w351],[w182,w192,w239,w281,w319,w352],[w182,w192,w239,w281,w350,w351],[w183,w192,w239,w281,w319,w351],[w183,w239,w269,w281,w319],[w183,w239,w281,w319,w351],[w184,w192,w239,w281,w319,w351],[w192,w223,w239,w281,w319,w351],[w192,w228,w239,w281,w319,w352],[w192,w228,w239,w281,w331,w351],[w192,w228,w239,w281,w350,w351],[w192,w228,w279,w281,w319],[w192,w228,w281,w319,w352],[w192,w228,w281,w350,w351],[w192,w229,w239,w281,w319,w351],[w192,w239,w240,w281,w319,w351],[w192,w239,w242,w281,w319,w351],[w192,w239,w249,w269,w281,w319],[w192,w239,w249,w281,w319,w351],[w192,w239,w255,w281,w319,w351],[w192,w239,w269,w281,w322],[w192,w239,w269,w281,w332],[w192,w239,w281,w323,w351],[w192,w239,w281,w324,w351],[w192,w239,w281,w328,w351]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 22) (nx := s26_x_4) (decHints s26_P 278 [0xc33db22c9bcbbb24,0xba43c3e2364f33c3,0x7c0e13e7c155322d,0x2ba11bb2cb240e1,0x3fb74feb538c50f1,0xaa31319d117b371d,0x3f2ff2f1e355fbdb,0x314c1b9c377eb7b3,0xc11fbb4bb4ac0313,0x5b42d40c8b11ab4b,0xc33bccc8b20ceb5b,0xccdc4bb400e2ab20,0x5c85c3442160f60f,0x3f385c8321321ebb,0xb00320b3c0bcb840,0xc40f40f70f11fbbb,0x3e0ab11f1e40f2d8,0x2112c160f2160f22,0x80f180f9b2442132,0xbad03f3228b8b9c5,0x180f221e0220c7b1,0xd4c1b220e1bd80f2,0xb2284f4421320c23,0x13f13f12232294fb,0x114cb221e01e21e0,0x316c2ecd22ac21cd,0x221e8fb83e13]) s26_cfg (s26_l_4) s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 83 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := [[w31,w192,w239,w269,w281,w319],[w31,w192,w239,w281,w319,w351],[w32,w192,w239,w269,w281,w319],[w32,w192,w239,w281,w319,w351],[w33,w192,w239,w269,w281,w319],[w34,w192,w239,w269,w281,w319],[w35,w84,w192,w239,w269,w319],[w35,w158,w239,w269,w281,w319],[w35,w192,w239,w269,w281,w350],[w36,w84,w192,w239,w269,w319],[w36,w192,w239,w269,w280,w319],[w36,w192,w239,w269,w281,w350],[w37,w73,w192,w239,w281,w319],[w37,w84,w192,w239,w319],[w37,w158,w192,w239,w281,w319],[w38,w192,w239,w269,w281,w319],[w62,w192,w239,w269,w281,w319],[w63,w192,w239,w269,w281,w319],[w64,w84,w192,w239,w269,w319],[w64,w158,w239,w269,w281,w319],[w64,w192,w239,w279,w281,w319],[w64,w192,w239,w281,w319,w351],[w68,w84,w192,w239,w269,w319],[w68,w192,w239,w269,w273,w319],[w68,w192,w239,w279,w281,w319],[w68,w192,w239,w281,w319,w351],[w71,w192,w239,w269,w281,w319],[w73,w84,w192,w239,w269,w319],[w73,w158,w239,w269,w281,w319],[w73,w192,w239,w269,w272,w281,w319],[w73,w192,w239,w269,w279,w281,w319],[w73,w192,w239,w269,w281,w319,w325],[w73,w192,w239,w269,w281,w319,w350],[w73,w192,w239,w269,w281,w319,w351],[w73,w192,w239,w269,w317,w319],[w73,w192,w239,w281,w319,w351],[w84,w158,w192,w239,w269,w319],[w84,w192,w239,w269,w279,w319],[w84,w192,w239,w269,w319,w350],[w84,w192,w239,w269,w319,w351],[w84,w192,w239,w319,w351],[w89,w192,w239,w269,w281,w319],[w89,w192,w239,w269,w281,w319,w351],[w89,w192,w239,w281,w319,w351],[w132,w158,w192,w239,w269,w319],[w158,w192,w239,w269,w275,w281,w319],[w158,w192,w239,w269,w279,w281,w319],[w158,w192,w239,w269,w281,w319,w328],[w158,w192,w239,w269,w281,w319,w350],[w158,w192,w239,w269,w281,w319,w351],[w158,w192,w239,w269,w302,w319],[w158,w192,w239,w269,w317,w319],[w158,w192,w239,w281,w319,w351],[w171,w192,w239,w269,w281,w319],[w172,w192,w239,w269,w279,w281,w319],[w172,w192,w239,w269,w281,w319],[w179,w192,w239,w269,w281,w319],[w181,w192,w239,w269,w281,w319],[w181,w192,w239,w269,w281,w319,w350],[w182,w192,w239,w269,w281,w319],[w182,w192,w239,w269,w281,w319,w351],[w182,w192,w239,w281,w319,w351],[w192,w223,w239,w269,w281,w319],[w192,w228,w239,w269,w281,w319],[w192,w228,w239,w269,w281,w319,w351],[w192,w228,w239,w281,w319,w351],[w192,w239,w242,w269,w281,w319],[w192,w239,w269,w271,w281,w319],[w192,w239,w269,w272,w281,w319],[w192,w239,w269,w275,w281,w319],[w192,w239,w269,w281,w319,w323],[w192,w239,w269,w281,w319,w324],[w192,w239,w269,w281,w319,w325],[w192,w239,w269,w281,w319,w328],[w192,w239,w269,w281,w319,w352],[w192,w239,w269,w281,w350,w351],[w192,w239,w279,w281,w319,w351],[w192,w239,w281,w319,w351,w352],[w192,w239,w281,w350,w351]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 83) (nx := s26_x_5) (decHints s26_P 1390 [0xf141227e023e14e0,0xc2221f22e133f123,0x1db1421a4f441143,0xe043f00440e0221,0x222e00e60b113e7c,0xd1b163f53f10e411,0x1d2231f224d112e1,0x2e0220e1eb11ad21,0x2e0221e0220ea1e2,0x1e0220b0b00e32e2,0xe2b5114e01e73f22,0x4330033e073f73f0,0x882e02e40043e00e,0x22e043e23e0440e0,0xe305114e01e30e0,0x22331e24e00e32e0,0x333e21e00e32e0,0xfb2ea0e47b46e4b3,0xe78ca0e47b1eaaca,0xc93f4c2e33e83f3d,0xe47b48e55e393f8,0x847b3e483f59c2e5,0xe6b0e5d004404c2e,0x60e20b0b20e32e21,0xbc226b23d7c626b6,0x6241f24e12e01122,0xb113e52e0661e036,0x13e02e1660e02e60,0x10113e00e13190f1,0x3e051f0e54e00e57,0x6ecec6e052c2e055,0xdd1226110e712e06,0xc6e4221f23e161f1,0x511ab14617441142,0xe1d171f114e02e,0xe73e61e74e07110e,0x10e70e60e72e0661,0x64d114e781f44161,0xd1d2e1330e631f0e,0x40550e10c11ad611,0xc6c1e64e10e1b004,0xf05112e01efc2116,0x48cbd2e00efc30a0,0xb9b4e0fd0b00ed2e,0xb400eec551200ed7,0x2e42afcfb300fd4,0x4091f1102112cba4,0xb2e01ea4e4b2e04b,0xa0e49b1eafcfc0e4,0x5c0e49ba1f11cc5e,0xb0f0b4b1eacbbda4,0x6d05113e00e0bb0f,0x4c00f02b02b1e030,0x11772b110e03e155,0xa3f3313d137110e7,0x2b02b0e0b4fb4f3e,0x53310f3c0f0e3033,0x71176e10e700151,0xd1103c0f71172b11,0xe33e4d11e31e712,0x350fbd50f00f5e4d,0x310f3350f11b1f1e,0x4c1f00e79d117d0e,0x1e5b0e2b3f0d1f0e,0x8b8bab8b5e5b8b8b,0xc3f41e5b2d5b8b0c,0xcc8b2e600e8b0e5b,0x1d3f02ff1f0e4e1f,0xf1b8d30e8b4e5b0e,0xf0f5be0f9d5bdbd0,0x8b0e5b1eb18d5b5b,0x2f05114e00b0b0e5,0xc22f02b02b1e0801,0x15dc0e050155009,0x32f04030812f8504,0x1220f8040400a3f3,0x42c4e3f110321551,0x1e80e0b0e52e050,0xe52e08800e81e51e,0x5000eb0f1e82b500,0x49b1e80b0b55881e,0x232f34d822f2e80e,0x404f1130f0e42f3f,0xf00f83c41e849b4,0x32204e4b4e051e82,0x81f1e060f60f1100,0x204e54e00e14004b,0x542f00661e10032,0xe00e20e05ea2114e,0x66005e82114e0441,0x52f0e24004402e8,0xe62f0e05e0d2e45e,0x2f0e15e43e01e0d0,0xd124fcc14f30f116,0x41441e0d5c0e44e0,0xd0f82f0d72fb1f0d,0xedc0e47e062f0e0d,0x2c4f2000b0b00e31,0xdc61f000edc0330,0xb02e1b5d5d0e35e,0x192f101b1b2e5d0b,0xe60e8b1555e1b1e0,0x1b0e1470f430f5d2,0xe944f34d1b34f1e,0xba2f7d1b5b8d0e1b,0x1d2f1c2f1b1bb2f1,0x13e053e05d0e1b8d,0x322013300edc0e01,0xe5d0022110e0dcdd,0xe21e7c2e26b217c0,0x1f4b4b14e01fed0,0xec1e62e4b3e14b0e,0x62e51e155110e03e,0x90fcdcd66e451f1e,0x4e221f22e2f220e0,0x222e02ecd0b20ecd,0xe1b0e071f6c6c64,0x4fd04e1d4e231f22,0xe2ac224e42a0fa4e,0x6d83e403ea0b2aa2,0xe83e2f3f220e4008,0x25b16c1241101202,0x662002660e21e12e,0xe6c1e2033c0f6c6c,0x2f221e6c1e250e22,0xf106b610e7004114,0xb6b0e6bc1e64e192,0x41154f182f552e16,0x11d2f1c2f6b21d4f,0x420f22bc1e24e15b,0x472f42252f1e34cb,0x2fa2f0e310f2e342,0xe2927e3f0fe0f22b,0x50]) s26_cfg (s26_l_5) s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6 : 79 = s26_d_6.length := by decide +kernel
def s26_d_7 : List (List Nat) := [[w35,w192,w239,w269,w281,w319],[w36,w192,w239,w269,w281,w319],[w37,w192,w239,w281,w319],[w64,w192,w239,w269,w281,w319],[w68,w192,w239,w269,w281,w319],[w73,w192,w239,w269,w281,w319],[w84,w192,w239,w269,w319],[w158,w192,w239,w269,w281,w319],[w192,w239,w269,w279,w281,w319],[w192,w239,w269,w281,w319,w350],[w192,w239,w269,w281,w319,w351],[w192,w239,w269,w317,w319],[w192,w239,w281,w319,w351]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 79) (nx := s26_x_6) (decHints s26_P 537 [0xe450e47b0e4fb1e4,0xe49c0e45e30e4db0,0xac334c2e3266001f,0x3081f00e40fb0ee3,0xe352eb244f27c7c3,0x2662e03ab31c3bc6,0xb0e33d2e326605e3,0xe342c4cc3de9ee3a,0xc2f05c00e55e30ca,0x6445e70e443f09b0,0xb0e070f036db6d2f,0xe92d999e3b993b3,0xe99d3e94660cb2e7,0x3f00e01f05c01e70,0xc7b1f6e797d0e90b,0xe036eb6b2f6adad1,0x97d0e901f6604e72,0x3e9ad66000f2e70e,0x1e3b6d01e70e990f,0xb4b9b0a2fc0f4b4b,0x4f44fcfc1eafcfc4,0xe3b06d0447b033f3,0xfcaf1fa04b010f0d,0xd1f2e4b40e2f0a0f,0x773e1c2ea2c4bd0f,0x2b72ba0f2b8d4e1c,0xfe0f72b4c2b32bcb,0x1fc1f333df0f3700,0x4f551e3b6d030c7e,0x1f50b0b555c092f0,0x441c0be3f0b55355,0x3b3b1e4fb023f32f,0xb0b3b3b70f3e3b6d,0xd505030f03b9c5e3,0xd2e54020f08d0b5f,0xfec30f2e8cc502fe,0xd3fc3f92d1e9ec10,0x6b1e7ecec9b1ecec,0xf2e72e97d1e96b66,0xf3e97d996b666be0,0x6dd16b6b5e70e9a1,0x2f420f0e76b6b6bd,0xf52f3ac5e326624e,0x2e32662447b24442,0xf391f8e3ab1e3f0f,0xf252dd26c6c1e341,0xe94d1f4edabbe371,0x2f72f1e33e79d140,0xf9a1f0e944db1448,0x391f33c1f2e39990,0x2feb1dd163f54f0e,0xfd502fe3ce7124f2,0x71e37e7b0ff1fb0f,0xf402f00fe31c1c2e,0x2e343c453f5e34d0,0x4f61f0e341f33e1f,0x99e312f8c1]) s26_cfg (s26_l_6) s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 13 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w192,w239,w269,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 13) (nx := s26_x_7) (decHints s26_P 38 [0xc3b8c3b93bfb3b9c,0xbac93bdb3b33b331,0xc3d34c1c3ab31c97,0x2e3eb72cbc2e733]) s26_cfg (s26_l_7) s26_n_7 rfl (by decide +kernel)
def s26_x_8 := toC16 s26_d_8
theorem s26_n_8 : 1 = s26_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 9217320232512290794
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s27_B s18_B s18_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s27_s_0
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14],[0,2,4,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0xbfe0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 16918030148870662856
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 9172846507576819532
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s29_B s11_B s11_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,6,8,9,10,11,12,13,14],[0,1,4,5,7,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 9172964687896963784
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (57421771435671756,5,[0,2,4],false) := mkSlice (w := 2) s30_B s18_B s18_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(12297641735351828480,3,[1,2,3],false),(57421771435671756,5,[0,2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
  · exact s30_s_4
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(4,[(1,0,2)]),(4,[(2,2,0)]),(4,[(2,0,2)]),(4,[(0,0,2)]),(1,[]),(1,[(2,3,0)]),(1,[(2,0,3)]),(1,[(1,0,3)]),(4,[(0,0,2),(1,0,2)]),(0,[]),(4,[(2,2,0),(2,1,3)]),(4,[(2,0,2),(2,1,3)]),(2,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,6,7,9,11,13,14,15,18,19,22,24,25,26,27,28,29,30],[0,1,2,4,5,8,10,12,16,17,20,21,23,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 15 15 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,4,1,11,8,3,7,5,6,16,2,12,10,17,15,9],[13,14,18]]
def s30_d_5 : List (List Nat) := [[w170,w192,w239,w281,w319],[w178,w239,w269,w281,w330],[w192,w239,w262,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 17 [0x31b1b0b0b000b0b,0x1e5b0e02e1b0e]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 3 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w35,w192,w239,w269,w281,w319],[w120,w192,w239,w269,w281,w319],[w178,w192,w239,w269,w281,w319],[w192,w239,w269,w281,w319,w330]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 3) (nx := s30_x_5) (decHints s30_P 74 [0x1e12b402e40e10e0,0x50e01e11e0441100,0x53e01e53b602e60e,0xe708830e70e3663e,0x4b4baa1e70091e01,0x3ea3e4b7ea1e0900,0x6b0]) s30_cfg (s30_l_5) s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 4 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w192,w239,w269,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 4) (nx := s30_x_6) (decHints s30_P 16 [0x93b7b2b1e21e81e2,0x1e21e802fe2]) s30_cfg (s30_l_6) s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 1 = s30_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 12934535495156806528
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s31_B s12_B s12_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[7,8,9,12,13,15],[0,1,2,3,4,5,6,10,11,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0x0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 9207749937273012168
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (11574427654092267680,3,[1,3],false) := mkSlice (w := 5) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false),(11574427654092267680,3,[1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2),(2,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14],[0,1,2,4,5,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 8 8 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,8,11,4,2,5,9,10,3,1,6,7,13,12]]
def s32_d_4 : List (List Nat) := [[w46,w173,w239,w269,w281],[w46,w192,w239,w259,w281],[w54,w174,w239,w269,w281],[w54,w192,w239,w258,w281],[w174,w239,w269,w281],[w192,w239,w259,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 6 [0x1e0b1ea3e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 6 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w46,w192,w239,w269,w281],[w54,w192,w239,w269,w281],[w173,w192,w239,w269,w281],[w192,w239,w258,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 6) (nx := s32_x_4) (decHints s32_P 64 [0x33001b062e01e301,0x42b072e0330e0100,0xe024400440e021e,0x5011e0553e01e501,0x22e023e83e0885]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 4 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w192,w239,w269,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 4) (nx := s32_x_5) (decHints s32_P 14 [0x6027e901071e03e9,0x0]) s32_cfg (s32_l_5) s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 1 = s32_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 5497909743362801608
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s33_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (18374966859414961920,4,[0,1,2,4],true) := mkSlice (w := 8) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (57421771435671756,5,[0,2,4],false) := mkSlice (w := 2) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (225176545447116,5,[0,2,3],false) := mkSlice (w := 2) s33_B s18_B s18_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],true),(281470681808895,7,[0,1,2,3],false),(361700864190383365,3,[1,3,4],false),(11574427654092267680,4,[1,3,4],false),(57421771435671756,5,[0,2,4],false),(225176545447116,5,[0,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s33_s_0
  · exact s33_s_1
  · exact s33_s_2
  · exact s33_s_3
  · exact s33_s_4
  · exact s33_s_5
  · exact s33_s_6
  · exact s33_s_7
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(4,[]),(6,[(0,0,1)]),(7,[(0,0,1)]),(1,[]),(0,[]),(3,[(0,0,1)]),(3,[(0,1,2)]),(6,[(2,0,1)]),(6,[(2,1,0)]),(3,[(0,0,2)]),(1,[(0,0,1)]),(3,[]),(3,[(2,2,3)]),(3,[(2,0,3)]),(3,[(0,0,1),(2,2,4)]),(3,[(0,1,2),(2,0,4)]),(3,[(0,0,1),(0,2,4)]),(3,[(2,1,0)]),(3,[(2,1,2)]),(3,[(2,0,3),(2,2,4)]),(0,[(0,0,1)]),(3,[(0,0,2),(2,2,3)]),(3,[(2,2,3),(2,0,4)]),(3,[(0,0,2),(2,0,3)]),(3,[(0,0,2),(2,4,3)]),(2,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,18,19,22,26,27,30],[0,1,2,4,5,15,16,17,20,21,23,24,25,28,29,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 28 28 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,2,0,3,6,5,4,10,9,12,16,8,22,7,17,28],[11,18,29,14,30,37,13,26,25,23,24,21,15,20,34,38],[35,33,39,32,36,31,27,41,40,19]]
def s33_d_6 : List (List Nat) := [[w45,w192,w239,w269,w281,w319],[w46,w168,w239,w269,w281,w319],[w54,w168,w192,w239,w281,w319],[w78,w192,w217,w239,w281,w319],[w78,w192,w239,w269,w281,w319],[w130,w158,w239,w269,w281,w319],[w130,w192,w239,w269,w281,w319],[w150,w158,w239,w269,w281,w319],[w150,w192,w217,w239,w281,w319],[w150,w192,w239,w269,w281,w319],[w158,w168,w239,w269,w281,w319],[w168,w192,w217,w239,w281,w319],[w174,w192,w239,w269,w281,w319],[w192,w239,w259,w269,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 275 [0xecbbcbc0e10e30e1,0xe00e31e0cbcb1e30,0x2e32e133dbdb0111,0x311000e11e01edb,0x1e30e0330e1ebeb0,0xe11e3b4e82e11eeb,0xe00e11e3b88001b2,0xe82e1881e3b4e84,0xa0e70e1991e01e3b,0x1aa77aa771e1001e,0xe02ea0e70e12e73e,0xe30e12e0aa77aa13,0x1e63311e9001e6b0,0xe61e3002e11e6b33,0x300660e30e10e1b1,0xe60e30e100e11e63,0x1e6b331e61001e93,0xe03e63312e0113e9,0x22e11e6333e61e32,0x1e61e30e0221e12,0xe63300660e30e10e,0x881efb4e01e80e11,0x10e7fbfb880110e0,0x71e0c0e00e12e73e,0x1e0c7]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 14 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w46,w192,w239,w269,w281,w319],[w54,w192,w239,w269,w281,w319],[w68,w192,w239,w281,w319],[w111,w239,w269,w281,w319],[w158,w192,w239,w269,w281,w319],[w158,w239,w269,w281,w319],[w168,w192,w239,w269,w281,w319],[w192,w217,w239,w269,w281,w319],[w192,w217,w239,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 14) (nx := s33_x_6) (decHints s33_P 226 [0xe0cc10e014b18e2,0x2440e07b03e25e1c,0x4b17e1c00fe25e42,0xe8b008e21dc10e01,0x8b1e255009b03e25,0x23e53e8b5e5ee21e,0xc7e21e2c7e21e52e,0xec00fe29e42441e2,0xc10e01ab1001e27e,0xc1e43e25e2b4e213,0x25e2b4e20e490e44,0xc995c0e47e2b00fe,0xe2b00fe21e2b1e26,0xe023e020e0ab1e07,0x4e04c04e5b0e04b0,0x5b5b2e07b2e01e5,0xb1e01e5b1e31e07c,0x8c101ab15e5b2e09,0xe21b1e507c03e201,0x55e0b7e21e51e0b1,0xbac1b9cbe0bee25e,0xb1e20e51e0b7e21,0x1e0b7e21e]) s33_cfg (s33_l_6) s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 9 = s33_d_7.length := rfl
def s33_d_8 : List (List Nat) := [[w192,w239,w269,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 9) (nx := s33_x_7) (decHints s33_P 31 [0x424543cac4226c8c,0x29b559c5c1ebb44b,0x7ebb57b521ebb2e]) s33_cfg (s33_l_7) s33_n_7 rfl (by decide +kernel)
def s33_x_8 := toC16 s33_d_8
theorem s33_n_8 : 1 = s33_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 9217320086483402696
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s34_B s32_B s32_L (by decide +kernel)
def s34_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s34_s_0
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,17,19,21,22,23,24,25,26,27,28,29,30],[0,1,2,4,5,15,16,18,20,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 (Nat.pow 2 10 - 1) 22 10 (Nat.pow 2 10) (mkRep 10 22) (Nat.pow 2 220 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7 : List (List Nat) := [[w192,w239,w269,w281,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x1efe0]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 1 = s34_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def stop_T : Nat := 9187145656306401224
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,9,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1229782938247303441,3,[3,4,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (11574427654092267680,6,[1,3,4,5],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (23925738098196565,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,2,4,5],true) := mkSlice (w := 9) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (187647121205930,6,[1,2,3,5],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (57421771435671756,5,[0,2,5],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (225176545447116,6,[0,2,3,5],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757170082422194176,6,[0,2,3,5],false) := mkSlice (w := 18) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435973836,5,[0,2,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (67555025218437360,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (264913582878960,6,[0,1,3,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17361376567555522560,6,[0,1,3,5],false) := mkSlice (w := 20) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17361641477096079360,3,[0,1,4],false) := mkSlice (w := 36) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,2,4],false) := mkSlice (w := 40) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (65535,7,[0,1,2,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (72340172838076673,3,[3,4,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (45036683478958240,3,[1,4,5],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (5519032976645,3,[1,3,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (176609055252640,4,[1,3,5],false) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (47851476185251840,3,[1,2,4],false) := mkSlice (w := 33) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (876173328588,5,[0,2,5],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (57420895262343168,5,[0,2,5],false) := mkSlice (w := 18) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (52428,5,[0,2,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3435921408,5,[0,2,3],false) := mkSlice (w := 18) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (67553994426286080,5,[0,1,5],false) := mkSlice (w := 20) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (263882790727680,3,[0,1,5],true) := mkSlice (w := 12) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (61680,4,[0,1,3],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (4042260480,5,[0,1,3],false) := mkSlice (w := 20) stop_B s18_B s18_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4,5],false),(12297829382473034410,7,[1,2,3,4,5],false),(17361641481138401520,9,[0,1,3,4,5],false),(71777214294589695,8,[0,1,2,4,5],false),(281470681808895,9,[0,1,2,3,5],false),(4294967295,8,[0,1,2,3,4],false),(1229782938247303441,3,[3,4,5],false),(11574427654092267680,6,[1,3,4,5],false),(23925738098196565,4,[1,2,4,5],false),(12249977906276641280,4,[1,2,4,5],true),(187647121205930,6,[1,2,3,5],false),(2863311530,5,[1,2,3,4],false),(57421771435671756,5,[0,2,5],false),(225176545447116,6,[0,2,3,5],false),(14757170082422194176,6,[0,2,3,5],false),(3435973836,5,[0,2,3],false),(67555025218437360,6,[0,1,4,5],false),(264913582878960,6,[0,1,3,5],false),(17361376567555522560,6,[0,1,3,5],false),(4042322160,6,[0,1,3,4],false),(17361641477096079360,3,[0,1,4],false),(16711935,4,[0,1,2,4],false),(18374966855136706560,4,[0,1,2,4],false),(65535,7,[0,1,2,3],false),(72340172838076673,3,[3,4,5],false),(45036683478958240,3,[1,4,5],false),(5519032976645,3,[1,3,5],false),(176609055252640,4,[1,3,5],false),(2694881440,4,[1,3,4],false),(47851476185251840,3,[1,2,4],false),(876173328588,5,[0,2,5],false),(57420895262343168,5,[0,2,5],false),(52428,5,[0,2,3],false),(3435921408,5,[0,2,3],false),(67553994426286080,5,[0,1,5],false),(263882790727680,3,[0,1,5],true),(61680,4,[0,1,3],false),(4042260480,5,[0,1,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
  · exact stop_s_33
  · exact stop_s_34
  · exact stop_s_35
  · exact stop_s_36
  · exact stop_s_37
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(33,[]),(31,[]),(6,[]),(7,[(1,1,3)]),(32,[(2,0,2)]),(1,[(1,0,3),(0,0,1)]),(33,[(0,0,1)]),(35,[]),(24,[]),(22,[]),(32,[(2,0,1)]),(11,[]),(29,[]),(0,[]),(31,[(0,0,1)]),(11,[(0,0,1),(1,0,3)]),(1,[(0,0,1)]),(1,[]),(27,[]),(33,[(1,0,2)]),(31,[(1,0,2)]),(23,[(2,0,3)]),(30,[(2,0,1)]),(30,[(2,0,2)]),(32,[(0,0,2)]),(10,[]),(10,[(0,0,1)]),(7,[(1,0,2)]),(21,[]),(10,[(1,2,3)]),(30,[(1,1,2)]),(32,[(1,0,1)]),(30,[]),(11,[(0,0,1)]),(32,[(2,1,2)]),(32,[(2,0,2),(2,1,3)]),(32,[(2,2,0)]),(32,[(0,0,1)]),(12,[(2,1,0)]),(28,[(2,2,0)]),(33,[(2,1,0)]),(0,[(1,2,4)]),(33,[(0,1,2)]),(15,[(2,1,0)]),(26,[]),(33,[(2,1,0),(1,2,3)]),(12,[(1,0,1)]),(3,[]),(23,[(2,0,3),(2,2,4)]),(32,[(2,2,1),(2,0,3)]),(2,[(0,0,1)]),(30,[(2,1,2)]),(12,[(2,1,2)]),(32,[(2,2,1)]),(2,[(1,2,4)]),(30,[(0,0,1)]),(5,[(1,1,4),(0,1,2),(1,3,6)]),(2,[(1,2,4),(0,0,5)]),(5,[(0,1,2),(1,3,5)]),(33,[(2,2,0),(2,1,3)]),(18,[]),(20,[]),(30,[(2,1,0),(1,2,3)]),(2,[(1,2,4),(0,1,5)]),(15,[(2,2,1)]),(12,[(2,1,0),(1,2,3)]),(2,[(1,1,3),(0,0,1)]),(5,[]),(25,[]),(2,[(1,1,3),(1,2,4)]),(30,[(2,2,0)]),(12,[(1,0,1),(0,0,1)]),(9,[]),(7,[]),(2,[(1,2,4),(2,0,5)]),(2,[(0,0,1),(1,4,5)]),(23,[(0,1,2)]),(2,[(1,2,4),(0,0,1)]),(31,[(2,1,0)]),(33,[(1,0,1),(0,0,1)]),(15,[(1,0,1),(0,0,1)]),(2,[(1,1,3)]),(30,[(1,0,1),(0,0,1)]),(33,[(2,0,1)]),(2,[(2,0,2),(1,4,5)]),(36,[]),(2,[(2,0,4)]),(2,[(1,0,4)]),(3,[(0,1,2),(2,5,0)]),(2,[(0,0,1),(1,2,5)]),(2,[(2,0,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(2,5,4)]),(2,[(0,0,1),(1,3,5)]),(4,[(1,3,4),(0,0,5)]),(34,[(1,0,2)]),(7,[(1,0,2),(1,1,3)]),(32,[(2,0,2),(1,1,3)]),(12,[(2,0,1),(1,2,3)]),(4,[(1,3,4)]),(8,[]),(12,[(2,2,1)]),(2,[(2,0,4),(1,2,5)]),(2,[(1,0,4),(0,1,5)]),(2,[(0,0,1),(1,4,5),(1,2,4)]),(30,[(2,0,1),(1,2,3)]),(2,[(1,1,3),(2,0,4)]),(30,[(2,2,1)]),(32,[(0,1,2),(1,1,2)]),(2,[(2,1,4)]),(5,[(0,0,3)]),(2,[(1,1,3),(2,0,2)]),(37,[(2,0,2)]),(10,[(0,0,1),(1,2,3)]),(15,[(2,0,2),(1,1,3)]),(2,[]),(2,[(2,1,0)]),(2,[(1,2,4),(2,1,5)]),(2,[(1,0,4),(0,0,1)]),(33,[(1,1,2)]),(2,[(2,0,2),(1,4,5),(1,2,4)]),(32,[(2,1,2),(2,0,3)]),(27,[(1,1,2)]),(3,[(0,1,2),(1,0,5)]),(30,[(0,1,2)]),(15,[(0,1,2),(1,1,2)]),(4,[(0,0,1)]),(2,[(2,2,4),(0,0,1)]),(31,[(2,1,2)]),(3,[(0,0,4)]),(2,[(1,2,4),(2,0,2)]),(11,[(1,0,3)]),(2,[(1,0,4),(2,5,2)]),(2,[(1,0,2),(0,0,1)]),(37,[(0,0,2)]),(33,[(2,0,2),(2,1,3)]),(15,[(2,1,2),(2,0,3)]),(13,[]),(3,[(2,0,4)]),(2,[(2,0,4),(0,0,1)]),(30,[(2,0,2),(2,1,3)]),(17,[(0,0,1)]),(4,[]),(2,[(1,1,2)]),(2,[(2,1,0),(1,2,5)]),(31,[(2,2,0)]),(31,[(2,0,1)]),(2,[(2,1,2)]),(2,[(0,0,1),(2,5,4)]),(2,[(2,0,4),(2,1,0)]),(2,[(2,0,4),(2,1,5)]),(14,[(1,2,3),(2,0,4)]),(7,[(2,1,3)]),(31,[(1,1,2)]),(12,[(2,2,0),(2,1,3)]),(2,[(2,0,2),(2,1,5)]),(33,[(2,1,2),(1,0,3)]),(2,[(1,2,4),(2,1,2)]),(2,[(1,0,2),(0,1,5)]),(23,[(0,1,2),(0,3,4)]),(17,[]),(15,[(1,1,2)]),(33,[(2,2,1),(1,0,3)]),(3,[(1,0,4)]),(2,[(2,0,1)]),(2,[(2,2,4),(1,1,3)]),(7,[(1,0,3),(1,1,3)]),(2,[(1,1,4),(1,2,4),(0,0,1)]),(2,[(1,1,3),(2,0,2),(1,4,6)]),(33,[(2,2,0),(1,1,3)]),(33,[(2,1,0),(2,2,3)]),(15,[(2,2,1),(2,0,3)]),(2,[(2,2,4)]),(2,[(1,0,1)]),(16,[]),(2,[(1,1,3),(1,2,4),(2,0,2)]),(2,[(1,0,2),(1,1,3),(1,2,4)]),(2,[(2,0,4),(1,2,5),(1,1,3)]),(15,[(2,1,0),(2,2,3)]),(2,[(1,1,4),(1,2,4)]),(2,[(2,1,4),(1,0,2)]),(2,[(2,1,2),(1,0,4)]),(2,[(2,1,0),(2,0,2)]),(2,[(2,1,0),(1,4,5)]),(2,[(1,2,4),(0,1,5),(1,1,4)]),(33,[(2,0,2)]),(16,[(1,1,3)]),(37,[(2,0,2),(2,1,3)]),(31,[(2,1,0),(1,2,3)]),(15,[(2,2,1),(1,0,3)]),(23,[(0,1,3)]),(10,[(0,0,1),(2,2,3)]),(33,[(2,1,2)]),(36,[(0,0,1)]),(4,[(0,1,2)]),(2,[(0,0,1),(2,5,2)]),(4,[(0,1,2),(2,0,5)]),(4,[(1,0,4),(0,0,1)]),(2,[(2,0,2),(0,0,1)]),(2,[(2,0,2),(1,4,5),(0,0,1)]),(10,[(1,0,3),(1,2,3)]),(33,[(2,2,0)]),(30,[(2,1,2),(2,0,3)]),(12,[(1,0,2),(0,0,2)]),(12,[(2,0,2),(1,1,3)]),(12,[(2,2,1),(2,0,3)]),(12,[(2,2,1),(1,0,3)]),(15,[(2,2,0),(1,1,3)]),(27,[(1,0,2)]),(2,[(1,1,4)]),(4,[(2,0,4)]),(3,[(1,1,3),(0,0,4)]),(2,[(1,2,4),(2,5,1),(0,1,2)]),(3,[(0,1,2),(0,0,4)]),(3,[(0,0,4),(1,0,4)]),(30,[(2,2,0),(2,1,3)]),(2,[(1,1,3),(2,0,1)]),(19,[(1,1,2)]),(3,[(1,1,3),(0,1,2),(0,0,4)]),(2,[(1,1,3),(2,0,2),(1,4,6),(1,2,4)]),(2,[(1,0,2),(2,5,4),(1,1,3),(1,2,4)]),(30,[(2,2,1),(2,0,3)]),(12,[(2,1,2),(1,0,3)]),(23,[(2,1,3)]),(3,[(2,4,0)]),(2,[(2,1,2),(1,3,5)]),(2,[(1,1,4),(0,0,1)]),(33,[(1,0,1)]),(3,[(2,4,0),(2,2,5)]),(4,[(0,0,1),(1,4,5),(1,3,4)]),(7,[(1,0,3)]),(7,[(1,0,1)]),(31,[(2,0,1),(1,2,3)]),(33,[(2,2,1),(2,0,3)]),(33,[(0,1,2),(1,1,2)]),(30,[(0,1,2),(1,1,2)]),(30,[(2,1,0),(2,2,3)]),(12,[(0,1,2),(1,1,2)]),(12,[(2,1,0),(2,2,3)]),(15,[(2,0,1),(1,2,3)]),(4,[(1,3,4),(0,0,1)]),(2,[(2,3,1)]),(19,[]),(2,[(1,1,2),(0,0,1)]),(33,[(2,2,1)]),(2,[(0,0,1),(2,3,1)]),(2,[(1,1,2),(2,5,4),(0,1,2)]),(30,[(2,0,2),(1,1,3)]),(2,[(2,0,1),(1,4,5),(2,1,0)]),(19,[(2,0,1)]),(2,[(2,2,4),(2,0,1),(1,4,6),(2,1,0)]),(30,[(2,2,1),(1,0,3)]),(33,[(2,1,2),(2,0,3)]),(31,[(2,0,2),(1,1,3)]),(2,[(1,2,4),(2,3,1)]),(23,[(0,1,2),(1,3,4)]),(2,[(1,2,4),(2,0,5),(0,0,1)]),(3,[(2,0,4),(2,2,5)]),(2,[(2,0,2),(1,2,4),(0,0,1)]),(2,[(1,2,4),(2,0,2),(2,1,6)]),(2,[(2,0,1),(2,3,1)]),(2,[(1,1,2),(0,1,4)]),(2,[(1,0,4),(2,5,2),(0,0,1)]),(2,[(2,0,2),(1,4,5),(2,1,0)]),(2,[(1,2,4),(2,5,1),(2,3,1)]),(2,[(1,1,4),(1,2,4),(2,3,1)]),(2,[(1,2,4),(2,5,1),(1,1,4),(2,3,1)]),(19,[(2,2,1),(2,0,4)]),(30,[(2,1,2),(1,0,3)]),(2,[(1,2,4),(0,1,5),(1,1,4),(2,3,1)]),(30,[(2,2,0),(1,1,3)]),(3,[(0,1,2),(0,0,4),(1,0,4)]),(30,[(2,0,1),(2,2,3)]),(2,[(2,0,2),(1,4,5),(1,2,4),(2,1,0)]),(2,[(2,0,2),(1,4,5),(1,2,4),(0,0,1)]),(32,[(2,2,0),(2,1,3)]),(15,[(2,1,2),(1,0,3)]),(12,[(2,2,0),(1,1,3)]),(3,[(1,1,3),(0,1,2),(0,0,4),(1,0,4)]),(12,[(2,0,1),(2,2,3)]),(4,[(2,3,4)]),(4,[(2,0,3)]),(2,[(2,2,4),(2,1,0)]),(2,[(1,1,4),(0,0,5)]),(4,[(2,1,2)]),(2,[(1,1,2),(0,0,5)]),(4,[(0,1,2),(1,4,5)]),(4,[(2,0,4),(0,1,2)]),(4,[(2,0,4),(1,3,5)]),(4,[(0,0,1),(1,4,5)]),(2,[(2,2,4),(2,3,1)]),(4,[(0,1,2),(1,4,5),(1,3,4)]),(33,[(0,0,2)]),(2,[(2,1,4),(2,3,1)]),(2,[(1,1,4),(2,3,1)]),(2,[(2,1,2),(2,3,1)]),(2,[(1,1,2),(2,3,1)]),(2,[(2,0,4),(2,3,1)]),(2,[(2,0,2),(2,3,1)]),(2,[(1,1,4),(0,1,4)]),(2,[(1,1,2),(0,1,2)]),(2,[(2,0,1),(0,0,1)]),(2,[(2,0,1),(2,1,0)]),(2,[(2,0,4),(1,2,5),(0,0,1)]),(2,[(1,0,2),(2,5,4),(0,0,1)]),(10,[(1,0,3)]),(2,[(2,0,1),(2,2,4),(2,3,1)]),(2,[(0,0,1),(2,2,4),(2,3,1)]),(2,[(2,0,1),(2,2,4),(0,0,1)]),(2,[(2,0,1),(2,2,4),(2,1,0)]),(2,[(1,2,4),(0,1,5),(2,3,1)]),(2,[(1,2,4),(0,0,5),(2,3,1)]),(2,[(2,0,1),(1,2,4),(2,3,1)]),(2,[(0,0,1),(1,2,4),(2,3,1)]),(33,[(2,0,2),(1,1,3)]),(2,[(2,0,1),(1,2,4),(0,0,1)]),(2,[(1,2,4),(1,2,4),(0,1,6)]),(2,[(1,1,2),(1,4,5),(0,1,2)]),(2,[(2,1,2),(1,4,5),(2,3,1)]),(2,[(1,1,2),(2,5,4),(2,3,1)]),(2,[(2,0,2),(1,4,5),(2,3,1)]),(2,[(2,0,1),(1,4,5),(2,3,1)]),(2,[(0,0,1),(1,4,5),(2,3,1)]),(2,[(2,0,1),(1,4,5),(0,0,1)]),(2,[(2,0,1),(1,2,5),(0,0,1)]),(2,[(2,0,1),(1,2,5),(2,1,0)]),(2,[(2,2,4),(2,0,1),(1,4,6),(2,3,1)]),(17,[(2,2,3),(2,1,0)]),(2,[(2,2,4),(2,0,1),(1,4,6),(0,0,1)]),(2,[(0,0,1),(1,4,5),(1,2,4),(2,3,1)]),(17,[(1,2,3),(2,1,0)]),(31,[(2,0,2),(2,1,3)]),(17,[(1,1,3),(2,1,0)]),(17,[(0,1,3)]),(17,[(0,1,2)]),(17,[(1,1,3),(1,2,3),(2,1,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,17,19,21,22,23,24,25,26,27,28,29,30,34,35,38,42,43,46,48,49,50,51,52,53,54,56,57,58,59,60,61,62],[0,1,2,4,5,15,16,18,20,31,32,33,36,37,39,40,41,44,45,47,55,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 336 336 (Nat.pow 2 22 - 1) 42 22 (Nat.pow 2 22) (mkRep 22 42) (Nat.pow 2 924 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,1,3,4,5,9,15,6,7,10,12,14,18,8,13],[20,11,16,28,23,22,30,33,26,19,39,34,24,21,35,17],[25,29,41,38,42,27,44,37,45,49,43,31,36,56,40,58],[52,32,350,336,51,66,50,359,375,351,46,47,337,342,382,374],[344,98,65,61,113,345,343,349,360,366,363,357,339,341,383,346],[352,355,376,371,380,530,397,411,53,55,358,377,340,367,354,114],[519,395,64,507,97,95,62,70,356,381,386,388,348,347,368,378],[373,372,518,531,533,486,407,421,467,508,108,88,96,362,125,379],[370,469,389,450,71,393,401,596,406,431,622,520,532,59,588,67],[387,338,364,365,136,481,623,416,439,608,396,529,400,403,404,517],[405,418,412,410,425,428,124,451,449,101,573,485,580,140,82,100],[83,107,353,361,369,385,442,446,470,477,553,564,461,511,591,390],[135,391,399,392,413,427,430,505,447,506,452,460,492,501,509,534],[535,539,121,79,63,471,482,514,582,586,422,438,463,445,464,465],[455,577,398,424,408,409,415,414,423,429,448,549,435,441,459,462],[574,491,521,563,581,105,611,677,57,137,60,478,479,554,556,583],[624,642,454,568,609,635,618,483,522,525,443]]
def stop_d_2 : List (List Nat) := [[w30,w150,w336]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w3,w139,w380,w387],[w3,w147,w350,w354],[w6,w145,w350,w354],[w8,w139,w380,w387],[w20,w139,w217,w362],[w20,w150,w350,w366],[w20,w207,w217,w362],[w27,w192,w217,w336],[w30,w150,w281,w343],[w30,w150,w350,w358],[w30,w151,w350,w387],[w30,w192,w217,w336],[w30,w192,w246,w350],[w46,w139,w380,w387],[w46,w147,w350,w354],[w52,w145,w350,w354],[w78,w139,w380,w387],[w78,w192,w217,w346],[w78,w194,w350,w380],[w97,w103,w192,w380],[w103,w109,w350,w354],[w103,w190,w350,w380],[w103,w192,w347,w380],[w103,w192,w350,w378],[w103,w206,w380,w387],[w105,w192,w350,w377],[w105,w192,w350,w380],[w139,w217,w358,w387],[w139,w281,w362,w380],[w140,w192,w380,w387],[w143,w151,w350,w387],[w144,w350,w380,w387],[w146,w350,w380,w387],[w149,w350,w354,w398],[w150,w281,w338,w354],[w150,w314,w336,w354],[w150,w344,w380,w387],[w150,w349,w380,w387],[w150,w350,w360,w387],[w150,w350,w381,w387],[w151,w350,w354,w392],[w151,w350,w359,w387],[w151,w350,w364,w387],[w151,w350,w364,w392],[w151,w350,w381,w387],[w152,w350,w358,w387],[w153,w350,w354,w387],[w192,w217,w346,w362],[w206,w217,w375,w387],[w206,w217,w380,w387],[w207,w217,w358,w387],[w208,w217,w350,w358],[w208,w219,w350,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 9 [0xdfbfb1c0df8d8dfb,0xfbfb8]) stop_cfg (stop_l_2) stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 53 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := [[w3,w103,w107,w350,w354],[w3,w103,w192,w350,w380],[w3,w139,w217,w354,w387],[w3,w147,w239,w319,w354],[w3,w150,w350,w354,w398],[w3,w150,w350,w380,w387],[w3,w152,w350,w354,w387],[w3,w207,w217,w354,w387],[w3,w208,w217,w350,w354],[w4,w103,w192,w350,w380],[w4,w151,w350,w354,w387],[w6,w145,w239,w319,w354],[w6,w150,w350,w354,w387],[w8,w139,w281,w354,w380],[w8,w150,w350,w380,w387],[w9,w192,w217,w350,w387],[w12,w139,w281,w380],[w14,w20,w192,w207,w217],[w20,w78,w139,w217,w354],[w20,w78,w192,w217,w339],[w20,w78,w207,w217,w354],[w20,w107,w217,w350,w362],[w20,w129,w150,w350,w354],[w20,w129,w217,w350,w354],[w20,w150,w217,w350,w362],[w20,w150,w239,w319,w366],[w20,w192,w217,w339,w362],[w21,w192,w217,w350,w387],[w23,w192,w217,w337,w354],[w23,w192,w217,w350,w387],[w23,w192,w217,w350,w392],[w25,w192,w217,w350,w387],[w27,w192,w217,w281,w343],[w27,w192,w239,w269,w336],[w28,w150,w217,w350,w387],[w28,w150,w281,w350,w380],[w28,w188,w217,w350,w387],[w29,w192,w207,w217,w281],[w30,w46,w150,w350,w354],[w30,w78,w192,w350,w387],[w30,w103,w192,w350,w387],[w30,w150,w192,w350,w387],[w30,w150,w239,w319,w358],[w30,w150,w281,w350,w374],[w30,w151,w239,w319,w387],[w30,w190,w217,w350,w354],[w30,w192,w214,w350,w387],[w30,w192,w214,w350,w398],[w30,w192,w217,w281,w343],[w30,w192,w217,w290,w354],[w30,w192,w217,w334,w387],[w30,w192,w217,w347,w354],[w30,w192,w217,w350,w358],[w30,w192,w217,w350,w359],[w30,w192,w239,w246,w319],[w46,w103,w107,w350,w354],[w46,w139,w217,w354,w387],[w46,w139,w281,w354,w380],[w46,w147,w239,w319,w354],[w46,w150,w350,w354,w398],[w46,w150,w350,w380,w387],[w46,w152,w350,w354,w387],[w46,w207,w217,w354,w387],[w46,w208,w217,w350,w354],[w48,w150,w281,w343,w354],[w48,w151,w350,w354,w387],[w49,w192,w217,w281,w354],[w52,w145,w239,w319,w354],[w52,w150,w350,w354,w387],[w60,w150,w314,w350,w354],[w77,w192,w350,w380,w387],[w78,w123,w350,w380,w387],[w78,w124,w350,w380,w387],[w78,w139,w217,w354,w387],[w78,w139,w281,w354,w380],[w78,w150,w350,w380,w387],[w78,w152,w350,w354,w387],[w78,w186,w350,w380,w387],[w78,w188,w350,w354,w398],[w78,w188,w350,w380,w387],[w78,w192,w350,w359,w387],[w78,w194,w239,w319,w380],[w78,w207,w217,w354,w387],[w78,w208,w217,w350,w354],[w79,w192,w350,w354,w398],[w79,w192,w350,w380,w387],[w80,w192,w350,w354,w387],[w90,w192,w215,w319,w387],[w91,w192,w243,w319,w387],[w94,w192,w350,w380,w387],[w96,w151,w217,w354,w387],[w97,w103,w192,w217,w354],[w97,w192,w214,w380,w387],[w97,w192,w217,w377,w387],[w97,w192,w217,w380,w387],[w99,w192,w217,w350,w387],[w100,w192,w214,w350,w387],[w101,w192,w236,w319,w387],[w103,w109,w239,w319,w354],[w103,w151,w350,w380,w387],[w103,w188,w192,w350,w380],[w103,w188,w254,w350,w354],[w103,w190,w217,w350,w354],[w103,w190,w239,w319,w380],[w103,w192,w210,w350,w354],[w103,w192,w214,w350,w380],[w103,w192,w215,w350,w354],[w103,w192,w217,w290,w354],[w103,w192,w217,w347,w354],[w103,w192,w235,w319,w380],[w103,w192,w239,w319,w378],[w103,w192,w281,w350,w364],[w103,w192,w294,w350,w354],[w103,w192,w350,w354,w392],[w103,w192,w350,w359,w387],[w103,w192,w350,w364,w387],[w103,w192,w350,w364,w392],[w103,w192,w350,w377,w380],[w103,w193,w281,w350,w354],[w103,w193,w350,w354,w387],[w103,w206,w217,w281,w354],[w103,w206,w217,w354,w387],[w103,w209,w350,w380,w387],[w104,w192,w350,w380,w387],[w105,w192,w214,w350,w354],[w105,w192,w217,w350,w354],[w105,w192,w239,w319,w377],[w105,w192,w239,w319,w380],[w105,w192,w281,w350,w354],[w105,w192,w350,w354,w387],[w105,w192,w350,w354,w398],[w107,w151,w350,w354,w387],[w107,w217,w281,w336,w354],[w107,w217,w350,w358,w387],[w107,w219,w350,w354,w387],[w109,w217,w350,w354,w387],[w110,w192,w204,w217,w354],[w110,w192,w217,w350,w392],[w119,w217,w281,w350,w355],[w121,w217,w281,w347,w354],[w121,w217,w347,w354,w387],[w124,w217,w350,w358,w387],[w124,w219,w281,w350,w354],[w124,w219,w350,w354,w387],[w125,w217,w281,w290,w354],[w126,w217,w281,w350,w354],[w126,w217,w350,w354,w387],[w127,w217,w281,w350,w354],[w128,w217,w281,w350,w354],[w129,w150,w350,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 53) (nx := stop_x_3) (decHints stop_P 127 [0x10f8df0fcd10fd2f,0xf30f8dddba0df10f,0x1f24f55f03ff2fe2,0x30f65f02f30ff1f0,0x11f111f75f65f40f,0xf1c0df77f12f0fb,0xc0df12f21ffb20f2,0xb7b0f1dc131f21f1,0xfa0f41f13fa0ffbf,0xfa0f150f34f41f50,0xf0c0ff0f7d13f23,0xf2fe2fc0fdd7d7dc,0xdfed40fed02f555f,0xf51f33f32f22fba0,0xe61f32f51f51f75,0xfcd01f01fd2fd2f1,0x2f71f00cdf1fcd61,0xdf7730f044f43f0,0x87fd0fba0dfd0fec,0xf43f97f24f87f24f,0xdcd2f03f55ff2f71,0x30f0e2f]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w129,w217,w350,w354,w387],[w137,w281,w314,w350,w354],[w139,w150,w192,w380,w387],[w139,w192,w217,w367,w387],[w139,w192,w217,w380,w387],[w139,w192,w281,w380,w387],[w139,w192,w380,w387],[w139,w217,w281,w288,w354],[w139,w217,w281,w354,w358],[w139,w217,w281,w354,w362],[w140,w192,w217,w354,w387],[w143,w151,w239,w319,w387],[w144,w239,w319,w380,w387],[w144,w281,w350,w354,w380],[w145,w192,w350,w380,w387],[w145,w254,w281,w350,w354],[w145,w254,w350,w354,w387],[w146,w217,w350,w354,w387],[w146,w239,w319,w380,w387],[w147,w192,w281,w350,w354],[w147,w192,w350,w354,w387],[w148,w192,w350,w354,w398],[w148,w192,w350,w380,w387],[w148,w254,w350,w354,w387],[w149,w239,w319,w354,w398],[w150,w192,w350,w359,w387],[w150,w217,w281,w336,w354],[w150,w217,w349,w354,w387],[w150,w217,w350,w358,w387],[w150,w219,w350,w354,w387],[w150,w221,w350,w354,w387],[w150,w222,w281,w350,w354],[w150,w239,w319,w360,w387],[w150,w239,w319,w381,w387],[w150,w254,w350,w367,w387],[w150,w254,w350,w380,w387],[w150,w281,w285,w350,w380],[w150,w281,w299,w350,w354],[w150,w281,w314,w343,w354],[w150,w281,w314,w350,w355],[w150,w281,w344,w354,w380],[w150,w281,w350,w354,w360],[w150,w281,w350,w354,w366],[w150,w281,w350,w354,w381],[w150,w281,w350,w362,w380],[w150,w288,w314,w350,w354],[w150,w308,w350,w380,w387],[w150,w314,w350,w354,w358],[w150,w350,w380,w386,w387],[w150,w350,w380,w387,w397],[w151,w192,w350,w380,w387],[w151,w217,w350,w368,w387],[w151,w217,w350,w380,w387],[w151,w219,w350,w354,w387],[w151,w239,w319,w354,w392],[w151,w239,w319,w359,w387],[w151,w239,w319,w364,w387],[w151,w239,w319,w364,w392],[w151,w239,w319,w381,w387],[w151,w254,w350,w354,w387],[w151,w281,w350,w354,w398],[w151,w281,w350,w380,w387],[w151,w314,w350,w354,w387],[w151,w350,w354,w387,w398],[w151,w350,w380,w387],[w152,w192,w350,w369,w387],[w152,w192,w350,w380,w387],[w152,w239,w319,w358,w387],[w153,w239,w319,w354,w387],[w159,w269,w350,w358,w387],[w169,w239,w350,w358,w387],[w176,w217,w281,w343,w354],[w180,w217,w347,w354,w387],[w181,w217,w350,w361,w388],[w181,w217,w350,w364,w392],[w186,w217,w281,w344,w354],[w188,w217,w281,w349,w354],[w188,w217,w349,w354,w387],[w188,w217,w350,w358,w387],[w188,w219,w350,w354,w387],[w190,w217,w347,w354,w387],[w190,w217,w350,w354,w398],[w190,w217,w350,w359,w387],[w190,w217,w350,w380,w387],[w192,w194,w217,w350,w380],[w192,w205,w217,w354,w387],[w192,w207,w217,w376,w387],[w192,w207,w217,w380,w387],[w192,w208,w217,w350,w380],[w192,w211,w350,w380,w387],[w192,w214,w350,w354,w392],[w192,w214,w350,w359,w387],[w192,w214,w350,w364,w387],[w192,w214,w350,w377,w398],[w192,w214,w350,w380,w398],[w192,w215,w350,w354,w392],[w192,w215,w350,w354,w398],[w192,w215,w350,w358,w387],[w192,w215,w350,w364,w392],[w192,w215,w350,w378,w387],[w192,w215,w350,w380,w387],[w192,w215,w350,w383,w387],[w192,w216,w350,w380,w387],[w192,w217,w281,w289,w354],[w192,w217,w281,w333,w355],[w192,w217,w281,w335,w354],[w192,w217,w281,w337,w354],[w192,w217,w281,w338,w354],[w192,w217,w281,w342,w354],[w192,w217,w281,w345,w354],[w192,w217,w290,w354,w398],[w192,w217,w290,w359,w387],[w192,w217,w290,w380,w387],[w192,w217,w290,w387,w390],[w192,w217,w294,w337,w354],[w192,w217,w294,w350,w391],[w192,w217,w300,w354,w387],[w192,w217,w314,w336,w354],[w192,w217,w336,w353,w354],[w192,w217,w336,w358,w387],[w192,w217,w344,w380,w387],[w192,w217,w345,w354,w387],[w192,w217,w347,w354,w398],[w192,w217,w347,w359,w387],[w192,w217,w347,w380,w387],[w192,w217,w347,w387,w390],[w192,w217,w348,w354,w387],[w192,w217,w349,w380,w387],[w192,w217,w349,w387,w396],[w192,w217,w350,w355,w387],[w192,w217,w350,w355,w389],[w192,w217,w350,w356,w387],[w192,w217,w350,w360,w387],[w192,w217,w350,w378,w387],[w192,w217,w350,w378,w392],[w192,w217,w350,w379,w387],[w192,w217,w350,w380,w392],[w192,w217,w350,w381,w387],[w192,w219,w350,w358,w387],[w192,w219,w350,w380,w387],[w192,w219,w350,w381,w387],[w192,w246,w281,w350,w380],[w192,w246,w314,w350,w354],[w192,w246,w350,w354,w398],[w192,w246,w350,w380,w387],[w192,w247,w350,w380,w387],[w193,w214,w350,w354,w387],[w193,w217,w347,w354,w387],[w193,w217,w350,w359,w387],[w193,w217,w350,w380,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 53) (nx := stop_x_3) (decHints stop_P 124 [0xc0ffb51f0efb51f,0x8dfb11ffbfbf41df,0xe0f85f12f75ff0f0,0xed0ba0df22ffb22f,0x7d33f33ffb65f30f,0xfb2b81f97f85f10f,0xdd40f0eddf0f53f7,0xf40f63ffb50f0efb,0xfb75f2bddfb21f54,0xfb63f22ffb81fa0f,0x1f91fec91f53f33f,0x41f91f44f43f02f7,0x91fba0dfba0df41f,0xe2f30fe2ffbfbe0f,0xbc0df5760f95fe2f,0x87ffb32f01fbc0df,0x60f54f60fcd3c24f,0x63f1b0f23f81f60f,0x40f60f153ff1f60f,0xba0df42f1ddcdcd1,0x13f13f42f91f]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w202,w207,w217,w281,w354],[w206,w217,w281,w354,w387],[w206,w217,w354,w387],[w207,w217,w281,w288,w354],[w207,w217,w281,w354,w358],[w207,w217,w281,w354,w362],[w208,w217,w239,w319,w358],[w208,w219,w239,w319,w354],[w209,w217,w350,w380,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 53) (nx := stop_x_3) (decHints stop_P 13 [0x77a7f7081dfec0df,0x3f55f20ff2fec0df,0xfba7f0]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 309 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w0,w192,w217,w350,w354,w387],[w1,w192,w217,w350,w354,w387],[w3,w103,w107,w239,w319,w354],[w3,w103,w192,w217,w350,w354],[w3,w103,w192,w239,w319,w380],[w3,w107,w217,w350,w354,w387],[w3,w124,w217,w281,w350,w354],[w3,w124,w217,w350,w354,w387],[w3,w150,w217,w350,w354,w387],[w3,w150,w239,w319,w354,w398],[w3,w150,w239,w319,w380,w387],[w3,w152,w239,w319,w354,w387],[w3,w159,w269,w350,w354,w387],[w3,w169,w239,w350,w354,w387],[w3,w188,w217,w350,w354,w387],[w3,w192,w215,w350,w354,w387],[w3,w192,w217,w350,w354,w398],[w3,w192,w217,w350,w358,w387],[w3,w192,w217,w350,w380,w387],[w3,w192,w219,w350,w354,w387],[w3,w208,w217,w239,w319,w354],[w4,w30,w192,w217,w350,w354],[w4,w78,w192,w350,w354,w387],[w4,w103,w192,w217,w350,w354],[w4,w103,w192,w239,w319,w380],[w4,w103,w192,w281,w350,w354],[w4,w103,w192,w350,w354,w387],[w4,w150,w192,w350,w354,w387],[w4,w151,w239,w319,w354,w387],[w4,w190,w217,w350,w354,w387],[w4,w192,w214,w350,w354,w387],[w4,w192,w217,w347,w354,w387],[w4,w192,w217,w350,w354,w398],[w4,w192,w217,w350,w359,w387],[w4,w192,w217,w350,w380,w387],[w4,w193,w217,w350,w354,w387],[w6,w150,w239,w319,w354,w387],[w6,w192,w217,w350,w354,w387],[w8,w123,w217,w281,w350,w354],[w8,w150,w239,w319,w380,w387],[w8,w150,w281,w350,w354,w380],[w8,w192,w217,w350,w380,w387],[w9,w192,w217,w239,w319,w387],[w9,w192,w217,w281,w350,w354],[w12,w123,w217,w281,w350,w380],[w12,w139,w217,w281,w354],[w12,w150,w281,w314,w350,w354],[w12,w150,w281,w350,w380],[w12,w207,w217,w281,w354],[w13,w192,w217,w350,w364],[w14,w192,w207,w217,w281,w354],[w14,w192,w217,w281,w350,w364],[w15,w94,w192,w281,w350,w354],[w15,w139,w192,w281,w354],[w15,w150,w281,w308,w350,w354],[w19,w150,w281,w350,w354],[w20,w78,w107,w217,w350,w354],[w20,w78,w150,w217,w350,w354],[w20,w78,w192,w217,w350,w362],[w20,w107,w217,w239,w319,w362],[w20,w129,w150,w239,w319,w354],[w20,w129,w217,w239,w319,w354],[w20,w139,w150,w192,w217,w354],[w20,w139,w192,w217,w354],[w20,w150,w217,w239,w319,w362],[w20,w150,w217,w254,w350,w354],[w20,w150,w254,w350,w354],[w20,w192,w207,w217,w354],[w20,w192,w217,w350,w362],[w20,w192,w217,w350,w364],[w21,w192,w217,w239,w319,w387],[w21,w192,w217,w281,w350,w354],[w22,w192,w217,w281,w290,w354],[w23,w192,w217,w231,w319,w354],[w23,w192,w217,w239,w319,w387],[w23,w192,w217,w239,w319,w392],[w23,w192,w217,w281,w350,w354],[w23,w192,w217,w294,w350,w354],[w23,w192,w217,w350,w354],[w25,w192,w217,w239,w319,w387],[w25,w192,w217,w281,w350,w354],[w27,w192,w239,w269,w281,w343],[w28,w150,w217,w239,w319,w387],[w28,w150,w217,w281,w350,w354],[w28,w150,w239,w281,w319,w380],[w28,w188,w217,w239,w319,w387],[w28,w188,w239,w269,w350,w387],[w28,w192,w217,w281,w350,w380],[w28,w192,w217,w350,w387],[w30,w46,w150,w239,w319,w354],[w30,w46,w192,w217,w350,w354],[w30,w48,w192,w217,w350,w354],[w30,w78,w192,w239,w319,w387],[w30,w78,w192,w281,w350,w354],[w30,w103,w192,w239,w319,w387],[w30,w150,w192,w239,w319,w387],[w30,w150,w192,w281,w350,w354],[w30,w150,w239,w281,w319,w374],[w30,w190,w217,w239,w319,w354],[w30,w192,w214,w239,w319,w387],[w30,w192,w214,w239,w319,w398],[w30,w192,w217,w235,w319,w354],[w30,w192,w217,w239,w319,w358],[w30,w192,w217,w239,w319,w359],[w30,w192,w217,w281,w334,w354],[w30,w192,w217,w281,w350,w374],[w30,w192,w217,w281,w350,w380],[w30,w192,w217,w281,w350,w398],[w30,w192,w217,w314,w350,w387],[w30,w192,w217,w350,w387],[w30,w192,w217,w350,w387,w398],[w39,w192,w239,w267,w387],[w41,w119,w217,w281,w350,w354],[w41,w150,w281,w314,w350,w354],[w41,w192,w217,w350,w354,w387],[w42,w192,w217,w281,w350,w354],[w43,w192,w217,w350,w354,w387],[w46,w103,w107,w239,w319,w354],[w46,w103,w192,w217,w350,w354],[w46,w107,w217,w350,w354,w387],[w46,w119,w217,w314,w350,w354],[w46,w124,w217,w350,w354,w387],[w46,w139,w217,w281,w354],[w46,w150,w217,w350,w354,w387],[w46,w150,w239,w319,w354,w398],[w46,w150,w239,w319,w380,w387],[w46,w150,w281,w350,w354,w380],[w46,w150,w314,w350,w354],[w46,w152,w239,w319,w354,w387],[w46,w159,w269,w350,w354,w387],[w46,w169,w239,w350,w354,w387],[w46,w188,w217,w350,w354,w387],[w46,w192,w217,w281,w336,w354],[w46,w192,w217,w350,w354,w398],[w46,w192,w217,w350,w358,w387],[w46,w192,w217,w350,w380,w387],[w46,w207,w217,w281,w354],[w46,w208,w217,w239,w319,w354],[w47,w192,w207,w217,w281,w354],[w47,w192,w217,w294,w350,w354],[w48,w78,w192,w350,w354,w387],[w48,w102,w192,w281,w350,w354],[w48,w103,w192,w217,w350,w354],[w48,w103,w192,w350,w354,w387],[w48,w150,w192,w350,w354,w387],[w48,w150,w281,w350,w354,w374],[w48,w151,w239,w319,w354,w387],[w48,w192,w214,w350,w354,w387],[w48,w192,w217,w281,w343,w354],[w48,w192,w217,w290,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 309) (nx := stop_x_4) (decHints stop_P 543 [0x2df3c95f762df42f,0xd11f2b1df962df46,0x10fc7f10f8d7b7f8,0xd50fb0f64fd7fa9f,0x7f1cfb9f00cfa5f8,0x9f302dfba0df20fe,0x12f11f12f21f65fc,0xff7f2cf21f52fec,0x120f3cf20fb22df2,0x9f4cf42f08f532df,0x414cf5cf08f12f7d,0xb62dfb5fe9f172df,0x5cf3c532df10f21f,0xfe2f150f6cf382df,0xfc5f7f9f74f55f34,0x1afa0fcb1df0af18,0x7cf3afa0f2afd5f,0x8f7741f84f5af4af,0x2df741fd12df2cf2,0x1872df732df8cf63,0x632df972df34f6af,0xf34f732dfe5f9cf1,0x6af8cfa72df34fe5,0xdf9c932dfacf19cf,0x872df95fa0f9c262,0x73f2cfa72df972df,0x13fbcf42f713f23f,0x7dc0f5a1f17d1ccf,0xb0fbfb00ed2ed7d7,0x11701e851f80800f,0x7051f80e0800dcf,0x2e70f77005007077,0xe70ffb70f70f0e7,0xbfb082e070f77f50,0xe700700fb51e80f,0x1d2f01fcd77002b0,0xdf61f1d0f32fd0f7,0xf1cdf1f87f01f841,0xe8741df82e1bfb32,0xfaf0df1efb32ffb0,0x7f1f72e94ffbcdd0,0xcfc2e8c4e050dffb,0xf77f710e7d2f77f,0xf60f60f01fd0f3e6,0xaa550df24faa641d,0xfcfbfcfc2e72e70f,0x85f11dcf0f1f0f0e,0xf052df101e0fdcdc,0x5fdce0f852df8c85,0xdcfbdcdc77dce0f7,0xf22f38f1122f110e,0x4f81f2b754f3cb33,0xd781f063f63f81f5,0x63f9b9b754f0e17e,0x40f03f740f43f997,0x1fdddd48f74fa7f1,0x2f44f40f502f71f9,0xfae0df30fe2f44f0,0x74f03f43f31fae0d,0x81df44f0f2f5d5d,0x5d0e21550df550df,0x5ddd02f5d5df2f1e,0xbb5d5d71f30f995d,0xb0b1e58f71f31fbb,0xd1df4e1df58f58f0,0x11762dfecf583f2a,0x1df11962dfa52df0,0x4f68f58b1df68fa8,0x1fe7f068f78f7af6,0xe0ee1df1b0e01b0b,0x402df21b88f0a4f0,0x81df62ff5f88fc9f,0x4f06f0f5f52f62fa,0x93f1b2e062ff5fa,0xff7f40f62f1b08c0,0xb1f3cfb1fb22dfb1,0xf5fb5f262f508f1,0xe0082df50e0c72df,0x5f5078f6cf8c7af0,0x8f72b4f84ffcfbbc,0xaf1b4fd12df16f52,0xdf116fd42df534f6,0xcc4f0c552]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w48,w192,w217,w350,w354,w398],[w48,w192,w217,w350,w359,w387],[w48,w192,w217,w350,w380,w387],[w52,w150,w239,w319,w354,w387],[w52,w150,w281,w350,w354],[w52,w192,w217,w350,w354,w387],[w56,w192,w217,w281,w343,w354],[w57,w192,w217,w281,w350,w354],[w58,w192,w217,w281,w350,w354],[w60,w150,w217,w281,w350,w354],[w60,w150,w239,w314,w319,w354],[w60,w192,w217,w314,w350,w354],[w61,w78,w192,w281,w350,w354],[w61,w150,w192,w281,w350,w354],[w61,w192,w217,w314,w350,w354],[w61,w192,w217,w350,w354,w398],[w61,w192,w217,w350,w380,w387],[w70,w103,w192,w217,w319,w354],[w74,w91,w192,w269,w319,w387],[w77,w192,w217,w350,w354,w387],[w77,w192,w239,w319,w380,w387],[w78,w96,w150,w281,w350,w354],[w78,w107,w217,w350,w354,w387],[w78,w119,w281,w314,w350,w354],[w78,w123,w239,w319,w380,w387],[w78,w123,w281,w350,w354,w380],[w78,w124,w217,w350,w354,w387],[w78,w124,w239,w319,w380,w387],[w78,w139,w217,w281,w350,w354],[w78,w139,w217,w281,w354],[w78,w141,w217,w281,w350,w354],[w78,w150,w217,w350,w354,w387],[w78,w150,w239,w319,w380,w387],[w78,w150,w281,w314,w350,w354],[w78,w150,w281,w350,w354,w380],[w78,w152,w239,w319,w354,w387],[w78,w176,w281,w314,w350,w354],[w78,w186,w239,w319,w380,w387],[w78,w186,w281,w350,w354,w380],[w78,w188,w217,w350,w354,w387],[w78,w188,w239,w319,w354,w398],[w78,w188,w239,w319,w380,w387],[w78,w192,w217,w281,w339,w354],[w78,w192,w217,w350,w380,w387],[w78,w192,w239,w319,w359,w387],[w78,w192,w281,w286,w350,w354],[w78,w192,w281,w350,w354,w359],[w78,w192,w281,w350,w354,w398],[w78,w192,w281,w350,w362,w380],[w78,w192,w281,w350,w380,w387],[w78,w192,w288,w314,w350,w354],[w78,w192,w314,w350,w354,w387],[w78,w192,w350,w354,w387,w398],[w78,w192,w350,w380,w387],[w78,w207,w217,w281,w350,w354],[w78,w207,w217,w281,w354],[w78,w208,w217,w239,w319,w354],[w79,w192,w217,w350,w354,w387],[w79,w192,w239,w319,w354,w398],[w79,w192,w239,w319,w380,w387],[w80,w192,w239,w319,w354,w387],[w83,w91,w192,w269,w319,w387],[w90,w192,w236,w269,w319,w387],[w93,w192,w217,w281,w350,w354],[w94,w150,w217,w281,w350,w354],[w94,w192,w217,w350,w354,w387],[w94,w192,w239,w319,w380,w387],[w94,w192,w281,w350,w354,w380],[w97,w192,w214,w217,w354,w387],[w97,w192,w217,w281,w354],[w97,w192,w217,w354,w387],[w98,w192,w217,w281,w354],[w99,w192,w217,w239,w319,w387],[w99,w192,w217,w281,w350,w354],[w100,w192,w214,w239,w319,w387],[w102,w150,w217,w281,w350,w354],[w102,w192,w281,w314,w350,w354],[w103,w107,w192,w281,w350,w354],[w103,w107,w192,w350,w354,w387],[w103,w151,w217,w281,w350,w354],[w103,w151,w217,w350,w354,w387],[w103,w151,w239,w319,w380,w387],[w103,w188,w192,w217,w350,w354],[w103,w188,w192,w239,w319,w380],[w103,w188,w239,w254,w319,w354],[w103,w190,w217,w239,w319,w354],[w103,w192,w210,w239,w319,w354],[w103,w192,w214,w217,w350,w354],[w103,w192,w214,w239,w319,w380],[w103,w192,w215,w239,w319,w354],[w103,w192,w217,w235,w319,w354],[w103,w192,w217,w350,w380,w387],[w103,w192,w239,w267,w319,w354],[w103,w192,w239,w281,w319,w364],[w103,w192,w239,w294,w319,w354],[w103,w192,w239,w319,w354,w392],[w103,w192,w239,w319,w359,w387],[w103,w192,w239,w319,w364,w387],[w103,w192,w239,w319,w364,w392],[w103,w192,w239,w319,w377,w380],[w103,w192,w254,w281,w350,w354],[w103,w192,w254,w350,w354,w387],[w103,w192,w281,w350,w354,w398],[w103,w192,w281,w350,w380,w387],[w103,w192,w314,w350,w354,w387],[w103,w192,w350,w354,w387,w398],[w103,w192,w350,w380,w387],[w103,w193,w239,w281,w319,w354],[w103,w193,w239,w319,w354,w387],[w103,w209,w217,w281,w350,w354],[w103,w209,w217,w350,w354,w387],[w103,w209,w239,w319,w380,w387],[w104,w192,w217,w350,w354,w387],[w104,w192,w239,w319,w380,w387],[w105,w192,w214,w239,w319,w354],[w105,w192,w217,w239,w319,w354],[w105,w192,w239,w281,w319,w354],[w105,w192,w239,w319,w354,w387],[w105,w192,w239,w319,w354,w398],[w106,w192,w217,w281,w354],[w107,w151,w239,w319,w354,w387],[w107,w192,w214,w350,w354,w387],[w107,w192,w217,w350,w380,w387],[w107,w217,w239,w319,w358,w387],[w107,w217,w281,w288,w350,w354],[w107,w217,w281,w350,w354,w358],[w107,w217,w281,w350,w354,w362],[w107,w219,w239,w319,w354,w387],[w108,w192,w217,w350,w354,w387],[w109,w217,w239,w319,w354,w387],[w110,w162,w192,w217,w319,w354],[w110,w192,w217,w239,w319,w392],[w110,w192,w217,w350,w354],[w114,w192,w217,w319,w354,w387],[w118,w192,w217,w281,w290,w354],[w119,w217,w239,w281,w319,w355],[w123,w192,w217,w350,w380,w387],[w124,w192,w217,w350,w380,w387],[w124,w217,w239,w319,w358,w387],[w124,w219,w239,w281,w319,w354],[w124,w219,w239,w319,w354,w387],[w124,w239,w269,w350,w358,w387],[w126,w217,w239,w281,w319,w354],[w126,w217,w239,w319,w354,w387],[w126,w239,w269,w281,w350,w354],[w126,w239,w269,w350,w354,w387],[w127,w217,w239,w281,w319,w354],[w128,w217,w239,w281,w319,w354],[w129,w150,w239,w319,w354,w387],[w129,w150,w281,w350,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 309) (nx := stop_x_4) (decHints stop_P 397 [0xc652df1552df1c4f,0xf050e036f26f73f9,0xf36f2b1e0f02df94,0xf2b46f036f1bcf94,0xf80f11556f056f56,0xbd4fecd4fba0df8a,0xdf3a1df66fa3f0e2,0xb3f1a1df2f1df7e1,0x76f7f1dfb3f3f1df,0x4e2b19af8f1df9af,0x86f0fe1df0de1df,0xaaf712b2b132faaf,0x6f5a1f583fc1fc1f,0x95f98f98f76fc1f8,0xc0dfbafcafcafbaf,0xf5c5fc5fc1f61f51,0x72df283f0372dfa1,0xfddcaf7572dfdd04,0xaa672dfd4f1ea8c1,0x80df9afbafb3f98f,0x2df0f72df0e500ed,0x3c3a1dfd2f66f018,0xc3f4a1df4a1dfc3f,0xfed22b2b22daff9f,0xf9ceaf196f196f96,0x9119c9c3e09a6fa8,0xb6fb6fa8f99cb8f9,0x12b11e4f11771e0,0x8f20e2b10b1dfe4f,0x3fe8f68fd8ffaf0c,0xc222df58dd6fc6fd,0xf1bfdc0dfec0bf7e,0x1df4b1df5b1df71b,0xfd5f5b1df2b1df4b,0x8f34f18b1dfc7f0a,0xc7f2bf80f2bfe6fa,0xa12df482df2afb7f,0xe6fa0f2bfa01df21,0xd6fc12dffaf0d8f0,0xc6fe12df84fd12df,0xf005c1dff8ff12df,0x22df5b1df42f122d,0xf01422df0322df12,0x4f71f34f34f0bf71,0xdf812df1bfac1dfd,0x72f9c2bf1e72f622,0x2f72f10f4b1df72f,0x2cf7cf0a0f5c1df7,0xdf7ec8c1df705af,0xdfecac1df9c1dfec,0xf3bf3bfed1197ac1,0xaf3af18f1af09f4b,0xc91e02d1dfef1df4,0x3cd3fc12dfe12df8,0xf8f6f8042df242df,0xf6cf211dffb5bff4,0xf64f082dff72df64,0xdffb01f182df4d1d,0xbbb32df95fd7f382,0xdf0edca9f2b1df71,0x79d1df8d1df8c9d1,0xbab10e8cfb1edc2e,0xa32dff4f81ad1dfa,0x9af822df772dfb3f,0x1cf2cf0cf0e7ff7f,0x9fa5fe7f3cfb22df,0xf4e1dfccfb9fa5fb,0x12df500b02df0007,0xf1f07f2b000]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w129,w217,w239,w319,w354,w387],[w129,w217,w281,w350,w354],[w135,w150,w217,w281,w350,w354],[w136,w150,w192,w281,w350,w354],[w137,w239,w281,w314,w319,w354],[w139,w150,w192,w217,w354,w387],[w139,w150,w192,w281,w314,w354],[w139,w150,w192,w281,w354,w380],[w139,w181,w217,w281,w354],[w139,w192,w217,w281,w301,w354],[w139,w192,w217,w281,w314,w354],[w139,w192,w217,w281,w354,w367],[w139,w192,w217,w281,w354,w380],[w139,w192,w217,w281,w354,w387],[w139,w192,w217,w354,w387],[w139,w192,w281,w354,w380],[w142,w150,w217,w281,w350,w354],[w144,w239,w281,w319,w354,w380],[w145,w192,w217,w281,w350,w354],[w145,w192,w217,w350,w354,w387],[w145,w192,w239,w319,w380,w387],[w145,w239,w254,w281,w319,w354],[w145,w239,w254,w319,w354,w387],[w146,w217,w239,w319,w354,w387],[w147,w192,w239,w281,w319,w354],[w147,w192,w239,w319,w354,w387],[w148,w192,w217,w350,w354,w387],[w148,w192,w239,w319,w354,w398],[w148,w192,w239,w319,w380,w387],[w148,w239,w254,w319,w354,w387],[w150,w192,w217,w350,w367,w387],[w150,w192,w217,w350,w380,w387],[w150,w192,w239,w319,w359,w387],[w150,w192,w281,w286,w350,w354],[w150,w192,w281,w350,w354,w359],[w150,w192,w281,w350,w354,w398],[w150,w192,w281,w350,w380,w387],[w150,w192,w314,w350,w354,w387],[w150,w192,w350,w354,w387,w398],[w150,w192,w350,w380,w387],[w150,w217,w239,w319,w358,w387],[w150,w217,w245,w281,w350,w354],[w150,w217,w254,w350,w354,w387],[w150,w217,w281,w285,w350,w354],[w150,w217,w281,w288,w350,w354],[w150,w217,w281,w343,w354],[w150,w217,w281,w350,w354,w358],[w150,w217,w281,w350,w354,w362],[w150,w217,w308,w350,w354,w387],[w150,w217,w350,w354,w387,w397],[w150,w219,w239,w319,w354,w387],[w150,w220,w281,w350,w354],[w150,w221,w239,w319,w354,w387],[w150,w221,w281,w350,w354],[w150,w222,w239,w281,w319,w354],[w150,w239,w254,w319,w367,w387],[w150,w239,w254,w319,w380,w387],[w150,w239,w281,w285,w319,w380],[w150,w239,w281,w299,w319,w354],[w150,w239,w281,w314,w319,w355],[w150,w239,w281,w319,w354,w360],[w150,w239,w281,w319,w354,w366],[w150,w239,w281,w319,w354,w381],[w150,w239,w281,w319,w362,w380],[w150,w239,w288,w314,w319,w354],[w150,w239,w308,w319,w380,w387],[w150,w239,w314,w319,w354,w358],[w150,w239,w319,w380,w386,w387],[w150,w239,w319,w380,w387,w397],[w150,w251,w281,w350,w354],[w150,w254,w281,w301,w350,w354],[w150,w254,w281,w314,w350,w354],[w150,w254,w281,w350,w354,w367],[w150,w254,w281,w350,w354,w380],[w150,w254,w281,w350,w354,w387],[w150,w254,w350,w354,w387],[w150,w281,w308,w350,w354,w380],[w150,w281,w314,w318,w350,w354],[w150,w281,w314,w350,w354,w374],[w150,w281,w350,w354,w380,w386],[w151,w192,w217,w350,w354,w387],[w151,w192,w239,w319,w380,w387],[w151,w217,w239,w319,w368,w387],[w151,w217,w239,w319,w380,w387],[w151,w217,w281,w350,w354],[w151,w217,w281,w350,w354,w387],[w151,w217,w350,w354,w387],[w151,w219,w239,w319,w354,w387],[w151,w239,w254,w319,w354,w387],[w151,w239,w281,w319,w354,w398],[w151,w239,w281,w319,w380,w387],[w151,w239,w314,w319,w354,w387],[w151,w239,w319,w354,w387,w398],[w151,w239,w319,w380,w387],[w152,w159,w192,w350,w354,w387],[w152,w192,w217,w350,w354,w387],[w152,w192,w239,w319,w369,w387],[w152,w192,w239,w319,w380,w387],[w152,w192,w281,w350,w354,w387],[w152,w192,w350,w354,w387],[w154,w192,w239,w319,w370,w387],[w154,w192,w239,w319,w371,w387],[w159,w239,w269,w319,w358,w387],[w163,w192,w217,w319,w354,w387],[w169,w239,w319,w358,w387],[w175,w192,w217,w350,w354,w387],[w176,w192,w217,w350,w354,w387],[w176,w217,w281,w318,w350,w354],[w176,w217,w281,w350,w354,w374],[w181,w207,w217,w281,w354],[w181,w217,w245,w281,w354],[w181,w217,w281,w350,w361],[w181,w217,w281,w350,w364],[w181,w217,w287,w350,w354],[w181,w217,w294,w350,w354],[w186,w192,w217,w350,w380,w387],[w186,w217,w281,w308,w350,w354],[w186,w217,w281,w350,w354,w386],[w188,w192,w217,w350,w354,w398],[w188,w192,w217,w350,w380,w387],[w188,w217,w239,w319,w358,w387],[w188,w217,w254,w350,w354,w387],[w188,w217,w281,w350,w354,w397],[w188,w217,w308,w350,w354,w387],[w188,w217,w350,w354,w387,w397],[w188,w219,w239,w319,w354,w387],[w188,w239,w269,w281,w349,w354],[w188,w239,w269,w349,w354,w387],[w188,w239,w269,w350,w358,w387],[w190,w192,w217,w350,w354,w387],[w190,w217,w235,w319,w354,w387],[w190,w217,w239,w319,w354,w398],[w190,w217,w239,w319,w359,w387],[w190,w217,w239,w319,w380,w387],[w190,w217,w281,w350,w354],[w190,w217,w281,w350,w354,w387],[w190,w217,w350,w354,w387],[w191,w192,w217,w350,w354,w387],[w192,w194,w217,w239,w319,w380],[w192,w207,w217,w281,w310,w354],[w192,w207,w217,w281,w314,w354],[w192,w207,w217,w281,w354,w376],[w192,w207,w217,w281,w354,w380],[w192,w207,w217,w281,w354,w387],[w192,w207,w217,w354,w387],[w192,w208,w217,w239,w319,w380],[w192,w208,w217,w281,w350,w354],[w192,w208,w217,w350,w354],[w192,w208,w217,w350,w354,w387],[w192,w210,w217,w350,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 309) (nx := stop_x_4) (decHints stop_P 603 [0xbcda3f2b050e0a3f,0xfaaf17e1df0552b2,0xb008e1dffbfb9e1d,0xb008e1df2b0086f2,0x881b1b2e2b2e80e2,0x2b001b01e81b1b,0x6ffb9e1df80080fb,0x88ffbae1df002b08,0xe8a41df1b6bf0fb,0xba70dfaaf0ea70df,0x19ffbae1df65ffbf,0xd0df8c41df1b0efb,0x1f80e0d0dfa4f0e0,0xfb19ffb6bfc0ffb5,0xf1df3f1df0e2b00e,0xf277ba0df29f1002,0x4f1dfec4f1df6f1d,0xf6f1df2cf26f29f0,0x81df7f1df8f1df23,0x20f1dfe8f11fc8fa,0xe3f82f82fe3f39f1,0x1df805f19e1df39f,0x505028fc1f7bf7ae,0x5f06bf562fc8f28f,0x8f82f02f0700f5f1,0xe1dfac1f02f712fe,0x84f1dfe3f7719f88,0x11df21f59f7d49f8,0xba3f0e2b1c9f52f1,0xde1dfdcf7fb77bff,0xfc02df111e2b583f,0xfee1df1e82b1e516,0xdf002dfc9f06f093,0xb1c0dfd0f5a1ffe1,0xf7f1dffb54f15f7f,0xdf52f54f102df759,0xe7007050df0e0302,0xe94f0e0402df52f2,0x46f94f402df006f2,0xcfb02dfdcf7bf05f,0x7f012df73ff02dfe,0x15f83fa1f52f06f8,0xdf49f2f1df43f93f,0x94f2b2b0e059f8f1,0x503e050df5094f,0x7bf50fb05f050fb5,0x7f94f0736f729f0,0x50df05f050dffb7,0x71e050df6f1df39f,0x81f15ffb1e94f13f,0xdf544f56f07e1df5,0x2df49f3f1dffbc02,0x3f122df15b42f0e0,0x22df812df812dfd,0xdfec0e9e0df912df,0xec00edc0df0e0a12,0xf322dfb4f422df2e,0xd3f69fdc0df0222d,0xaa1dfec912dfecec,0xec622dfeca12dfec,0xc0df0eec41f0bfec,0xdf122df69f022dfd,0x91f422df322df222,0x1f1df022df91f0bf,0xffbecec622dfecec,0xf76f71bbfb77a90d,0x7822df722df7822d,0xdf76f7a90df07b1f,0x25f722dfa70dfa70,0xf7f1ea90df20f72e,0xcf440dff7f1b22df,0xd22df4e1df50b993,0x52e05efc8c8c0550,0xdf0e2b0e03eaabab,0x1c0df1c0df60ff22,0x770f032df0e2b0e0,0x1efe0df0e2b0e07,0x598f881edc0e2b0e,0x3fcaf82f132dfccf,0xf08f4b1dfbafd4fe,0x1dfa5f5b1dfa9f39,0x8bfb9f63f232df61,0x2df532df63f611df,0xfbc0df8bfbc0df23,0xf8cf732dfcf0df08,0x90e095f0932dfd5,0xf95fac0df95f95f0,0x32df95f932df9995,0xdfac0df0e95f0af7,0x5053f770a32df1a1,0xf7f6f050c32df500,0xe766f77fc8c077a,0x77f6f7c32df17b0f,0xdf0e778f775bf8c,0xb0df3a1df750f7ee,0xdfee0dfee0df3e2,0xe2b0df5bfa70dfa7,0xdf9ee0df2750f770,0x8b1df71b62]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w192,w211,w217,w350,w354,w387],[w192,w211,w239,w319,w380,w387],[w192,w211,w281,w350,w354,w380],[w192,w213,w281,w314,w350,w354],[w192,w214,w217,w350,w354,w398],[w192,w214,w217,w350,w377,w387],[w192,w214,w217,w350,w380,w387],[w192,w214,w239,w319,w354,w392],[w192,w214,w239,w319,w359,w387],[w192,w214,w239,w319,w364,w387],[w192,w214,w239,w319,w377,w398],[w192,w214,w239,w319,w380,w398],[w192,w214,w254,w350,w354,w387],[w192,w214,w281,w350,w354,w398],[w192,w214,w281,w350,w380],[w192,w214,w281,w350,w380,w387],[w192,w214,w314,w350,w354],[w192,w214,w314,w350,w354,w387],[w192,w214,w350,w354,w387,w398],[w192,w214,w350,w354,w398],[w192,w214,w350,w380,w387],[w192,w215,w217,w350,w354,w387],[w192,w215,w236,w319,w385,w387],[w192,w215,w236,w350,w354,w387],[w192,w215,w239,w319,w354,w392],[w192,w215,w239,w319,w354,w398],[w192,w215,w239,w319,w358,w387],[w192,w215,w239,w319,w364,w392],[w192,w215,w239,w319,w378,w387],[w192,w215,w239,w319,w380,w387],[w192,w215,w239,w319,w383,w387],[w192,w215,w267,w350,w354,w387],[w192,w215,w281,w350,w354],[w192,w215,w281,w350,w354,w387],[w192,w215,w350,w354,w387],[w192,w216,w217,w350,w354,w387],[w192,w216,w239,w319,w380,w387],[w192,w217,w219,w350,w354,w387],[w192,w217,w221,w350,w354,w387],[w192,w217,w222,w281,w350,w354],[w192,w217,w230,w319,w358,w387],[w192,w217,w235,w319,w354,w398],[w192,w217,w235,w319,w359,w387],[w192,w217,w235,w319,w380,w387],[w192,w217,w237,w319,w354,w387],[w192,w217,w238,w319,w380,w387],[w192,w217,w238,w319,w384,w387],[w192,w217,w239,w319,w355,w387],[w192,w217,w239,w319,w355,w389],[w192,w217,w239,w319,w356,w387],[w192,w217,w239,w319,w360,w387],[w192,w217,w239,w319,w378,w387],[w192,w217,w239,w319,w378,w392],[w192,w217,w239,w319,w379,w387],[w192,w217,w239,w319,w380,w392],[w192,w217,w239,w319,w381,w387],[w192,w217,w239,w331,w364,w392],[w192,w217,w239,w350,w364,w392],[w192,w217,w246,w281,w350,w354],[w192,w217,w246,w350,w354,w387],[w192,w217,w247,w350,w354,w387],[w192,w217,w252,w350,w354,w387],[w192,w217,w253,w350,w354,w387],[w192,w217,w254,w350,w380,w387],[w192,w217,w281,w282,w350,w354],[w192,w217,w281,w283,w350,w354],[w192,w217,w281,w285,w350,w380],[w192,w217,w281,w286,w340,w354],[w192,w217,w281,w286,w350,w380],[w192,w217,w281,w290,w309,w354],[w192,w217,w281,w290,w354,w359],[w192,w217,w281,w290,w354,w374],[w192,w217,w281,w290,w354,w380],[w192,w217,w281,w290,w354,w390],[w192,w217,w281,w291,w350,w354],[w192,w217,w281,w292,w350,w354],[w192,w217,w281,w297,w350,w354],[w192,w217,w281,w300,w354],[w192,w217,w281,w304,w350,w354],[w192,w217,w281,w305,w350,w354],[w192,w217,w281,w306,w350,w354],[w192,w217,w281,w307,w350,w354],[w192,w217,w281,w311,w350,w354],[w192,w217,w281,w312,w350,w354],[w192,w217,w281,w313,w350,w354],[w192,w217,w281,w314,w334,w354],[w192,w217,w281,w314,w340,w354],[w192,w217,w281,w314,w343,w354],[w192,w217,w281,w314,w350,w355],[w192,w217,w281,w314,w350,w364],[w192,w217,w281,w336,w354],[w192,w217,w281,w336,w354,w358],[w192,w217,w281,w339,w354,w362],[w192,w217,w281,w340,w380],[w192,w217,w281,w341,w354],[w192,w217,w281,w343,w353,w354],[w192,w217,w281,w344,w354,w380],[w192,w217,w281,w347,w354],[w192,w217,w281,w347,w354,w387],[w192,w217,w281,w349,w354,w387],[w192,w217,w281,w350,w354,w355],[w192,w217,w281,w350,w354,w356],[w192,w217,w281,w350,w354,w360],[w192,w217,w281,w350,w354,w363],[w192,w217,w281,w350,w354,w372],[w192,w217,w281,w350,w354,w373],[w192,w217,w281,w350,w354,w378],[w192,w217,w281,w350,w354,w379],[w192,w217,w281,w350,w354,w381],[w192,w217,w281,w350,w354,w389],[w192,w217,w281,w350,w354,w392],[w192,w217,w281,w350,w354,w394],[w192,w217,w281,w350,w355],[w192,w217,w281,w350,w362,w380],[w192,w217,w281,w350,w364,w380],[w192,w217,w281,w350,w364,w387],[w192,w217,w281,w350,w364,w392],[w192,w217,w281,w350,w367,w387],[w192,w217,w281,w350,w378],[w192,w217,w288,w314,w350,w354],[w192,w217,w288,w350,w354,w387],[w192,w217,w290,w314,w354],[w192,w217,w290,w354,w387],[w192,w217,w293,w294,w350,w354],[w192,w217,w294,w314,w350,w354],[w192,w217,w294,w350,w354,w380],[w192,w217,w294,w350,w354,w387],[w192,w217,w294,w350,w354,w392],[w192,w217,w298,w350,w354,w380],[w192,w217,w301,w350,w354,w387],[w192,w217,w308,w350,w380,w387],[w192,w217,w312,w350,w354],[w192,w217,w314,w350,w354,w358],[w192,w217,w314,w350,w354,w359],[w192,w217,w314,w350,w380,w387],[w192,w217,w347,w354,w387],[w192,w217,w349,w354,w387],[w192,w217,w350,w354,w359,w398],[w192,w217,w350,w354,w387,w389],[w192,w217,w350,w354,w387,w392],[w192,w217,w350,w354,w387,w394],[w192,w217,w350,w354,w392],[w192,w217,w350,w358,w387],[w192,w217,w350,w359,w387],[w192,w217,w350,w364,w387],[w192,w217,w350,w364,w392],[w192,w217,w350,w367,w387],[w192,w217,w350,w377,w380,w387],[w192,w217,w350,w380,w386,w387],[w192,w217,w350,w380,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 309) (nx := stop_x_4) (decHints stop_P 523 [0xb90ef32df1d62df9,0xf1eaf34f17f918fb,0xdf0cb8f342df9ce6,0xaf042df2bf17fd01,0xaf342df4bf242df6,0xdf3aff9f39f17f1,0xc09c009c9c0e0de,0xd0b6f0e0de0df17f,0x4f30f34f34f00905,0xf82f30fde0df4af3,0x42df9934f34f4a1d,0xe34f2d1df09f34f3,0x6f9c9cc3fe3f31f0,0x72f2bf0c0b1df9ca,0x71b62df9de0df17f,0x1b1dfb7fd9f3ce9f,0xbf3cb42df9daf58f,0xdfb41df3c4cfd9f9,0xfbe9f942dfc7f842,0x3c0090e03c0b42df,0x942df993c3c27f3c,0x927f0e3cb7f9bf3c,0x2df35f35f1d62df,0x5f42f172dfecd7f3,0xb5f42f2402df42fb,0x2af990df0e5b246f,0x62df11762df5b0e1,0x3f962df8e0dfabf8,0x7fb62dfc7f11bcf7,0x2ff4fd62dfc62dfc,0xdf5dcdcfb711b5f5,0xf7711df1372df472,0xdf711df572df672d,0x2dfdcffba7bf7772,0x291dfd42df2c4f55,0xf0e1df02c4f652df,0x1e41df1d42df752d,0x1ba52df1e01b005,0xd22dfc02df27f27f,0xad1df0ecf081df77,0xbb52df4d1df002df,0x2df0e4c52df2b2b5,0xe800e124f44d5,0x2dfe02df33f77188,0xe0bd1df0e52df513,0xf5b5232df5d0c0c3,0x1d41df60f60f762d,0xf1bcff02df1962df,0xf60f01fb60f1152d,0xb62df3c3c60f252d,0xb5f206fd62df770f,0x60f352df60f012b,0x862df9060f0e070f,0xdfa1f60fe42df60f,0x2d8f0f4f550df550,0x70f0e02270fd8f02,0xfc62df3c070f0e0,0x7fc4f221f0f183f7,0xfcfc4f0c652df11a,0x7952df20c0c752df,0xfaf07085ffaf0f4f,0x2df15f122ff4fe0f,0x27f070e01ed96ff3,0x2df703f93f770090,0xfe22df2120174fb5,0xe5f0c262df11cd1d,0xdf5d0c0cbbfcb1df,0x2df9778bf7eb7102,0x174f5b77662df756,0xf60f95ff52df95f,0x5f70f3cd6f042dff,0x7f4f99dcdc7722f8,0xc9fe0f0edcd6f9bf,0xb5f99e7f08f4464f,0x5f28f3e4d52dfe4f,0x184f6af1199bbbbc,0xdfa70dffcfc771e,0x7211c6f242df11a7,0xfa70df7032df7727,0xf8f842df7f4fa70d,0x22e8941df881e70f,0x9fbbbb5c1df9c9c2,0xbf35f59fae52dfa4,0xedd62df1562df3]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w192,w217,w350,w380,w387,w398],[w192,w218,w236,w319,w354,w387],[w192,w219,w239,w319,w358,w387],[w192,w219,w239,w319,w380,w387],[w192,w219,w239,w319,w381,w387],[w192,w219,w281,w350,w354],[w192,w219,w281,w350,w354,w387],[w192,w219,w350,w354,w387],[w192,w234,w243,w319,w385,w387],[w192,w236,w267,w350,w354,w387],[w192,w236,w269,w350,w358,w387],[w192,w236,w269,w350,w383,w387],[w192,w239,w243,w319,w382,w387],[w192,w239,w246,w281,w319,w380],[w192,w239,w246,w314,w319,w354],[w192,w239,w246,w319,w354,w398],[w192,w239,w246,w319,w380,w387],[w192,w239,w247,w319,w380,w387],[w192,w239,w267,w350,w358,w387],[w192,w239,w269,w336,w353,w354],[w192,w239,w269,w336,w358,w387],[w192,w239,w269,w349,w387,w396],[w192,w247,w281,w350,w354,w387],[w192,w247,w350,w354,w387],[w193,w214,w239,w319,w354,w387],[w193,w217,w235,w319,w354,w387],[w193,w217,w239,w319,w359,w387],[w193,w217,w239,w319,w380,w387],[w193,w217,w281,w350,w354,w387],[w193,w217,w350,w354,w387],[w209,w217,w239,w319,w380,w387],[w209,w217,w281,w350,w354,w387],[w209,w217,w350,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 309) (nx := stop_x_4) (decHints stop_P 99 [0xf680dfbbbb72f17f,0xcdf0df92f5cf680d,0x272df022df172dfe,0xdf0e0df0dfdf0df,0xdf0cf042f42f0ecc,0xf42f42fd7f69fcc0,0x2df42f42f1cf532d,0xf58fcc0df1e42f27,0x2dfb42df44cf3c8a,0xf572df48f472df37,0xc4cf772df672df48,0xf1d52df97fc52df3,0xdffc0df511df662d,0x1df1efc0df0e7fc0,0x72dfc90df872df51,0xf77ed0df7cf0acfa,0xf7acf99411df411d,0xdf1eed0df5af872d,0xdf7ec0dfd72df482,0x70edb0dfe72dfdb0,0x82dfa70dfa70df0e,0xec0df1edb0df4]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 633 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w192,w217,w239,w319,w354,w387],[w1,w192,w217,w239,w319,w354,w387],[w3,w39,w192,w239,w269,w387],[w3,w103,w192,w217,w239,w319,w354],[w3,w107,w217,w239,w319,w354,w387],[w3,w124,w217,w239,w281,w319,w354],[w3,w124,w217,w239,w319,w354,w387],[w3,w124,w239,w269,w281,w350,w354],[w3,w124,w239,w269,w350,w354,w387],[w3,w150,w217,w239,w319,w354,w387],[w3,w159,w239,w269,w319,w354,w387],[w3,w169,w239,w281,w319,w354],[w3,w169,w239,w319,w354,w387],[w3,w188,w217,w239,w319,w354,w387],[w3,w188,w239,w269,w350,w354,w387],[w3,w192,w215,w239,w319,w354,w387],[w3,w192,w217,w239,w319,w354,w398],[w3,w192,w217,w239,w319,w358,w387],[w3,w192,w217,w239,w319,w380,w387],[w3,w192,w217,w281,w350,w354],[w3,w192,w217,w281,w350,w354,w387],[w3,w192,w217,w350,w354,w387],[w3,w192,w219,w239,w319,w354,w387],[w3,w192,w236,w269,w350,w354,w387],[w3,w192,w239,w267,w350,w354,w387],[w3,w192,w239,w269,w350,w358,w387],[w4,w30,w192,w217,w239,w319,w354],[w4,w78,w192,w239,w319,w354,w387],[w4,w103,w192,w217,w239,w319,w354],[w4,w103,w192,w239,w281,w319,w354],[w4,w103,w192,w239,w319,w354,w387],[w4,w150,w192,w239,w319,w354,w387],[w4,w190,w217,w239,w319,w354,w387],[w4,w192,w214,w239,w319,w354,w387],[w4,w192,w217,w235,w319,w354,w387],[w4,w192,w217,w239,w319,w354,w398],[w4,w192,w217,w239,w319,w359,w387],[w4,w192,w217,w239,w319,w380,w387],[w4,w192,w217,w281,w350,w354],[w4,w192,w217,w281,w350,w354,w387],[w4,w192,w217,w350,w354,w387],[w4,w193,w217,w239,w319,w354,w387],[w6,w192,w217,w239,w319,w354,w387],[w7,w134,w192,w239,w269,w319,w354],[w8,w123,w217,w239,w281,w319,w354],[w8,w150,w239,w281,w319,w354,w380],[w8,w192,w217,w239,w319,w380,w387],[w8,w192,w217,w281,w350,w354],[w8,w192,w217,w281,w350,w354,w380],[w9,w192,w217,w239,w281,w319,w354],[w10,w192,w217,w281,w350,w354],[w12,w107,w217,w281,w350,w354],[w12,w123,w217,w239,w281,w319,w380],[w12,w150,w217,w281,w350,w354],[w12,w150,w239,w281,w314,w319,w354],[w12,w150,w239,w281,w319,w380],[w12,w192,w217,w281,w314,w350,w354],[w12,w192,w217,w281,w350,w380],[w13,w192,w217,w239,w319,w364],[w15,w78,w192,w281,w350,w354],[w15,w94,w192,w239,w281,w319,w354],[w15,w150,w192,w281,w350,w354],[w15,w150,w239,w281,w308,w319,w354],[w15,w192,w217,w281,w286,w350,w354],[w15,w192,w217,w281,w308,w350,w354],[w15,w192,w217,w281,w314,w350,w354],[w15,w192,w217,w281,w340,w354],[w15,w192,w217,w281,w350,w380],[w19,w150,w239,w281,w319,w354],[w19,w192,w217,w281,w350,w354],[w20,w78,w107,w217,w239,w319,w354],[w20,w78,w150,w217,w239,w319,w354],[w20,w78,w192,w217,w239,w319,w362],[w20,w78,w192,w217,w350,w354],[w20,w107,w192,w217,w350,w354],[w20,w150,w192,w217,w350,w354],[w20,w150,w217,w239,w254,w319,w354],[w20,w150,w239,w254,w319,w354],[w20,w192,w217,w239,w319,w362],[w20,w192,w217,w239,w319,w364],[w20,w192,w217,w254,w350,w354],[w21,w192,w217,w239,w281,w319,w354],[w23,w192,w217,w239,w281,w319,w354],[w23,w192,w217,w239,w294,w319,w354],[w23,w192,w217,w239,w319,w354],[w24,w192,w239,w269,w319,w387],[w25,w192,w217,w239,w281,w319,w354],[w26,w192,w239,w269,w319,w387],[w28,w150,w217,w239,w281,w319,w354],[w28,w158,w239,w269,w319,w387],[w28,w188,w239,w269,w319,w387],[w28,w192,w217,w239,w281,w319,w380],[w28,w192,w217,w239,w319,w387],[w28,w192,w217,w281,w350,w354],[w28,w192,w234,w239,w269,w319,w387],[w28,w192,w239,w269,w350,w387],[w30,w46,w192,w217,w239,w319,w354],[w30,w48,w192,w217,w239,w319,w354],[w30,w78,w192,w239,w281,w319,w354],[w30,w150,w192,w239,w281,w319,w354],[w30,w192,w217,w239,w281,w319,w374],[w30,w192,w217,w239,w281,w319,w380],[w30,w192,w217,w239,w281,w319,w398],[w30,w192,w217,w239,w314,w319,w387],[w30,w192,w217,w239,w319,w387],[w30,w192,w217,w239,w319,w387,w398],[w30,w192,w217,w281,w314,w350,w354],[w30,w192,w217,w281,w350,w354],[w39,w192,w239,w269,w358,w387],[w41,w119,w217,w239,w281,w319,w354],[w41,w150,w239,w281,w314,w319,w354],[w41,w192,w217,w239,w319,w354,w387],[w41,w192,w217,w281,w314,w350,w354],[w41,w192,w217,w281,w350,w354],[w42,w192,w217,w239,w281,w319,w354],[w43,w192,w217,w239,w319,w354,w387],[w43,w192,w217,w281,w350,w354],[w46,w103,w192,w217,w239,w319,w354],[w46,w107,w217,w239,w319,w354,w387],[w46,w107,w217,w281,w350,w354],[w46,w119,w217,w239,w314,w319,w354],[w46,w124,w217,w239,w319,w354,w387],[w46,w124,w239,w269,w350,w354,w387],[w46,w150,w217,w239,w319,w354,w387],[w46,w150,w217,w281,w350,w354],[w46,w150,w239,w281,w319,w354,w380],[w46,w150,w239,w314,w319,w354],[w46,w159,w239,w269,w319,w354,w387],[w46,w169,w239,w319,w354,w387],[w46,w188,w217,w239,w319,w354,w387],[w46,w188,w239,w269,w350,w354,w387],[w46,w192,w217,w239,w319,w354,w398],[w46,w192,w217,w239,w319,w358,w387],[w46,w192,w217,w239,w319,w380,w387],[w46,w192,w217,w281,w350,w354,w358],[w46,w192,w217,w281,w350,w354,w380],[w46,w192,w217,w314,w350,w354],[w46,w192,w217,w350,w354,w387],[w46,w192,w239,w269,w281,w336,w354],[w46,w192,w239,w269,w350,w358,w387],[w48,w78,w192,w239,w319,w354,w387],[w48,w78,w192,w281,w350,w354],[w48,w102,w192,w239,w281,w319,w354],[w48,w103,w192,w217,w239,w319,w354],[w48,w103,w192,w239,w319,w354,w387],[w48,w150,w192,w239,w319,w354,w387],[w48,w150,w192,w281,w350,w354],[w48,w150,w239,w281,w319,w354,w374],[w48,w192,w214,w239,w319,w354,w387],[w48,w192,w217,w239,w319,w354,w398]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 633) (nx := stop_x_5) (decHints stop_P 1387 [0xf3c79f8d143df92f,0xc110f343df41e33d,0xdf790df110e0b0e2,0x90df99d8f992e070,0xf790df0b0b1e93e7,0x12f65f3f32df790d,0x9cf562df762df11f,0xdf21f65fd2f001df,0x72df20f0172df472,0xfb0f23f5cf272df5,0x772df20f3b3b672d,0xecb0fc0f13f372df,0xf41f34a2dfea2df,0xb13f23f2e2df50fa,0xb6b6b3b3b003e0b6,0x323f0b0b4e2df1e0,0xf18b8b996b0b9c0f,0xf2df17d4f2df9f2d,0x3dfedc23df92f7dc,0xdf4f2df51fa0f3b2,0xdf477f1c23dfaa3,0x43dff23dfba3df79,0x32f12f41f543df9,0x233df0e0da3df2e,0x40e042e0402e9b,0xb5b7333dfea3df44,0x1f10f1c7d9b20f05,0xfed8dfa3df733df6,0x477f1e4433df723d,0xd4421f50f770a3df,0xf51f432f99b0f777,0xdf3c9f2df9b0e411,0xb3dfbb0df161faa3,0xf1b3df3ced2b3df1,0xf4cf2dfedab3df42,0xfa2fab3dfa2f2b3d,0xb1dff3f2b1df1477,0xa1f3222df01fd5f5,0x2dfb32df952dff1f,0x52dfa52dfcdd0f04,0xf252dfb52df87f01,0xfc92df3324f75fd9,0x79fcf0dfef2df3f0,0x3df85fff2df003df,0xdfe0ff3fa13df10c,0xc0c0df1ef2df1c3,0xf0c0dfb33dfc33df,0xff3fb33dff3fff2d,0x13df003df2c3df33,0xfbbbb990dfc33dfa,0xdf9c103df3c3df97,0x54fd0fbbbb9cd33,0x2d0e0203df00550e,0xc0e0bb0373df0c0,0xf4c3df0c0c0090e0,0xbbbb473df2d303d,0xc3df781f10f5d87f,0xf403dfdf2df85f75,0x7f993df0c22f9ce0,0xf0f2d33f1a3df0c9,0xf0c54f990c0cf1f,0xf5d0e0c24fcd33fe,0x90df1c3df0c3df79,0x92f381f2c3df90fc,0x72df353f63f443df,0xdd71f3bb2df140f8,0x253df2e002fddcb,0xf70ea0a0e0a01ea2,0x202f40f071f7383d,0x20353df2e043f44f,0x800800e80073df80,0xffc1e01e70071e08,0x7002b01100fc081d,0xfa2df1e010191f07,0xf801e58007a2df00,0x1f8080030f1008e2,0xb2df1130fcb01e83,0xe08831f80cb5e05,0x453df3e05030f707,0x1f005483df0e0100,0xf0e1091f0e010e03,0xb0dffbfb0ecb4eb2,0xb2fb2fa7f0eb2fc,0x4ea0e0a0a0083f1e,0x92df0551e010103f,0x874f80e080800d,0x20048f32e80048f1,0x3df550653df553df,0xb6f0203f048ffb06,0x5d0553df4e0863df,0x112e0f63df101e,0xdf100653df1e00e1,0xe1010e00e1f63,0xb68fdb2e00e300cb,0xe0d2076e0cbcbdbd,0xb00e50e068f05501,0x431df62fb1f77002,0x4f531df16fcb188f,0xfa6eaba81df116fa,0x6faa81df2ea778a4,0xdfaa88f77a4f1ea3,0xe8cbcf78c22ea231,0x6f77126f8c781e76,0xb1efc88f0e710e75,0x77aa4f88e1b0e8cf,0xdfb4f71e878f87af,0x8331df1e87a4f291,0xb4f37f89fb1ffb2e,0xfcbf5ffbfb34e37f,0xf37f291df0e37f89,0x2f16f5eabfcbcb37,0xf0dfaf0dfabfabf6,0xdfaa36f0ea8e0dfa,0xb4eb2f8e0dfaa9f0,0x6f0eb2f3dfbfb2ec,0xb4f774efdb2fb2f5,0xfb7a0d0d1e7291df,0x10101d4fb3f18e0d,0x8f2bdc0dc86f76f4,0xfb0dfdcaafdcc1f9,0xdfdcfbfb0ecbc1f,0xe5bdcdccafdcdcfb,0xbbafc5f411014e43,0xf4a1df3cb4e9b3ee,0xe6b0e9b2266f3a1d,0x8b1e9b8b0e47f330,0xdf09f9f3c3f1e30b,0x2e1cb43fcbdaf4a1,0xeb0e3c3f9b9b366f,0x12219b9b8af0e9b,0x553e9b77117744f7,0x1e2b9b9b0e53a1df,0xb9b0e78af79b7daf,0xb3e19beb347f47f5,0xb9bcd0dfcd0df9b9,0x8afcd0df9b6cf9f9,0xcb1e9bcd0dfcd0df,0xf0df1aa1df96f0af,0x6f3a6feafa8fd5f6,0xf0e4f0b1df1b1df9,0xfcf1b7f002bf1b1d,0xdf1e9d22cb1df22,0xe4f0e9d1e080df9d,0xf1bf9d080df99a6f,0xdf9d9d2af9d9db8,0x2c7fb8f4b1df0e99,0xcb1dfa8f763df210,0xe2d122005502dfcf,0xf5d8b1df4e5d01f1,0xaf0b1dfbbfcf550d,0xd2bf5d5daa1df5de,0xb7f5df31dfa8f5d2,0xd0e2d2af2d0e5d2d,0x63e440df5b5b1e45,0x72df663ea2f3e5b6,0x3cb2df2fafd62df9,0x4f1143dfd6f7b2df,0xda63dffd983dffd8,0x12eab2e0faf0d6f2,0x1100283df673df0,0x6f01ab84fab0ab0e,0xf44343df41301dfc,0x1f53df1b01b2e0f8,0xf1b0e01b010773df,0xf5c1df3c32df1bf8,0xf9d1df201df9cf7c,0xbf0e8c2e05af5c1d,0xe08d1df8c0223e0b,0xcf8c1df08c5af2b2,0xaf372df9c1df3af5,0xb2df29c1df2d1df4,0x3bf09f18f34a2df0,0x1b0e01b2df1e0202,0xdf1b023e0aa2df0e,0x1b01b1b1af1b0ac1,0xfab2df01b3bf04bf,0xeb2df1e009f18f4b,0x1b1af1b0e004f1e0,0x3af2e2df96f09f1b,0xb4e2df0b0b6b4af,0x6b0b92d1df33af3e,0x1d3f4f2df18b8b99,0xf64f09f3d3fcf2df,0x7a9f18f943df22d7,0xe024d1df25d7f100,0x4bfe53df0e73df0,0xe83df6e0264fa9f5,0xe01af0e0693df225,0xf64f200e208c1df2,0x4f833dff8f22aa1d,0xdf4d7f11e2113df8,0xaf3bf1e4771e40a3,0xf999c1df55d3f445,0x1df20e47cf64f4a9,0xe0cd1dfa1f2d7f4d,0x2eab1e015fab0ab2,0xd0dfbbe7fabcd1df,0xf321cfb9fd9f0cf4,0x51e02020e1dfc92d,0x3e0e92df1b01b005,0xb0e1df0a5f2e1b02,0xcff3fa13df1a5f31,0xa3f1d31dfc]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w48,w192,w217,w239,w319,w359,w387],[w48,w192,w217,w239,w319,w380,w387],[w48,w192,w217,w281,w290,w354],[w48,w192,w217,w281,w350,w354,w359],[w48,w192,w217,w281,w350,w354,w374],[w48,w192,w217,w281,w350,w354,w380],[w48,w192,w217,w314,w350,w354],[w48,w192,w217,w350,w354,w387],[w52,w150,w239,w281,w319,w354],[w52,w192,w217,w239,w319,w354,w387],[w52,w192,w217,w281,w350,w354],[w54,w134,w192,w239,w269,w319,w354],[w56,w192,w239,w269,w281,w343,w354],[w57,w192,w217,w239,w281,w319,w354],[w58,w192,w217,w239,w281,w319,w354],[w60,w150,w217,w239,w281,w319,w354],[w60,w158,w239,w269,w302,w319,w354],[w60,w192,w217,w239,w314,w319,w354],[w60,w192,w217,w281,w350,w354],[w61,w78,w192,w239,w281,w319,w354],[w61,w150,w192,w239,w281,w319,w354],[w61,w192,w217,w239,w314,w319,w354],[w61,w192,w217,w239,w319,w354,w398],[w61,w192,w217,w239,w319,w380,w387],[w61,w192,w217,w281,w350,w354],[w61,w192,w217,w281,w350,w354,w380],[w67,w192,w236,w239,w319,w354,w387],[w69,w192,w239,w281,w319,w354],[w69,w192,w239,w319,w354,w387],[w70,w192,w214,w217,w319,w354,w387],[w74,w117,w239,w269,w319,w354,w387],[w74,w192,w234,w269,w319,w385,w387],[w74,w192,w239,w269,w319,w382,w387],[w76,w181,w217,w281,w350,w354],[w77,w192,w217,w239,w319,w354,w387],[w78,w96,w192,w217,w281,w350,w354],[w78,w96,w192,w281,w350,w354],[w78,w107,w217,w239,w319,w354,w387],[w78,w107,w217,w281,w350,w354],[w78,w111,w217,w281,w350,w354],[w78,w119,w239,w281,w314,w319,w354],[w78,w122,w217,w281,w350,w354],[w78,w123,w239,w281,w319,w354,w380],[w78,w124,w217,w239,w319,w354,w387],[w78,w150,w217,w239,w319,w354,w387],[w78,w150,w217,w281,w350,w354],[w78,w150,w239,w281,w314,w319,w354],[w78,w150,w239,w281,w319,w354,w380],[w78,w158,w217,w281,w350,w354],[w78,w176,w239,w281,w314,w319,w354],[w78,w181,w217,w281,w350,w354],[w78,w186,w239,w281,w319,w354,w380],[w78,w188,w217,w239,w319,w354,w387],[w78,w192,w217,w239,w319,w380,w387],[w78,w192,w217,w245,w281,w350,w354],[w78,w192,w217,w281,w288,w350,w354],[w78,w192,w217,w281,w314,w350,w354],[w78,w192,w217,w281,w350,w354,w362],[w78,w192,w217,w281,w350,w354,w380],[w78,w192,w217,w281,w350,w354,w387],[w78,w192,w217,w350,w354,w387],[w78,w192,w239,w281,w286,w319,w354],[w78,w192,w239,w281,w319,w354,w359],[w78,w192,w239,w281,w319,w354,w398],[w78,w192,w239,w281,w319,w362,w380],[w78,w192,w239,w281,w319,w380,w387],[w78,w192,w239,w288,w314,w319,w354],[w78,w192,w239,w314,w319,w354,w387],[w78,w192,w239,w319,w354,w387,w398],[w78,w192,w239,w319,w380,w387],[w78,w192,w281,w314,w350,w354],[w78,w192,w281,w350,w354,w380],[w79,w192,w217,w239,w319,w354,w387],[w82,w192,w239,w269,w319,w354,w387],[w83,w192,w239,w269,w319,w382,w387],[w91,w192,w234,w269,w319,w387],[w93,w192,w217,w239,w281,w319,w354],[w94,w150,w217,w239,w281,w319,w354],[w94,w192,w217,w239,w319,w354,w387],[w94,w192,w217,w281,w350,w354],[w94,w192,w239,w281,w319,w354,w380],[w96,w122,w217,w281,w354],[w96,w150,w192,w217,w281,w350,w354],[w96,w150,w192,w281,w350,w354],[w96,w181,w192,w217,w281,w354],[w96,w181,w217,w281,w354],[w99,w192,w217,w239,w281,w319,w354],[w102,w150,w217,w239,w281,w319,w354],[w102,w192,w217,w281,w350,w354],[w102,w192,w239,w281,w314,w319,w354],[w103,w107,w192,w239,w281,w319,w354],[w103,w107,w192,w239,w319,w354,w387],[w103,w151,w217,w239,w281,w319,w354],[w103,w151,w217,w239,w319,w354,w387],[w103,w188,w192,w217,w239,w319,w354],[w103,w192,w214,w217,w239,w319,w354],[w103,w192,w217,w239,w319,w380,w387],[w103,w192,w217,w281,w350,w354],[w103,w192,w217,w281,w350,w354,w387],[w103,w192,w217,w350,w354,w387],[w103,w192,w239,w254,w281,w319,w354],[w103,w192,w239,w254,w319,w354,w387],[w103,w192,w239,w281,w319,w354,w398],[w103,w192,w239,w281,w319,w380,w387],[w103,w192,w239,w314,w319,w354,w387],[w103,w192,w239,w319,w354,w387,w398],[w103,w192,w239,w319,w380,w387],[w103,w209,w217,w239,w281,w319,w354],[w103,w209,w217,w239,w319,w354,w387],[w104,w192,w217,w239,w319,w354,w387],[w107,w181,w217,w281,w350,w354],[w107,w192,w214,w239,w319,w354,w387],[w107,w192,w217,w239,w319,w380,w387],[w107,w192,w217,w281,w314,w350,w354],[w107,w192,w217,w281,w350,w354,w380],[w107,w192,w217,w281,w350,w354,w387],[w107,w192,w217,w350,w354,w387],[w107,w217,w239,w281,w288,w319,w354],[w107,w217,w239,w281,w319,w354,w358],[w107,w217,w239,w281,w319,w354,w362],[w108,w192,w217,w239,w319,w354,w387],[w110,w192,w217,w239,w319,w354],[w111,w239,w269,w319,w358,w387],[w119,w192,w217,w281,w314,w350,w354],[w122,w150,w217,w281,w350,w354],[w122,w181,w217,w281,w354],[w122,w217,w245,w281,w350,w354],[w123,w192,w217,w239,w319,w380,w387],[w123,w192,w217,w281,w350,w354,w380],[w124,w192,w217,w239,w319,w380,w387],[w124,w192,w217,w281,w350,w354,w387],[w124,w192,w217,w350,w354,w387],[w124,w239,w269,w319,w358,w387],[w126,w239,w269,w281,w319,w354],[w126,w239,w269,w319,w354,w387],[w129,w150,w239,w281,w319,w354],[w129,w217,w239,w281,w319,w354],[w131,w192,w239,w269,w319,w354,w387],[w134,w192,w239,w269,w319,w371,w387],[w135,w150,w217,w239,w281,w319,w354],[w136,w150,w192,w239,w281,w319,w354],[w139,w150,w192,w217,w281,w350,w354],[w139,w150,w192,w217,w281,w354],[w139,w192,w217,w239,w281,w354],[w139,w192,w217,w281,w350,w354],[w139,w192,w217,w281,w354],[w142,w150,w217,w239,w281,w319,w354],[w145,w192,w217,w239,w281,w319,w354],[w145,w192,w217,w239,w319,w354,w387],[w148,w192,w217,w239,w319,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 633) (nx := stop_x_5) (decHints stop_P 1525 [0xdf0c0c990dfab0df,0xe1df9c41ab0df7e1,0xdf00e2b83df24e08,0x207f2e22e00c0853,0x1df100853df793df,0xdf550953df2a3f7e,0x24e1dfe7f0a5fc53,0x3f8e1df9c01a53df,0xdfb83df20222e02a,0x8fa3f200e21e0793,0x7f225e2df77f8fa,0xdf0c7e1df1c83df2,0x1e0c2da3f2e0c1a3,0x990c0ccd1df0e1df,0xcfa3fccf0c8e1df,0xb2df30e020e0c1cf,0xfdbdbae1dfdb5e08,0x1df1443df37f9e1d,0x3df12efd6e06bf9e,0x52e0ae1df001087,0xdf019f3fd6bf2b0e,0xdf32b2dfee1dfde1,0xdf0f1df0fe1df0f1,0xc6f933df021121f1,0x440e5fe1df5e4550,0x1df442b2b5b1f1df,0xf14f1df13f1df32f,0xf211005506f1df29,0x1df3f1df104ebb29,0xc99bb4f1dfbbbb2f,0xbb29f6f1df2010c0,0xfb80f9a2f9a3df3c,0x93c3c3e080fbb0df,0xc194e3c0e958f58f,0xf7f1df9c80f99c9,0xdf0b3df80f380f8,0x4b3dfa2f8f1df79,0xfa01eabde2dfab3e,0x1eabe2dfa0aae2d,0xec4ea0abab2b2b2e,0xf053e2b110c8fe8f,0x2f2b2b2ea2b02b82,0xb0ea10e2b5eab2b8,0x2b2b1ea00abab1e2,0x12dfb31dfc72dfaa,0x2df00d72df00e3fe,0x2df3e0462df50026,0xfe3f2b0e0d12dfc1,0xa0e0aa1eab1e088,0x402df39f082df0ea,0x54ea1e2b0eab20e5,0x1ea2b2babab0e00e,0x2dfef1df28fd82df,0x1002df102df7bf39,0x8a2df3e546f73f33,0xc9f1e0ba2dfcbf00,0x5f82f0052f302df,0x52f3cb2dfa4f46f0,0x110073f05f3bb2df,0xeab2e0aa1eab0e0,0xb2e0110e0dcf2ea0,0x2e01eaae2dfa04ea,0x2dfc02df4ea00eab,0xfe02dff02df79fb0,0xbcbf06fa57f73fec,0x8a2df2b2b05000e2,0x2983df05812df200,0xba2df005052f2052,0x2dfa81df0549f100,0x5f10511383df501,0x84fa83df206f0050,0xf50c43df0f73df02,0x93f59fcd1df912d,0xdfc8f5ea77846fab,0xf7746fd43df8dc93,0x31df002dfecfaae3,0xa12dfaa69fa06fa8,0x1f15f83fab0eaf1f,0x3df49fbb2df93f3a,0x812dfcb2df59f05b,0xfa6f912df06b3df2,0xfa12dfe02df37b3d,0xb3dfe8f1ea873fa6,0x2dfef1dfb02dfaa8,0x2faa69faa102dff0,0x550eab812df1b1b5,0xb39f55dcf00eab22,0xeab912dfabab00ea,0x9f0ea805feaf93f0,0x2df00ea11550ea4,0xfaa69fa59f28f55c,0x2df3c02ea2f1df93,0xdf3cf12df022df12,0xdf8b8f1df8b11bb0,0xdf3320bf21e8b322,0x22df822df43f2622,0x5eab0e5622df2e57,0x5622df144f973df1,0x3ff7f2b2b1eab2e,0x822dff7f1ab722df,0x1e200fe2b2e25e2b,0x2b082f0e2b5059e1,0x88001b1b51e2b52b,0x12b2b0e1babab82f,0xb00e81e2b1e1b0e8,0xe10ed80df5e2b502,0x2b3e01e11e24e2b2,0xe2dfd80df03e11e2,0x3e12e22ed80df9,0x1e22b0d80dfd80df,0xf0141108e11e21e1,0x32df331e22dff22d,0x3df20e5132df2e51,0x2df5ea1e2b2c6fd5,0x7f232df00ea0e513,0xdf232df21ea2b2be,0xc1df342df17f0492,0xcfe52df592df8bf5,0x5d2df308f65f9bf4,0xfec8d2df3532dfec,0xf3632df732dfdd0d,0xf3f18cf932dfa32d,0xdff6f5bf67f7f1df,0xfa01df21fc2df6c3,0x6afd0f5bfd1f4f0d,0x32df0e5352df067f,0x2fbbbb35f0d2df05,0xf8bfe9f16ee6f1e7,0xe6f0cf1ee6f7cfe6,0xf7c3df4e72f801df,0xe42df02121121d2d,0x6f87f35fd42df1cf,0xdf78c3df7c4fc8fe,0x38f2d2dfcc2df632,0xf6f10ee6f5e72f2d,0x72f72f08fb42df9c,0xaf72f801df11f8cf,0xf72f72f052df72f6,0xf2e72f24fcd38ff6,0xf92f4d2dfe9f00e6,0xf15d2dfb42dfa32d,0x2dfd42df06d2df35,0xd2dfb8fe42df017d,0xe8fb8f38ff3ff3f8,0xfdc2df732df552df,0x117a0df7a0df9d2d,0xd1f12f932df9c5bf,0x2df1ed1f052dfd1f,0xbec352dfcb0d0f94,0xe3c4f552dfbf0dfc,0x52df752df43f1140,0x1e8cee2df8c3e06,0xce2dffc019e2df8c,0xefc08c8c1e01efc,0xb13df3c1efc2b2b0,0x7a0df8f52df913df,0xfd03df843dfcccc1,0x3df1b1be83df1be5,0x3df80502db63df80,0x81483dfa03dfbbf8,0x27093df2e5ffb050,0x83df01583dfb03df,0xbf0075af7e03df00,0xcc03dffc780e78c8,0xdf7710e72a3df77f,0xf013df77f93dfd93,0xf71efce3f0e7f03d,0x7e5fa70dfa70df21,0x41df1e8c08ff52df,0xcfbbf7c0df262df4,0x9f62f462df341df9,0x2df31bbbb13e2df7,0xfb0dfdc862dfdc66,0xfdcfbfb4ecb962df,0xcdcdcbcfdcdcfb0d,0xe43e0b111df6b7c7,0xf1b1be83df1b25b4,0x5cbf5faf58c1df39,0x5588001b1b0e5cbf,0xb1b0e810e2b0e1b2,0x2df500e11e80e2b1,0xe22b2b050019e5ae,0xcbf0e57e11e21e11,0xbab55ae2dfa5cbf5,0xe2b0eab2aa0e2ba,0xf603df843df813ea,0xbb293df81f4fef1d,0xf591f28f01483df,0xdfdd2df9b3dff4f4,0xed2dfeb3dfb5f102,0xf20f79c1df702112,0x7fb3dfe43df1e7c2,0x4e1d7fd2dfbd2df7,0xe71e1d002df71c7,0xb5fa70dfa70dfb0f,0x6b2e2df6bc2f1e1d,0x95cf8b8b4e2df90e,0x72df0b0b699372df,0xdf0b0b699672df34,0x6996b69772df3572,0xe09b2df06b2df006,0xfa72dfdbdbacfdb3,0xdbdbd72dfdb4e0f5,0xdf860df1b1fc72df,0xe72df337c7c211e2,0xbc9f8550f72df033,0x2b2b00e82b2b02b2,0xf0e0302df002b2b0,0xfb0782df01b0582d,0x6cf02b02b002b0fb,0x7af182df0382df0,0x3e2b112e2b12b2b,0x881b1b00881b1b3e,0x3e2b12e2b3e81e1b,0x9f0e2b0e81002e1b,0x88482df801b2b2bc,0xb882b2b1b1b81e2b,0xfce2b15e2b3e81e1,0xe2bac1df2e2b302d,0x1b0682df02be2f2,0x8874f0b82df882df,0x878f1ba82df982df,0xf192df100c82df33,0x292df2cbcbece82d,0x1b62dff82df092df,0xf892df992df19b9b,0x692df792d]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w150,w181,w217,w281,w350,w354],[w150,w192,w217,w239,w319,w367,w387],[w150,w192,w217,w239,w319,w380,w387],[w150,w192,w217,w281,w301,w350,w354],[w150,w192,w217,w281,w314,w350,w354],[w150,w192,w217,w281,w350,w354,w367],[w150,w192,w217,w281,w350,w354,w380],[w150,w192,w217,w281,w350,w354,w387],[w150,w192,w217,w350,w354,w387],[w150,w192,w239,w281,w286,w319,w354],[w150,w192,w239,w281,w319,w354,w359],[w150,w192,w239,w281,w319,w354,w398],[w150,w192,w239,w281,w319,w380,w387],[w150,w192,w239,w314,w319,w354,w387],[w150,w192,w239,w319,w354,w387,w398],[w150,w192,w239,w319,w380,w387],[w150,w192,w281,w314,w350,w354],[w150,w192,w281,w350,w354,w380],[w150,w217,w239,w254,w319,w354,w387],[w150,w217,w239,w281,w285,w319,w354],[w150,w217,w239,w281,w288,w319,w354],[w150,w217,w239,w281,w319,w354,w358],[w150,w217,w239,w281,w319,w354,w362],[w150,w217,w239,w308,w319,w354,w387],[w150,w217,w239,w319,w354,w387,w397],[w150,w217,w254,w281,w350,w354],[w150,w217,w281,w308,w350,w354],[w150,w217,w281,w350,w354,w374],[w150,w220,w239,w281,w319,w354],[w150,w221,w239,w281,w319,w354],[w150,w239,w254,w281,w301,w319,w354],[w150,w239,w254,w281,w314,w319,w354],[w150,w239,w254,w281,w319,w354,w367],[w150,w239,w254,w281,w319,w354,w380],[w150,w239,w254,w281,w319,w354,w387],[w150,w239,w254,w281,w327,w354],[w150,w239,w254,w281,w331,w354],[w150,w239,w254,w281,w350,w354],[w150,w239,w254,w319,w354,w387],[w150,w239,w281,w308,w319,w354,w380],[w150,w239,w281,w314,w318,w319,w354],[w150,w239,w281,w314,w319,w354,w374],[w150,w239,w281,w319,w354,w380,w386],[w150,w254,w281,w350,w354],[w151,w192,w217,w239,w319,w354,w387],[w151,w217,w239,w281,w319,w354],[w151,w217,w239,w281,w319,w354,w387],[w151,w217,w239,w319,w354,w387],[w152,w159,w192,w239,w319,w354,w387],[w152,w192,w217,w239,w319,w354,w387],[w152,w192,w239,w281,w319,w354,w387],[w152,w192,w239,w319,w354,w387],[w154,w158,w192,w239,w319,w354,w387],[w154,w192,w239,w269,w319,w354,w387],[w154,w192,w239,w281,w319,w354],[w154,w192,w239,w319,w354,w387],[w155,w192,w217,w281,w350,w354],[w158,w217,w254,w281,w350,w354],[w158,w239,w269,w308,w319,w371,w387],[w158,w239,w269,w319,w358,w387],[w158,w239,w269,w319,w371,w387,w397],[w159,w192,w269,w281,w350,w354,w387],[w159,w192,w269,w350,w354,w387],[w165,w239,w276,w281,w319,w354],[w166,w239,w277,w281,w319,w354],[w167,w192,w239,w269,w319,w385,w387],[w169,w192,w239,w281,w350,w354,w387],[w169,w192,w239,w319,w385,w387],[w169,w192,w239,w350,w354,w387],[w175,w192,w217,w239,w319,w354,w387],[w175,w192,w217,w281,w350,w354],[w176,w192,w217,w239,w319,w354,w387],[w176,w192,w217,w281,w314,w350,w354],[w176,w192,w217,w281,w350,w354],[w176,w217,w239,w281,w318,w319,w354],[w176,w217,w239,w281,w319,w354,w374],[w181,w217,w251,w281,w350,w354],[w181,w217,w254,w281,w350,w354],[w185,w192,w217,w281,w350,w354],[w186,w192,w217,w239,w319,w380,w387],[w186,w192,w217,w281,w350,w354],[w186,w192,w217,w281,w350,w354,w380],[w186,w217,w239,w281,w308,w319,w354],[w186,w217,w239,w281,w319,w354,w386],[w188,w192,w217,w239,w319,w354,w398],[w188,w192,w217,w239,w319,w380,w387],[w188,w192,w217,w281,w350,w354],[w188,w192,w217,w281,w350,w354,w387],[w188,w192,w217,w350,w354,w387],[w188,w217,w239,w254,w319,w354,w387],[w188,w217,w239,w281,w319,w354,w397],[w188,w217,w239,w308,w319,w354,w387],[w188,w217,w239,w319,w354,w387,w397],[w188,w239,w269,w281,w350,w354,w397],[w188,w239,w269,w308,w350,w354,w387],[w188,w239,w269,w319,w358,w387],[w188,w239,w269,w350,w354,w387,w397],[w190,w192,w217,w239,w319,w354,w387],[w190,w217,w239,w281,w319,w354],[w190,w217,w239,w281,w319,w354,w387],[w190,w217,w239,w319,w354,w387],[w191,w192,w217,w239,w319,w354,w387],[w192,w196,w239,w269,w319,w354,w387],[w192,w198,w217,w239,w281,w354],[w192,w203,w217,w239,w281,w354],[w192,w207,w217,w239,w281,w354],[w192,w207,w217,w281,w350,w354],[w192,w207,w217,w281,w354],[w192,w208,w217,w239,w281,w319,w354],[w192,w208,w217,w239,w319,w354],[w192,w208,w217,w239,w319,w354,w387],[w192,w210,w217,w239,w319,w354,w387],[w192,w210,w217,w281,w350,w354],[w192,w211,w217,w239,w319,w354,w387],[w192,w211,w217,w281,w350,w354],[w192,w211,w239,w281,w319,w354,w380],[w192,w212,w217,w281,w350,w354],[w192,w213,w217,w281,w350,w354],[w192,w213,w239,w281,w314,w319,w354],[w192,w214,w217,w239,w319,w354,w398],[w192,w214,w217,w239,w319,w377,w387],[w192,w214,w217,w239,w319,w380,w387],[w192,w214,w217,w281,w350,w354],[w192,w214,w217,w281,w350,w354,w387],[w192,w214,w217,w350,w354,w387],[w192,w214,w239,w254,w319,w354,w387],[w192,w214,w239,w281,w319,w354,w398],[w192,w214,w239,w281,w319,w380],[w192,w214,w239,w281,w319,w380,w387],[w192,w214,w239,w314,w319,w354],[w192,w214,w239,w314,w319,w354,w387],[w192,w214,w239,w319,w354,w387,w398],[w192,w214,w239,w319,w354,w398],[w192,w214,w239,w319,w380,w387],[w192,w215,w217,w239,w319,w354,w387],[w192,w215,w236,w239,w319,w354,w387],[w192,w215,w239,w267,w319,w354,w387],[w192,w215,w239,w269,w319,w354,w387],[w192,w215,w239,w281,w319,w354],[w192,w215,w239,w281,w319,w354,w387],[w192,w215,w239,w319,w354,w387],[w192,w216,w217,w239,w319,w354,w387],[w192,w217,w219,w239,w319,w354,w387],[w192,w217,w220,w281,w350,w354],[w192,w217,w221,w239,w319,w354,w387],[w192,w217,w221,w281,w350,w354],[w192,w217,w222,w239,w281,w319,w354],[w192,w217,w230,w281,w319,w354],[w192,w217,w230,w281,w319,w354,w358],[w192,w217,w233,w281,w314,w319,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 633) (nx := stop_x_5) (decHints stop_P 1585 [0xe8482df800e1b2e0,0x801b1b001c2df001,0x86a0df4e801b1b0e,0xa92dfcc3b2dfcccc,0x3f4b2dfcb416a0df,0x82df200b92dfcc87,0xc0201b00502c2df5,0x5052f3c2df682df8,0x4c2df100782df0e0,0x882dfa92df080050,0xe05005f5c2df701,0xf2f8f393df2b92df,0x183df01783df982d,0xca2df6c2dfe82df0,0xf0e1df1a2df053bf,0xa46f1b0f92df0a2d,0xdf8a82df8182df77,0x92df1e84a3df8a92,0xf7f82df10fe93df6,0x1e8746f7c2df6a2d,0xdf8931df50fda2df,0x2a2df883a2df8b92,0xd92df301b0e8f0f,0x492dfc92dfe92df3,0xfdb2df0f92df309f,0x1a2df0300a2df018,0xa0f592df792dfe4f,0xdfa73fe4f2a2df3,0xdfcbcbcc86a0df6a,0xfddfb2df092df892,0x883a2df8841f0c2d,0x8cf72df2020ab52f,0xdf51af1b00e1b6cf,0xc2df1b1b5d6f59c2,0x1a2df1b1b01b30fa,0x5f0b1dff92df0e1b,0x88b82df8382dfa0,0x801e84bf8c2df771,0xdf571f5bc2df531f,0xf92df883a2df80a2,0xfc72df302e83f1df,0xa2dfcb4b2df90f89,0xf7a2df5b2dfcbfb6,0xf8a2df3cb2df541d,0xfab2df0eb2df701d,0xdf8f0df4a2dfaa2d,0xdf3316fba2df3bb2,0x92df366fca2dfdb2,0x66fda2df30c2df3,0xf0e02b2b0d72df1e,0xc2df02b094f03c2d,0x4f6a2df055005705,0xb0e2b5e72df2255b,0xf2b2b622df1e51b1,0x1bca2df0048f8c2d,0xdf112e2b3a1df50e,0x2b2ba5fac2df5c82,0x1df588132df1e588,0xcb5e0559a2df58fe,0xcbcfa2dfbc07b7b0,0xb2df7b7b3e0cbcbb,0xdfbcbc1b2dfbc00a,0xdf0302c2df37f0b2,0x2df0304c2df303c2,0xf04b2df305c2df3b,0x39e1df36c2df192d,0xdb001edb2e037f0,0x1edb2e089f89f0db,0xb2b2e01e89f0db00,0x1e050df2e94f2e02,0xdf331e050df1e94f,0xb3b2df90f89f3a72,0x9f89f292df992dfc,0xf63f33e89f7c2df8,0xb2df8c2df37f0e89,0xc2df082df34a1dfd,0xb1df0f1dfac2df09,0xb2dfbc2dfd82df31,0x4f02c2df05acf00f,0x1e5704c2df00e2b9,0xf5e51c2df55ae1df,0x2df6c2df2e94f568,0xe050df291df94f7c,0x52df4d2df15b92f2,0xdf1e0cc2dfdc2dfe,0xdf1eec00dd0dfdd0,0xfb9f7d2df1eec0d2,0xf1d2df05d2df6d2d,0xdfe52df3d2dfdd0d,0xfb01dfb01dfecec2,0x2dfecfc2dfec9e0d,0xec75f8d2dfecec9d,0xdd0df4eec2d2dfec,0xfcb7d0df90f25f33,0xf31bbbb133cbad2d,0xfcbdd2df90f25f7b,0xfed2df033af3bd2d,0x90f25f337bf37d0d,0xf25f23f1ecbcd2df,0xd0df4e25ffd2df25,0xdf1e2df311df25f7,0xb3b3b1e8b0016311,0x5f2e8b0e2df338b8,0xe1b0e0112e08b4e2,0x2b000e812b2b04,0x4e801b1b0e801e1b,0x2efd0e02b0e02eac,0x211df7c6b6b21e0d,0xf0e1d5b4e48b2e7c,0xc2f3b6c4af6ced2d,0x14ffd2df14fad2df,0x6c2e1dc2f6c6c14f,0xe93e3bc2f2e1d13f,0xdf3e0b3e3b0e89f0,0xdf3b6c2d1df6ced2,0xe25f0b0b1e25fa90,0xf14f8b8b25f0e0b1,0xf6c5e25ffd2df25,0xe2df3ea90df6c6cc,0x10a73df14eab4e05,0xfab0e095f01eab00,0xe1b6e2dfab5e2d,0xe1b5e07e2df0dcf5,0xf1e1b0010b73df14,0x31b6e2df1b008e2d,0x8e2df7e2df972df,0xdf0e0552e01c2df0,0x5500efd2d80dfd80,0xfd0e052e05005e0d,0x63df4e05e0d5506e,0xeaac0df0e05ea202,0xdfb02df88aa00a01,0x5e820363df4e0fe2,0x3e800e8000f2df00,0xdf01f2df0c02df50,0xdf872df30f2dffe2,0x2dfe02df792df1f2,0xff02dfe8f892df2f,0xe15e03f2df932d,0xc0ead0df0e05e1c2,0x121c1c001c0e01e1,0x6f2dfd3f7f2df521,0xdf692df47dad0df0,0x75e1c662dfc8f053,0xdf71e1cecf5f2df7,0x2df1c731df77d8f2,0xe1c8cf2f2df1c3f,0xf762df992dfad0df,0xdf472df5f2dfa32d,0xc3f7f2dff01df6f2,0xff01df8f2df572df,0xc0df6f2df672dfc3,0x8bf9f7f2dfaf2dfb,0xdf94f2df6b6b990b,0x2df772df0e699cf2,0xff9fbc0dfbf2df8f,0xbc203dfbc6e0df2d,0xdf303df79f79fbc,0x3df79fcf0df99ac,0x9fb32dfff2df79f1,0xdf4e79f403df79f7,0x1b00db00503dfac0,0x1b1b0e02edb3e81b,0x5ecce1fe1f001e8,0xc8c2e01e50cccc0e,0x4edb0e2b00fcfc8,0x51e8c13efc0e8c0e,0x2df8c08c5c12df2e,0xe8c55fc1e58c8c9e,0x1e8c2b2b0efc1005,0x2df5e59e2df03efc,0x1df2e58d1df2e5d1,0x703df8c0e2b1e508,0xf2f903df78cad1df,0xa03df08c0803df07,0xf8cc03dfb03df770,0x3df0e39d1df33726,0x12df3d2f3ce0dfe0,0xce0dfce0df0ecb3e,0xfd03df90faa0df33,0xaa0dff03df0eaa0d,0xdf013df23d2f333e,0x2df34543df419ce0,0x51e08c4e0113dfc3,0xdf01d52df8c0200e,0xe8c01100883dfc73,0x138c113df3c08c00,0x13df313df4743df4,0xb2b00e1b20e54e02,0x1b01b1b10d73df12,0x3df1b213df0413df,0xf0e0774e0313df41,0xfc02200593df563d,0x7f0100e50fcd22df,0xf20e54e02e70fc02,0xf0e812b2b020663d,0xb9513df2e800513d,0xff3fae0df9952dfb,0x280f613dff3fd13d,0x3dfc13df9c67f19b,0xcd01df0c0c180f71,0xdf5bfd13dff90df9,0x200e11e09c4e0813,0x1eb6f9cb22df9c0,0xb6fb6f223dfb6f01,0x21e9c023df9c09c0,0xcf323dfe6f129211,0xfb6f0f13df123dfc,0xe13df7f12df7692d,0xcf0ce0f9c9cf52df,0x29c713df9c3cf9c2,0x631df72ff6f0e9c2,0x9c623df9c813df9c,0x23df423df613df9c,0xdfb6f0e9cf6fe0f5,0x2dfe13df222df992,0xc6e0be0dff13dfa5,0x3dfbcbc023dfbc00,0xd2e0123dfbe0dfd1,0xfbcbc223dfbc2e09,0xf3f1bf323dff3ff3,0xfbe0df423dfb52df,0xdf99022df792df1b,0xdff3fc13dff3fae0,0xdff3ff3fc52df852,0x2df4b1df4ef3f523,0xf9c80f80f122df89,0x1f5bf0c032dff90d,0xdf9c9c623df9c9cd,0x543df419be0dfd13,0xdf3cf23df3c58f34,0xf99723dff32dfb23,0x923df3c033df3c58,0x2df33c6958f823df,0xdf31641133df924,0x1e3c233df3c6e0bb,0xf3c58f9927f333df,0xf32dfa23df3ce23d,0x27f4e3c433df3c3c,0xdf633df4743df413,0xfec562dfea2df533,0xf92fba3df92fa31d,0xdf00733df92f943d,0xdf0e072e011e0fa2,0x7e0d20720e0d0cc0,0xdf943df92f20b2df,0xe021e01b2df00833,0x42f0fd0fdfd00fd2,0x33df10e73df15efd,0xe0933df22b2dffd8,0xa33df5b5b4400e16,0x25b45b]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w192,w217,w233,w281,w316,w319,w354],[w192,w217,w238,w281,w319,w354,w387],[w192,w217,w238,w319,w354,w387],[w192,w217,w239,w246,w281,w319,w354],[w192,w217,w239,w246,w319,w354,w387],[w192,w217,w239,w247,w319,w354,w387],[w192,w217,w239,w252,w319,w354,w387],[w192,w217,w239,w253,w319,w354,w387],[w192,w217,w239,w254,w319,w380,w387],[w192,w217,w239,w281,w282,w319,w354],[w192,w217,w239,w281,w283,w319,w354],[w192,w217,w239,w281,w285,w319,w380],[w192,w217,w239,w281,w286,w319,w380],[w192,w217,w239,w281,w291,w319,w354],[w192,w217,w239,w281,w292,w319,w354],[w192,w217,w239,w281,w297,w319,w354],[w192,w217,w239,w281,w304,w319,w354],[w192,w217,w239,w281,w305,w319,w354],[w192,w217,w239,w281,w306,w319,w354],[w192,w217,w239,w281,w307,w319,w354],[w192,w217,w239,w281,w311,w319,w354],[w192,w217,w239,w281,w312,w319,w354],[w192,w217,w239,w281,w313,w319,w354],[w192,w217,w239,w281,w314,w319,w355],[w192,w217,w239,w281,w314,w319,w364],[w192,w217,w239,w281,w319,w354,w355],[w192,w217,w239,w281,w319,w354,w356],[w192,w217,w239,w281,w319,w354,w360],[w192,w217,w239,w281,w319,w354,w363],[w192,w217,w239,w281,w319,w354,w372],[w192,w217,w239,w281,w319,w354,w373],[w192,w217,w239,w281,w319,w354,w378],[w192,w217,w239,w281,w319,w354,w379],[w192,w217,w239,w281,w319,w354,w381],[w192,w217,w239,w281,w319,w354,w389],[w192,w217,w239,w281,w319,w354,w392],[w192,w217,w239,w281,w319,w354,w394],[w192,w217,w239,w281,w319,w355],[w192,w217,w239,w281,w319,w362,w380],[w192,w217,w239,w281,w319,w364,w380],[w192,w217,w239,w281,w319,w364,w387],[w192,w217,w239,w281,w319,w364,w392],[w192,w217,w239,w281,w319,w367,w387],[w192,w217,w239,w281,w319,w378],[w192,w217,w239,w281,w331,w364],[w192,w217,w239,w281,w350,w364],[w192,w217,w239,w288,w314,w319,w354],[w192,w217,w239,w288,w319,w354,w387],[w192,w217,w239,w294,w314,w319,w354],[w192,w217,w239,w294,w319,w354,w380],[w192,w217,w239,w294,w319,w354,w387],[w192,w217,w239,w294,w319,w354,w392],[w192,w217,w239,w294,w331,w354],[w192,w217,w239,w294,w350,w354],[w192,w217,w239,w298,w319,w354,w380],[w192,w217,w239,w301,w319,w354,w387],[w192,w217,w239,w308,w319,w380,w387],[w192,w217,w239,w312,w319,w354],[w192,w217,w239,w314,w319,w354,w358],[w192,w217,w239,w314,w319,w354,w359],[w192,w217,w239,w314,w319,w380,w387],[w192,w217,w239,w319,w354,w359,w398],[w192,w217,w239,w319,w354,w387,w389],[w192,w217,w239,w319,w354,w387,w392],[w192,w217,w239,w319,w354,w387,w394],[w192,w217,w239,w319,w354,w392],[w192,w217,w239,w319,w358,w387],[w192,w217,w239,w319,w359,w387],[w192,w217,w239,w319,w364,w387],[w192,w217,w239,w319,w364,w392],[w192,w217,w239,w319,w367,w387],[w192,w217,w239,w319,w377,w380,w387],[w192,w217,w239,w319,w380,w386,w387],[w192,w217,w239,w319,w380,w387,w397],[w192,w217,w239,w319,w380,w387,w398],[w192,w217,w245,w281,w350,w354],[w192,w217,w251,w281,w350,w354],[w192,w217,w254,w281,w314,w350,w354],[w192,w217,w254,w281,w350,w354,w380],[w192,w217,w254,w281,w350,w354,w387],[w192,w217,w254,w350,w354,w387],[w192,w217,w281,w285,w350,w354],[w192,w217,w281,w286,w350,w354],[w192,w217,w281,w288,w350,w354],[w192,w217,w281,w290,w354],[w192,w217,w281,w294,w350,w354],[w192,w217,w281,w301,w350,w354],[w192,w217,w281,w308,w350,w354,w380],[w192,w217,w281,w314,w318,w350,w354],[w192,w217,w281,w314,w350,w354,w374],[w192,w217,w281,w314,w350,w354,w380],[w192,w217,w281,w314,w350,w354,w398],[w192,w217,w281,w340,w354],[w192,w217,w281,w343,w354],[w192,w217,w281,w350,w354,w358],[w192,w217,w281,w350,w354,w359],[w192,w217,w281,w350,w354,w362],[w192,w217,w281,w350,w354,w364],[w192,w217,w281,w350,w354,w367],[w192,w217,w281,w350,w354,w380,w386],[w192,w217,w281,w350,w354,w380,w398],[w192,w217,w281,w350,w354,w387,w397],[w192,w217,w281,w350,w354,w387,w398],[w192,w217,w281,w350,w354,w398],[w192,w217,w281,w350,w364],[w192,w217,w281,w350,w380,w387],[w192,w217,w294,w350,w354],[w192,w217,w308,w350,w354,w387],[w192,w217,w314,w350,w354,w387],[w192,w217,w350,w354,w387,w397],[w192,w217,w350,w354,w387,w398],[w192,w217,w350,w380,w387],[w192,w219,w239,w281,w319,w354],[w192,w219,w239,w281,w319,w354,w387],[w192,w219,w239,w319,w354,w387],[w192,w227,w239,w269,w319,w384,w387],[w192,w230,w239,w269,w319,w358,w387],[w192,w234,w239,w243,w319,w354,w387],[w192,w234,w239,w267,w319,w354,w387],[w192,w234,w239,w269,w319,w358,w387],[w192,w236,w239,w267,w319,w354,w387],[w192,w236,w239,w269,w319,w358,w387],[w192,w236,w239,w269,w319,w383,w387],[w192,w236,w239,w270,w319,w354,w387],[w192,w236,w269,w281,w350,w354],[w192,w236,w269,w281,w350,w354,w387],[w192,w236,w269,w319,w385,w387],[w192,w236,w269,w350,w354,w387],[w192,w238,w239,w269,w319,w384,w387],[w192,w238,w269,w319,w385,w387],[w192,w239,w243,w269,w319,w354,w387],[w192,w239,w243,w281,w319,w354,w387],[w192,w239,w243,w319,w354,w387],[w192,w239,w247,w281,w319,w354,w387],[w192,w239,w247,w319,w354,w387],[w192,w239,w260,w281,w319,w354],[w192,w239,w261,w294,w319,w354],[w192,w239,w264,w281,w319,w354],[w192,w239,w265,w281,w319,w364],[w192,w239,w265,w296,w319,w354],[w192,w239,w266,w281,w319,w354],[w192,w239,w266,w319,w354,w387],[w192,w239,w267,w281,w350,w354],[w192,w239,w267,w281,w350,w354,w387],[w192,w239,w267,w319,w358,w387],[w192,w239,w267,w319,w385,w387],[w192,w239,w267,w350,w354,w387],[w192,w239,w268,w319,w354,w387],[w192,w239,w269,w281,w336,w354],[w192,w239,w269,w281,w336,w354,w358]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 633) (nx := stop_x_5) (decHints stop_P 1451 [0x33df90feb335b15b,0xe5b043df90f2eebf,0x43df5b3df6b3df32,0x3df8b3df3011df1c,0xa0df011dfd43df7b,0xe43dfcb9b3df90f9,0xa4b2df053dff43df,0xf353df253df153df,0x10653df453df5b2d,0x14d53df1014c53df,0x63df063df03e53df,0x63df363df263df01,0x63df563df27f27f4,0x63dfd62df07b2df6,0x3df10673dfb63dfa,0x3df773df10eabf14,0xf10873df8b2df134,0xbf10973df141443d,0xabf10a73df01abfa,0x3df3c3cb73df1abf,0xd73df3b2f543dfc7,0xe73df2ab2df743df,0xf73df014943df10,0x2f083df01abfabf1,0x283dfbc6e0183dfb,0xabf243dfabf0bcbc,0x3dfbb2df8e0dfabf,0xf0843df483df0038,0x42df022583df342d,0x22783dfb2f683df3,0xcbc883dfbc03c6e0,0x1edb2e0b2f643dfb,0xc4e0cb0dfa43df00,0xfc03e70f2b2b00ea,0xfcb2df70fb43df70,0xdf1d4fa83df1983d,0x7f0843dff83dfe83,0xf17f03086f093df1,0x1edb2e0c1f193d,0x2b2b00eac4e0dcdc,0x3df293df6edc08c0,0xdb2df1baf393df84,0xf493df822df313df,0xdfbc2e027f2e0143,0xeb2dfcbcbbcbc593,0x793dfcb0af0693df,0x3df212893df01d5f,0xdfc93df79f1d5fb9,0x13dfd4fabf141c31,0x6fb2fd93df3c9bf9,0xfdc1e3bafe93df8,0x9bfa23dfcb843df9,0xc1f4edcf93dfdcdc,0xf4f2df449cf4a2df,0x22df943df45b995c,0x4a33df440a3df44e,0x99a1fc92df1e5b4e,0x9fa13df0e0c990df,0xe35e0c1a3df0c0cd,0x4cfb13df1190f3d1,0xcb23e3d2a3df3d3d,0xdf90fa43df1e32cb,0xf842dfd23dfcb843,0xf90f3a3df90fb43d,0xdf860df3ecb0df90,0xecc4a3df2ecc8860,0xa3df942df9c9c223,0x6a3dfafb2dfbbbb5,0x3df0c2df1417a0df,0x33df7a3df752df63,0x13df43f743df141f,0xcbfbbbb8a3dfd1fd,0xaae2dfa3e5cbf1e5,0xab2aa0e2babab55a,0xe01c2df003ea000e,0xd22b2b0e0554e011,0xb503c2df6e0d00ef,0xa505c2df20500aba,0x2df153df1050e0fb,0x5076bf72e9f0506c,0x77c2df6a2df7fd50,0xdf7a75f2df0d0d1e,0xdf7153dfa70dfa70,0x43df5e0db42dfe13,0x77a2df1efd753f7f,0xdf990bf7709b9b4e,0xfd92df7eeb007453,0x12000e5d5050e083,0x5d5d002d653df992,0xa2df0e2d2e5d2d2d,0xabab2020e0262df8,0x995fdfdabab983df,0x12eaba83dfabab00,0xe22e01b3ff73df,0x53df0c62df0753df,0xf06e2b83df220c09,0x2c83df3e20c0a53d,0xe50c9afb53df0c0e,0xe8c0e83df0e8c7,0x8c093df2e8c1e2b2,0x176f083df11e8c7,0x99202000e1b2020e,0x12e1b393df1b1b00,0xdf8c2df1c5f183df,0x93dff7f413df50f2,0xf544f5163dfdaf14,0xdf00ab57e2df9c2d,0xdf513df58e2dfac2,0x3df2bf11f1df2232,0x3df2963dfc6f5546,0xbbb1b7f14f1df289,0xf2d4f1dfa3fe6f1b,0x50dffb0fb2e02dfc,0xf5e15d0863df05e5,0xf5be550df0e1f63d,0x63df5b8e16e59a2d,0x12b2b1e55b4e1df9,0x5b19f5b173df5b1e,0xe477bbfaa2df6e1,0x41df5b693df12100,0xf22df0e73df00440,0x4e4770e40a3df45b,0xdf03e4c63dfd63df,0xf505000e0c15fe92,0xc0ce31dfbb793d,0xe0c1a3df0cbb1210,0xdf007ebbb93dfbb0,0x101000ea462dfba2,0xd0daa383dfa141df,0x73df236fa60f0ea0,0xfe63df0eade1df2f,0xe50efc5503ea550d,0xefc0483df02b2b4,0xf2a3df7583df710,0x3df7083df7756f77,0xe805efc77272f9,0x1010088241df1010,0xdf2884a3df8783df,0x2df04e8ee1df2183,0xdf6a3dfa51f2dfbc,0xbb8a3df72f00a273,0x5b56f2dfbbb7f29f,0xf13df9b9b4573df4,0xf92df5d5d0cbb35f,0x5050bbbb64fbb93f,0xbbb35fe6f99a3fbb,0x2d1ebb29fbb2d2db,0xf05e5ce2df8e5fcf,0x3df00e2b70f0b63d,0xdf683df2e70f7048,0x55ffc77a7f70f3a3,0x93dfbb59f0a2dffc,0x93dfbb000ebba9f4,0xe1901dfbb8e1df8,0x42df0023df123df0,0xebb8a3dfbb21e1d,0x200ebb2e1bb6f1df,0x83df05e5ee2df8e5,0x70f83df00e2b8c0e,0xf7bd1df8c8cd83df,0x7caf98ff93df193d,0x220e7ca2df0edc7,0xdf77213df707f2df,0x775eeb493df99722,0xdf1e2447711778af,0x4f76e2df912df1a2,0xd893df9922002278,0x2df0223df323df02,0x2dcb1df0e2d1e2e4,0xf3e20c0c02e2d2af,0x78f2df7ebeb7da2d,0x7533df77a3df991e,0xa93df70eeb652df7,0x748af775b0eeb177,0xf1a0dfa12df2a2df,0x3df51f2f2df1a0d,0xdf2d8a3df9978d75,0x33f523df423df613,0x6e1a0df38f72f38f,0xf33f0c2afc7f2dbb,0x6f153df3a2dfb92d,0xffe2df3e1e5f69f0,0xf3f2dff4f02f6a3d,0x901df1b5f32f7a3d,0x3df623df813df1e1,0x7e1052df6af54f8a,0xbb54f8a3df25a3df,0xbcbcda3dfbc4e0bb,0xa3df172df092f92f,0x562df3d2df7f0dfe,0x272df9f2df92f92f,0xe92fca3df92f92f,0xb7f0df4e92ffa3df,0xa33df445b18c0df5,0xdf3c4b3df3c58f5b,0xb8b8b63c6958f0b3,0x93c6958f33c14645,0xc23df7c48b61b3df,0xf42b3df0e4a2fa2f,0x90df80f033df790d,0x2fa2f3c43b3df447,0x6bb0df9a3dffb69a,0xe40e3b233df3b044,0x80f823df9b333df2,0xdf6e4422df4790df,0xdf433dfbb0df923,0xe43b3df99bb0dfbb,0x43df18c0df5b9b3,0x66116b6b8c0df5b6,0xfeb3df47f6e3c47f,0xa0df9a0df1e3e01d,0x1df4e9a0dffb3df9,0xb1edc1e0663e3be0,0x3b663b3b1e0665e3,0xe93e3c663e3b663e,0x3b233df3b0e3c661,0x7c27f333df2e3c0e,0xf9c23df0b0b1e90b,0xd8f60e93c3c9ab3d,0x3c663c2e63e3c1e6,0x8e3c433df133df0e,0xa2fa2f4466e3c27f,0x1a2fa2fc63dfa2f4,0xdfd63df0e4bb3df1,0x44cb3]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w192,w239,w269,w281,w343,w353,w354],[w192,w239,w269,w281,w349,w354,w387],[w192,w239,w269,w319,w357,w387],[w192,w239,w269,w319,w383,w387],[w192,w239,w269,w319,w384,w387],[w192,w239,w269,w349,w354,w387],[w192,w239,w269,w350,w358,w387],[w193,w217,w239,w281,w319,w354,w387],[w193,w217,w239,w319,w354,w387],[w209,w217,w239,w281,w319,w354,w387],[w209,w217,w239,w319,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 633) (nx := stop_x_5) (decHints stop_P 85 [0x2df1a1df1173df51,0xe6de45b573df5af,0x4f14febeb7e5b0e1,0x4feb6cbf2df6ceb1,0x5b5b10e14fa93df1,0xbd0df440e5bdb3df,0x72dfcf2df44bd0df,0xd0df0a3dfbd0df43,0xe4cb3df3e4bd0dfb,0x1df4c3df152df03,0xc3df90fc90df1e3c,0xdf252df0c3dfcb3,0x90df5c3dfc90dfc9,0xdf7c3dfc01df4ec,0x3df90f2a0df7e3bf,0xdf8c3df0e2a0df6c,0xbf0df4e2a0]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 611 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w2,w192,w239,w269,w319,w354,w387],[w3,w111,w239,w269,w281,w319,w354],[w3,w111,w239,w269,w319,w354,w387],[w3,w124,w239,w269,w281,w319,w354],[w3,w124,w239,w269,w319,w354,w387],[w3,w158,w239,w269,w281,w319,w354,w387],[w3,w158,w239,w269,w319,w354,w387],[w3,w188,w239,w269,w319,w354,w387],[w3,w192,w217,w239,w281,w319,w354],[w3,w192,w217,w239,w281,w319,w354,w387],[w3,w192,w217,w239,w319,w354,w387],[w3,w192,w234,w239,w269,w319,w354,w387],[w3,w192,w236,w239,w269,w319,w354,w387],[w3,w192,w239,w267,w319,w354,w387],[w3,w192,w239,w269,w281,w350,w354],[w3,w192,w239,w269,w281,w350,w354,w387],[w3,w192,w239,w269,w319,w358,w387],[w3,w192,w239,w269,w319,w385,w387],[w3,w192,w239,w269,w350,w354,w387],[w4,w192,w217,w239,w281,w319,w354],[w4,w192,w217,w239,w281,w319,w354,w387],[w4,w192,w217,w239,w319,w354,w387],[w5,w192,w234,w269,w281,w319,w354],[w5,w192,w234,w269,w319,w354,w387],[w8,w192,w217,w239,w281,w319,w354],[w8,w192,w217,w239,w281,w319,w354,w380],[w10,w192,w217,w239,w281,w319,w354],[w12,w107,w217,w239,w281,w319,w354],[w12,w150,w217,w239,w281,w319,w354],[w12,w192,w217,w239,w281,w314,w319,w354],[w12,w192,w217,w239,w281,w319,w380],[w12,w192,w217,w281,w350,w354],[w15,w78,w192,w239,w281,w319,w354],[w15,w150,w192,w239,w281,w319,w354],[w15,w192,w217,w239,w281,w286,w319,w354],[w15,w192,w217,w239,w281,w308,w319,w354],[w15,w192,w217,w239,w281,w314,w319,w354],[w15,w192,w217,w239,w281,w319,w380],[w15,w192,w217,w281,w350,w354],[w16,w192,w239,w269,w281,w319,w354],[w17,w192,w239,w269,w281,w319,w354],[w18,w192,w239,w269,w281,w319,w358],[w19,w192,w217,w239,w281,w319,w354],[w20,w78,w192,w217,w239,w319,w354],[w20,w107,w192,w217,w239,w319,w354],[w20,w150,w192,w217,w239,w319,w354],[w20,w192,w217,w239,w254,w319,w354],[w20,w192,w217,w350,w354],[w24,w192,w239,w269,w281,w319,w354],[w26,w192,w239,w269,w281,w319,w354],[w28,w158,w239,w269,w281,w319,w354],[w28,w192,w217,w239,w281,w319,w354],[w28,w192,w239,w269,w281,w350,w354],[w28,w192,w239,w269,w319,w387],[w30,w192,w217,w239,w281,w314,w319,w354],[w30,w192,w217,w239,w281,w319,w354],[w36,w150,w192,w217,w281,w319,w354],[w39,w192,w239,w269,w281,w354,w358],[w41,w192,w217,w239,w281,w314,w319,w354],[w41,w192,w217,w239,w281,w319,w354],[w43,w192,w217,w239,w281,w319,w354],[w44,w192,w239,w269,w319,w354,w387],[w46,w107,w217,w239,w281,w319,w354],[w46,w111,w239,w269,w319,w354,w387],[w46,w124,w239,w269,w319,w354,w387],[w46,w150,w217,w239,w281,w319,w354],[w46,w158,w239,w269,w319,w354,w387],[w46,w188,w239,w269,w319,w354,w387],[w46,w192,w217,w239,w281,w319,w354,w358],[w46,w192,w217,w239,w281,w319,w354,w380],[w46,w192,w217,w239,w314,w319,w354],[w46,w192,w217,w239,w319,w354,w387],[w46,w192,w217,w281,w350,w354],[w46,w192,w234,w239,w269,w319,w354,w387],[w46,w192,w239,w269,w281,w350,w354,w358],[w46,w192,w239,w269,w319,w358,w387],[w46,w192,w239,w269,w350,w354,w387],[w48,w78,w192,w239,w281,w319,w354],[w48,w150,w192,w239,w281,w319,w354],[w48,w192,w217,w239,w281,w319,w354,w359],[w48,w192,w217,w239,w281,w319,w354,w374],[w48,w192,w217,w239,w281,w319,w354,w380],[w48,w192,w217,w239,w314,w319,w354],[w48,w192,w217,w239,w319,w354,w387],[w48,w192,w217,w281,w350,w354],[w50,w192,w239,w269,w281,w319,w354],[w51,w192,w233,w269,w281,w319,w354],[w51,w192,w234,w269,w319,w354,w387],[w52,w192,w217,w239,w281,w319,w354],[w59,w158,w192,w239,w269,w281,w319,w354],[w59,w192,w239,w269,w281,w319,w354],[w60,w158,w239,w269,w281,w319,w354],[w60,w192,w217,w239,w281,w319,w354],[w60,w192,w239,w269,w281,w350,w354],[w61,w192,w217,w239,w281,w319,w354],[w61,w192,w217,w239,w281,w319,w354,w380],[w65,w192,w239,w265,w281,w319,w354],[w66,w192,w239,w261,w281,w319,w354],[w74,w192,w234,w239,w269,w319,w354,w387],[w74,w192,w239,w269,w281,w319,w354,w387],[w74,w192,w239,w269,w319,w354,w387],[w78,w107,w217,w239,w281,w319,w354],[w78,w111,w217,w239,w281,w319,w354],[w78,w150,w217,w239,w281,w319,w354],[w78,w158,w217,w239,w281,w319,w354],[w78,w192,w217,w239,w281,w288,w319,w354],[w78,w192,w217,w239,w281,w314,w319,w354],[w78,w192,w217,w239,w281,w319,w354,w362],[w78,w192,w217,w239,w281,w319,w354,w380],[w78,w192,w217,w239,w281,w319,w354,w387],[w78,w192,w217,w239,w281,w331,w354],[w78,w192,w217,w239,w281,w350,w354],[w78,w192,w217,w239,w319,w354,w387],[w78,w192,w217,w281,w350,w354],[w78,w192,w239,w281,w314,w319,w354],[w78,w192,w239,w281,w319,w354,w380],[w86,w150,w192,w217,w239,w281,w354],[w94,w192,w217,w239,w281,w319,w354],[w95,w150,w192,w217,w239,w281,w354],[w96,w192,w217,w281,w350,w354],[w102,w192,w217,w239,w281,w319,w354],[w103,w192,w217,w239,w281,w319,w354],[w103,w192,w217,w239,w281,w319,w354,w387],[w103,w192,w217,w239,w319,w354,w387],[w107,w192,w217,w239,w281,w314,w319,w354],[w107,w192,w217,w239,w281,w319,w354,w380],[w107,w192,w217,w239,w281,w319,w354,w387],[w107,w192,w217,w239,w281,w331,w354],[w107,w192,w217,w239,w281,w350,w354],[w107,w192,w217,w239,w319,w354,w387],[w107,w192,w217,w281,w350,w354],[w111,w192,w217,w281,w350,w354],[w111,w239,w269,w281,w319,w354,w358],[w112,w192,w239,w269,w281,w319,w354],[w112,w192,w239,w269,w319,w354,w387],[w115,w192,w239,w261,w281,w319,w354],[w116,w192,w239,w265,w281,w319,w354],[w119,w192,w217,w239,w281,w314,w319,w354],[w122,w181,w239,w269,w281,w354],[w122,w192,w217,w281,w350,w354],[w122,w217,w281,w350,w354],[w123,w192,w217,w239,w281,w319,w354,w380],[w124,w192,w217,w239,w281,w319,w354,w387],[w124,w192,w217,w239,w319,w354,w387],[w124,w192,w239,w269,w281,w350,w354,w387],[w124,w192,w239,w269,w319,w385,w387],[w124,w192,w239,w269,w350,w354,w387],[w134,w158,w192,w239,w269,w281,w319,w354],[w134,w158,w192,w239,w269,w319,w354,w387],[w134,w192,w239,w269,w281,w319,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 611) (nx := stop_x_6) (decHints stop_P 3330 [0xa3df99330e940e0b,0xaa3df660e4110e95,0xb0e9b4e3b66e466,0xb110b0b446e3b0e,0x340e0be5f0b0b40e,0x2df0b0b9b6e48b4e,0x23f0e33b3b4e0bb6,0xb0b699b0f321f33,0xe0bbcf1e0bc62df,0x20f6313f30e0b41f,0xb6b166996b6950f3,0x7c7c1e49b8b8b5b5,0x37b2df47c41e7c11,0x48b4e7c001df7c1e,0x6bd2df1e60e39b6e,0x97d9c0f33990b8b6,0x283df2e066998b6,0x402e9b2e0603df0e,0xf383df1e461f4ce0,0x2f21f05b5beb703d,0xdff1f10f1cc0f9bd,0x3dfed8d483dfa03,0x3df477f5e4803df2,0x3c0f4412fa0f3345,0x432f49b0df3320f3,0x9b4e401f4411f51f,0xb983df883df99feb,0xf66164649b0df8b8,0x8bb83dfa83dfd83d,0xcd4649b0df3ed7c3,0xe3a83df3c3c0e0b6,0xb7c662a3df62e90,0xf69d0f9ed0b0b1e9,0xb3b112e3b61e030d,0x3bacac0e3be83df3,0x43b2e9b3b0a3df3b,0xe3b61f3b442e3b0e,0x3dfa2ff83df12e40,0xd2fb0f3b5b5beb1a,0xf440bbd2df0b0b9b,0x70df870df0e9b83d,0xc1e6b2e92a3df998,0x7f977f0b0b1e90b7,0xb1e665f60e2c4498,0x80f093df460e11e0,0xf80f7a0df7a0df0e,0xf665e480f3a3df80,0xb0b3e80f4466ba3d,0xe41c7d6642e63e40,0x2e070df193df4cd2,0xdf4a3df070dfd0f,0xa3df070df87f1e07,0x7d1e070df446c6ce,0x1f070df450f6c6c,0x9b6e4070df070df,0x1e0ed2df007b7b0e,0xb04403e080df099f,0xc0cbcbc40fbc8e0b,0x4d99ffd2dffa3df0,0x10f9ddd85f00ebb1,0x2df33f30b3df302f,0xf54f9c97f0e2dfdd,0xe0c1e0c0df499f99,0x4d81f553df0c63f0,0xf0c0c0df99f0f22f,0xe0f75f81f97f0c53,0x3e19d4e0c71f0c0c,0xe20e61e14e8b1e6,0xb13df6e01e23e8b,0x1ea31fa6e0a2ebc2,0x91f0e2fcb833dfcb,0x690df3e030f081df,0x804402e820c13df2,0xcb1e01e8f2f84e0,0x4e0b80df0e07b7b0,0xcbdbdb55fdb4e011,0xf00892df1e0101cb,0x90df000e7b00f82d,0x8f81e048f0012e05,0xcb0e01e874f1e86,0xdf5e088f7b048fcb,0xf007b933df1e0d13,0x4f0e12e003f4e068,0xf0b03df0f2f02e1a,0x363df7200f2df031,0x4f0556e19b9b61f0,0xe56e1505055f0e07,0x1921df19b088f010,0x322df3e0ee1a4f0e,0x1ea62f2ea2e0a1e0,0x2df0e07b7b1e0101,0xe807af16e081e058,0xf2009d0df1e8b1f1,0xfb78fe13df9d080d,0xf07af9b2223df330,0x2b6f02501df16ff5,0x3dfb21df3e0b4f9b,0x26f0e14e0111e0e1,0xac2df05050f2f011,0xf0463df78f20110,0x63df1291df15d5d4,0x62f00b1f0126f1e,0xd0b4f07e15d016f0,0xee126f1e1521df15,0x3e4660e45e5b8e3b,0x660e9b0e12e68e3b,0xae3b15e63e3b3eeb,0xf04edb20cbae02e6,0xcbdbdb56fdbae036,0x890df8b3fa8eabcb,0xf1eacafa9af4ea1e,0x890dfaad4fcbcbb3,0xaaaaf2ea57f890df,0xe04f2f52dfcb04f2,0xdff70dfcb81ecb7,0xfb0dffb0df2e3df7,0xcb10ecbbafcbcb44,0xf3dfbfbcbcbd4f0e,0xb3d3d86f3d3dfb0d,0x90dfcbcbab3f8ae1,0xf76fcb4ecc2e80e8,0xdff70df88cbb3f98,0xfccccc1f2ecc8f70,0x98f76fcbcb6eb70d,0xa1e890df0d0dcbcb,0xdc5f4e0d3e0dfcb,0xfaafc5fc1f1de27e,0xe0b8e1221df8e186,0xb4e6b3b333b3b112,0xbfb3e41e0b0e42e5,0x3b112e0b66c3f66f,0xe12e61e9b3b333b,0xf0e64e9b3e0b0e9b,0xb3e47f0e9b2266da,0x1e47f031df47f2e6,0x2216b6b96f6b2e9b,0xbcb5e9bcba7fcb01,0x7b0e9b7b8af333e9,0xf0eeba8f9beb330e,0xbeba6feb9bebebea,0x1e9b1eac2eeb221e,0xc9b9b553e9b380df,0xeafac9b559b9b1ea,0xeebe4feb2e9bacac,0x30e9b16e6b15e6b1,0x2e3aa1dfce396f2e,0xb9be4f9b9b1e3a6f,0x28e99b9b66b8f6c9,0xdfb7f9b2102501df,0x3304d0afd5f1b1,0xd0e9d0df1e9d0122,0x1e080df41024f1e4,0xb1df1bfbb0af0e9d,0xf4d4b1df0b1df9d2,0x1b1df9d6f0df6f0d,0x9d4d5b1df9d080df,0x8b1df4d0e9dfcf1e,0x1e010cccc0e04d4d,0x4ecc5e1b2e0ad8,0xcc0e1b881b1b00db,0x40df5b5b442e5b2e,0xf64e440df5e5b7e4,0xb70df0e614e6cb1d,0xd923dfb70df043df,0xab6e0faf2af0c7f4,0x733dfb23df012e,0x8fababd6fab6e011,0x3e1b0b90df3e0abd,0x1b4e010c23df0e40,0xb221bc6f1b1bf8f,0xa3df661e4114e90b,0x2e027e42e6110e6a,0xe06c0df2e0c52df3,0xfdbdb5afdb8e0220,0xbe5f0b0b3e204f7c,0x1e0b7e28b4e324e0,0xf30e0b1af4e0bbcf,0x9ac1df39c1df633a,0x2df1e02023e190df,0xf2e0192df1b0e099,0x4bf1b2e020e06b0d,0xb09f1b0018f00e1b,0x27c7c5e21b3bf1b1,0xe7c33447b2df47c,0xe28b4e7c201df7c2,0x8b3e6bd2df1e6338,0x92d1df94af33990b,0xd7f100cb66998b6,0x3df0e024234d1df2,0x9f7b018f123df033,0x243df8e02d3f64fa,0x4e04bf0e0c43df7b,0x1df200220e08c1df,0x6f220b1dfd3f228d,0xe2be2dfd8fc03dfc,0x1e4453df44d1df15,0x4af447cf3bf1e433,0xf464f42339c1df33,0xe49d1df445c1dfd3,0xf0d03df0f8f01e24,0x105e2552ce2df0d6,0xf04461f0073dfd7f,0xe20e52205af0e009,0xf1e28d1df2250504,0xdf3e240a9f02a21d,0x983df44eb14e29d1,0xb380df1e6d28b8b4,0xdf25bd1dfd7f13b3,0xe440df440e7c2ad1,0xe440df7c0e64e2c2,0x29bd1df94d1df660,0x1efa0df6e260e2c2,0x4ea3df4bd1df11e2,0xdffa0df3e46c6c1e,0xc1df552d1df22fa0,0xa0df9d1dffa0df2a,0x90df4e07e2fa0dff,0xb3e0422df0290df2,0xbcd1dfababe7f2ea,0x1b1e07b7b1e0202a,0x1b0025e0682df01b,0x1b1bb9f1b00ccf1b,0xfd43dfab0df1ba5f,0xf9e1df100c0c990d,0x33041440df207fa3,0xe1df0cf0ccff13df,0xc0441ab0df29b20a,0x3e0207f7e1df6bf9,0xe0d43df01e2c21df,0xdf07f2219f200223,0xf221c2df33c6f1b1,0xa3f1e0c2e20eea0d,0x4d07f2e0c553df0c,0xd299cd1dfa5f1e0c,0x7f4e1df0c7e1df6,0xe1df0c0c0e1df1cf,0xf05050f8f024e0cd,0x1df2219f0e202c2d,0xf9e1df10663df28e,0xb9f00c0c40f0173d,0xae1df06e200e7f00,0x21df1e219f0e20c0,0xe1df3e20c06bf027,0xbae43e5b8e3b4e2d,0xb0e5b4e62e3b21e3,0xe06e6d4e11e25e13,0xf0010d23df12edba,0xdb0f1dfdbae0ee1d,0x2112b70dffe1dfdb,0x12e840df45b5b621,0x2b1e16e47e93b3b1,0x601df601df33441e,0x21124e45b5b6f1df,0xdb0110084fe03df0,0x1e3447b29f0e413e,0xf1df0e45b5b7f1df,0x43eac2e5b1121e48,0x8f1dfac0e41eac7e,0xbb11003303e4acac,0x8fe8f104ebbe3f2e,0x990df990df82f99c,0xc0cbbbbef1df0ebb,0xbbbe3f39f28f2010,0xab5e3b3ea4eab6e3,0xb2ea5e96e3b1eaab,0x3df99f30ea0e95e3,0x473f49b0df8b8b78,0x3311661593df346f,0x7c4110e7c9b8b8b1,0x93df493df7c0e37c,0x2df7c441335e47c6,0xf4f009b6e48b7c40,0x2e0d52df0b52df00,0xbc02dfdb8e0d21df,0xab5e0d4fb02dfdbd,0x1ea00abab7e0aa1e,0x92df3e7b1eaecf,0x1e0e21df2e0292df,0x83fbc0093f0e015f,0xe01100b3fa1fbcbc,0xabab7e0aa1eab4,0x92df3ea49f1ea,0x3dfd12df03822df2,0xf007b015f2032204,0x292dfe12dfab290d,0xf12df03622df100,0x311833df57fa9afa,0xdf0aa57f7b093f10,0x2d8f143df269f022,0xf7b0513df0433df0,0xbf722dfcd1dff7,0xe290df6e0ab122df,0xf0bcbc4e00e57f14,0x1e57fa0290df290d,0x7f57f08d0df8d0df,0xdf001001eac3e05,0x49f3e00ea15eab8d,0xa0abab00a0ecf1e0,0x1f3ea3eabaa401df,0x53df05f7ea1e38a,0x2df33a1f613df8d,0x57f3306fa12dfaab,0xf2cfaab22dfa69fa,0xf0ab4ea222dfaaf0,0xdfd12df20550ad83,0xa0df0ababd6f0563,0xaad53dfc12df1ea0,0xaa31f0273dff12df,0x50c02df0e5083f0,0xf02df5aa812df05,0xe7f03cfe12df0505,0xdf0dcf401df7bfab,0xeaba62f0d22df022,0xaafab222df122df2,0x22df0eab1b15f2ea,0xeab227b7b0eab8,0xbab1e0e02df3359f,0xbfabf7f00eab3cfa,0x2df0ea893f2b1df0,0xf00ea117b7b0ea62,0x2dfaa012df33912d,0xb22dfa722df3ead2,0xdfbcbc0ac8f0bfaa,0x3e0ad88adbcbc3e2,0xdb000e810e1b22b,0x1e81b1b00881b1b0,0x19eab0e7b8bf2e7b,0xe7b8bf1a7fe23df,0x290dfabab3300eab,0xdfababf5f632dfab,0xbcbcab08fabab532,0xb5e0ad00ebc4e2df,0xdb000ecc10ee1f22,0x1f00cccce1fe1f00,0x50e0a0df1ecce1fe,0xa0df4b2df0e0a0df,0x32df8cf5e12e20e0,0x22b2bdcf7bf2b2b9,0x2e2b32df2a32df2e,0xe15e21e1732df12b,0xe30f6f2ea9e16e26,0xea284f023df21ea3,0xea0e7bf6f5e57f1,0xea57f0cff32df330,0xe7b152df01ea5bf2,0xb35f9a2df0242df0,0x6e67f1ed1f20110b,0xc1df67f042dfe9f1,0x7f67f4d0df4d0df5,0xed1f4f0df67f1cf6,0xdf1b3df1ed1f4cf4,0xfe42df0212112aa2,0xf85f35fd42df0e1d,0x3252df05f67f842d,0x8a2df342df32b3df,0xf9ed1f4d38fba2df,0xfb42df9c9bf10e67,0xdf4d0df11f17f6a,0xd1fd9fd1f4f0df4d,0x8f9bfd1fd1f052df,0x2dfd1fd1fe0f75f3,0xf0df1b67f6ed1f94,0x3df9b1b1b2243df3,0xdf8752df0304da2,0x933df41bb343df2e,0xf652df852df03084,0xdf4223443df2d40d,0x8e2df0533df04a33,0x52df042df0037cf3,0xe40df02ad3e004f9,0xfbc01ee40df643df,0xde33df3dbcbc4e2d,0xe40dfe40df1e01e3,0xd3d001edb0e03d3d,0xc743df8c02ad3e03,0xffc015e2df8c01e8,0xc1e8c5e01efcf33d,0xfc3e8c2b2b0e0fcf,0x40dfd40df380e33e,0xbcb4490f90f2e3dd,0x3df3310ecb653dfc,0xdfae2df33353df15,0xcbcb3b02df0e39e2,0xb652df90f3d3312f,0x2df3d3d6af552dfc,0xe5ad2e504f4e3da5,0x221e5c73df763df1,0xf1e57e2df6e2df55,0xe5111e5a73df373d,0x4f555af1e5c02df3,0xc0752df0555f5e5c,0xe8c70852df00e2b8,0x86f8ca52df952df2,0xd550ad5500e12efc,0x5ecf55006e156e2a,0x12b2b2e23e15e22e,0xb701df6b4b4b00fe,0xe0be5f0e0b6e43e6,0xb2118e3b0e0b1e43,0x1c3e0b4e1c0e13b3,0xe2df330b8b2e0b3e,0xb0b1e1c0e10b0b2,0xb3e1c7e0b0e1c22,0x3df67e3b0b1c1c0e,0x1e3b5e3d0e04f6a9,0x67e3b4e3d0e840df,0x63ebc20b0b6d93df,0xb1e3b0e3d6c93df,0x1b243df1b23e3d1e,0x2af38c1dfe02df1b,0xe3b4e1ae5c6e19cf,0x2eacbbfac3e10e22,0xe5d53df0e5ae19e2,0x262df56e156e2ad0,0x155e20e5f02df0e5,0xfe12b2b2e2ae1bbf,0x25262df5462df500,0x32df2e21e12bbf1e,0xfbb843df801fe127,0xf303f012df01933d,0x93df562df662df91,0xc1df302112ea2df7,0x1e3c2f862df21f39,0xa2df33893df713df,0xf31c38e1d3fa2dfd,0xc0df3320f1ecb306,0x62df0e1d762df1d9,0x2f9b2df1c2f4e1d9,0x6c3b211a2feb2dfa,0xf862dfb0f6cac1df,0xe6a0df1d110e6bc2,0x6a0df7a0df7a0df0,0xd6a0dffb2df6a0df,0xd2e0b3e1d3e0b4e1,0x1d6c0e11e6c8b8b1,0xf540df0e14fab2df,0xf0c2df14f14f540d,0x6c1e1d1c6c4e1d14,0xf962df14f1d50f0e,0xe5bc2f6e1d14f14,0xc1d190df7c7c13b3,0xdf210b2df30eeb7,0x8b10e7c1d5cf1d9c,0xb8b0e38b8b4e1d33,0x16ec2f2e1d2b2df3,0xf4ec2f0e8b7c8b8b,0x8b8b1f1d]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w134,w192,w239,w269,w319,w354,w387],[w138,w150,w192,w217,w239,w281,w354],[w150,w192,w217,w239,w281,w301,w319,w354],[w150,w192,w217,w239,w281,w314,w319,w354],[w150,w192,w217,w239,w281,w319,w354,w367],[w150,w192,w217,w239,w281,w319,w354,w380],[w150,w192,w217,w239,w281,w319,w354,w387],[w150,w192,w217,w239,w281,w327,w354],[w150,w192,w217,w239,w281,w331,w354],[w150,w192,w217,w239,w281,w350,w354],[w150,w192,w217,w239,w319,w354,w387],[w150,w192,w217,w281,w319,w350,w354],[w150,w192,w217,w281,w350,w354],[w150,w192,w239,w281,w314,w319,w354],[w150,w192,w239,w281,w319,w354,w380],[w150,w217,w239,w254,w281,w319,w354],[w150,w217,w239,w281,w308,w319,w354],[w150,w217,w239,w281,w319,w354,w374],[w150,w239,w254,w281,w319,w354],[w157,w192,w239,w269,w319,w354,w387],[w158,w192,w217,w281,w350,w354],[w158,w192,w239,w269,w281,w319,w354,w395],[w158,w192,w239,w269,w281,w319,w371,w387],[w158,w192,w239,w269,w302,w319,w354,w387],[w158,w192,w239,w269,w319,w354,w387,w395],[w158,w192,w239,w269,w319,w371,w387],[w158,w217,w239,w254,w281,w319,w354],[w158,w239,w269,w281,w285,w319,w354],[w158,w239,w269,w281,w302,w319,w354,w374],[w158,w239,w269,w281,w308,w319,w354,w371],[w158,w239,w269,w281,w319,w354,w358],[w158,w239,w269,w281,w319,w354,w387,w397],[w158,w239,w269,w308,w319,w354,w387],[w158,w239,w269,w319,w354,w387,w397],[w159,w192,w239,w269,w281,w319,w354,w387],[w159,w192,w239,w269,w319,w354,w387],[w165,w192,w239,w261,w281,w319,w354],[w166,w192,w239,w265,w281,w319,w354],[w169,w192,w239,w281,w319,w354,w387],[w169,w192,w239,w319,w354,w387],[w175,w192,w217,w239,w281,w319,w354],[w176,w192,w217,w239,w281,w314,w319,w354],[w176,w192,w217,w239,w281,w319,w354],[w181,w192,w217,w281,w350,w354],[w181,w217,w281,w350,w354],[w185,w192,w217,w239,w281,w319,w354],[w186,w192,w217,w239,w281,w319,w354],[w186,w192,w217,w239,w281,w319,w354,w380],[w188,w192,w217,w239,w281,w319,w354],[w188,w192,w217,w239,w281,w319,w354,w387],[w188,w192,w217,w239,w319,w354,w387],[w188,w192,w239,w269,w281,w350,w354],[w188,w192,w239,w269,w281,w350,w354,w387],[w188,w192,w239,w269,w319,w385,w387],[w188,w192,w239,w269,w350,w354,w387],[w188,w239,w269,w281,w319,w354,w397],[w188,w239,w269,w308,w319,w354,w387],[w188,w239,w269,w319,w354,w387,w397],[w189,w192,w239,w269,w319,w354,w387],[w192,w201,w239,w269,w281,w319,w354],[w192,w201,w239,w269,w319,w354,w387],[w192,w210,w217,w239,w281,w319,w354],[w192,w211,w217,w239,w281,w319,w354],[w192,w212,w217,w239,w281,w319,w354],[w192,w213,w217,w239,w281,w319,w354],[w192,w214,w217,w239,w281,w319,w354],[w192,w214,w217,w239,w281,w319,w354,w387],[w192,w214,w217,w239,w319,w354,w387],[w192,w217,w220,w239,w281,w319,w354],[w192,w217,w221,w239,w281,w319,w354],[w192,w217,w233,w281,w319,w354],[w192,w217,w239,w254,w281,w314,w319,w354],[w192,w217,w239,w254,w281,w319,w354,w380],[w192,w217,w239,w254,w281,w319,w354,w387],[w192,w217,w239,w254,w281,w331,w354],[w192,w217,w239,w254,w281,w350,w354],[w192,w217,w239,w254,w319,w354,w387],[w192,w217,w239,w281,w285,w319,w354],[w192,w217,w239,w281,w286,w319,w354],[w192,w217,w239,w281,w288,w319,w354],[w192,w217,w239,w281,w294,w319,w354],[w192,w217,w239,w281,w301,w319,w354],[w192,w217,w239,w281,w308,w319,w354,w380],[w192,w217,w239,w281,w314,w318,w319,w354],[w192,w217,w239,w281,w314,w319,w354,w374],[w192,w217,w239,w281,w314,w319,w354,w380],[w192,w217,w239,w281,w314,w319,w354,w398],[w192,w217,w239,w281,w319,w354,w358],[w192,w217,w239,w281,w319,w354,w359],[w192,w217,w239,w281,w319,w354,w362],[w192,w217,w239,w281,w319,w354,w364],[w192,w217,w239,w281,w319,w354,w367],[w192,w217,w239,w281,w319,w354,w380,w386],[w192,w217,w239,w281,w319,w354,w380,w398],[w192,w217,w239,w281,w319,w354,w387,w397],[w192,w217,w239,w281,w319,w354,w387,w398],[w192,w217,w239,w281,w319,w354,w398],[w192,w217,w239,w281,w319,w364],[w192,w217,w239,w281,w319,w380,w387],[w192,w217,w239,w294,w319,w354],[w192,w217,w239,w308,w319,w354,w387],[w192,w217,w239,w314,w319,w354,w387],[w192,w217,w239,w319,w354,w387,w397],[w192,w217,w239,w319,w354,w387,w398],[w192,w217,w239,w319,w380,w387],[w192,w217,w254,w281,w350,w354],[w192,w217,w281,w308,w350,w354],[w192,w217,w281,w314,w350,w354],[w192,w217,w281,w350,w354,w374],[w192,w217,w281,w350,w354,w380],[w192,w217,w281,w350,w354,w387],[w192,w217,w350,w354,w387],[w192,w224,w239,w269,w281,w319,w354],[w192,w225,w239,w269,w281,w319,w354],[w192,w226,w239,w269,w319,w354,w387],[w192,w227,w239,w269,w281,w319,w354,w384],[w192,w227,w239,w269,w319,w354,w387],[w192,w230,w239,w269,w281,w319,w354],[w192,w230,w239,w269,w281,w319,w354,w358],[w192,w233,w239,w269,w281,w316,w319,w354],[w192,w234,w239,w256,w269,w319,w354,w387],[w192,w234,w239,w269,w281,w319,w354,w397],[w192,w234,w239,w269,w308,w319,w354,w387],[w192,w234,w239,w269,w319,w354,w387,w397],[w192,w234,w239,w269,w319,w382,w387],[w192,w234,w269,w319,w385,w387],[w192,w236,w239,w269,w281,w319,w354],[w192,w236,w239,w269,w281,w319,w354,w387],[w192,w236,w239,w269,w319,w354,w387],[w192,w238,w239,w269,w281,w319,w354,w387],[w192,w238,w239,w269,w319,w354,w387],[w192,w239,w261,w276,w281,w319,w354],[w192,w239,w265,w277,w281,w319,w354],[w192,w239,w267,w281,w319,w354],[w192,w239,w267,w281,w319,w354,w387],[w192,w239,w267,w319,w354,w387],[w192,w239,w269,w281,w284,w319,w354],[w192,w239,w269,w281,w285,w350,w354],[w192,w239,w269,w281,w315,w319,w354],[w192,w239,w269,w281,w316,w319,w354],[w192,w239,w269,w281,w319,w354,w357],[w192,w239,w269,w281,w319,w354,w383],[w192,w239,w269,w281,w319,w354,w384],[w192,w239,w269,w281,w319,w354,w393],[w192,w239,w269,w281,w319,w354,w395],[w192,w239,w269,w281,w319,w365,w387],[w192,w239,w269,w281,w319,w371,w387],[w192,w239,w269,w281,w343,w354],[w192,w239,w269,w281,w350,w354,w358],[w192,w239,w269,w281,w350,w354,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 611) (nx := stop_x_6) (decHints stop_P 3520 [0xe38b8b4e1d338b1,0x1d8b3b2df1b2df8b,0xd8b7c4e8b0ec2f4e,0x81e190df44f8b5e1,0xf02b5e0adcccc01e,0x1f00db001ecc0ee1,0xe1fe1f00cccce1fe,0x1f1b2007e0df1ecc,0xdf01b001b0a92dfe,0x9b204f027e0dff72,0x1b0e07b015fb92df,0xcc86e0df082dfe1f,0xf080080c92df10cc,0x416e0dfd72df182d,0x7b093fd92dfcb04,0x23e72df6cf0cccc8,0xc33df422c6f943df,0x2df972df0633df04,0x2df07b3bf392dfe9,0x782df882dfa5f98,0xe1b2ac3e01b382df,0xf92df000e81ecc0,0xe800e1b00881b1b0,0xe1b2ac3e08800ad1,0xa2df000e81dbdb00,0x1b1b00881b1b000,0x2ac3e0880adad2e8,0x1e8572df800e1b,0x881e1b3e01a2df,0xe1b885f0df801b1b,0xcc2e82e3aa1f3e83,0xcc853dfccd72df1e,0x2df10f253dfacf1e,0xa1f2a2dfe82df3a7,0xcc833a0f492df883,0xccccb82dfcce72df,0x82dfcccc22fa82df,0x3ee1f2ebc1b4ecc4,0xb0e810e2b0edb3e8,0x1ebc0ee1fbcbc0ed,0x1ecc1ebc0ee1f0e8,0x8d0df83f05e80e1b,0x863dff72df20550,0x72df372df1b1bf8f,0x2df10772df672df4,0xf5088f2f0473df18,0x5083f07a2df592d,0x72df0509f0692df5,0x792df50262df588c,0xc82df082df0574f0,0xdf5f0df8cf1bb9f0,0xb1f0d82df6cf0932,0xb482df382df2e1b8,0xe0dfab15f2e8c1f1,0xf272df20207e0df7,0x34bf1b00ee1f1b04,0xfcbf7bc7f7b4a2df,0x1bc82df1b1b1e048,0xf782df1b982df00e,0x6e0df6e0dfa93f1b,0x3a2dfcbcb100ecc8,0x6a2df368f808018f,0xe8d82df887be2f7b,0xdf88b82df8882df3,0xf4f0032e08e8f782,0x37f37f0b92df4e0,0x92df01edb0a2dfdb,0xedb592dfdb0cb0d,0x22e376fe82df07b0,0x1b33db1b7b172df2,0x2dfdb1b8bf1e7b1b,0x1b692df1b1b7af3a,0x38af7b1b392df00e,0xf33a872df0ecc82e,0x6f1e7b0ecc8ccfcb,0x887b7b88792df88f,0xf00e3007b7b29f7b,0x37f0a92df07bd62d,0xf00edbf92dfdb37f,0xf2e37f2e0cb0c92d,0xf1edb7a2dfdb1a2d,0xe7bee1df1e7b1e89,0xe92df2e37f7b36f6,0x2e89f98f37f2a2df,0xb8bb5f338b1c0e7c,0x1c228b8b1e1c0e18,0xe18b6e1c3e8b0e,0x5e1dbdb6e2502ead,0x8e20049f05b2df00,0x1fe15f0df2e23e1,0x60e5b7c8b95b7c7c,0xf4b4b15e0df5b5b6,0xbeb691e27c7c6b2d,0xeb69eb0e47f224b4,0x147febeb7c8b7c7c,0xe10e860df7c6b6b1,0xf667c0e10e5e0df2,0xb2df0e17c7c0e15c,0x1fe07b00225e17c8,0xbcb0dbdb5b2dfdb0,0x1df4b6b6b2e0d007,0xeb0e6b4e9b3e4bf2,0xbebeb47f16f1df1e,0xb6b5b5b47f6b2df9,0xb6e45e4b7c0df4b6,0x46b6b447b2df45b3,0x445b8b8b4b4b5b3e,0xb2df6c0e21e39b9b,0x6f1e6b7e28b8b6b6,0x6ceb1e31e240e6b9,0xeb31d8b8b6b8b2df,0xf6b6b5b6b6b4438e,0x2fa2fea2df7c7c96,0x8b0e1c0ec2f2211a,0xe8b9b2df3b31af3,0xa2df3ca2df3e3c2f,0x1e1d1e9c0df42e3f,0x1d0e1c0e6b20ec2f,0x2df1e1d41f1e6b1d,0x90df8b8b6b3e1dab,0xb0e814e1b6e3b1e1,0x1b1b3b3bbb2df3b3,0x1b6e3b1e81b1b3e8,0xbcb2df3b3b0e814e,0xe81b1b3e81b1b3b3,0xe6b3af9be3ea2df1,0xdf840df8b8b23f95,0xd0df6ceb2df8b840,0x8b8b0b0b3b7d0df7,0xe0b4e0df1e8b0e6c,0xa2df2e38b8b2e6c1,0xc6b13f3e6b0afe3f,0x6b6b0e6c0c2df6c6,0xf0b0b8b0e6bfb2df,0xe4e0df5e6c0e25,0xe010f23df14eab8e,0xdfab4e079f0abab1,0x1bab1c2dfabab2c2,0xdf06c2df059f300e,0x33df14e1b8e04c2,0x3e07c2df1b1b0010,0x3c2df1b1b5c2df1b,0xf0e53df0ad00e11b,0xf05e1556e2500a0d,0x812df09c2df0c72d,0x5e1bbf15ae20c4f0,0xdf02fe12a32df2e2,0xe2c4f52f8c2dfc72,0xb32df2e21e12bbf2,0x20423df8e002fe12,0x4e0aaac0df2e05ea,0x23df8e01eaac2dfa,0x880ec2df005e8205,0xdf304e8cc2df82e0,0xfdc2df0fc2df0912,0x5e1c200e19e0bc2d,0xe01c1c0e5d0df0e0,0x21121e1c2d2df1c6,0xf06d2df4af7d2df3,0xacf4c0f5d0df3d2d,0xe1ce52df05f913df,0xc1ca12df5d2df339,0x1df0e3c0f8d2df31,0xd2df1c1d2df1c42,0x4e1c4d2df1c1c17f,0x6c6c0e19e3b5d0df,0xe1c0e3d0df3b5e1c,0x2e1c0e3b2d2df3b2,0xf2d1dfad2df52112,0x3d0df3d2df3b9d2d,0x550dfdb2df1e1c66,0xc3e0b5e1c0b550df,0x47d8b8b1c2e0b3e1,0xc6c6c9e680df1e1c,0x1c6c7dcd2df6c1e1,0xf680df4d2df680df,0xb8b3d0df6e1c680d,0x2dfb62df0b0b1e30,0x96b699d2df8b996d,0x2e96d0df6d0df62e,0xd2df1e0b330b8b66,0xe8b66b69ad2df37,0xb660e92e6aa1df66,0xfc62df0b0b1e30b8,0xb66b69cd2df38d2d,0x1df660e6d0df3e98,0x337c1c110e7c66aa,0x3e80f1c1c38e1c0b,0x8b31e0b2e30b6e1c,0x5e6c14e33b3b112e,0x3e0b2e36b0e35e1c,0x5e1c1e31c110e8b3,0x1c335e1c33128b8b,0x7b023c0df7e08b0e,0xdf00e400e100200e,0xf0e01100d33df133,0xe2dfbc03c0e00e04,0x7e004fbe2dfbcbcc,0x10233df0e406e1b3,0x1b00fe2df00e1b00,0x1bde2df1b1bee2df,0xf723df02490df7e0,0xe402e3d2200b43d,0xe027f0e0100e7b0,0x7e01e3d0f2df2e3d,0x4ecc2e820823df23,0x2df1e80e02f2df00,0xe9c570df7e01e81f,0xe200e402e9c202,0xfb6fdf2dfb6f0e01,0x1e9cbf2df9c0e0b6,0xb2211291e9c6f2df,0xe1dfef2df67f19b9,0xf2df0af2dfcf2df4,0xdf3e22df3acfb6f7,0x2df0c97f552df9f2,0x2e9c570df570df30,0x90df4f2df1ef90df,0x99fd1f9bf0e9c22f,0xf5f2dff90df9c99f,0xdff90df103dff90d,0x3dfff2df3f2dff90,0xf2df9c9c9bf97f00,0x892df00b6f4e9c8,0xe0d007f0df8e011e,0xdb03df7e0d20cb23,0xe021e0992df001e0,0x2f0e0b70dfb70df7,0x3df2ebc27b7b2e09,0xcbcd03dfbc01bc33,0x6fe7bb70dfc03dfb,0xb2e15b0113df0300,0x5e15b0213df01e1d,0xab30b92df00fe1db,0x92df20300abf53df,0xf10300a063dfa30d,0xfe9f030e92dfa13d,0x30303fe1df32163d,0xc4e00a2df00b70df,0xeac1e0bcbc0e00ea,0xf10db2ebc20db000,0x1a2df003e0df3e0d,0xc00e51e05b2df1e0,0xe5ad002b2b0e00ea,0xe0d5efd1e0d6efd3,0xd332a2dfe82df33,0xdf3a0e35d2df330d,0xf2df0da13df0d3e0,0xd263df3e0db42df9,0xe0d343f3813df9e0,0xe9bcbf82dfb70df0,0x32dfcbcb0992ecb0,0xdf4eebd13df9beb2,0x2df7eeb00ebeb363,0x993030e0322df58,0x13df9d080df2120e,0xe9d463df5e9d4de,0x4d4d0ebb1144d4d0,0xeabb52df092df,0x23abab043df99202,0xdf6eab290df290df,0x43dfabab00eab563,0x1a1df433df12eab1,0xf0243df09e940df1,0xdfdbe40df200e04,0xee40df763df7ee4,0xcb04f443dfcb2edb,0xe0166f533df11edb,0x1f1b2020e0992020,0xdf00ee1f863df6ee,0xf9f633df12e1b943,0xe2df3ec2df3a2df1,0xa43df963df632dff,0xdf3a7f3323dfa8f1,0xa63dfab36c2df4a2,0x2f2df37c2dfcbf00,0x2113dfb63dff32df,0x23df4b1df17f1df2,0xdfc63df29b84f336,0xbb15b1df182f2e43,0x2f07fd63df67f1bb,0x2df192df4d0af4d8,0xdf1210e0cbcb44c5,0xb5bc43df7c0df7c0,0xc32df0333df00445,0xf013df2e4073df44,0x4453df45b2e4f03d,0xf005b5b7e4cbcb0e,0xf3030e0422df682d,0xdfd43dfab0dfab0d,0x21000c0c990df990,0xc6ebb173dfbbbb1,0xf43dfbb0e0c553df,0xd52df292df005ebb,0xdf8f0df101000ea,0xd0daa833dfa57f8f,0xf0df2ea273df0ea0,0xcafaabf4ea9f0df9,0xf5ea3f1df2433df2,0xdb3d9e940df00e57,0xd3d100e3d0933df0,0xda33df8e3d373df3,0xcbbafcbb2f653df3,0xb2353dfcb533dfcb,0x1010e06edbcbcb2c,0xcccc8860df860df,0xdf5e8473df881010,0x33df288853df8c33,0x6a2df02e84f1df26,0xe0df573dfa3fc2df,0xdfd1f0014a53df12,0x1dfe3fbbc53df673,0xf773df36d2dfbb5b,0xdf9b9b1445b1313d,0xd0cbb873df35faf2,0xd3fbb0bf782df9d9,0x990df07fbb993030,0x73df1ebb35f67fbb,0xbbe3fbb4d4d3ebb9,0xe304fe7b0af4d1e,0xfdbb2fb2f0a23df0,0xb0933df00edbe33d,0x3dfdbf33df3eb2fc,0xf3eb2f03d01edba7,0x81dfb2f753dfb33d,0xdf882df0edbcbcba,0xbb64fa43dfbb722,0x3dfbbab0dfab0df0,0xf011bb1bb7e1dfe4,0x1d42df0bf2dfcf2d,0x3dfbb27e1b73df3e,0xbb0e1bb39f0ebbc5,0xdf00e304fe7b200e,0xb643dfdb004f0243,0xdc0cb0343df00ed,0xc73dfdb743df0edc,0xdfcb1edb1edc1edb,0x1df3a1df353df543,0x3392df0edbcbcb4a,0x2df0e307d2df01e2,0xba43df6d208f33de,0xcbcb8eebd73df4ee,0x1e2443311cbcba6f,0x8f33c2dff7f982df,0xe43df6d0e299003d,0xdf0df2dfef2df04d,0x4d7e2e73df3e2e42,0x2e4d8b1df4dd5f0e,0xeb3492df1e20c0c0,0x90feb3e38d2df3eb,0xdf33903dfebb53df,0x2eebf73dfebeb352,0xeb433eeb33413df3,0x2df34a6fcbcb5b3e,0x2df51f0d2df2cfa8,0xdf770df9938d31e,0xf2dfff0dfc53dfff,0x8f81f003dfff2df3,0x70df770df38fd1f3,0xdbbee770df083df7,0xdf81f0c8b1df2bf4,0x69fa13dfb82dfe72,0x2df5e1652dfb22df,0xf562df30fa53dfbc,0x62df32fb53df1d2d,0xf2e17a0df7a0df17,0x3df5f2df0e1321d,0x52dfd9f53fc53df1,0xdf06fe1183df1e10,0xbbbb53fc53df2953,0xf9e57a2df592df50,0xdf058d0df6e59c2d,0x63df00e2bfd0f53,0xf0e50f1df0e52070,0xf0e510e510e5e53d,0x3df163df2efd5556,0x92df52e0dc5ffd26,0x21e52e24e5223e56,0x532df2e5ee2df51e,0x2716f963df72b2b2,0xbeb8e2d73df3e252,0x82df1e255eaf0e5e,0xe12dff53dfc82df0,0x8d1df1e2752df3cf,0xa63df5c2df4c2df2,0x2d3e259cfd6ffaf5,0x19f1e22d88fb63df,0xc63df2d2821df3e2,0x3df5e219f222db4f,0xdfd63df2d2d8e2e7,0xe20e2dfcfb7f973,0xb3e56e16e5792df5,0x2b15bae1dfb63df5,0xbf2e51f2df51e12b,0x8f1df2e55b5b7e15,0x52e12e5f63df53e1,0x2df063dfd82df6cf,0xdfbb852dfd22df02,0xf1a4f7e1bba9f963,0xf5573dfcc2dfdc2d,0xfbb5662df31f081d,0x1621df1bb6bfc63d,0xdf1b73df8e126f2e,0xf673dfbbbb1e1183,0xef1df28fbbbb973d,0x163df382df26fde1,0x3df0e2952df122df,0xdf1e15e29d1df2d7,0x2f5773df2d2df3d2,0x3df0e25862df61fd,0xef0df0e2de1df2e7,0x7f2df0e1b73df0e1,0xd973df873df6f2df,0x29e14cf842df40fd,0x3df482df202fe11e,0xf7e1a52df222df26,0x62df01ff73df4d2d,0x1183df0e1ef0df19,0xf71f083df8f2df0e,0x5e5b8e3b29e1942d,0xe3b444e5b2e0b1e4,0x2e0b1e9b0e12e0b8,0xb1e7c1e26b6b4e9b,0xb1e42e2301df330,0xe0b110e0bba3df0b,0x13b3b131df5b7e20,0x10e6c2e29e3583df,0x2eeb6ca3df6583df,0x5e47e5b9e3b7e244,0xb61e41e3bf03df3b,0xf0e6013df16445b5,0x95b23b3b5b44683d,0xceb48b8b0e6213df,0xbebeb8b8b0b5b0b6,0x24330e8b145b6462,0x69eb8b8b1b8f2e6d,0xb8bb8f5b146645b,0xfa2fa2f8b0e0b73f,0x18b8bde6d2e1032d,0xb46f0b8b1e18b8b1,0xf1e0b5e11e8b0df0,0x2df6d6d2e11e8b0d,0x3b9e11e80fbe6d13,0x3b3b30e3b603df7e,0xe9b7e40e13b1e9b,0x3df0e40e9be83df,0xb2e9b1166a2fa2f7,0xc9b0e6f83df665b5,0xdf303df1e7c441c1,0x33002df3803df503,0x1e41e9b0df4f22df,0xeb3e4ba3df4c83df,0x3df1e4193df1e4eb,0x116619b0e460e409,0xb2e6313df441e5b4,0x3df10e6c2eeb9e35,0xb442eeb6ca3df629,0x3df1eeb33413df3e,0xf1e3b1e5b60eeb39,0xb3e0d4e9ce3bbb2d,0xe0bce3bcb2df1e3,0x3df3b02fe4b7e0d,0x663b3b102df3b3b6,0xdf3c3c0a3df0e3c,0xfe030df5e92e03,0xb660b9703df5e0b,0x663b27f27f91a3df,0x6e9101df0e6ae93c,0xdf3997c33c3c7c66,0xdf403df1e0b5e030,0xa3df0e3cc9f99803,0xa3df0e030df3c3c4,0xc66883df0e030df3,0xdf2e94e030df3c3,0xe9b3e4b101df8e03,0xb0df9b9b6eeb5e98,0xe9b3e380df1b0df1,0x1b0df363df1b0df0,0x1e1b0df3e9b1b0df,0xb5eeb0e380df0e9b,0xe9993df1e97e43e6,0xb3e840df5e41e631,0xe43e4b6eeb5e98e5,0x4aa3df499663b3b8,0x7e43e0b64e41e60e,0x636366b93df63b46,0xe6b62e43e6ba3df6,0xdf663663b3b8eeb3,0xe43e362eeb3e6ca3,0xe6331e9e93df1e97,0x3e98e5b3e0b62e40,0xe39e13e362eeb0e6,0x22e6b1e622e61e13,0x2e860df5b9e13e0b,0x60e5b11e622e61e1,0x3dfacae18eac3e16,0xf5b9eacbe12eacf6,0x6e15b2f1df5b8a3d,0x80df8a0df8a0df44,0x1213b3b0e4380df3,0x8a0df073df8a0df4,0xb2e8a0df8e48a0df,0x380df50e4ea3df45,0x3e46a3df7a3df4e4,0x45b773df59d2df3b,0x9b9b49a3df]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w192,w239,w269,w295,w319,w354,w387],[w192,w239,w269,w302,w319,w354,w387],[w192,w239,w269,w308,w350,w354,w387],[w192,w239,w269,w319,w354,w387,w393],[w192,w239,w269,w319,w354,w387,w395],[w192,w239,w269,w319,w358,w387],[w192,w239,w269,w319,w365,w387],[w192,w239,w269,w319,w371,w387],[w192,w239,w269,w319,w385,w387,w397],[w192,w239,w269,w350,w354,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 611) (nx := stop_x_6) (decHints stop_P 240 [0xf0e618e99e2331e2,0x4b4b5e22e6b0e6c3,0xe6daf0e618e99e2,0xb0df0b0df1e23e91,0x26c3bad2df3b1e20,0xf0b0dfd73df0b0df,0xe21e0b0df5e20b0d,0x2eebe4feb6c0eeb3,0x1e99e43e31e2443b,0xf0e64e431e9f93df,0x69e99eeb3e0b66c3,0x447b2df7c66daf1e,0x2c2e870df7ce5f6b,0xf0e0bbd2df0e0b3e,0x70df453df870dfbc,0xdf2c44ea3df441e8,0x464983df44644683,0x4e2c5e870df0e2c4,0xe310e63e2c1cb1df,0xbbe6c5e307fe103f,0x5e11e860df1e19b9,0x5e860df08fe11e0b,0x80f5b5b20e6267e1,0xf65b663e5b3e0b1e,0xf2e80f2e5b66393d,0xdf1e62e5b40e8c0d,0x14febeb6611e6ca3,0x6ccd2df6cebeb14f,0xf14ff73df14feb1e,0xc0eeb1e14f7eeb14,0xb0eeb16c6cda3df6,0xc4e4f380df380df5,0x6]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 310 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w3,w192,w239,w269,w281,w319,w354],[w3,w192,w239,w269,w281,w319,w354,w387],[w3,w192,w239,w269,w319,w354,w387],[w5,w192,w239,w269,w281,w319,w354],[w5,w192,w239,w269,w281,w319,w354,w387],[w5,w192,w239,w269,w319,w354,w387],[w11,w192,w239,w269,w281,w319,w354],[w12,w51,w192,w239,w269,w281,w319,w354],[w12,w111,w239,w269,w281,w319,w354],[w12,w158,w239,w269,w281,w319,w354],[w12,w192,w217,w239,w281,w319,w354],[w12,w192,w239,w269,w281,w350,w354],[w15,w192,w217,w239,w281,w319,w354],[w18,w46,w192,w239,w269,w281,w319,w354],[w18,w192,w239,w269,w281,w308,w319,w354],[w20,w111,w192,w239,w269,w319,w354],[w20,w158,w192,w239,w269,w319,w354],[w20,w192,w217,w239,w319,w354],[w20,w192,w239,w269,w350,w354],[w28,w192,w239,w269,w281,w319,w354],[w40,w192,w239,w269,w281,w354],[w44,w192,w239,w269,w281,w319,w354],[w46,w111,w239,w269,w281,w319,w354],[w46,w158,w239,w269,w281,w319,w354],[w46,w192,w217,w239,w281,w319,w354],[w46,w192,w226,w239,w269,w281,w319,w354],[w46,w192,w239,w269,w281,w319,w354,w358],[w46,w192,w239,w269,w281,w350,w354],[w46,w192,w239,w269,w319,w354,w387],[w48,w192,w217,w239,w281,w319,w354],[w51,w192,w239,w269,w281,w319,w354,w374],[w51,w192,w239,w269,w319,w354,w387],[w60,w192,w239,w269,w281,w319,w354],[w78,w192,w217,w239,w281,w319,w354],[w107,w192,w217,w239,w281,w319,w354],[w111,w192,w217,w239,w281,w319,w354],[w111,w192,w239,w269,w281,w319,w354,w387],[w111,w192,w239,w269,w281,w350,w354],[w111,w192,w239,w269,w319,w354,w387],[w122,w192,w239,w269,w281,w350,w354],[w122,w239,w269,w281,w350,w354],[w124,w192,w239,w269,w281,w319,w354,w387],[w124,w192,w239,w269,w319,w354,w387],[w150,w192,w217,w239,w281,w319,w354],[w158,w192,w217,w239,w281,w319,w354],[w158,w192,w239,w269,w281,w302,w319,w354],[w158,w192,w239,w269,w281,w319,w354,w371],[w158,w192,w239,w269,w281,w319,w354,w387],[w158,w192,w239,w269,w281,w328,w354],[w158,w192,w239,w269,w281,w350,w354],[w158,w192,w239,w269,w319,w354,w387],[w158,w239,w269,w281,w308,w319,w354],[w158,w239,w269,w281,w319,w354,w374],[w177,w192,w239,w269,w281,w319,w354],[w181,w192,w239,w269,w281,w350,w354],[w181,w239,w269,w281,w350,w354],[w187,w192,w239,w269,w281,w319,w354],[w188,w192,w239,w269,w281,w319,w354],[w188,w192,w239,w269,w281,w319,w354,w387],[w188,w192,w239,w269,w319,w354,w387],[w192,w217,w239,w254,w281,w319,w354],[w192,w217,w239,w281,w308,w319,w354],[w192,w217,w239,w281,w314,w319,w354],[w192,w217,w239,w281,w319,w354,w374],[w192,w217,w239,w281,w319,w354,w380],[w192,w217,w239,w281,w319,w354,w387],[w192,w217,w239,w281,w331,w354],[w192,w217,w239,w281,w350,w354],[w192,w217,w239,w319,w354,w387],[w192,w217,w281,w350,w354],[w192,w226,w239,w269,w281,w319,w354],[w192,w227,w239,w269,w281,w319,w354],[w192,w232,w239,w269,w281,w319,w354],[w192,w233,w239,w269,w281,w319,w354],[w192,w234,w239,w269,w281,w319,w354],[w192,w234,w239,w269,w281,w319,w354,w387],[w192,w234,w239,w269,w319,w354,w387],[w192,w239,w244,w281,w319,w354],[w192,w239,w250,w281,w319,w354],[w192,w239,w261,w281,w319,w354],[w192,w239,w263,w281,w350,w354],[w192,w239,w265,w281,w319,w354],[w192,w239,w269,w281,w285,w319,w354],[w192,w239,w269,w281,w295,w319,w354],[w192,w239,w269,w281,w302,w319,w354],[w192,w239,w269,w281,w308,w350,w354],[w192,w239,w269,w281,w319,w354,w358],[w192,w239,w269,w281,w319,w354,w365],[w192,w239,w269,w281,w319,w354,w371],[w192,w239,w269,w281,w319,w354,w387,w397],[w192,w239,w269,w281,w320,w354],[w192,w239,w269,w281,w321,w354],[w192,w239,w269,w281,w326,w354],[w192,w239,w269,w281,w328,w354],[w192,w239,w269,w281,w350,w354,w374],[w192,w239,w269,w281,w350,w354,w387],[w192,w239,w269,w308,w319,w354,w387],[w192,w239,w269,w319,w354,w387,w397],[w192,w239,w269,w319,w385,w387],[w192,w239,w269,w350,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 310) (nx := stop_x_7) (decHints stop_P 3729 [0x4b462df0e4b13e4b,0xfa40df1e4bbdbd1e,0x2c4b6e2c0e6bb62d,0xa40df2e4b10f2e4b,0xdf3b3b50f3bbe4b,0xb9b7d3e9ba40dfa4,0xb00fe2c5e92e2c9,0x40df0e9562df110e,0xb99c62df99d40dfd,0xe33a0df3a0df2e96,0xb4b3e0b990b21f0,0xed4660b9a0f11f0e,0xe6ae94663b9b9b2c,0xb0f0b67e2ca80df0,0x62df13f1e48d6dbf,0x40dfc0f5ea40df66,0xf2c51f6e2cd62dfa,0xf34420f7c0e3182d,0xb5e2c2ea40df365,0xa40df12f0e30bb0f,0x432f441ea40df41f,0x623f0e2c77f0e2c4,0xdf9e2c8ea40df446,0x14b3b3633b4b6a80,0xd9e14e570df61f1f,0x20afe14e22e3b7e6,0x13e912e0b00fe15e,0x1f68e14e0b7e6d3e,0x627e11e29e91e26f,0xd1022df0b3630b8d,0xdf6e14e570df61c,0xe570df1e13e21efd,0x1cd01fe11e0b5e11,0x6b6b1e128e12e9ae,0x4b490df0e4b30e4b,0x14b6e120e4bf4f0e,0x2fe1de4b2e14b12c,0xb4b66be19e490df0,0x64e9b8e3b6b663e9,0xc2c9b9b3e17e3b0e,0x13e9b0e12e3b2e12,0xe5c6b6b10f5e6b8e,0x1de6b590df2e4c17,0xcfe19e590df02fe,0xe5c5e4b102df4e4b,0xe1ee4bb80df2e4b4,0x4f0ee19eb80df03f,0xe100bf0d0f02cf02,0x1e9b50f08bfcb204,0xf0e075f07b7b4e1,0xe12edb07b02e10f,0xb80dfb80df110e7b,0x11df1e19b9b085f0,0xffe122f8e1e0f11f,0xdf9b9b4ea60df3b0,0xe19b9b7d3bb5f380,0xb3ea60df3e15c5c6,0xe10e5c6e19b3b5c9,0x2ea60df22fa60df0,0x5fe12ea60df8e1,0xe1083f07b07b024f,0x8f54f200e2f0df0,0xc40df4e11e9d61f0,0x97f0c40df53f1e,0xe19d9d081f3e033f,0x63f04b0df4b0df5,0x3f1ec40df1e19d9d,0xe140f5e10ec40df5,0x66dd60e414b6604f,0x2e3b8e6d5e28e3b1,0xe3b10e602f6612e2,0xeb3363e6b3e42e24,0xb0e6b16671f661e2,0xdf4b0df4e6d223ee,0x4b0df9eeb3e0b4b0,0x10cfe25eeb0e621e,0x6bf70df0e6b16b2e,0x6b0e6d6e1a11df0e,0xefe215fe12e6b1be,0xf70df47f6b6b2e10,0xdf6bbe10e6d6e14e,0x104fe216fe11ef70,0xfae191f44f30fe2f,0x40df2e1f70dff70d,0x2fe29e131f114ec,0xdf9e11e5a0df2e1,0x5fe12e5a0df31f5a,0xe6b10e6b71f6e6b0,0x6b116b6b4ec50df0,0xcf2f7e5c1e9b4b1e,0xdfde4c2ec50df2e5,0xe9b1ec50df55fc50,0xdf1e6b5c9b9b03f3,0xba80df62e9b9ec50,0xe4c08fe15e6b74f6,0xb24b1e27e100fe29,0x4b23c0df0e4b30e4,0x272df0e4b0e6d7e2,0xafe202fe4b10e4b,0xde2b1f3e21e3c0df,0xd1df0b0b6e5c1e3b,0xe4c4b4b20b10f0b4,0xfe22e4c8e26b0df2,0x278f3e21e6b0df0a,0xf4b4b4e24e4b05fe,0xdf2e4b22e4b402d,0xfe22e4b3e24e4b6c,0x91df3e21e6c0df0a,0xf0b22df0f5f07e22,0x1edb5e20322df062,0x450f0f6f36f103e2,0xb5e207af0e0b4f04,0xb0df2407b02e20e7,0x6d5e2d4f226b0df6,0xfbe29af5e24056f0,0x2e3b1e20e4b9e2b3,0x3b1e4b3e23e0b2e2,0xb0e6d5e24e3b23e,0xb440e4b0b0b3e21e,0xe0b7c0df7c0df60,0xb4b1e40e4b4e2c6b,0xf440df36f8e0b4b0,0xdf2623b3b2c2c86,0x7e2c32e6c1f64e44,0x4ef60df3b8e26626,0x2df86f445e25c5c2,0xf60df3e2447d3ba7,0xb5c44e20e5c0e23e,0x60df9aff60df2243,0x21ef60df03fe22ef,0xb1e2b1f67e276f3e,0x2c4e280df6852df0,0x4e2c182df2cc1f8e,0x22291df7c3e2c0e3,0x5e2c2e280df378f3,0x16f30b0b30b26f0b,0x21e280dfb3f280df,0xf0e2c20e2c2276f2,0x8e2c2e95e2c262aa,0x2df07b07b0f5f02,0x66f20eea0df0e20e,0x5bfbaf100e6d7e2,0x98f00caf00c0c61f,0xdf20c0c5f04e23e0,0xe266f0e25b0df5b0,0xf5e20c01a1df06d5,0xf4e23a1dfbe24a1d,0x113e5b33612e840d,0xc3f660e12c2c5b5b,0xf5b0df2e5b366266,0xe5b1e840df115b0d,0xe5b0df0e166f9f66,0xb1f263e19b613e61,0xe14ed90df3e230e2,0x2fe11e20e12c226,0xe840df5e11ed90df,0x22e9be1daf01fe11,0xf0b1e4c3f65e4c9e,0x8e5c4e480df6652d,0xdf2e4ca8f4c5e2c,0xa6f480dfbe4c2e48,0x5beaf3e5b1e480df,0xfe2c5e92e2c5b,0x1eabd07b7b0bdd5f,0x2f0532df2bf20bd0,0xfcf1ea1e57f1eab6,0xd5f0aad0f0f32df,0x8b1df05b1df0e7b,0x7b02edb07b00af0e,0x84fb7f01e940df0,0xbcbcc7fbcabab98f,0xf0c6fcb1df04c0df,0xf4c0dfd8f3eaba33,0x1eab2ea1e4c0dfd6,0x7b2ea44fabfaf2af,0xf1e7bbdbd7b0bd2e,0xb221e7b942df632d,0xf1e7bebf2edb12ed,0xe7b111e7b4cf042d,0xe7b7af5e7b5b1df3,0x4f009f00e37bf0f6,0x18f00edb1afdb00,0xdfdb3af3ee40dfcb,0xe40df1e3d1edb2d1,0x91fe40df4af4bf2e,0x70df7b7b00e12e3d,0xbf00fe27b1bd00e4,0xb0af7b7b005e10ee,0xdb6e2334e1ae24e7,0x5e31306fe1d3f9e1,0xe6d4e21e3c72df2,0x310e6b772df6b6b1,0x2df8b1e3572df61e,0xe278f21e3220e312,0x3ce20b10f0b4e6b0,0xc15c1e127e16e24e,0xe1e70df15c3e28ea,0x5e15e25e5c12e5c6,0xe103fe22eacd3fac,0xc6c6c2e19e31304f,0x12e6b6cf6b6b0e12,0x222df0e3f72df0e3,0xb65f3e6bbe6c13e3,0x8e129e11e30cfe16,0x6eacee15c3e28eac,0xacce1ad1df15c5e2,0xe103fe22eacbd1df,0x2ad1df1e22eac04f,0x2efbfcd1dffbf3e1,0xf110e300fe103fe2,0x3d40dfd40df0e305,0x221e3111e3c02df3,0x2e34b8b8b1222e6c,0x30cf11f65e6b16f6,0xdf8b840df840df8b,0xb0b8bc2fc2f6c0e1,0x1e8b1e6c4e38b8b0,0xb8b2e6c1e0b0e0df,0xdf2e37bf0e313e38,0x5e6c0e3ecf2e3d40,0x12f06fe6bdbf4e6b,0x6cb9f6c6c1e31cf3,0xb8b0e6ba5f6b6b0e,0xdf7e6c8e31d1d0b0,0xb04a0dfd5f00e0e0,0x1df200e940df07b7,0x1ee1ff5f0732df8e,0xe1dfdb1018de1df8,0x6afae1df10ebfdb7,0xf1df29f7b08824f0,0x1df7b2e07b0d5f08,0x1df7b02edbb4f06f,0xdf01e940df75f07f,0xfe1fcaf03f1df9e1,0xf07cfdb8ee1df8e1,0x3e1b897f04f1df6b,0xb2f1df1f1dffe1df,0xe1b2eccf8f1b88f1,0xe8e2f1b0f1df19f1,0xfee22e7b3ebd0e12,0xf0002df005e10eeb,0xe19e27b2e1008b1d,0x8f9e1ebf6e2bdbd4,0xdf840df2206fe1e,0x4b0e20e950df4b84,0x2eb664b0e6d6e20e,0x9f5e22e4b24b4b0e,0x4b22e950df8e24bc,0xe147f82f12e239f,0x65b0eb40df4b6b6b,0xe1121df14b2e15b6,0xb302df4b4e10e4b0,0xdfee12e4b0e14b4,0x2f21128f1e3f2eb4,0xdf33114b2e196f28,0x72df239f0e21ed40,0xf10e6d5e2b1f27cd,0xb8b4b1e1872df1e3,0xf4b64b672df682f4,0x3f23230e107f8bcc,0x4b110e2291df27c7,0xe234b21f4b4c46f3,0x127e16e24ed40dfc,0xed50df0e4b5c5c1e,0x24e4bbe10e5c6e22,0xe19ed50df08fe17e,0x5c6e25ead5c5c00f,0xd5e19e22eacbe10e,0x7e211ae22eade8fa,0xe15ed40df3304fe1,0xf128f0e10e0f0df6,0xf1dfc8f7c3e1382d,0xf4e1df8d7c082dfe,0x2f37c9e12e33e1a3,0x40df0cfe1320f7c5,0x80df4b33229e11ed,0xb302df4b5cbe22e5,0x29e580df0cfe26b4,0xe4c6e273f222e5c2,0xdf4b3311e24cf2f1,0xe15b4bc9f5b2e670,0x1de670df11fe15c2,0xc0df3e1a8f2e4c7e,0x30e4b8e14b0e13e5,0xbbe1de2d11df0e4b,0xe15e208fe17e23e4,0xc5c6e24efbf3b0bf,0xf15cbe25efbfde15,0xfbf06ffbf7e1ad1d,0xefbf06fe103fe22e,0xfbf3e12ad1df2e21,0xfe103fe22efbfa1f,0xb11df0e4b30e4b0d,0xfe17e23e4bbe1de2,0xb13e4b00fe15e208,0xf4b0e30e4b64f0e4,0xe4b2e6b111e4bdb,0xe4b24b0e1c0e4b1,0x3e4b2e180df8e4b1,0x3b3b49f3b1ee60df,0xc0e180df3bdbfdbf,0x50df1c1c912df1c1,0xdf8b8edbf3b1e1ce,0x8b665ee60df2e180,0xb8b20e0b338b0b11,0xb34e0b1143e6b18,0xb26f0b0be12df0e,0x9f34b0b0bd12df2e,0x840df840df8bdbf5,0x8b0be50dfa12df8b,0xf4edbf8b8b0b0b8b,0xb180df1e8b1ee50d,0xb8b8b2ee50df1e0,0xb1e1cc8f8b2cb0f,0xb5ee50df5edbfd7f,0xc7c0e33ee60df6b6,0xdf6b6b1e6c2e31c1,0xf0bf12df331ee60,0xedbf812dfdbf30bb,0xdf1c1cc12df1c1c1,0xdf1c1c69f1c1ce50,0xdbf1c1c0b0b8be60,0xdf5ee50df1c1c8e,0xb8f1df29f7b00e18,0xe301fe7b002df2e7,0xd22df07b4a0df00,0xedb032dfdb0b70df,0xe7bbd0cb0e22df00,0xb132df0e0d00d012,0x7b201e0d1edb38fd,0x7b15edb0e7b8af0e,0xfcb1edb7b7b43f0e,0xfb70df232dff22d,0x2e7b6f1df7b2e0d3,0xf7b1e2332be7b6e2,0x2e25c1df2e7b422d,0xfde2eb81f8cfebdb,0xe9f222edb7e2052d,0x7b55f0e7bebeb8e2,0xf3f1df9e1df1e27b,0x5e209f84fb7fd22d,0xdf012dff02df2d4f,0x1df62fa81df7b932,0x5fa32df4d1e27b9d,0xe23f0df3f0df24d8,0xb32df4d6d7e266f1,0x2152df00fe24d63f,0x8e2b42df3e266f7e,0xf48fd9fc32df4d4d,0x7f1df7b0e20e4d68,0xe7b117e7b2e12e7b,0x5bc5fa32df5b3313,0xb622df7b1e1db2e1,0x252df5e18c1df2e7,0xbae12e7b3cf7b7e1,0xf7b3e1a6f2e7b5b5,0xf4f1df6bf7b7e1eb,0x118fc6fcb1dfe22d,0xe1bbbb56f8cfbb1e,0x242df15f93f1e0f4,0xdf17be7fd0f87f7b,0xfb32dfbb2e0df2e0,0xe11df1e1bbbb1a1d,0xe1352dfae153f1e1,0xe1e42df1842df06f,0xbbbd9f342dfbbbb1,0xf53fae1bbb8fe4fb,0x4e24bf2aff22df19,0x59f1e13e2b3f2e9f,0xcf50fa0f7b17f49f,0x2df220eea0df17b0,0xc40df4e23a1df2b4,0xdf0ec40df842df0e,0x2fd9f9bf722df822,0xe19c1dfac1df61fd,0x2fe11e20cfe1c4f9,0xfc7f032dfee1df20,0xf2e2adad2e19e21a,0x10e150df9e1ebfeb,0x8f132dffe1df02fe,0xe2d3f2e1e8f13afd,0x1f0df2e2adad2e17,0x3fe18e22e11f0df1,0xaffaf232df0f1df0,0xf41f35f812df9e14,0x2e1d40dfd40df11c,0x40dfe42df0ec40df,0xbf01fd42dff7f0ec,0x2df11c40dfc40df3,0x38f2f1df208fe155,0xaf052df22d1dfd6f,0xfbd1df22a1f06f29,0xf2122f252df1cd1d,0xdf5af24a1df152d,0x40f352df1c11df1f,0x31f2552dfc4f2e21,0x22e3b1e24b6e22e1,0xdf3b4b4b21e0b4e,0xf0b440e6dee24eb9,0xcfe210bdd0b372d,0x2852df3e21eb90df,0xee90df3b0ffe4c4e,0x52df6b6b0e5cee24,0x26b6b71f3b472df9,0xdf3e21ee90df0cfe,0xe6b10efe6b4e2a52,0xf0e6b690df0e6b30,0x12c16b6e120e6b5c,0x4cbe19e690df0cfe,0xb5b4e760df3b0ffe,0xc3f3b172dfd52df5,0xdf7e10e5c6e15b5b,0x1e12e760df3cf760,0xbe19e760dfae1f9f,0x3b33b4b3b33b4b3b,0xe99f1f1f2e14e26e,0x20e115fe6d02fe15,0xf231bf38b00fe15e,0xb3bf52df3b2aafe5,0xfe6dee11e99f18b8,0xf63e13e2daf21101,0x27e16e24e99f22f1,0x2b1df3e52dfc8f8b,0x1e99f1e138b4b1df,0xcd18b23f9cf8b5e1,0x3eeb0df6e15e99f1,0xfe100feb0df262df,0x99f7e1cd5e1bbf07,0x4a0df4b1e129e11e,0xfe15e206fe15e20e,0xfe10afe202fe4c00,0xf1b1df962dfdcf04,0xfe15e206fe15e2a9,0xdf3e17e21efbf04,0xfe1adad00fe22e15,0xf0b1dfbcfb02df04,0x15e206fe15e28d1d,0xf2e6b102df4b00fe,0x60df04fe6b2e660d,0xb1e9b1e660df8bf6,0xf9b9b12e6b752df6,0x91e6b021df9b9bb5,0xdf0e4bce660df2e,0xe6b1eeb42e6b3ea8,0xe230efe20cfe4cb,0xdf224e5cce090df9,0xf6572df6448e2c72,0x950df1e22e46081d,0xeb664bae24b1e21e,0x2200fe950df10fe2,0xbeb8e2d72df3e24b,0x2eeb6a7f6672df6e,0x2e24e5c225eac3e2,0x2eac052dfac22eac,0x2eac2e26eac05fe2,0xeb8e2e72df3e25c2,0x1e25c5c03f0e5ceb,0x4d1df6b44402df4b,0xb6b0b0b2e450df4b,0xb2e2c4b5e2c6b0b0,0xdff6f450df445b5,0xb5ba72df3e5b1e45,0xfc52df2c02f2e2c5,0xdf0e5bdd644b52d,0xc3a0df3e2c03fe45,0x2c0e6b3e2c182df2,0xfe4c0e4b1a4f02fe,0x12e2b669b0cfe10c,0xf3e15e7b0df0e131,0xf0e6b1e16cf1772d,0x134e16e6b26b572d,0x5e11e0b1eb40df1e,0x4feb40df15fe14b,0xe1382df1872df3e1,0xdf626672df65b5b1,0xf65e346f4bbe1aa1,0x660b317f2e36d12d,0xbf52df5b5b9acfeb,0xee9135b762df5b65,0x5e92c2e63a0df0e6,0xfa80df1e610e912c,0x21efbf1e14b3a80d,0xf04fe15e206fe15e,0xe206fe15e21e1e0d,0xafe204fe5c00fe15,0xfe17e21eac04fe10,0xac02fe19ed50df06,0x52dfac14eac6e18e,0xe12eac01fe12eac2,0x2e5c5b5b7e15eac6,0xe5c972df5c3e1eaf,0x1e540df1e15c2e12,0x15e276f2e72df0e2,0xcacf912dfa12df1e,0xdf115c0e1df7ded5,0xfe22e540dfc4f540,0x40df6e13e540df0a,0x73f3202fe1de25e5,0xe9f3e3e12df05fe3,0xdf0e22e3a52df2e3,0xe6b26b6b6c22e72,0xb6e6c03fe3262e5f,0xc1e3111e6b74f3e6,0x2fe352f30e29e6c2,0xb1e335f5e3f12df0,0x6b6cebeb582dfebe,0x669cf0e6b482df6b,0x2fe312e3862df3eb,0xa0df14e6c2cae6c0,0x132c6b74f0e6b0e3,0xf69f5e11e3b0df1e,0xbbfde1a5f77f482d,0xf8e11e3b0dfbe1,0x2df7e11e540df5e1,0xf11b9f32f582dfc1,0x2e540df552df540d,0x29e11e540df05fe1]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 100 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w12,w192,w239,w269,w281,w319,w354],[w18,w192,w239,w269,w281,w319,w354],[w20,w192,w239,w269,w319,w354],[w46,w192,w239,w269,w281,w319,w354],[w51,w192,w239,w269,w281,w319,w354],[w73,w192,w239,w269,w281,w319,w354],[w111,w192,w239,w269,w281,w319,w354],[w158,w192,w239,w269,w281,w319,w354],[w192,w217,w239,w281,w319,w354],[w192,w239,w257,w269,w281,w319,w354],[w192,w239,w269,w281,w308,w319,w354],[w192,w239,w269,w281,w317,w319,w354],[w192,w239,w269,w281,w319,w354,w374],[w192,w239,w269,w281,w319,w354,w385],[w192,w239,w269,w281,w319,w354,w387],[w192,w239,w269,w281,w350,w354],[w192,w239,w269,w319,w354,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 810 [0x9af6b1e120f4b0e1,0xdfa80df4e650df4b,0x80df8d4b66f6ba80,0xe5c1e12c2ca80dfa,0xdf50f4c11a0f4b2,0x112e5c4b4c4b3e65,0xdf41f650df11e4c,0xe1b0f1a80df1e65,0xdf1e12d0df1123f,0x7e45f1e2d0df9e65,0x60df3e14c0e120f1,0xdf4e111f0e1224ed,0xdf4e1e70df2e1aa1,0xdfe12c0f7d21ed60,0xfe00fbe19ed60df0,0xa0dfed1151f45f02,0xe45f2c2c112c1ec,0x11eca0df77fca0df,0x2c1e1811df1132f1,0x4b0e24e45f2c2c11,0xdf4bd4f87f1e201f,0x1e2c1e22e5c4ea50,0x4b2c2c8d4bf9f24f,0x3ea50dff1f4c22cd,0xb4c4b1e5c21e4c22,0xa50dfd0fa50df4c4,0xc911df22f0f3e21e,0xe28ea50df22c0f22,0x1e2c0e00f75f00f2,0x90df3e24c0e201f2,0x70df2e2a8f5e24e3,0x90df3e211f0e211e,0xe21b0fe0f15e21e3,0x2f3e20e390df10df,0x1bdbd4e1bd114e22,0x101fe298f4a0df1e,0x15e21e4a0df14c7e,0x4c4c03fe15e206fe,0x70df0e4cbd0e4cbd,0xc20e4c3a1df4c224,0x1e70df2e5ca6f2e5,0x13e4c10e4cdaf4c1,0xf6e5c4c4cf1f5e4c,0x70df81f470df5c50,0x1e15c2253f3e21e4,0x40f63f2e29e470df,0x225ebd0e4c5e1ed2,0xc2201f4b4a1dfe2f,0xc11eaf1081df15c5,0x8af30f110ee70df5,0xc4c0e14c0e120f4b,0x2cd4b55f4c21ebd4,0xf4b03f4c13ee70df,0xf3e21ebd91fbd1a0,0x9ebd1e1e70df22a7,0x2e151f2f2f31f2e2,0x191f54f97ff5f44f,0x1ebf2d0fb1f281f1,0xebd141f78f1ebf1,0x91df1ebf285f7af2,0x3f16f12c0dfebf12,0x56f2c0df26f3e211,0xb4f2e21e11e2c0df,0xc3e14c3e177f236f,0xfda0df06fe101fe4,0x24e1ee25eda0dfca,0x2e4c55f4c00fe15e,0xe4c0e00f22eb50df,0x1eb50dfb1fb50dfb,0xf0e22e4cb3f4c1e2,0xdf227d26b5c22c3,0x2e5c00f00f01feb5,0x5c0e00f0b1df00f2,0x5c4c4c61f0e4c16e,0xf2e21ef80df1e11e,0xf05fe2de14c2e274,0xdfbd2e1baf1f80d,0x3f4c06fe16e27ef8,0x7e4c2e750df2e4c0,0xdf78f750df4e4c1,0xe1e0f13a0df1e75,0xcaaf4c1e15c11b8f,0xe5c02fe750df12e4,0x3a0df3a0df3e45f1,0xdf0e5c1e133f2e4c,0xc45f5cd2f4e5ce70,0xe15e21e1d0df1e14,0xe208fe14c2e188f2,0x11a1df11d0df2e15,0x2b1df14e2bd1bd2e,0xf1131f1102fe22e1,0xf00f21e630df63,0xf00f75f00f0b1df,0xdf0e45f2c2c112c0,0x8d10f4c96fa4fa81,0xdfb4f630df4c02f,0x22f2100f00f21e63,0x11360df11e4f0e12,0xf12f2286fc1f2112,0xf205fe630df0e211,0xf2c2c20e100f00,0xf0e29e360df3e14e,0xf21e150df53f11a7,0xdd2268f48f2f0fc3,0x150df123fb8f171f,0x150df56f150df26f,0x1e70dfe70df2e22e,0x50dfc5f2e150df1e,0x32f21bfe4f2e25e1,0x630df40f11f2f2e1,0xf0e45f11e360df1e,0xdf43f65f1b1df62,0xbf111e630df36f63,0x12b1df11360df111,0x30df121f176f45f1,0xe00f5e360df119e6,0x0]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w192,w239,w269,w281,w319,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 47 [0x70df20f21fa0fb0f,0xf00f11f41f00f1e3,0x3f45f0ee80dfe70d,0xdf50f370df45f8d1,0xf12f23f00f1e370,0xdfede80dfe80df0,0x45f10fc0f45f0ee8,0xf1ee80df9e370df,0xf45f65f00f51f7d0,0xee80df45]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9259598417403150391
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 42) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127362__k13

theorem PEqualNP.Outside.V_meta_127362__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259598417403150391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259598417403150391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127362__k13.upper, PEqualNP.Outside.V_meta_127362__k13.lower⟩
