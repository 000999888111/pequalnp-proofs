import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127518__k13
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
def w0 : Nat := 3472328296227680304
def w1 : Nat := 11574427654092267680
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 12297829382473034410
def w5 : Nat := 723401728380766730
def w6 : Nat := 18229723555195321596
def w7 : Nat := 1012762419733073422
def w8 : Nat := 17216961135462248174
def w9 : Nat := 9838263505978427528
def w10 : Nat := 17506321826814554866
def w11 : Nat := 9982943851654580874
def w12 : Nat := 17680276016752031068
def w13 : Nat := 768438411859724970
def w14 : Nat := 6150885046138721628
def w15 : Nat := 70932776479359228
def w16 : Nat := 6848390681519087370
def w17 : Nat := 6182410724573992396
def w18 : Nat := 17348130476094714048
def w19 : Nat := 18085043209519168250
def w20 : Nat := 47851476196393130
def w21 : Nat := 6871471981802053468
def w22 : Nat := 18374966859414961920
def w23 : Nat := 3377751260921868
def w24 : Nat := 6868094230541131600
def w25 : Nat := 18442521884633399280
def w26 : Nat := 11577805405353189548
def w27 : Nat := 11577242446809702570
def w28 : Nat := 18378344610675883788
def w29 : Nat := 18377781652132396810
def w30 : Nat := 17319419590376878170
def w31 : Nat := 18432388630850633676
def w32 : Nat := 17364456273855836410
def w33 : Nat := 11576679488266215592
def w34 : Nat := 17365019232399323388
def w35 : Nat := 5788339744133107796
def w36 : Nat := 1084258154755919628
def w37 : Nat := 5835065303242526970
def w38 : Nat := 11574990612635754658
def w39 : Nat := 17723060866057041396
def w40 : Nat := 11936409997554394534
def w41 : Nat := 6171714512247739814
def w42 : Nat := 18445899635894321148
def w43 : Nat := 765623619142290080
def w44 : Nat := 17676898265491109200
def w45 : Nat := 12295014589755599520
def w46 : Nat := 6147507294877799760
def w47 : Nat := 1075250818060127980
def w48 : Nat := 17294086455919964160
def w49 : Nat := 17297464207180886028
def w50 : Nat := 18445336677350834170
def w51 : Nat := 17296901248637399050
def w52 : Nat := 11532205763330744330
def w53 : Nat := 1148435428713435120
def w54 : Nat := 12680641192044179450
def w55 : Nat := 3688504376926679856
def w56 : Nat := 14987082344710328316
def w57 : Nat := 13838646915996893196
def w58 : Nat := 1075813776603614958
def w59 : Nat := 18443084843176886258
def w60 : Nat := 15983518966682279376
def w61 : Nat := 4966420270642119916
def w62 : Nat := 18082228416801733360
def w63 : Nat := 6123863036051346684
def w64 : Nat := 12249977906276641280
def w65 : Nat := 18422818335611355050
def w66 : Nat := 18158790778715962368
def w67 : Nat := 11595820078744772844
def w68 : Nat := 6866968313454157644
def w69 : Nat := 6655295901103053916
def w70 : Nat := 57421771435671756
def w71 : Nat := 17577817561837401072
def w72 : Nat := 12288259087233755784
def w73 : Nat := 191968863329059498
def w74 : Nat := 6195921729617679868
def w75 : Nat := 6192543978356758000
def w76 : Nat := 6195358771074192890
def w77 : Nat := 2814792717434890
def w78 : Nat := 70369817935872250
def w79 : Nat := 67555025218437360
def w80 : Nat := 12252792698994076170
def w81 : Nat := 12153149036796881064
def w82 : Nat := 12250540864820128258
def w83 : Nat := 14973571339666640844
def w84 : Nat := 45036683478958240
def w85 : Nat := 17316604797659443280
def w86 : Nat := 1120287501539086220
def w87 : Nat := 12649678472152395660
def w88 : Nat := 5787213827046133840
def w89 : Nat := 5826620925090222300
def w90 : Nat := 12252229740450589192
def w91 : Nat := 6126114870225294596
def w92 : Nat := 11578931322440163504
def w93 : Nat := 18394107449893519172
def w94 : Nat := 6191981019813271022
def w95 : Nat := 12659248767391674286
def w96 : Nat := 17721934948970067440
def w97 : Nat := 18301782248761654780
def w98 : Nat := 18436892299198529500
def w99 : Nat := 12658122850304700330
def w100 : Nat := 18422255377067868072
def w101 : Nat := 18398611118241414996
def w102 : Nat := 47288517652906152
def w103 : Nat := 6076574518398440532
def w104 : Nat := 1151813179974356988
def w105 : Nat := 12321473641299487486
def w106 : Nat := 48977393283367086
def w107 : Nat := 23644258826453076
def w108 : Nat := 18086169126606142206
def w109 : Nat := 18375529817958448898
def w110 : Nat := 45599642022445218
def w111 : Nat := 12316407014408104684
def w112 : Nat := 17216398176918761196
def w113 : Nat := 1151250221430870010
def w114 : Nat := 15986896717943201244
def w115 : Nat := 6150322087595234650
def w116 : Nat := 12298392341016521388
def w117 : Nat := 18396359284067467084
def w118 : Nat := 17362204439681888498
def w119 : Nat := 17365582190942810366
def w120 : Nat := 3940709804408846
def w121 : Nat := 66992066674950382
def w122 : Nat := 1080880403494997760
def w123 : Nat := 17213020425657839328
def w124 : Nat := 16208139425533583598
def w125 : Nat := 18384537154654240546
def w126 : Nat := 68117983761924338
def w127 : Nat := 17447774138291909154
def w128 : Nat := 2459565876494606882
def w129 : Nat := 2518113565017252594
def w130 : Nat := 17207390840222969548
def w131 : Nat := 17072280789786094828
def w132 : Nat := 66429108131463404
def w133 : Nat := 18420003542893920160
def w134 : Nat := 18373840942327987964
def w135 : Nat := 21392424652505164
def w136 : Nat := 3674993371882992384
def w137 : Nat := 12943542831852598176
def w138 : Nat := 9847833801217706154
def w139 : Nat := 1083695196212432650
def w140 : Nat := 18070969245931993800
def w141 : Nat := 14482108531202509050
def w142 : Nat := 14770906264011328764
def w143 : Nat := 17352634144442609872
def w144 : Nat := 14766402595663432940
def w145 : Nat := 868082074056920076
def w146 : Nat := 18220716218499529948
def w147 : Nat := 17709549861013353924
def w148 : Nat := 3511172435728281786
def w149 : Nat := 38844139500601482
def w150 : Nat := 18388477864458649392
def w151 : Nat := 6144129543616877892
def w152 : Nat := 3722844848079385514
def w153 : Nat := 1128731879691390890
def w154 : Nat := 61925439783567580
def w155 : Nat := 18397485201154441040
def w156 : Nat := 39407098044088460
def w157 : Nat := 3544386989794013488
def w158 : Nat := 12176793295623334140
def w159 : Nat := 6124988953138320640
def w160 : Nat := 8309268101867795280
def w161 : Nat := 18084480250975681272
def w162 : Nat := 12320347724212513530
def w163 : Nat := 17940925822386501882
def w164 : Nat := 11718545041224934048
def w165 : Nat := 4921383587163161676
def w166 : Nat := 17072843748329581806
def w167 : Nat := 2315448489361940514
def w168 : Nat := 14766965554206919918
def w169 : Nat := 9570295239278626
def w170 : Nat := 15914838024376868060
def w171 : Nat := 11596945995831746800
def w172 : Nat := 18216212550151634124
def w173 : Nat := 18446462603027742720
def w174 : Nat := 18374967890207113200
def w175 : Nat := 18446650250148948650
def w176 : Nat := 187647121205930
def w177 : Nat := 264913582878960
def w178 : Nat := 3617008641903833650
def w179 : Nat := 13455272147882261178
def w180 : Nat := 15982393049595305420
def w181 : Nat := 18374403900871474942
def w182 : Nat := 18441958926089912302
def w183 : Nat := 1157442765409226768
def w184 : Nat := 1224997790627664128
def w185 : Nat := 12659524727630441130
def w186 : Nat := 18379188984066604800
def w187 : Nat := 12297641735351828480
def w188 : Nat := 6148820867675914240
def w189 : Nat := 1085086035472220160
def w190 : Nat := 18446518824149660450
def w191 : Nat := 3684563667122271010
def w192 : Nat := 55190329766450
def w193 : Nat := 15987178124200500684
def w194 : Nat := 275951648832250
def w195 : Nat := 17361588498421825728
def w196 : Nat := 52982716575792
def w197 : Nat := 144734221745926914
def w198 : Nat := 18302009641510227148
def w199 : Nat := 723455604450540298
def w200 : Nat := 18446687779573189836
def w201 : Nat := 56221121917730
def w202 : Nat := 18446550907555369040
def w203 : Nat := 2459584568192283426
def w204 : Nat := 18446705440478715100
def w205 : Nat := 12297848074170710954
def w206 : Nat := 14757448172964740332
def w207 : Nat := 18446691086698008526
def w208 : Nat := 17361588567141302480
def w209 : Nat := 15987177093408349404
def w210 : Nat := 2459583537400132146
def w211 : Nat := 18446706471270866380
def w212 : Nat := 6148914326164296960
def w213 : Nat := 14757448241684217084
def w214 : Nat := 1229782865232859392
def w215 : Nat := 17723342323853948400
def w216 : Nat := 18302063723738430972
def w217 : Nat := 12153149397574134012
def w218 : Nat := 3544668464770789680
def w219 : Nat := 17072280858505571580
def w220 : Nat := 281062659915680
def w221 : Nat := 13527612247705893802
def w222 : Nat := 6872316011595390720
def w223 : Nat := 18446740762289765628
def w224 : Nat := 11574532107696930720
def w225 : Nat := 14757451480089559022
def w226 : Nat := 281105609588650
def w227 : Nat := 18446556061516125440
def w228 : Nat := 6148895926524396612
def w229 : Nat := 3689311212303225088
def w230 : Nat := 18446668941846625194
def w231 : Nat := 11574427997689651440
def w232 : Nat := 17216979827159924718
def w233 : Nat := 12297922840961417130
def w234 : Nat := 17654379923751630080
def w235 : Nat := 3689348604288512770
def w236 : Nat := 18446689987186380494
def w237 : Nat := 14757449135037414860
def w238 : Nat := 18446473641093696010
def w239 : Nat := 144171263202439936
def w240 : Nat := 53876069773568
def w241 : Nat := 723454711097342522
def w242 : Nat := 18446742978492890880
def w243 : Nat := 17723341293061797120
def w244 : Nat := 18446518686710706946
def w245 : Nat := 723671108729634570
def w246 : Nat := 281397667364846
def w247 : Nat := 723407225938906890
def w248 : Nat := 14757412919873166556
def w249 : Nat := 88304527626320
def w250 : Nat := 17339123139398922400
def w251 : Nat := 14974134298210127822
def w252 : Nat := 17362995890485575876
def w253 : Nat := 18446743708637331370
def w254 : Nat := 3689348741727466274
def w255 : Nat := 242837450972380
def w256 : Nat := 14974415764596969420
def w257 : Nat := 1085102528146640640
def w258 : Nat := 18446725308997431022
def w259 : Nat := 17361464872083148880
def w260 : Nat := 18446479138651836170
def w261 : Nat := 18446655747707088810
def w262 : Nat := 264569985495200
def w263 : Nat := 52913997099040
def w264 : Nat := 6148909172203540560
def w265 : Nat := 18446727516610621680
def w266 : Nat := 12297917687000660730
def w267 : Nat := 18441906012092813262
def w268 : Nat := 18422553765625859850
def w269 : Nat := 14757398566092459982
def w270 : Nat := 92719754007636
def w271 : Nat := 6148914618222073156
def w272 : Nat := 6148914669761680720
def w273 : Nat := 12297829726070418170
def w274 : Nat := 4919149413894739028
def w275 : Nat := 1085100380662992140
def w276 : Nat := 3689346602833752368
def w277 : Nat := 14757430649498168572
def w278 : Nat := 176952652636400
def w279 : Nat := 18446650593746332410
def w280 : Nat := 12297791853048793224
def w281 : Nat := 3689330118749266482
def w282 : Nat := 14757413950665317836
def w283 : Nat := 18446738554676574970
def w284 : Nat := 93750546158916
def w285 : Nat := 3689347710935314994
def w286 : Nat := 93458488382720
def w287 : Nat := 18446556353573901636
def w288 : Nat := 278159262022908
def w289 : Nat := 18446744000695107566
def w290 : Nat := 18446687487515413640
def w291 : Nat := 18446475848706886668
def w292 : Nat := 18446654665375329966
def w293 : Nat := 17578661651760280482
def w294 : Nat := 205308026731194
def w295 : Nat := 18229723538015452408
def w296 : Nat := 1085155485093412650
def w297 : Nat := 18446667911054473914
def w298 : Nat := 18374967589559402410
def w299 : Nat := 18446479095702163200
def w300 : Nat := 18446655017562648320
def w301 : Nat := 14770943655996616446
def w302 : Nat := 67741985144875770
def w303 : Nat := 18229538115687306324
def w304 : Nat := 18446463633819894000
def w305 : Nat := 3689311281022701840
def w306 : Nat := 14757432857111359230
def w307 : Nat := 187990718589690
def w308 : Nat := 12297828652328593920
def w309 : Nat := 9838263798036203724
def w310 : Nat := 4919131752989213764
def w311 : Nat := 2314885599537930288
def w312 : Nat := 8463799925702227248
def w313 : Nat := 270411141019120
def w314 : Nat := 2531906045037716258
def w315 : Nat := 17072298381972143340
def w316 : Nat := 11574515615022510240
def w317 : Nat := 14902076704155422670
def w318 : Nat := 18446743854666219468
def w319 : Nat := 3689348595698578176
def w320 : Nat := 16131858461286719436
def w321 : Nat := 56083682964226
def w322 : Nat := 280418414821130
def w323 : Nat := 14757451334060670924
def w324 : Nat := 280375465148160
def w325 : Nat := 18446743021442563850
def w326 : Nat := 269380348867840
def w327 : Nat := 14902075604643794638
def w328 : Nat := 6870909023258566490
def w329 : Nat := 3689292520605548544
def w330 : Nat := 18446556405113509200
def w331 : Nat := 16535624093450
def w332 : Nat := 1083871805267685290
def w333 : Nat := 176609055252640
def w334 : Nat := 3689295827730367234
def w335 : Nat := 15046755950319947984
def w336 : Nat := 4556251984700313354
def w337 : Nat := 3689345503322124336
def w338 : Nat := 18446463333172183210
def w339 : Nat := 18446687925602077934
def w340 : Nat := 18446733014168761840
def w341 : Nat := 281406257299440
def w342 : Nat := 3689330050029789730
def w343 : Nat := 18446725377716907774
def w344 : Nat := 17361641137541017760
def w345 : Nat := 1085102571096313610
def w346 : Nat := 18446674533894045888
def w347 : Nat := 18446720893771049706
def w348 : Nat := 4557430798604517162
def w349 : Nat := 14757394966909865096
def w350 : Nat := 3472328571105587312
def w351 : Nat := 17361652519204354810
def w352 : Nat := 18446463676769566970
def w353 : Nat := 1080880446444670730
def w354 : Nat := 1081057055499923370
def w355 : Nat := 1081056325355482880
def w356 : Nat := 13548397028975154
def w357 : Nat := 14757432788391882478
def w358 : Nat := 37529424241186
def w359 : Nat := 18446687985731620092
def w360 : Nat := 18446706539990343132
def w361 : Nat := 37598143717938
def w362 : Nat := 17216960989433360076
def w363 : Nat := 17361640450346250240
def w364 : Nat := 17289301304005357550
def w365 : Nat := 12659530225188581290
def w366 : Nat := 3399988067555028770
def w367 : Nat := 6510615555426900570
def w368 : Nat := 17699416607230588320
def w369 : Nat := 17723071912712929280
def w370 : Nat := 18422630688490149120
def w371 : Nat := 3467824627879784480
def w372 : Nat := 93802085766480
def w373 : Nat := 13889313184910721216
def w374 : Nat := 18374779942438196480
def w375 : Nat := 67555068168110330
def w376 : Nat := 18442521197438631760
def w377 : Nat := 17294087143114731680
def w378 : Nat := 18442334280461866320
def w379 : Nat := 6845575888801652480
def w380 : Nat := 18446639212082995360
def w381 : Nat := 11038065953290
def w382 : Nat := 17361553176610775200
def w383 : Nat := 1085097073538173450
def w384 : Nat := 12297818344407081120
def w385 : Nat := 12297652773417781770
def w386 : Nat := 18446744069414584320

def s0_T : Nat := 10416984888683040912
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [16,128]
def s0_QM : List Nat := [1,8,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,2,1]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w2,w3],[w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 17795682518166861558
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16,128]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 4 2 4 85 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_1 : List (List Nat) := [[w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w3,w6],[w5,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 14033993530586874562
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,64,128]
def s2_QM : List Nat := [1,4,8,16,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,2,1]]
def s2_d_1 : List (List Nat) := [[w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w8,w3],[w5,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9114861777597660798
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s3_d_2 : List (List Nat) := [[w9,w8,w3],[w4,w2,w10],[w11,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w9,w4,w2,w3],[w4,w2,w8,w3],[w5,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 4 [8448]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 3 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 12 [205163978892336]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 6914819789650550774
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,4,[2,3,0],true),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(12297829382473034410,4,[1,2,3],true),(3689348814741910323,5,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(3,0,2)]),(0,[(3,1,2),(0,0,2)]),(1,[(1,0,2),(2,1,2)]),(2,[(1,1,2),(2,0,2)]),(1,[(2,0,2),(1,1,2)]),(3,[(1,0,2),(2,3,1)]),(3,[(1,0,1),(2,3,2)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(4,[(2,0,1),(1,3,2)]),(4,[(2,0,2),(1,3,1)]),(1,[(1,1,2)]),(2,[(2,1,2),(1,0,2)]),(2,[(2,1,2)]),(2,[]),(4,[(3,1,2),(3,3,0)]),(4,[(2,1,2),(3,3,0)]),(0,[]),(4,[(1,1,2),(0,1,2)]),(4,[]),(1,[(2,0,2)]),(1,[(2,1,2)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(0,[(3,1,2)]),(0,[(0,0,2)]),(2,[(2,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2)]),(3,[(1,0,2)]),(0,[(3,0,2)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(0,0,1),(1,0,1)]),(4,[(2,0,2)]),(1,[]),(4,[(2,0,1),(3,3,2)]),(4,[(3,1,2)]),(3,[(2,0,2)]),(4,[(3,0,1),(1,3,2)]),(4,[(3,0,2),(3,3,1)]),(4,[(2,1,2),(1,3,0)]),(4,[(2,1,2)]),(4,[(1,0,2)]),(4,[(0,1,2)]),(4,[(1,0,1)]),(4,[(0,0,1)]),(3,[]),(4,[(0,0,2)]),(4,[(3,0,2),(1,3,1)]),(4,[(1,1,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[2]],[1,2,4,5,6,7,8,9,10,11,12,14],[0,3,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,16,32,64,128,256,512,1024,2048,4096,16384]
def s4_QM : List Nat := [1,8,8192,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 51 51 15 12 4 16 18764998447377 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[14,17,21,19,35,22,8,20,11,24,47,4,29,34,25,6],[1,13,50,38,7,72,2,10,26,42,45,46,3,28,5,32],[9,18,52,101,55,71,74,77,51,67,73,75,76,80,27,62],[66,15,81,31,91,54,56,59,97,98,104,107,108,60,84,87],[106,43,92,94,53,95,96,100,61,105,78,82,83,88,23,68],[102,126,131,155,206,207,276,93,57,58,103,110,70,79,85,86],[89,90,226,65,30,114,118,123,132,136,127,157,183,192,193,63],[64,224,69,121,128,130,133,140,145,147,150,154,39,162,41,164],[171,175,179,180,184,196,197,200,202,182,286,16,109,111,232,230],[234,278,282,115,116,119,296,129,134,135,137,139,141,120,143,144],[146,151,153,325,40,165,168,176,178,44,185,186,187,188,189,190],[194,195,198,199,203,204,205,211,214,215,219,113,99,112,450,220],[12,225,229,250,264,274,233,277,280,273,281,117,293,125,138,142],[148,149,327,328,329,302,156,307,158,308,161,159,309,332,166,167],[314,338,320,311,346,312,191,201,208,209,212,213,323,216,217,324],[358,359,172,461,235,263,279,297,582,222,227,238,244,258,259,261],[242,265,33,272,288,289,291,36,290,122,37]]
def s4_d_1 : List (List Nat) := [[w4,w12],[w13,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2_0 : List (List Nat) := [[w15,w16,w2],[w15,w16,w6],[w15,w16],[w17,w18,w19],[w20,w21,w22],[w20,w21],[w23,w20,w24],[w20,w21,w25],[w20,w26,w25],[w27,w19,w28],[w27,w6,w29],[w4,w30,w31],[w27,w32,w28],[w33,w34,w29],[w35,w34,w29],[w20,w36,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2_0 : LevelN true s4_T 2 s4_d_2_0 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [1974438199519]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_d_2_1 : List (List Nat) := [[w20,w36,w21],[w38,w39,w22],[w40,w3,w22],[w41,w3,w22],[w27,w28,w42],[w43,w4,w42],[w23,w4,w44],[w13,w45,w42],[w23,w13,w46],[w47,w4,w25],[w14,w4,w48],[w4,w49,w50],[w4,w51,w42],[w46,w4,w49],[w52,w2,w42],[w52,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2_1 : LevelN true s4_T 2 s4_d_2_1 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 10 [8997272298924596252,56348]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_d_2_2 : List (List Nat) := [[w53,w54,w42],[w53,w52,w42],[w52,w4,w42],[w52,w42],[w23,w52,w25],[w55,w52,w2],[w52,w56,w25],[w52,w57,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2_2 : LevelN true s4_T 2 s4_d_2_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [505199388]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_d_2 : List (List Nat) := (s4_d_2_0 ++ (s4_d_2_1 ++ s4_d_2_2))
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := (LevelN_append s4_l_2_0 (LevelN_append s4_l_2_1 s4_l_2_2))
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 40 = s4_d_2.length := rfl
def s4_d_3_0 : List (List Nat) := [[w58,w4,w2,w25],[w4,w2,w48,w59],[w27,w2,w10,w22],[w4,w2,w60,w48],[w20,w36,w4,w3],[w61,w4,w3,w22],[w4,w3,w62,w28],[w63,w1,w4,w22],[w1,w64,w4,w42],[w37,w2,w3,w31],[w37,w3,w31],[w15,w1,w2,w65],[w17,w3,w19,w31],[w1,w66,w6,w65],[w1,w22,w65,w42],[w15,w1,w6,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_0 : LevelN true s4_T 3 s4_d_3_0 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 21 [1012075488253582347,12810506379462833935,2194306102314427]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_1 : List (List Nat) := [[w15,w1,w22,w65],[w15,w1,w65],[w63,w3,w19,w22],[w67,w3,w22,w65],[w1,w34,w22,w65],[w20,w1,w4,w42],[w20,w68,w4,w3],[w20,w1,w32,w31],[w20,w69,w6,w22],[w20,w1,w22,w42],[w20,w1,w42],[w20,w15,w1,w22],[w20,w68,w3,w22],[w20,w1,w31,w25],[w20,w68,w3,w31],[w20,w67,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_1 : LevelN true s4_T 3 s4_d_3_1 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 19 [14677736656263166748,13527640860745117875,15052981]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_2 : List (List Nat) := [[w20,w1,w34,w22],[w20,w70,w1,w25],[w20,w1,w2,w71],[w20,w24,w2,w25],[w20,w1,w25,w42],[w23,w20,w1,w25],[w17,w72,w4,w3],[w17,w4,w18,w3],[w73,w1,w6,w22],[w74,w4,w3],[w63,w4,w3,w25],[w67,w4,w22,w25],[w23,w75,w4,w3],[w76,w2,w3,w25],[w23,w1,w22,w50],[w77,w1,w22,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_2 : LevelN true s4_T 3 s4_d_3_2 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 18 [6615191904950357595,7714561643198995743,30129622]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_3 : List (List Nat) := [[w74,w4,w3,w25],[w26,w4,w22,w25],[w78,w4,w3,w42],[w79,w4,w34,w65],[w78,w4,w3,w28],[w70,w80,w3,w65],[w78,w72,w3,w31],[w15,w81,w3,w65],[w78,w4,w18,w31],[w78,w36,w4,w3],[w78,w36,w4,w31],[w15,w82,w3,w65],[w78,w36,w4,w22],[w78,w4,w83,w3],[w27,w2,w3,w29],[w20,w80,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_3 : LevelN true s4_T 3 s4_d_3_3 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 14 [13902819538691411437,39636242194500539]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_4 : List (List Nat) := [[w4,w2,w30,w22],[w84,w4,w32,w31],[w20,w4,w32,w28],[w20,w36,w4,w32],[w70,w80,w3,w29],[w4,w3,w32,w28],[w4,w3,w34,w29],[w4,w32,w28],[w79,w4,w32,w31],[w15,w4,w3,w29],[w20,w45,w3,w31],[w77,w4,w85,w31],[w77,w4,w3,w28],[w20,w4,w85,w28],[w20,w86,w4,w3],[w20,w36,w4,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_4 : LevelN true s4_T 3 s4_d_3_4 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 23 [17433633786746997837,16212906656139012875,13599943830492203916,0]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_5 : List (List Nat) := [[w20,w5,w4,w42],[w20,w37,w3,w31],[w20,w87,w2,w3],[w20,w36,w88,w2],[w20,w87,w3,w22],[w20,w36,w88,w22],[w20,w87,w3,w31],[w20,w87,w3],[w20,w36,w88,w31],[w20,w36,w88],[w20,w89,w3,w22],[w20,w90,w3,w28],[w20,w91,w3,w28],[w20,w92,w22,w31],[w20,w36,w4,w25],[w20,w72,w3,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_5 : LevelN true s4_T 3 s4_d_3_5 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 20 [17997949109500992284,15041684239170755440,4159338250203]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_6 : List (List Nat) := [[w20,w36,w72,w3],[w20,w94,w3,w31],[w20,w92,w31],[w20,w38,w3,w31],[w20,w36,w95,w3],[w20,w36,w38,w3],[w20,w4,w34,w25],[w20,w45,w3,w42],[w20,w46,w3,w42],[w15,w4,w2,w96],[w15,w4,w3,w96],[w15,w4,w96,w6],[w15,w4,w96],[w15,w4,w96,w97],[w15,w74,w4,w3],[w89,w4,w3,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_6 : LevelN true s4_T 3 s4_d_3_6 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 11 [6560437386531900171,998491]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_7 : List (List Nat) := [[w15,w99,w2,w3],[w15,w4,w3,w100],[w15,w4,w3,w101],[w102,w4,w3,w101],[w103,w82,w3,w22],[w15,w4,w34,w25],[w15,w99,w3,w6],[w15,w99,w3],[w77,w27,w6,w22],[w15,w104,w4,w3],[w102,w105,w3,w22],[w106,w36,w4,w3],[w107,w82,w3,w22],[w33,w3,w108,w22],[w4,w3,w34,w109],[w110,w91,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_7 : LevelN true s4_T 3 s4_d_3_7 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 14 [15055833653849420047,12695384499154186591,3937012]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_8 : List (List Nat) := [[w4,w3,w34,w101],[w45,w4,w3,w28],[w27,w4,w3,w28],[w27,w3,w28],[w79,w4,w34,w42],[w4,w111,w3,w22],[w43,w4,w2,w25],[w4,w2,w44,w25],[w13,w45,w2,w25],[w13,w46,w2,w25],[w13,w4,w25,w42],[w23,w13,w4,w25],[w4,w112,w48,w25],[w45,w4,w48,w42],[w23,w4,w48,w50],[w113,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_8 : LevelN true s4_T 3 s4_d_3_8 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 26 [7758588644481437643,15689362196439417439,14756802639698840240,12316923]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_9 : List (List Nat) := [[w4,w2,w51,w25],[w77,w4,w48,w42],[w4,w114,w48,w25],[w23,w46,w4,w48],[w53,w4,w2,w42],[w104,w4,w2,w25],[w53,w4,w25,w42],[w53,w4,w42],[w104,w4,w25,w42],[w104,w4,w25],[w4,w49,w25],[w23,w53,w4,w25],[w53,w55,w4,w2],[w53,w54,w2,w25],[w53,w52,w2,w25],[w52,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_9 : LevelN true s4_T 3 s4_d_3_9 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 34 [16123692340684464887,17514237244293117904,7795151471215128370,3391763995189900898,218826236661]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_10 : List (List Nat) := [[w52,w2,w25],[w53,w4,w56,w25],[w53,w4,w57,w25],[w115,w2,w3,w22],[w14,w4,w3,w22],[w4,w116,w3,w22],[w45,w4,w3,w117],[w15,w36,w4,w25],[w27,w2,w118,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_10 : LevelN true s4_T 3 s4_d_3_10 := levelStep_fast (nl := 40) (nx := s4_x_2) (decHints s4_P 11 [3396263940398784381,29199052645]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_d_3 : List (List Nat) := (((s4_d_3_0 ++ s4_d_3_1) ++ (s4_d_3_2 ++ (s4_d_3_3 ++ s4_d_3_4))) ++ ((s4_d_3_5 ++ (s4_d_3_6 ++ s4_d_3_7)) ++ (s4_d_3_8 ++ (s4_d_3_9 ++ s4_d_3_10))))
set_option maxRecDepth 16384 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := (LevelN_append (LevelN_append (LevelN_append s4_l_3_0 s4_l_3_1) (LevelN_append s4_l_3_2 (LevelN_append s4_l_3_3 s4_l_3_4))) (LevelN_append (LevelN_append s4_l_3_5 (LevelN_append s4_l_3_6 s4_l_3_7)) (LevelN_append s4_l_3_8 (LevelN_append s4_l_3_9 s4_l_3_10))))
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 169 = s4_d_3.length := by decide +kernel
def s4_d_4_0 : List (List Nat) := [[w4,w2,w3,w119,w22],[w120,w4,w2,w3,w22],[w121,w4,w2,w3,w25],[w121,w122,w4,w2,w3],[w58,w4,w2,w3,w22],[w4,w2,w8,w48,w25],[w4,w2,w123,w3,w22],[w27,w2,w8,w3,w22],[w4,w2,w124,w3,w22],[w1,w4,w2,w10,w22],[w20,w4,w2,w3,w125],[w4,w2,w48,w3,w125],[w79,w4,w2,w3,w125],[w4,w2,w3,w22,w59],[w126,w4,w2,w3,w22],[w4,w2,w3,w127,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 30 [15856544358307413168,2215625963573686321,51587011]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w128,w4,w2,w48,w25],[w4,w2,w60,w3,w22],[w129,w4,w2,w3,w22],[w128,w27,w2,w3,w22],[w4,w2,w3,w32,w22],[w77,w4,w2,w3,w22],[w20,w4,w3,w6,w22],[w20,w4,w3,w31],[w20,w4,w2,w3,w25],[w1,w4,w130,w3,w22],[w20,w4,w131,w3,w22],[w132,w4,w3,w22],[w1,w4,w2,w62,w22],[w20,w4,w2,w3,w133],[w45,w4,w2,w3,w22],[w4,w3,w62,w6,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 48 [545202953891458428,14526654215788468171,1239496734751158825,244066508339301195]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_2 : List (List Nat) := [[w70,w4,w3,w22,w133],[w4,w3,w62,w134,w22],[w135,w4,w3,w22,w133],[w1,w64,w4,w3,w31],[w1,w64,w4,w2,w25],[w37,w2,w3,w22],[w1,w2,w6,w22,w65],[w1,w6,w22,w65],[w1,w3,w22,w65,w31],[w70,w1,w3,w22,w65],[w1,w2,w22,w65,w25],[w1,w4,w2,w32,w22],[w20,w1,w4,w6,w22],[w20,w1,w4,w3,w31],[w20,w1,w4,w2,w25],[w20,w1,w2,w32,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_2 : LevelN true s4_T 4 s4_d_4_2 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 69 [15974697990110779183,8488579070971083763,8618653633748275063,6868767195320866703,6287586680474915828,774952337372401627,12347946051572906971,13595050106015563721,5]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_3 : List (List Nat) := [[w20,w1,w2,w6,w22],[w20,w1,w6,w22],[w20,w1,w2,w3,w31],[w20,w1,w3,w22,w31],[w20,w1,w3,w31],[w20,w70,w1,w3,w22],[w20,w136,w1,w2,w3],[w20,w1,w2,w22,w25],[w20,w1,w2,w25],[w15,w1,w4,w2,w22],[w17,w4,w3,w31],[w1,w81,w4,w6,w22],[w1,w4,w66,w6,w22],[w1,w4,w22,w42],[w15,w1,w4,w6,w22],[w15,w1,w4,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_3 : LevelN true s4_T 4 s4_d_4_3 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 106 [15399901520970845787,15145324202261806273,13246178026011611314,1292567180964840880,3242692006051516171,6576084381696381711,3725834080596313103,3403968091879895043,6039110689672344534,5544978507591139229,6718012480263040973,5413999594079724091,326165077996]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_4 : List (List Nat) := [[w63,w4,w2,w3,w22],[w63,w4,w3,w6,w22],[w63,w4,w3,w22],[w1,w4,w22,w31,w25],[w67,w4,w3,w22],[w1,w4,w34,w22],[w70,w1,w4,w22,w25],[w4,w137,w2,w3,w22],[w138,w1,w2,w3,w22],[w1,w4,w2,w71,w22],[w75,w4,w2,w3,w25],[w1,w2,w22,w25,w50],[w77,w1,w2,w22,w25],[w1,w4,w22,w25,w42],[w23,w1,w4,w22,w25],[w81,w2,w3,w19,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_4 : LevelN true s4_T 4 s4_d_4_4 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 87 [15219419649203752995,1005938188878832227,134833943976758159,2239118192921522902,14011530507131715824,3526383933236908538,17303871208062729009,566728947942817549,17095941270472152876,15934291349788475634,6095]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_5 : List (List Nat) := [[w81,w3,w19,w6,w22],[w78,w4,w3,w6,w22],[w4,w3,w19,w22,w42],[w15,w4,w3,w19,w22],[w4,w3,w34,w22,w65],[w70,w79,w4,w3,w65],[w70,w139,w4,w3,w22],[w81,w2,w3,w22,w65],[w15,w4,w2,w3,w65],[w78,w4,w2,w3,w31],[w4,w2,w3,w140,w22],[w81,w3,w6,w22,w65],[w4,w18,w19,w22,w31],[w15,w4,w3,w22,w65],[w15,w4,w3,w6,w65],[w15,w4,w3,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_5 : LevelN true s4_T 4 s4_d_4_5 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 70 [10589475154293487919,7693919906088666684,18253639821741204767,5553461003855838044,18126730182192857905,2057905811842088082,212990133848575837,13144798623130405649,1272509620]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_6 : List (List Nat) := [[w78,w4,w3,w22,w31],[w78,w4,w3,w31],[w4,w3,w140,w22,w31],[w4,w3,w34,w19,w22],[w70,w78,w4,w3,w22],[w4,w141,w2,w3,w22],[w78,w136,w4,w2,w3],[w45,w2,w3,w19,w22],[w78,w4,w2,w3,w25],[w27,w2,w3,w19,w22],[w4,w142,w3,w22,w65],[w79,w139,w4,w2,w22],[w20,w72,w2,w3,w22],[w20,w4,w2,w118,w22],[w20,w4,w2,w143,w22],[w20,w80,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_6 : LevelN true s4_T 4 s4_d_4_6 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 48 [3677665940833679800,68044441207376667,12834006800788426636,17459097759549698161,17553284331222922744,667509]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_7 : List (List Nat) := [[w20,w4,w144,w3,w22],[w84,w4,w2,w32,w22],[w84,w20,w4,w3,w31],[w77,w4,w2,w3,w29],[w20,w145,w4,w32,w22],[w20,w4,w3,w32,w31],[w20,w4,w2,w32,w25],[w20,w4,w2,w3,w29],[w27,w2,w3,w32,w22],[w4,w3,w32,w6,w22],[w70,w4,w3,w22,w29],[w70,w4,w3,w29],[w4,w3,w32,w22,w31],[w70,w4,w3,w32,w22],[w4,w2,w3,w29,w25],[w79,w4,w2,w32,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_7 : LevelN true s4_T 4 s4_d_4_7 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 58 [11110263699737900537,17992055495010639659,17510729494014508181,16556036916713928348,13524615095242425328,12799163043680069115,14660891368032570545,49904]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_8 : List (List Nat) := [[w20,w45,w2,w3,w22],[w77,w4,w2,w85,w22],[w77,w20,w4,w3,w31],[w77,w45,w2,w3,w22],[w77,w4,w3,w6,w22],[w77,w70,w4,w3,w22],[w20,w4,w3,w146,w22],[w20,w145,w4,w85,w22],[w20,w4,w85,w3,w31],[w20,w4,w2,w85,w25],[w20,w5,w4,w3,w31],[w20,w5,w4,w2,w25],[w20,w37,w2,w3,w22],[w20,w88,w2,w3,w31],[w20,w88,w3,w22,w31],[w20,w88,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_8 : LevelN true s4_T 4 s4_d_4_8 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 53 [18280849080577894899,10663601957238502241,738526537334851103,8210190604762549211,11229157494473174789,13623120398654629360,500146620725588704,3135]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_9 : List (List Nat) := [[w20,w70,w88,w3,w22],[w20,w136,w88,w2,w3],[w102,w4,w2,w3,w22],[w4,w2,w3,w147,w22],[w20,w81,w2,w3,w22],[w102,w4,w3,w6,w22],[w4,w3,w147,w22,w31],[w20,w81,w3,w6,w22],[w20,w103,w3,w6,w22],[w20,w4,w3,w6,w25],[w20,w122,w4,w3,w6],[w20,w4,w3,w22,w42],[w20,w4,w3,w42],[w20,w15,w4,w3,w22],[w20,w4,w3,w22,w28],[w20,w4,w3,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_9 : LevelN true s4_T 4 s4_d_4_9 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 68 [17334930676061925275,10887114487787226572,7358170761823164017,11028033442925951382,16625281012474362268,10664295137362774513,705155240928414515]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_10 : List (List Nat) := [[w20,w145,w4,w3,w25],[w20,w145,w122,w4,w3],[w148,w4,w2,w3,w22],[w149,w4,w2,w3,w22],[w20,w4,w2,w3,w150],[w20,w36,w4,w2,w3],[w20,w72,w3,w22,w31],[w20,w151,w3,w22,w31],[w20,w4,w3,w31,w25],[w20,w79,w4,w3,w31],[w20,w36,w4,w3,w22],[w20,w4,w3,w93,w31],[w20,w72,w4,w3,w31],[w20,w72,w3,w31],[w20,w151,w3,w31],[w20,w4,w18,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_10 : LevelN true s4_T 4 s4_d_4_10 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 74 [10892368230299629858,9801080803904282373,14047213032689540909,3398952863868361263,12697177391187097278,1948663731940498321,1953167075497099161,43925539218956043]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_11 : List (List Nat) := [[w20,w36,w4,w3,w31],[w20,w36,w4,w3],[w20,w4,w3,w34,w22],[w20,w70,w4,w3,w25],[w20,w152,w4,w2,w3],[w20,w4,w2,w3,w71],[w20,w45,w2,w3,w25],[w20,w46,w2,w3,w25],[w20,w4,w3,w25,w42],[w23,w20,w4,w3,w25],[w20,w4,w142,w3,w22],[w20,w153,w4,w2,w3],[w20,w4,w83,w3],[w154,w4,w3,w22],[w4,w2,w3,w155,w31],[w4,w3,w96,w6,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_11 : LevelN true s4_T 4 s4_d_4_11 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 72 [13394814080354729935,10439175686264649398,17493090032511138200,17975821222599008181,8867311652789481520,4576202919568246815,12682302722727835389,17453896142824444080,16968496006]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_12 : List (List Nat) := [[w4,w3,w155,w31],[w70,w4,w3,w22,w155],[w70,w4,w3,w155],[w0,w4,w2,w96,w22],[w4,w3,w96,w97,w22],[w156,w4,w3,w22,w155],[w4,w2,w3,w155,w98],[w4,w3,w155,w98],[w156,w4,w3,w155],[w157,w4,w2,w96,w22],[w158,w4,w2,w3,w22],[w15,w159,w4,w2,w3],[w158,w4,w3,w6,w22],[w158,w4,w3,w22],[w15,w159,w4,w3,w6],[w15,w159,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_12 : LevelN true s4_T 4 s4_d_4_12 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 95 [9478379155339870648,13153644692163991602,13296581121622949686,5703984411713245617,11457780373284778529,3396241583723353850,7176190690423152115,4424445717404144978,13146278865873608095,16072867021774143332,1765681]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_13 : List (List Nat) := [[w89,w4,w3,w22],[w160,w4,w2,w3,w22],[w88,w138,w2,w3,w22],[w4,w2,w3,w161,w22],[w15,w4,w2,w3,w25],[w162,w2,w3,w22,w31],[w27,w2,w3,w6,w22],[w79,w36,w4,w2,w22],[w38,w4,w2,w3,w22],[w4,w3,w161,w22,w31],[w15,w81,w4,w3,w22],[w4,w3,w39,w22,w31],[w4,w3,w6,w101],[w92,w4,w22,w31],[w15,w103,w4,w3,w22],[w45,w4,w3,w6,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_13 : LevelN true s4_T 4 s4_d_4_13 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 71 [8037562704439955251,12620017523945972497,2158269656029918930,2158988878993600724,6155930169161093059,9491401339164630933,12638141147473972763,2158567982466281140,98]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_14 : List (List Nat) := [[w4,w18,w22,w31,w25],[w4,w3,w22,w25,w42],[w15,w4,w3,w6,w25],[w15,w4,w3,w22,w25],[w15,w4,w3,w25],[w162,w3,w22,w31],[w27,w4,w3,w6,w22],[w27,w3,w6,w22],[w79,w36,w4,w22,w31],[w79,w36,w4,w22],[w73,w4,w3,w6,w22],[w15,w4,w3,w22],[w38,w4,w3,w22,w31],[w102,w15,w4,w3,w22],[w15,w4,w105,w3,w22],[w107,w15,w4,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_14 : LevelN true s4_T 4 s4_d_4_14 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 87 [2550747280646219440,2644938644968879862,5899551652545698694,6122556960691932963,2158914630207303019,7401815749300570197,1307815634438009757,16088251707487679480,17459183610176183712,454765649649038621]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_15 : List (List Nat) := [[w15,w82,w4,w3,w22],[w15,w4,w3,w34,w22],[w33,w4,w3,w34,w22],[w4,w3,w34,w108,w22],[w110,w4,w3,w22,w28],[w35,w4,w3,w34,w22],[w4,w3,w34,w22,w25],[w4,w3,w28,w25],[w79,w4,w34,w22],[w4,w3,w34,w22,w42],[w70,w45,w4,w3,w22],[w70,w162,w3,w22],[w70,w80,w4,w3,w22],[w70,w80,w3,w22],[w4,w2,w3,w163,w22],[w164,w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_15 : LevelN true s4_T 4 s4_d_4_15 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 87 [2319094452034197071,8054398414942746355,17455230193036359900,3900727857901138548,16099228441259548152,5899471571515781457,7286651466166902270,17551919716451164479,2159672298362295581,5899469632963435749,12691948205760705071,242460]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_16 : List (List Nat) := [[w13,w4,w2,w25],[w45,w4,w2,w48,w25],[w4,w2,w48,w25,w50],[w77,w4,w2,w48,w25],[w46,w4,w2,w48,w25],[w4,w2,w48,w25,w42],[w4,w48,w25,w42],[w23,w4,w48,w25],[w55,w4,w2,w48,w25],[w53,w4,w2,w25],[w4,w112,w3,w22,w25],[w45,w2,w3,w22,w50],[w45,w4,w3,w22,w42],[w23,w45,w4,w3,w22],[w45,w4,w112,w3,w22],[w165,w45,w4,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_16 : LevelN true s4_T 4 s4_d_4_16 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 87 [9162557494805884672,1729222856911308787,17827487576651051583,9162555883904520100,2590554313835673287,9194088558933011023,9162130029233859626,18023239816287564788,14407807818050416630,5749681098637180847,18135773764403565053,4541020130829024215,16074337718550604786,3928705]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_17 : List (List Nat) := [[w4,w3,w22,w50,w42],[w23,w4,w3,w22,w50],[w77,w46,w2,w3,w22],[w77,w4,w3,w22,w42],[w77,w23,w4,w3,w22],[w4,w114,w3,w22,w25],[w46,w4,w3,w22,w42],[w23,w46,w4,w3,w22],[w15,w4,w3,w25,w42],[w27,w2,w166,w3,w22],[w167,w27,w2,w3,w22],[w77,w27,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_17 : LevelN true s4_T 4 s4_d_4_17 := levelStep_fast (nl := 169) (nx := s4_x_3) (decHints s4_P 38 [2161117286231835103,18086983791119908768,5708016739189312420,14420328037829065579,16097685801158571187,1494274822109904]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_d_4 : List (List Nat) := ((((s4_d_4_0 ++ s4_d_4_1) ++ (s4_d_4_2 ++ s4_d_4_3)) ++ ((s4_d_4_4 ++ s4_d_4_5) ++ (s4_d_4_6 ++ (s4_d_4_7 ++ s4_d_4_8)))) ++ (((s4_d_4_9 ++ s4_d_4_10) ++ (s4_d_4_11 ++ s4_d_4_12)) ++ ((s4_d_4_13 ++ s4_d_4_14) ++ (s4_d_4_15 ++ (s4_d_4_16 ++ s4_d_4_17)))))
set_option maxRecDepth 16384 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s4_l_4_0 s4_l_4_1) (LevelN_append s4_l_4_2 s4_l_4_3)) (LevelN_append (LevelN_append s4_l_4_4 s4_l_4_5) (LevelN_append s4_l_4_6 (LevelN_append s4_l_4_7 s4_l_4_8)))) (LevelN_append (LevelN_append (LevelN_append s4_l_4_9 s4_l_4_10) (LevelN_append s4_l_4_11 s4_l_4_12)) (LevelN_append (LevelN_append s4_l_4_13 s4_l_4_14) (LevelN_append s4_l_4_15 (LevelN_append s4_l_4_16 s4_l_4_17)))))
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 284 = s4_d_4.length := by decide +kernel
def s4_d_5_0 : List (List Nat) := [[w121,w4,w2,w3,w22],[w4,w2,w8,w48,w3,w22],[w4,w2,w8,w3,w22,w25],[w79,w4,w2,w8,w3,w22],[w4,w2,w3,w10,w22],[w128,w1,w4,w2,w3,w22],[w20,w128,w4,w2,w3,w22],[w128,w4,w2,w48,w3,w22],[w128,w4,w2,w3,w22,w25],[w79,w128,w4,w2,w3,w22],[w20,w4,w2,w3,w22],[w4,w131,w3,w22],[w4,w2,w3,w62,w22],[w1,w64,w4,w2,w3,w22],[w1,w2,w3,w22,w65],[w20,w1,w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_0 : LevelN true s4_T 5 s4_d_5_0 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 260 [14826466873199756080,12759026589873410343,13621630767038271250,2098555312198775857,2387776768331993468,17442435956675662303,1378014698162853149,16112455735288527665,17515379122606377809,17514555110506828320,347510477209768144,17019456971561102385,4553462608439702514,372315262421237764,52927380137726071,6368616694899675149,2238040603309974988,13005769130835395138,1373338359156449066,12693352531671588339,13122908981926698493,17469989767458069872,11727379282685857602,14034957156163547615,14218641155518691794,3155941483948812914,62400557904011309]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_1 : List (List Nat) := [[w20,w1,w2,w3,w22],[w1,w4,w2,w6,w22],[w1,w4,w6,w22],[w1,w4,w2,w3,w22,w31],[w1,w4,w3,w22,w31],[w70,w1,w4,w3,w22],[w0,w64,w4,w2,w3,w22],[w1,w4,w2,w22,w25],[w4,w2,w3,w19,w6,w22],[w4,w3,w19,w6,w22],[w70,w4,w3,w22,w65],[w4,w2,w3,w19,w22,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_1 : LevelN true s4_T 5 s4_d_5_1 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 284 [2194038583060361328,17926433247543101296,1103654454443319121,14137716477264742256,10327586530670129348,1221517495726293537,4774545809385832260,3409913071868817455,2950898303493972214,17443058265434026127,9384107697098258461,9263449094096249311,12795253246586786072,17663030850623604865,2898955812381339633,2360504380981035788,2234393249697636975,9511557398027350049,7462991936464477954,4887955766180876767,11033242951557072575,17654379987786134543,4556380562870185825,13088571177366923513,2473112886626562367,6626278804651602418,12967784128430817204,17730643102963662175,39249223881928800,17722380514131577008,1393479115329108144,8053544965947849491,20753]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_2 : List (List Nat) := [[w4,w3,w19,w22,w31],[w70,w4,w3,w19,w22],[w0,w4,w2,w3,w22,w65],[w4,w2,w3,w19,w22,w25],[w79,w4,w2,w3,w22,w65],[w78,w4,w2,w3,w22],[w20,w4,w2,w168,w3,w22],[w169,w20,w4,w2,w3,w22],[w84,w20,w4,w2,w3,w22],[w20,w4,w2,w3,w32,w22],[w4,w2,w3,w32,w22],[w77,w20,w4,w2,w3,w22],[w77,w4,w2,w3,w22],[w20,w4,w2,w85,w3,w22],[w20,w5,w4,w2,w3,w22],[w20,w88,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_2 : LevelN true s4_T 5 s4_d_5_2 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 266 [8205447588648957979,7052385958946255286,16125734380688044469,1953154983287192993,10023624542344838719,12937504445196635131,13380795423949701055,2676552629685369048,16088460815770104287,5098070053535152497,17920349929848472048,17492932988665990915,1371823569337184994,11203401528708350001,18176345705938918229,16105425800294408163,16071925442672769713,18066518783995539616,17457345042365603620,17802397519101008806,8651139568419696458,13195617641751298527,17996911651000727993,12377851445357292573,5701738605375648655,16106265966574964215,14091535718851868080,18283971768385223418,14505880123654397715,572730588088782634,18280146806978421119,15122817759793409053,8584414747082831865,17455801524591650645,2104806302121779]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_3 : List (List Nat) := [[w20,w4,w2,w3,w6,w22],[w20,w4,w3,w6,w22],[w20,w145,w4,w3,w22],[w20,w0,w4,w2,w3,w22],[w20,w4,w2,w3,w22,w31],[w20,w4,w2,w3,w31],[w20,w4,w3,w22,w31],[w20,w4,w3,w31],[w20,w70,w4,w3,w22],[w20,w136,w4,w2,w3],[w20,w4,w2,w3,w22,w25],[w20,w4,w2,w3,w25],[w20,w79,w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_3 : LevelN true s4_T 5 s4_d_5_3 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 297 [10317216717734883603,13773802723067201521,6188472630395409399,5726839160123662581,18050193296907999229,3114761385109748151,11249416477347328811,17591200113701339615,16929804784397324081,3600266655381508319,17347636721675055903,3679785527629824727,3098479501264225041,10570848521377519923,13342922805981266361,16097263647750422674,4562695152650126289,12469890944924844035,15928661368695158768,12745106657202143920,12750794427164465141,1005849846666608415,10894041411042557949,1347506535546198559,3100924696404631555,9222734331698974507,567698762915416838,1081813598973801216,5383249113082602750,2253488112301704463,2485874904019108537,8394429295011079460,17998629860619410319,13411730470911745947,13682181017860665130,76509394]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_4 : List (List Nat) := [[w20,w122,w4,w2,w3],[w4,w170,w3,w22],[w4,w2,w3,w96,w22],[w4,w2,w3,w155],[w171,w4,w2,w22],[w88,w4,w2,w3,w22,w31],[w88,w4,w3,w22,w31],[w70,w88,w4,w3,w22],[w0,w159,w4,w2,w3,w22],[w81,w4,w2,w3,w22],[w4,w2,w3,w6,w22,w25],[w79,w4,w2,w3,w22,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_4 : LevelN true s4_T 5 s4_d_5_4 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 269 [17942352254728143055,12661860941273562637,1322468578166971935,2603378612163912467,3521709737020597668,16136447998645251569,1004604940887126320,4696677270568244079,11719567058808725523,11461081948901090725,9308373016798099599,4910122354174214722,3536343879506129376,4580492813719957727,9261682913523475650,9799982593557267167,9854208016040034577,9837408822122100763,5491228118066467551,10027348279842520306,9674662704259106,157045891372583714,8002319389027071234,2545115513005940210,2166430372825334323,1765193332136322037,12389474254539768076,3536260489829876499,2816807608726035]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_5 : List (List Nat) := [[w15,w4,w2,w3,w22],[w81,w4,w3,w6,w22],[w103,w4,w3,w6,w22],[w4,w3,w6,w22,w25],[w79,w4,w3,w22,w31],[w4,w18,w3,w22,w31],[w4,w3,w22,w42],[w15,w4,w3,w6,w22],[w15,w4,w3,w22],[w4,w3,w34,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_5 : LevelN true s4_T 5 s4_d_5_5 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 310 [1239593198086871887,12762833077148017185,17356599138008895742,13790561992604299566,879363213771288058,17781610057425834547,17722192020614094594,924632788628524829,2680544619552431889,6845998796228616532,17794249160428543845,1246538275902316317,9162887867614056079,2621793469700876538,6902042543570941542,2753866626227223542,17668430066976143490,3711266822402630445,9223513087617670648,10281930283797307272,9358343065765601051,3665675023673291515,10340590273304796666,7547502988888093682,11671394106340049375,11758319634098822678,12911245483554328337,18383113751259128626,2160953665917878751,16242006517865376528,17491134121202274145,11741465948567323165,17735178492055518559,7345983380941795142,4550591118730210239,17410686232096022015,16570631935359935005,17499858674937718671,2440700454861451805,455924]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_6 : List (List Nat) := [[w4,w3,w6,w22],[w70,w4,w3,w22,w25],[w70,w79,w4,w3,w22],[w138,w4,w2,w3,w22],[w4,w2,w3,w71,w22],[w13,w4,w2,w3,w22],[w4,w3,w172,w22],[w4,w2,w48,w25],[w45,w4,w2,w3,w22,w25],[w45,w4,w2,w3,w22],[w4,w2,w3,w22,w25,w50],[w77,w4,w2,w3,w22,w25],[w46,w4,w2,w3,w22,w25],[w4,w2,w3,w22,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_6 : LevelN true s4_T 5 s4_d_5_6 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 287 [8053951128250827842,13183427066250666803,2239134435054177271,18311064611492180763,10057937359025948144,4561916294451961856,1058956286863782450,16136993340756298530,16352836187601240113,1377523353633292800,18171761919371964895,16124872315311816780,373550232788399089,8876895244739744607,2526853655377993747,4612882296236681428,2162256841956968944,15474421319007806226,18347397284473786059,17781302641229422362,3593691043648888746,5169342784412184587,3593794390119633408,18347518643402695934,2157524474586704868,17316061566701024036,18054778034046630941,2292928137628980269,17419745451991178742,18066224518840561483,13339098250040369035,16103172705423392335,16104032517543818801,2159932898291348994,3313152992285863844,3850034]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_7 : List (List Nat) := [[w4,w3,w22,w25,w42],[w23,w4,w3,w22,w25],[w55,w4,w2,w3,w22,w25],[w162,w2,w3,w22],[w27,w4,w2,w3,w22],[w27,w2,w3,w22],[w4,w142,w3,w22],[w4,w2,w3,w22,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_7 : LevelN true s4_T 5 s4_d_5_7 := levelStep_fast (nl := 284) (nx := s4_x_4) (decHints s4_P 183 [11240019158855711039,11094127158577017311,2534953085528301416,17753058009513681631,13797683145648092189,11681762676035017724,16104922829427515259,11478540409732201873,16623449190183476727,18100494097083134496,6510431154928461108,3818365946267049538,2526853660276275871,1368565890282597292,17429069860351637357,17487315853908303864,9097798278286529565,4818690479729111520,206959158645874812,1374281648883103275,17609710538807383587,3459967015942410347,16149908347421831665,33]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5 : List (List Nat) := (((s4_d_5_0 ++ s4_d_5_1) ++ (s4_d_5_2 ++ s4_d_5_3)) ++ ((s4_d_5_4 ++ s4_d_5_5) ++ (s4_d_5_6 ++ s4_d_5_7)))
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := (LevelN_append (LevelN_append (LevelN_append s4_l_5_0 s4_l_5_1) (LevelN_append s4_l_5_2 s4_l_5_3)) (LevelN_append (LevelN_append s4_l_5_4 s4_l_5_5) (LevelN_append s4_l_5_6 s4_l_5_7)))
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 101 = s4_d_5.length := by decide +kernel
def s4_d_6_0 : List (List Nat) := [[w4,w2,w8,w3,w22],[w128,w4,w2,w3,w22],[w1,w4,w2,w3,w22],[w4,w2,w3,w19,w22],[w20,w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6_0 : LevelN true s4_T 6 s4_d_6_0 := levelStep_fast (nl := 101) (nx := s4_x_5) (decHints s4_P 267 [3865677985988415971,1243331258452357907,2144013593891900913,3539328065866889152,1990327238693339409,15707074677974446097,1360952655747875834,4970269813472621363,3694097716612375119,11583333164336030786,18038029369156570301,8355375725627071874,18064161036449890884,6512121784920369677,11936011233608246436,1531141233835102420,3313280429741251125,10733205962137513551,17522131782860449034,2252942423988826418,12296077100970889970,13977744278409050667,11597526194525864186,13903050818683321103,1085315772797230988,1163937140990]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_d_6_1 : List (List Nat) := [[w88,w4,w2,w3,w22],[w4,w2,w3,w6,w22],[w4,w3,w6,w22],[w70,w4,w3,w22],[w0,w4,w2,w3,w22],[w4,w2,w48,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6_1 : LevelN true s4_T 6 s4_d_6_1 := levelStep_fast (nl := 101) (nx := s4_x_5) (decHints s4_P 252 [4954277757329812036,2476918171939127859,16439487005168960580,5495558681190048929,17897107706897976356,17596429142251946555,1197698887952829761,4431437542404192814,3680341478046118238,8003195693303541571,5296185821974446098,1118291011180763199,17766502820874545147,4481525828431245682,17499501478546390111,8210078749937917815,1393284722055056687,1236729648720880627,9078178774478102064,3688780358640820205,1040298493382443586,3315287180168858112,4908926905491587331,6846630337615908463,7695]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_d_6_2 : List (List Nat) := [[w4,w2,w3,w22,w25],[w79,w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6_2 : LevelN true s4_T 6 s4_d_6_2 := levelStep_fast (nl := 101) (nx := s4_x_5) (decHints s4_P 120 [17302755309677776763,16208806236643794833,8046875933293872399,8917966392675400145,8212232831392301919,8890655897310672816,5719294455584117747,3332562861850635780,1460055301512098884,8017533250387914559,12629292832691773110,152632005397442606,3711864400640607,16452]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_d_6 : List (List Nat) := (s4_d_6_0 ++ (s4_d_6_1 ++ s4_d_6_2))
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := (LevelN_append s4_l_6_0 (LevelN_append s4_l_6_1 s4_l_6_2))
def s4_x_6 := toC16 s4_d_6
theorem s4_n_6 : 13 = s4_d_6.length := rfl
def s4_d_7 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 13) (nx := s4_x_6) (decHints s4_P 28 [13637456956824735171,16284206149792492637,14759329601211660979,2011106758911]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 8608485408159267806
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,8,[1,3,0,4],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,8,[1,3,0,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,2,4,7,8,11,13,14,16,21,22,26],[0,5,10,23])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,16,128,256,2048,8192,16384,65536,2097152,4194304,67108864]
def s5_QM : List Nat := [1,32,1024,8388608]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 12 4 16 18764998447377 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_8 : List (List Nat) := [[w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_8 : LevelN true s5_T 8 s5_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [110560]) s5_cfg (LevelN_nil true s5_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 9 := lowSearch s5_B s5_l_8 (by decide +kernel)

def s6_T : Nat := 8067758886711881718
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(12297829382473034410,4,[2,3,1],true),(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[2,3,0],true),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],true)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,4,7,8,11,13,14],[0,3,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16,128,256,2048,8192,16384]
def s6_QM : List Nat := [1,8,4096]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 6 6 7 8 3 8 2396745 16777215 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4,5]]
def s6_d_6 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 24 [3616971111906938896,1414804018]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 18399174076784901974
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,4,8,11,13],[0,3,5])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,16,256,2048,8192]
def s7_QM : List Nat := [1,8,32]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 7 6 3 8 37449 262143 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2272]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 16501440826690299136
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[8,10,13,14,15],[0,5,6,9,11,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [256,1024,8192,16384,32768]
def s8_QM : List Nat := [1,32,64,512,2048,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 5 6 64 17043521 1073741823 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [2016]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 16213206052424966400
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[8,13,14],[0,5,6,9,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [256,8192,16384]
def s9_QM : List Nat := [1,32,64,512,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 3 6 64 4161 262143 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2272]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 6221254864074593878
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16]
def s10_QM : List Nat := [1,8,32]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,1,2,5]]
def s10_d_1 : List (List Nat) := [[w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w4,w2,w6],[w4,w6],[w145,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 3 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 3) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 17871681921537603588
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[3,0,2],true) := mkSlice (w := 2) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[3,0,2],true),(1085102592571150095,4,[0,3,1],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,11,13],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,2048,8192]
def s11_QM : List Nat := [1,8,32,64,512,1024]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 63 3 6 64 4161 262143 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2]]
def s11_d_5 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 15 [16222495057922495200,7714]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 17691535187621770628
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,4,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,7,8,13,14],[0,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,128,256,8192,16384]
def s12_QM : List Nat := [1,8,32,64,512]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 5 5 32 1082401 33554431 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 8536140394893047414
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4,16,32,64]
def s13_QM : List Nat := [1,8,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,1,3]]
def s13_d_1 : List (List Nat) := [[w4,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w4,w2,w19],[w0,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9024788410639744318
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[3,1,2],true),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[0,3,1],false),(71777214294589695,4,[1,2,0],false),(18374966859414961920,4,[1,2,0],true)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,4,8,11,13,14],[0,6,9,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,256,2048,8192,16384]
def s14_QM : List Nat := [1,64,512,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 6 6 15 7 4 16 17895697 268435455 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,0,1,3,4,5,6]]
def s14_d_5 : List (List Nat) := [[w4,w2,w3,w6,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 15 [4995618093655925025]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 1 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 1) (nx := s14_x_5) (decHints s14_P 24 [3485822537758220577,1129529424]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 8599191751763588950
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,4,8,13,14],[0,3,5,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,16,256,8192,16384]
def s15_QM : List Nat := [1,8,32,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 15 6 4 16 1118481 16777215 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2]]
def s15_d_5 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 14 [1301995498212561376,17]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 18444210760263860214
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,4,7,8,11],[0,3])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,128,256,2048]
def s16_QM : List Nat := [1,8]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 3 6 2 4 1365 4095 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2784]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 6876844307285767542
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18374966859414961920,5,[4,1,2,0],true) := mkSlice (w := 8) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18446462603027742720,5,[1,3,0,2],true) := mkSlice (w := 16) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (17361641481138401520,6,[3,4,1,0],true) := mkSlice (w := 4) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (71777214294589695,7,[2,0,1,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (6148914691236517205,5,[2,4,1,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false),(1085102592571150095,5,[0,1,3,4],false),(18374966859414961920,5,[4,1,2,0],true),(18446462603027742720,5,[1,3,0,2],true),(17361641481138401520,6,[3,4,1,0],true),(12297829382473034410,5,[4,3,2,1],true),(71777214294589695,7,[2,0,1,4],false),(281470681808895,6,[0,1,3,2],false),(16557098929935,4,[0,1,3],false),(6148914691236517205,5,[2,4,1,3],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3),(1,4,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,2)]),(0,[]),(5,[]),(6,[(0,0,1)]),(6,[]),(7,[(0,0,3)]),(7,[]),(8,[]),(0,[(3,0,2)]),(6,[(2,0,1)]),(0,[(1,0,3)]),(6,[(1,1,3)]),(0,[(2,0,3)]),(6,[(2,1,3)]),(4,[(3,1,3)]),(9,[]),(0,[(2,2,3)]),(6,[(2,0,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,4,5,6,8,13,14,16,19,21,22,25,28],[0,3,9,15,20,23,29])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,16,32,64,256,8192,16384,65536,524288,2097152,4194304,33554432,268435456]
def s17_QM : List Nat := [1,8,512,32768,1048576,8388608,536870912]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 23 23 127 14 7 128 (ofL [72624976668147841,2164392968]) (ofL [1152921504606846975,274877906943]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[4,7,11,1,3,6,12,5,9,8,17,21,0,15,13,18],[22,2,10,16,23,14,19,20,24,25,26,27]]
def s17_d_6 : List (List Nat) := [[w4,w2,w3,w174,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 18 [16365590554993696283,8521091068977585]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 1 = s17_d_6.length := rfl
def s17_d_7_0 : List (List Nat) := [[w1,w4,w2,w3,w22,w173],[w88,w4,w2,w3,w22,w173],[w4,w2,w3,w22,w173,w175],[w176,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 1) (nx := s17_x_6) (decHints s17_P 226 [16827982604412481536,137121964286442370,16147205765932880190,8605742519062130,1733903796905121040,16222266304197890475,4259843834620281089,1598234598880437822,13126633242601054814,7111554421411947490,76843979113019019,2387623687942050274,289413812592071714,1882830392893146164,2399033998886135322,4765910574462804258,2460159623849271842]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w177,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 1) (nx := s17_x_6) (decHints s17_P 53 [3678092055496823603,2177971676156797011,2187375037431939208,3315179556823761378,31604226]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := (s17_d_7_0 ++ s17_d_7_1)
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append s17_l_7_0 s17_l_7_1)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 5 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 5) (nx := s17_x_7) (decHints s17_P 24 [13741079006953452005,16717573062627419439,1]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 7455259991398049654
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(6148914691236517205,4,[2,3,1],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[2,0,1],true),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[3,0,1],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(2,0,2)]),(0,[(1,0,2),(2,1,2)]),(1,[(2,0,2),(1,1,2)]),(1,[(1,0,2),(2,1,2)]),(2,[(3,1,2),(1,3,0)]),(3,[(1,0,1),(2,3,2)]),(4,[(3,0,2),(1,3,1)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,1,2)]),(2,[]),(0,[(1,0,2)]),(1,[(1,0,2)]),(5,[]),(1,[(2,0,2)]),(1,[(1,1,2)]),(4,[(1,1,2)]),(3,[(1,0,1)]),(5,[(1,0,2)]),(4,[(1,0,2)]),(5,[(1,0,1)]),(2,[(3,1,2)]),(4,[]),(4,[(3,0,2)]),(1,[]),(0,[]),(3,[]),(3,[(2,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[2],[0,2],[0]],[1,2,4,8,9,10,13,14],[0,3,12,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,16,256,512,1024,8192,16384]
def s18_QM : List Nat := [1,8,4096,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 28 28 15 8 4 16 286331153 4294967295 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[24,25,22,26,14,11,13,2,7,10,21,29,28,15,31,0],[3,4,5,8,12,30,17,19,20,42,23,32,35,36,39,33],[1,6,9,16,41,18,37,27,34,38]]
def s18_d_2 : List (List Nat) := [[w178,w151],[w179,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w4,w2,w181,w182],[w183,w4,w2,w182],[w183,w184,w4,w2],[w178,w4,w31],[w0,w4,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 17 [16666515363109231691,130891120752561]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 5 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w4,w2,w8,w3,w182],[w183,w4,w2,w8,w22],[w4,w2,w19,w31],[w0,w4,w2,w65],[w178,w4,w2,w22],[w4,w179,w2,w22],[w0,w159,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 5) (nx := s18_x_3) (decHints s18_P 73 [13000121432443177144,6470459777456716464,5250013316654017621,4286112126883473546,6228116220056773205,13441727541336035253,696520]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 7 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w4,w2,w8,w3,w22],[w4,w2,w3,w65],[w0,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 7) (nx := s18_x_4) (decHints s18_P 60 [7044225837873238496,11037253075430673254,16373904671547865568,1590371328800469954,2146602650418680290,62]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 3 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 3) (nx := s18_x_5) (decHints s18_P 32 [12899367066296975792,14058744976197732608,26409748766]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 6298096570661819766
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3689348814741910323,7,[2,0,3,4],false) := mkSlice (w := 0) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (67555025218437360,4,[4,0,1],true) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (6148914691236517205,5,[2,4,1,3],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
def s19_Z : List SliceD := [(18446462603027742720,6,[3,2,1,0],true),(16557098929935,4,[0,1,3],false),(3689348814741910323,7,[2,0,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,7,[0,1,2,4],false),(67555025218437360,4,[4,0,1],true),(17361376567555522560,4,[0,1,3],false),(6148914691236517205,5,[2,4,1,3],false)]
set_option maxRecDepth 16384 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,3)]),(1,[]),(2,[(3,0,3),(1,4,1)]),(2,[]),(3,[]),(0,[]),(4,[]),(5,[]),(6,[]),(2,[(3,0,3),(1,4,2)]),(2,[(1,0,1)]),(7,[]),(4,[(1,0,2)]),(2,[(3,0,1)]),(4,[(2,0,2)]),(2,[(0,1,3)]),(4,[(0,0,3)]),(2,[(3,1,3)]),(4,[(3,0,3)]),(2,[(3,0,3)]),(4,[(3,2,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,4,5,6,8,16,18,21,22,25,26,28],[0,3,7,9,19,20,23,27,29])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,16,32,64,256,65536,262144,2097152,4194304,33554432,67108864,268435456]
def s19_QM : List Nat := [1,8,128,512,524288,1048576,8388608,134217728,536870912]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 21 21 511 13 9 512 (ofL [18049651735527937,282025808367624]) (ofL [1152921504606846975,144115188075855871]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,4,5,11,3,6,10,8,12,19,9,17,13,15,7,2],[20,0,18,21,22,14,16,23,24,25]]
def s19_d_6 : List (List Nat) := [[w4,w185,w2,w3,w22,w173],[w4,w2,w3,w186,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 47 [4950779931407986795,509506351227277857,2178367838333909835,14845834965622485984]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 2 = s19_d_6.length := rfl
def s19_d_7_0 : List (List Nat) := [[w4,w2,w3,w19,w22,w173],[w5,w4,w2,w3,w22,w173],[w187,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 2) (nx := s19_x_6) (decHints s19_P 167 [12935326788650668518,7234580219483459638,9621709810287448510,2197759277390628142,3544688268496089361,226063109644856117,8148668763270615523,1232587130763587857,3113168364154932759,12921692865671938867,233670286193799995,3315461032335377072,1762]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w188,w4,w2,w3,w22,w173],[w189,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 2) (nx := s19_x_6) (decHints s19_P 129 [16145475033052217890,12908201639033196562,3637562366021012272,16302479795767214818,216702755356683778,2395915621313282187,1248937498716931329,16293560630832602769,1165908837456613634,50723046023537]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := (s19_d_7_0 ++ s19_d_7_1)
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append s19_l_7_0 s19_l_7_1)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 5 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 5) (nx := s19_x_7) (decHints s19_P 24 [2507130953412579812,16938624328701830363,485]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 3708511253719107414
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (6148914691236517205,8,[3,2,1,4],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(361700864190383365,5,[1,3,4],false),(6148914691236517205,8,[3,2,1,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[1,2,4,8,14,16,21,22],[0,3,5,12,15,23,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,16,256,16384,65536,2097152,4194304]
def s20_QM : List Nat := [1,8,32,4096,32768,8388608,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 127 8 7 128 567382630219905 72057594037927935 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0]]
def s20_d_8 : List (List Nat) := [[w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 32 [72339137782415617,1153204085235712001,992]) s20_cfg (LevelN_nil true s20_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 6140188833812469046
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s21_B s10_B s10_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(71777214294589695,4,[1,0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,2,4,8,14],[0,3,6,9,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,16,256,16384]
def s21_QM : List Nat := [1,8,64,512,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 3 3 31 5 5 32 1082401 33554431 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2]]
def s21_d_5 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 10 [1092987878513632]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 8608199088459380598
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s13_B s13_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,2,4,5,6,8,9,10],[0,3,7,11])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,16,32,64,256,512,1024]
def s22_QM : List Nat := [1,8,128,2048]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 8 4 16 286331153 4294967295 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2784]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 6293313557640927062
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s13_B s13_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2,4,8,9,10],[0,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,16,256,512,1024]
def s23_QM : List Nat := [1,8,32,2048,8192]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 6 5 32 34636833 1073741823 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [2272]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 18163294447063858192
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,10,12,13,14],[0,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [16,1024,4096,8192,16384]
def s24_QM : List Nat := [1,32,64,256,512]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 31 5 5 32 1082401 33554431 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 6293590634571191126
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (93823560602965,4,[1,3,2],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(281470681808895,6,[0,1,3,2],false),(14355442858917939,4,[0,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(6148914691236517205,5,[1,3,2,4],false),(1085102592571150095,6,[1,0,3,4],false),(71777214294589695,5,[0,1,2,4],false),(93823560602965,4,[1,3,2],false),(18374966859414961920,4,[4,2,1,0],true)]
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(3,[]),(4,[(1,0,1)]),(4,[]),(5,[]),(0,[]),(6,[]),(4,[(1,1,2)]),(7,[]),(4,[(3,1,2)]),(0,[(3,0,2)]),(4,[(1,1,3)]),(2,[(1,0,3)]),(1,[(1,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,4,8,12,14,16,20,25,26],[0,3,5,10,13,15,27,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,16,256,4096,16384,65536,1048576,33554432,67108864]
def s25_QM : List Nat := [1,8,32,1024,8192,32768,134217728,536870912]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 16 16 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[3,6,1,9,5,13,2,7,8,0,11,10,4,14,15,16],[12,17,18,19,20]]
def s25_d_4 : List (List Nat) := [[w4,w2,w3,w65,w190]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 1 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w191,w4,w2,w3,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 1) (nx := s25_x_4) (decHints s25_P 3 [10571]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w4,w2,w8,w3,w22,w173],[w4,w2,w3,w22,w65,w173],[w4,w2,w3,w65,w173],[w159,w4,w2,w3,w173],[w4,w2,w3,w22,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 1) (nx := s25_x_5) (decHints s25_P 137 [12997863933991084134,12833984084642447793,1310548595671312513,3693867806981513506,16174972115312381955,12829386662008315927,835858332751833380,76942922208907280,6331502430998110910,9419326153773755198,9361829378533]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 5 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 5) (nx := s25_x_6) (decHints s25_P 42 [1187660591733802166,7225537863224094859,8581452539594498402]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 6302320894336718710
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
def s26_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,5,[0,2,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(3,0,2),(1,3,1)]),(1,[]),(2,[(1,0,2)]),(0,[]),(1,[(2,0,1),(1,3,2)]),(2,[]),(0,[(3,0,2)]),(1,[(1,0,1)]),(1,[(2,0,2)]),(1,[(1,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[],[2]],[1,2,4,5,6,8,9,10,12],[0,3,7,11,13])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,16,32,64,256,512,1024,4096]
def s26_QM : List Nat := [1,8,128,2048,8192]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 11 11 31 9 5 32 1134979744801 35184372088831 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[4,2,6,0,3,8,9,11,12,10,5,22,13,14,15,17],[19,1,7,27,18,30,20,21]]
def s26_d_3 : List (List Nat) := [[w20,w4,w146,w22],[w4,w114,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1715]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 2 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w20,w4,w2,w3,w65],[w4,w2,w3,w22,w50],[w78,w4,w2,w3,w22],[w20,w4,w2,w32,w22],[w4,w2,w3,w32,w22],[w4,w2,w3,w29],[w77,w4,w2,w3,w22],[w20,w4,w2,w85,w22],[w20,w4,w2,w3,w25],[w45,w4,w2,w3,w22],[w46,w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 2) (nx := s26_x_3) (decHints s26_P 21 [32443610173555731,8061464]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 11 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w4,w2,w3,w19,w22],[w20,w4,w2,w3,w22],[w4,w2,w3,w22,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 11) (nx := s26_x_4) (decHints s26_P 71 [384236503015885568,100787979362123787,8225543911402847019,13092715093326980642,16181874541562907531,8225]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 3 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w4,w2,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 3) (nx := s26_x_5) (decHints s26_P 16 [11390310108651520481,131504]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 6293612762242705270
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (264913582878960,4,[3,0,1],true) := mkSlice (w := 4) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (280375465148160,4,[2,0,1],true) := mkSlice (w := 8) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (3689348814741910323,8,[2,3,0,4],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (14355442858917939,5,[0,2,4],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (3674993371882992384,4,[0,4,2],true) := mkSlice (w := 8) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (93823560602965,4,[2,3,1],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (56294136361779,4,[2,3,0],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (3472328296227680304,4,[3,0,4],true) := mkSlice (w := 4) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s27_B s11_B s11_L (by decide +kernel)
def s27_Z : List SliceD := [(1229782938247303441,4,[2,3,4],false),(264913582878960,4,[3,0,1],true),(280375465148160,4,[2,0,1],true),(17294086455919964160,4,[0,1,4],false),(3689348814741910323,8,[2,3,0,4],false),(14355442858917939,5,[0,2,4],false),(3674993371882992384,4,[0,4,2],true),(4222189076152335,4,[0,1,4],false),(1095216660735,4,[0,1,2],false),(16557098929935,4,[0,1,3],false),(93823560602965,4,[2,3,1],false),(56294136361779,4,[2,3,0],false),(71777214294589695,7,[0,1,2,4],false),(281470681808895,7,[0,1,2,3],false),(3472328296227680304,4,[3,0,4],true),(18374966859414961920,6,[4,2,1,0],true)]
set_option maxRecDepth 16384 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(1,1,2)]),(1,[(1,0,1),(2,3,2)]),(2,[(2,0,2)]),(3,[(1,1,2)]),(4,[(2,1,3),(1,4,2)]),(5,[(3,0,1)]),(2,[(1,0,2)]),(0,[(2,1,2)]),(6,[(3,1,2),(0,0,2)]),(1,[(1,0,1)]),(0,[(1,1,2)]),(7,[]),(8,[(1,1,2)]),(9,[(1,0,2)]),(10,[(2,0,2),(1,1,2)]),(10,[]),(1,[(2,0,1)]),(3,[]),(8,[(3,1,2)]),(11,[(2,1,2)]),(10,[(2,0,2)]),(7,[(3,0,2),(1,3,1)]),(11,[(1,1,2)]),(2,[]),(1,[(2,0,2)]),(3,[(3,1,2)]),(9,[]),(1,[]),(11,[(1,0,2)]),(6,[(3,1,2)]),(10,[(2,1,2),(1,0,2)]),(6,[(3,0,2),(0,1,2)]),(5,[(2,0,1),(1,3,2)]),(7,[(3,0,2)]),(9,[(3,0,2)]),(5,[(2,0,2)]),(12,[]),(7,[(1,1,2)]),(8,[]),(13,[(1,1,2),(3,0,3)]),(10,[(1,0,2)]),(10,[(1,1,2)]),(14,[(1,0,1),(2,3,2)]),(10,[(2,1,2)]),(13,[(1,0,1),(3,4,3)]),(8,[(1,0,2)]),(12,[(1,0,2),(1,4,3)]),(4,[]),(14,[(1,0,2)]),(14,[(1,0,2),(2,3,1)]),(12,[(2,0,2),(1,4,3)]),(7,[(1,0,2)]),(13,[(3,1,3),(1,0,2)]),(2,[(2,0,1)]),(9,[(3,0,2),(1,3,1)]),(5,[(3,0,1),(1,3,2)]),(0,[(2,1,2),(1,0,2)]),(13,[(1,1,3),(3,0,2)]),(11,[(2,0,2)]),(6,[(3,0,2)]),(7,[(3,1,2)]),(8,[(3,0,2)]),(8,[(3,0,2),(1,3,1)]),(12,[(2,0,3),(1,0,3)]),(5,[(0,0,1)]),(6,[]),(4,[(1,1,2),(1,4,3)]),(5,[(2,0,1)]),(12,[(2,0,1),(1,0,1)]),(14,[(1,0,1)]),(12,[(2,0,1),(1,1,3)]),(5,[(2,1,2),(1,3,0)]),(12,[(1,1,2),(2,0,3)]),(5,[(2,1,2)]),(12,[(1,1,2),(1,4,3)]),(12,[(1,1,2),(1,2,3)]),(12,[(1,1,3),(1,2,3)]),(13,[(1,1,3),(2,4,0)]),(9,[(3,1,2),(1,3,0)]),(5,[(1,0,2)]),(11,[]),(13,[(1,1,2),(1,0,3)]),(13,[(3,0,3),(1,4,1)]),(12,[(1,1,2),(1,1,3)]),(0,[]),(13,[]),(14,[]),(12,[(2,0,2)]),(2,[(1,0,1)]),(12,[(2,0,3)]),(12,[(1,0,2)]),(14,[(2,0,1)]),(15,[]),(12,[(1,0,2),(2,4,3)]),(13,[(1,0,2)]),(12,[(2,2,3),(1,0,3)]),(13,[(1,0,3)]),(12,[(1,0,3)]),(12,[(3,1,3)]),(12,[(1,0,1)]),(12,[(2,0,2),(1,4,1)]),(5,[]),(12,[(3,1,2)]),(13,[(3,1,2),(1,0,3)]),(12,[(2,0,1)]),(13,[(1,0,3),(2,4,1)]),(12,[(1,1,3)]),(12,[(1,2,3),(2,0,3)]),(13,[(3,0,3)]),(12,[(1,2,3)]),(12,[(2,0,3),(1,4,2)]),(12,[(1,2,3),(2,4,0)]),(13,[(3,1,3),(3,0,2)]),(13,[(3,0,2)]),(4,[(2,0,2),(2,4,3)]),(13,[(1,1,3),(1,0,2)]),(13,[(3,1,2),(3,0,3)]),(4,[(1,1,3),(2,4,2)]),(4,[(1,1,3)]),(4,[(0,0,2),(1,4,1)]),(4,[(0,0,2),(1,4,3)]),(4,[(1,0,2),(2,1,3)]),(4,[(0,0,2),(2,1,3)]),(4,[(1,1,2),(2,0,2)]),(4,[(1,0,3),(0,0,2)]),(4,[(0,0,2),(2,0,3)]),(4,[(1,1,3),(0,0,2)]),(4,[(2,1,3)]),(4,[(1,0,2),(1,1,2)]),(4,[(1,0,2),(2,1,2)]),(4,[(1,0,2),(1,2,3)]),(4,[(1,0,2),(2,4,3)]),(4,[(1,0,2),(1,1,3)]),(4,[(3,0,2),(1,4,1)]),(4,[(3,0,2),(1,4,3)]),(4,[(3,0,2),(2,0,3)]),(4,[(1,1,3),(3,0,2)]),(4,[(3,0,2),(2,1,3)]),(4,[(2,0,2),(1,4,3)]),(4,[(2,1,2),(2,0,2)]),(4,[(1,2,3),(2,0,2)]),(4,[(1,1,3),(2,0,2)]),(4,[(2,0,2),(2,1,3)]),(4,[(1,1,2),(1,2,3)]),(4,[(1,1,2),(0,4,0)]),(4,[(1,1,2),(2,0,3)]),(4,[(1,1,3),(2,0,3)]),(4,[(1,1,2),(2,4,3)]),(4,[(1,1,2),(1,0,3)]),(4,[(3,1,2),(3,4,0)]),(4,[(3,1,2),(1,4,3)]),(4,[(3,1,2),(2,0,3)]),(4,[(2,1,2),(1,4,3)]),(4,[(1,2,3),(2,1,2)]),(4,[(1,0,3),(2,1,2)]),(4,[(2,1,2),(2,0,3)]),(4,[(1,0,1),(1,2,3)]),(4,[(1,2,3),(2,0,1)]),(4,[(1,2,3),(2,0,3)]),(4,[(1,2,3),(0,4,0)]),(4,[(2,2,3),(1,4,0)]),(4,[(2,2,3),(3,4,0)]),(4,[(2,2,3),(1,4,1)]),(4,[(1,0,1),(2,2,3)]),(4,[(2,0,1),(2,2,3)]),(4,[(1,0,1),(2,4,2)]),(4,[(1,0,1),(2,4,3)]),(4,[(2,0,1),(1,4,2)]),(4,[(2,0,1),(1,4,3)]),(4,[(1,0,3),(2,4,2)]),(4,[(2,0,3),(1,4,2)]),(4,[(1,1,3),(0,4,0)]),(4,[(3,0,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(1,0,2)]),(4,[(1,1,2)]),(4,[(3,1,2)]),(4,[(2,1,2)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(1,0,3)]),(4,[(2,0,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,4,5,6,8,9,10,13,14,16,17,18,20,22,24,25,26,28,30],[0,3,7,11,12,15,19,21,23,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,16,32,64,256,512,1024,8192,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s27_QM : List Nat := [1,8,128,2048,4096,32768,524288,2097152,8388608,134217728,536870912]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 185 185 2047 20 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,537133184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[15,11,23,9,17,27,36,85,84,7,13,5,38,10,92,26],[3,96,47,22,29,90,65,94,16,0,50,33,1,108,79,113],[40,86,66,4,34,89,39,43,51,37,48,97,118,21,24,2],[20,87,41,19,30,117,6,55,147,44,121,80,95,42,176,110],[18,123,146,127,53,59,143,46,134,174,122,199,203,63,142,145],[158,14,185,191,193,197,202,208,69,109,173,175,186,196,198,200],[201,204,209,210,141,179,192,195,205,45,254,299,308,73,93,137],[161,167,172,206,229,307,400,101,178,180,184,189,194,207,235,236],[239,243,249,266,290,296,303,364,82,505,126,129,138,152,170,183],[12,187,188,212,220,221,224,227,228,245,258,268,271,284,305,306],[309,311,327,378,114,148,181,182,190,32,211,217,225,226,232,241],[242,246,247,248,252,253,256,257,56,261,262,285,286,294,297,301],[302,304,324,329,330,331,342,345,361,363,401,140,153,154,165,177],[35,213,214,215,216,219,222,230,233,234,237,238,240,250,251,54],[255,259,260,263,264,265,267,269,272,273,274,275,276,281,282,287],[288,289,61,293,298,300,310,312,313,315,316,323,325,326,332,338],[343,344,346,347,71,365,367,371,372,379,382]]
def s27_d_3_0 : List (List Nat) := [[w192,w4,w193,w3],[w194,w0,w4,w193],[w4,w193,w195,w19],[w196,w197,w4,w198],[w196,w199,w4,w198],[w196,w197,w4,w200],[w201,w4,w6,w202],[w203,w4,w6,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3_0 : LevelN true s27_T 3 s27_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [235]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_d_3_1 : List (List Nat) := [[w203,w4,w3,w204],[w201,w205,w6,w175],[w201,w103,w6,w175],[w4,w206,w3,w207],[w4,w2,w208,w207],[w201,w4,w209,w3],[w210,w4,w3,w211],[w201,w212,w6,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3_1 : LevelN true s27_T 3 s27_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 4 [474815516]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_d_3_2 : List (List Nat) := [[w0,w4,w213,w193],[w214,w0,w4,w213],[w196,w4,w193,w215],[w196,w4,w193,w6],[w196,w4,w193,w216],[w196,w214,w4,w6],[w196,w212,w217,w4],[w177,w218,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3_2 : LevelN true s27_T 3 s27_d_3_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [23531]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_d_3_3 : List (List Nat) := [[w177,w4,w193,w219],[w203,w4,w3,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3_3 : LevelN true s27_T 3 s27_d_3_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_d_3 : List (List Nat) := ((s27_d_3_0 ++ s27_d_3_1) ++ (s27_d_3_2 ++ s27_d_3_3))
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := (LevelN_append (LevelN_append s27_l_3_0 s27_l_3_1) (LevelN_append s27_l_3_2 s27_l_3_3))
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 26 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w220,w4,w6,w200],[w177,w1,w221,w2],[w222,w4,w6,w200],[w222,w4,w2,w200,w223],[w224,w4,w6,w200],[w224,w4,w2,w200,w223],[w194,w4,w2,w3,w190],[w194,w191,w4,w3,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 26 [9227296119661071244,6192749313709566955,2058649420396804298]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w178,w4,w225,w3,w173],[w4,w225,w3,w19,w200],[w226,w178,w4,w3,w200],[w194,w0,w4,w2,w227],[w192,w4,w2,w3,w227],[w178,w4,w3,w227,w200],[w178,w4,w3,w173,w211],[w228,w2,w3,w19,w227]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [24323703244319]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_2 : List (List Nat) := [[w229,w4,w3,w19,w200],[w194,w4,w2,w3,w211],[w194,w229,w4,w2,w3],[w192,w4,w180,w3,w173],[w194,w0,w4,w180,w173],[w194,w4,w180,w3,w200],[w194,w4,w2,w3,w230],[w192,w212,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_2 : LevelN true s27_T 4 s27_d_4_2 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 4 [95887249]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_3 : List (List Nat) := [[w194,w214,w4,w2,w3],[w194,w4,w2,w193,w3],[w194,w212,w231,w4,w2],[w194,w0,w212,w4,w2],[w194,w4,w221,w2,w3],[w0,w4,w193,w19,w173],[w178,w4,w193,w3,w173],[w4,w193,w3,w19,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_3 : LevelN true s27_T 4 s27_d_4_3 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 13 [1366014635988416287,2273585494653083435,7]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_4 : List (List Nat) := [[w178,w212,w4,w3,w200],[w212,w4,w2,w195,w19],[w178,w4,w232,w3,w173],[w203,w4,w3,w19,w200],[w178,w4,w233,w3,w200],[w196,w4,w198,w29],[w197,w4,w3,w198],[w196,w4,w234,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_4 : LevelN true s27_T 4 s27_d_4_4 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 29 [5561280585951544927,15519190568861742943,6569923216173904597]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_5 : List (List Nat) := [[w235,w4,w3,w236],[w0,w4,w237,w238],[w4,w237,w3,w236],[w196,w4,w198,w22,w236],[w239,w4,w3,w198,w236],[w240,w4,w3,w198,w236],[w241,w4,w198,w22],[w196,w239,w5,w4,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_5 : LevelN true s27_T 4 s27_d_4_5 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 27 [4436658392514760927,11867780874792307517,1007698968120744787,47206337]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_6 : List (List Nat) := [[w239,w199,w4,w3,w198],[w199,w4,w3,w198],[w241,w4,w2,w242],[w196,w4,w2,w243],[w196,w4,w2,w243,w200],[w197,w4,w2,w3,w244],[w197,w4,w3,w200],[w196,w245,w4,w2,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_6 : LevelN true s27_T 4 s27_d_4_6 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 32 [3481068371759475083,13742089668645744309,17570499112017746750,214]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_7 : List (List Nat) := [[w191,w4,w6,w173,w202],[w4,w6,w65,w202,w200],[w226,w4,w2,w6,w202],[w246,w4,w2,w3,w202],[w201,w4,w2,w3,w202],[w191,w4,w3,w202,w200],[w191,w4,w3,w173,w204],[w228,w2,w3,w65,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_7 : LevelN true s27_T 4 s27_d_4_7 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 11 [10961498168442685471,284]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_8 : List (List Nat) := [[w226,w4,w2,w3,w204],[w226,w139,w4,w2,w202],[w4,w2,w225,w3,w202],[w4,w180,w3,w202,w200],[w159,w4,w6,w202,w200],[w4,w2,w232,w3,w202],[w203,w4,w2,w3,w202],[w247,w4,w233,w2,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_8 : LevelN true s27_T 4 s27_d_4_8 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [626984423826]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_9 : List (List Nat) := [[w4,w233,w2,w6,w202],[w4,w233,w2,w3,w204],[w191,w4,w248,w3,w173],[w4,w248,w3,w65,w200],[w249,w191,w4,w6,w173],[w249,w4,w6,w65,w200],[w249,w191,w4,w3,w200],[w191,w4,w170,w250,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_9 : LevelN true s27_T 4 s27_d_4_9 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [7893407340034863]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_10 : List (List Nat) := [[w4,w170,w250,w65,w200],[w191,w88,w4,w250,w200],[w4,w251,w170,w65,w173],[w191,w88,w4,w251,w173],[w139,w191,w4,w170,w173],[w139,w4,w170,w65,w200],[w139,w191,w88,w4,w200],[w88,w4,w2,w252,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_10 : LevelN true s27_T 4 s27_d_4_10 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [265042207254963]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_11 : List (List Nat) := [[w4,w170,w3,w200,w253],[w254,w4,w170,w3,w173],[w254,w88,w4,w3,w200],[w88,w4,w225,w3,w200],[w201,w4,w170,w3,w173],[w201,w88,w4,w6,w173],[w226,w4,w170,w3,w200],[w226,w88,w4,w6,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_11 : LevelN true s27_T 4 s27_d_4_11 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 11 [14420417275881439683,49]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_12 : List (List Nat) := [[w4,w170,w3,w227,w200],[w229,w4,w170,w3,w173],[w255,w4,w2,w3,w227],[w88,w4,w6,w227,w200],[w229,w88,w4,w3,w200],[w214,w4,w170,w3,w173],[w212,w4,w170,w3,w200],[w88,w4,w193,w3,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_12 : LevelN true s27_T 4 s27_d_4_12 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [49665341509643]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_13 : List (List Nat) := [[w88,w212,w4,w6,w200],[w4,w256,w170,w173,w242],[w257,w4,w170,w200,w242],[w203,w4,w170,w3,w173],[w4,w233,w170,w3,w200],[w203,w88,w4,w6,w173],[w203,w88,w4,w3,w200],[w88,w4,w233,w6,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_13 : LevelN true s27_T 4 s27_d_4_13 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 10 [2241863496119585808,2233]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_14 : List (List Nat) := [[w201,w4,w6,w22,w175],[w0,w4,w213,w65,w175],[w191,w4,w213,w3,w175],[w196,w4,w6,w65,w175],[w177,w191,w4,w6,w175],[w177,w191,w4,w3,w258],[w201,w4,w6,w65,w175],[w226,w191,w4,w6,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_14 : LevelN true s27_T 4 s27_d_4_14 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 8 [503289034322877]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_15 : List (List Nat) := [[w226,w191,w4,w3,w258],[w201,w226,w4,w6,w175],[w201,w205,w2,w3,w175],[w201,w4,w3,w6,w175],[w201,w4,w6,w175],[w226,w103,w2,w3,w175],[w226,w0,w4,w6,w175],[w226,w103,w2,w6,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_15 : LevelN true s27_T 4 s27_d_4_15 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 19 [1509200386145959357,3467240386857769867,212015]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_16 : List (List Nat) := [[w4,w2,w259,w65,w260],[w4,w2,w259,w65,w261],[w262,w191,w4,w3,w200],[w177,w191,w4,w250,w200],[w263,w191,w4,w3,w200],[w196,w191,w4,w250,w200],[w191,w4,w206,w3,w173],[w191,w4,w213,w250,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_16 : LevelN true s27_T 4 s27_d_4_16 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 8 [1931697336499]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_17 : List (List Nat) := [[w4,w206,w3,w65,w200],[w4,w213,w250,w65,w200],[w128,w4,w3,w65,w207],[w191,w4,w3,w173,w207],[w191,w4,w3,w207],[w177,w191,w4,w251,w173],[w226,w4,w2,w3,w207],[w263,w4,w2,w3,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_17 : LevelN true s27_T 4 s27_d_4_17 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 8 [6602824813266235187]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_18 : List (List Nat) := [[w226,w0,w4,w2,w260],[w201,w4,w2,w3,w260],[w191,w4,w3,w260,w200],[w191,w4,w8,w3,w260],[w191,w4,w3,w260,w207],[w262,w4,w2,w3,w207],[w4,w2,w206,w3,w260],[w128,w4,w3,w252,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_18 : LevelN true s27_T 4 s27_d_4_18 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 12 [2520385018813684898,36146]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_19 : List (List Nat) := [[w177,w139,w191,w4,w200],[w191,w4,w3,w200,w207],[w196,w139,w191,w4,w200],[w201,w4,w2,w3,w207],[w139,w4,w2,w208,w200],[w191,w4,w209,w3,w173],[w4,w209,w3,w65,w200],[w226,w4,w2,w209,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_19 : LevelN true s27_T 4 s27_d_4_19 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 14 [14064498240308754975,63990502732225]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_20 : List (List Nat) := [[w201,w264,w4,w2,w3],[w191,w264,w4,w3,w200],[w264,w4,w2,w225,w3],[w201,w4,w2,w208,w265],[w210,w4,w3,w182,w173],[w210,w4,w3,w65,w200],[w191,w4,w266,w3,w200],[w191,w4,w3,w267,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_20 : LevelN true s27_T 4 s27_d_4_20 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 6 [10659611484975]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_21 : List (List Nat) := [[w191,w4,w3,w268,w200],[w0,w4,w213,w253],[w254,w4,w213,w3],[w177,w254,w4,w8,w3],[w201,w4,w206,w3,w173],[w226,w4,w206,w3,w200],[w201,w262,w4,w6,w173],[w262,w226,w4,w6,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_21 : LevelN true s27_T 4 s27_d_4_21 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 16 [14893907242063084187,41479514694113]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_22 : List (List Nat) := [[w201,w4,w269,w3,w173],[w226,w4,w269,w3,w200],[w103,w2,w3,w227,w175],[w0,w4,w6,w227,w175],[w270,w4,w2,w3,w227],[w103,w2,w6,w227,w175],[w270,w4,w2,w6,w227],[w271,w2,w3,w227,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_22 : LevelN true s27_T 4 s27_d_4_22 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 2 [1234]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_23 : List (List Nat) := [[w271,w2,w3,w175,w211],[w272,w2,w3,w227,w175],[w273,w2,w3,w227,w175],[w4,w6,w227,w200,w253],[w254,w4,w6,w173,w227],[w228,w2,w3,w227,w253],[w254,w4,w3,w227,w200],[w254,w4,w3,w173,w211]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_23 : LevelN true s27_T 4 s27_d_4_23 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [51327357231545756]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_24 : List (List Nat) := [[w210,w4,w2,w3,w227],[w4,w266,w2,w3,w211],[w229,w4,w266,w2,w3],[w274,w4,w2,w3,w227],[w177,w275,w4,w2,w211],[w276,w4,w3,w227,w200],[w276,w4,w3,w173,w211],[w4,w277,w3,w227,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_24 : LevelN true s27_T 4 s27_d_4_24 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 12 [859039647011953425,369110332687]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_25 : List (List Nat) := [[w4,w277,w3,w173,w211],[w278,w4,w6,w227,w200],[w177,w4,w180,w3,w258],[w264,w4,w180,w3,w200],[w184,w4,w209,w3,w173],[w159,w4,w209,w3,w200],[w159,w264,w4,w6,w200],[w210,w4,w180,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_25 : LevelN true s27_T 4 s27_d_4_25 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [34161041349403]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_26 : List (List Nat) := [[w4,w266,w180,w3,w200],[w210,w159,w4,w3,w200],[w4,w6,w22,w279,w200],[w280,w2,w3,w22,w279],[w281,w4,w3,w22,w200],[w0,w4,w213,w175,w253],[w254,w4,w213,w3,w175],[w196,w4,w6,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_26 : LevelN true s27_T 4 s27_d_4_26 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 7 [986791747360137196]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_27 : List (List Nat) := [[w177,w254,w4,w6,w175],[w177,w254,w4,w3,w258],[w177,w4,w282,w3,w258],[w0,w4,w282,w173,w283],[w284,w285,w4,w3,w173],[w286,w285,w4,w3,w200],[w4,w282,w3,w200,w283],[w285,w4,w282,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_27 : LevelN true s27_T 4 s27_d_4_27 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 5 [420655864860]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_28 : List (List Nat) := [[w4,w248,w3,w173,w230],[w4,w248,w3,w200,w253],[w254,w4,w248,w3,w173],[w249,w4,w6,w200,w253],[w249,w254,w4,w6,w173],[w249,w4,w2,w3,w287],[w249,w254,w4,w3,w200],[w212,w6,w175,w200,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_28 : LevelN true s27_T 4 s27_d_4_28 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 9 [301614974668231107]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_29 : List (List Nat) := [[w254,w212,w6,w173,w175],[w226,w212,w2,w6,w175],[w226,w0,w212,w2,w175],[w254,w212,w3,w175,w200],[w201,w212,w2,w3,w175],[w254,w103,w3,w173,w175],[w288,w254,w4,w3,w175],[w270,w254,w4,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_29 : LevelN true s27_T 4 s27_d_4_29 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 10 [15696222288052601903,115145]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_30 : List (List Nat) := [[w103,w6,w175,w200,w253],[w254,w103,w6,w173,w175],[w4,w6,w200,w258,w253],[w4,w6,w175,w200,w289],[w254,w4,w6,w175,w200],[w270,w4,w6,w200,w253],[w4,w6,w175,w290,w253],[w201,w4,w6,w175,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_30 : LevelN true s27_T 4 s27_d_4_30 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 33 [11321137951684703683,10428314428981845149,13318768938901375883,2549265147333520]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_31 : List (List Nat) := [[w201,w4,w6,w175,w253],[w254,w4,w6,w173,w258],[w226,w254,w4,w6,w175],[w201,w254,w4,w6,w175],[w288,w254,w4,w6,w175],[w270,w254,w4,w6,w173],[w254,w4,w3,w291,w175],[w254,w4,w3,w173,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_31 : LevelN true s27_T 4 s27_d_4_31 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 11 [2061409173476316207,7837]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_32 : List (List Nat) := [[w4,w3,w293,w175,w200],[w294,w4,w2,w3,w253],[w294,w0,w4,w2,w253],[w0,w254,w4,w175,w200],[w0,w254,w4,w173,w258],[w254,w4,w3,w200,w258],[w4,w295,w175,w200,w253],[w296,w4,w2,w3,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_32 : LevelN true s27_T 4 s27_d_4_32 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 3 [777099]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_33 : List (List Nat) := [[w226,w254,w4,w3,w258],[w201,w254,w4,w3,w258],[w4,w282,w3,w173,w297],[w0,w4,w282,w173,w297],[w286,w103,w6,w175,w200],[w4,w6,w175,w200,w211],[w270,w286,w4,w6,w200],[w4,w2,w259,w298,w299]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_33 : LevelN true s27_T 4 s27_d_4_33 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 12 [12878281547224126091,12472]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_34 : List (List Nat) := [[w4,w2,w259,w298,w260],[w4,w2,w259,w298,w300],[w4,w2,w259,w298,w261],[w4,w301,w3,w22,w200],[w302,w4,w6,w22,w200],[w4,w2,w303,w22,w304],[w305,w4,w3,w22,w200],[w4,w306,w3,w22,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_34 : LevelN true s27_T 4 s27_d_4_34 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 4 [199475]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_35 : List (List Nat) := [[w307,w4,w6,w22,w200],[w0,w308,w4,w213,w242],[w0,w212,w4,w213,w242],[w196,w4,w193,w3,w242],[w177,w0,w4,w193,w242],[w4,w2,w213,w193,w3],[w214,w4,w2,w213,w3],[w212,w231,w4,w2,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_35 : LevelN true s27_T 4 s27_d_4_35 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 11 [15111000811627397299,186602226]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_36 : List (List Nat) := [[w0,w212,w4,w2,w213],[w0,w212,w4,w213],[w196,w212,w4,w193,w3],[w196,w4,w2,w193,w3],[w196,w4,w193,w3],[w196,w214,w4,w2,w3],[w196,w212,w309,w4,w3],[w196,w212,w4,w2,w215]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_36 : LevelN true s27_T 4 s27_d_4_36 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 23 [17553637221271416811,13741294822606187793,17704450850999358206,23313]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_37 : List (List Nat) := [[w196,w212,w4,w2,w6],[w196,w212,w4,w6],[w177,w4,w2,w193,w215],[w177,w231,w4,w2,w193],[w177,w0,w212,w4,w193],[w177,w4,w193,w8,w3],[w177,w310,w4,w193,w3],[w177,w4,w2,w193,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_37 : LevelN true s27_T 4 s27_d_4_37 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 18 [12942144722704791087,13199819343843501301,194933609182]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_38 : List (List Nat) := [[w177,w0,w4,w2,w193],[w177,w0,w4,w193],[w177,w4,w2,w193,w216],[w177,w311,w4,w2,w193],[w177,w214,w4,w2,w6],[w177,w214,w0,w4,w2],[w177,w0,w212,w309,w4],[w177,w218,w212,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_38 : LevelN true s27_T 4 s27_d_4_38 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 19 [2293161116986168623,3292685753980465884,213240213527531]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_39 : List (List Nat) := [[w177,w212,w4,w2,w219],[w177,w212,w217,w4,w2],[w177,w212,w312,w4,w2],[w177,w128,w4,w256,w242],[w294,w308,w2,w3,w242],[w294,w0,w308,w2,w242],[w0,w4,w193,w215,w173],[w218,w4,w193,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_39 : LevelN true s27_T 4 s27_d_4_39 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 11 [15181949921503162124,3253916338]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_40 : List (List Nat) := [[w4,w193,w3,w215,w200],[w313,w4,w2,w193,w3],[w4,w193,w219,w3,w173],[w231,w4,w193,w3,w200],[w212,w4,w219,w3,w200],[w212,w231,w4,w6,w200],[w288,w212,w231,w4,w2],[w314,w4,w3,w200,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_40 : LevelN true s27_T 4 s27_d_4_40 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 11 [6569470860373176607,3266666285]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_41 : List (List Nat) := [[w203,w4,w315,w3,w173],[w4,w233,w315,w3,w200],[w203,w316,w4,w6,w173],[w203,w316,w4,w3,w200],[w103,w316,w233,w2,w173],[w316,w4,w233,w6,w200],[w203,w4,w317,w3,w173],[w4,w233,w2,w3,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_41 : LevelN true s27_T 4 s27_d_4_41 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 9 [9437344940088348812,3]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_42 : List (List Nat) := [[w203,w4,w2,w3,w260],[w0,w4,w233,w2,w260],[w247,w203,w4,w3,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_42 : LevelN true s27_T 4 s27_d_4_42 := levelStep_fast (nl := 26) (nx := s27_x_3) (decHints s27_P 3 [2197303068]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_4 : List (List Nat) := (((((s27_d_4_0 ++ s27_d_4_1) ++ (s27_d_4_2 ++ (s27_d_4_3 ++ s27_d_4_4))) ++ ((s27_d_4_5 ++ s27_d_4_6) ++ (s27_d_4_7 ++ (s27_d_4_8 ++ s27_d_4_9)))) ++ (((s27_d_4_10 ++ s27_d_4_11) ++ (s27_d_4_12 ++ (s27_d_4_13 ++ s27_d_4_14))) ++ ((s27_d_4_15 ++ (s27_d_4_16 ++ s27_d_4_17)) ++ (s27_d_4_18 ++ (s27_d_4_19 ++ s27_d_4_20))))) ++ ((((s27_d_4_21 ++ s27_d_4_22) ++ (s27_d_4_23 ++ (s27_d_4_24 ++ s27_d_4_25))) ++ ((s27_d_4_26 ++ (s27_d_4_27 ++ s27_d_4_28)) ++ (s27_d_4_29 ++ (s27_d_4_30 ++ s27_d_4_31)))) ++ (((s27_d_4_32 ++ s27_d_4_33) ++ (s27_d_4_34 ++ (s27_d_4_35 ++ s27_d_4_36))) ++ ((s27_d_4_37 ++ (s27_d_4_38 ++ s27_d_4_39)) ++ (s27_d_4_40 ++ (s27_d_4_41 ++ s27_d_4_42))))))
set_option maxRecDepth 16384 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_4_0 s27_l_4_1) (LevelN_append s27_l_4_2 (LevelN_append s27_l_4_3 s27_l_4_4))) (LevelN_append (LevelN_append s27_l_4_5 s27_l_4_6) (LevelN_append s27_l_4_7 (LevelN_append s27_l_4_8 s27_l_4_9)))) (LevelN_append (LevelN_append (LevelN_append s27_l_4_10 s27_l_4_11) (LevelN_append s27_l_4_12 (LevelN_append s27_l_4_13 s27_l_4_14))) (LevelN_append (LevelN_append s27_l_4_15 (LevelN_append s27_l_4_16 s27_l_4_17)) (LevelN_append s27_l_4_18 (LevelN_append s27_l_4_19 s27_l_4_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_4_21 s27_l_4_22) (LevelN_append s27_l_4_23 (LevelN_append s27_l_4_24 s27_l_4_25))) (LevelN_append (LevelN_append s27_l_4_26 (LevelN_append s27_l_4_27 s27_l_4_28)) (LevelN_append s27_l_4_29 (LevelN_append s27_l_4_30 s27_l_4_31)))) (LevelN_append (LevelN_append (LevelN_append s27_l_4_32 s27_l_4_33) (LevelN_append s27_l_4_34 (LevelN_append s27_l_4_35 s27_l_4_36))) (LevelN_append (LevelN_append s27_l_4_37 (LevelN_append s27_l_4_38 s27_l_4_39)) (LevelN_append s27_l_4_40 (LevelN_append s27_l_4_41 s27_l_4_42))))))
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 339 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w220,w4,w2,w6,w173],[w220,w4,w2,w3,w200],[w1,w4,w2,w213,w242],[w177,w4,w2,w131,w242],[w177,w1,w4,w2,w318],[w177,w319,w1,w4,w2,w242],[w177,w319,w1,w4,w2],[w4,w2,w320,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 119 [4121138020424159628,2461536194519775007,16357235964236652585,16999775712304111281,16155275111839820561,14897571950572531381,16999756118054620878,15284068180018797316,16135019909594561827,16052214366723815424,12803982995530626003,125750864633704930]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w222,w4,w2,w6,w173],[w222,w4,w2,w3,w200],[w224,w4,w2,w6,w173],[w224,w4,w2,w3,w200],[w192,w4,w2,w3,w65,w173],[w194,w0,w4,w2,w65,w173],[w194,w191,w4,w2,w3,w173],[w194,w4,w2,w3,w65,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 95 [3103309082198598323,5423658530856394571,795759631114382080,12151140895601120,1232808827325347313,10096560531431330611,356789189203272224,14124892682474946707,3675978472378831297,19247]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w4,w2,w225,w3,w19,w173],[w201,w4,w2,w3,w19,w173],[w226,w0,w4,w2,w19,w173],[w226,w178,w4,w2,w3,w173],[w226,w4,w2,w3,w19,w200],[w0,w4,w2,w19,w173,w227],[w178,w4,w2,w3,w173,w227],[w4,w2,w3,w19,w227,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 45 [2027199812167344011,148523266087213915,3729816889450611443,3448527992151579651,3670642277893341683,43479012655]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w4,w2,w3,w19,w173,w211],[w229,w4,w2,w3,w19,w173],[w194,w4,w2,w3,w227],[w307,w4,w2,w3,w173,w227],[w192,w159,w4,w2,w3,w173],[w194,w4,w2,w180,w3,w173],[w194,w0,w159,w4,w2,w173],[w194,w159,w4,w2,w3,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 49 [5979407133186322612,16186497468121214412,2283872773407114849,3387230016480469745,18243965744307741174,12743818041386278787,58973979632]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w192,w4,w2,w3,w22,w175],[w194,w0,w4,w2,w22,w175],[w194,w4,w2,w3,w31,w175],[w194,w136,w4,w2,w3,w175],[w194,w4,w2,w3,w22,w258],[w192,w4,w2,w3,w242],[w194,w4,w2,w8,w3,w242],[w194,w212,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 51 [5727250191620986800,7357774442542614450,6628231256586171883,2295554828257287164,17794974437913927180,8778752]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w194,w0,w4,w2,w242],[w194,w319,w4,w2,w3],[w4,w2,w193,w3,w19,w173],[w214,w4,w2,w3,w19,w173],[w212,w231,w4,w2,w19,w173],[w0,w212,w4,w2,w19,w173],[w178,w212,w4,w2,w3,w173],[w212,w4,w2,w3,w19,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 69 [4950353196796416001,16123960548466656756,16010090460879986915,17489622842853285555,17135214656921116553,6889515601928079151,3521685149572053448,9163518583627611969,13329660448240]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w4,w2,w232,w3,w19,w173],[w203,w4,w2,w3,w19,w173],[w316,w4,w233,w2,w19,w173],[w0,w4,w233,w2,w19,w173],[w178,w4,w233,w2,w3,w173],[w4,w233,w2,w3,w19,w200],[w4,w3,w198,w29],[w321,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 36 [14021386525951565708,6884941013311531512,17789847034924817930,187342054507347213]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w322,w0,w4,w2,w173],[w322,w4,w2,w3,w200],[w4,w3,w234,w198],[w0,w4,w2,w238,w242],[w4,w2,w3,w236,w242],[w319,w4,w2,w3,w238],[w4,w2,w323,w3,w238],[w324,w0,w4,w2,w238]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 108 [633480576217960844,10615987087358464546,13111477507504213984,16334858444784919987,6003826177602169680,7578257530916176563,16118593831992306475,18157274810547352243,15660372603622334953,627508]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_8 : List (List Nat) := [[w324,w4,w2,w3,w236],[w0,w4,w2,w238,w325],[w4,w2,w3,w236,w325],[w235,w4,w2,w3,w238],[w4,w2,w237,w3,w238],[w326,w0,w4,w2,w238],[w326,w4,w2,w3,w236],[w4,w3,w198,w22,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_8 : LevelN true s27_T 5 s27_d_5_8 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 138 [10615987087367903488,10570710347858719488,1020909926105816580,3169288114952830811,4466417441375958059,4405597757234817835,15647754472635759513,2203026649859606007,689953758024539759,689812265485592304,4422347066170364816,10661624831163389242,2430993112696511232]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_9 : List (List Nat) := [[w196,w5,w4,w198,w22],[w239,w5,w4,w3,w198],[w196,w5,w4,w2,w242],[w177,w4,w2,w327,w242],[w177,w4,w2,w243],[w177,w5,w319,w4,w2],[w0,w4,w2,w243,w173],[w4,w2,w3,w243,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_9 : LevelN true s27_T 5 s27_d_5_9 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 163 [12264229075178878283,15825452645408923531,4032328970956397396,11065829288966740473,10034879735690505051,4031799022964152639,6565789421377113937,6139509468178592847,1967708337333994475,239626760819528160,4831786066320221278,16950734375509420861,3687088294948716011,12989140788380503125,12921763977730805986,6147416457936745138,3109466853932959]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_10 : List (List Nat) := [[w197,w4,w2,w3,w173],[w245,w0,w4,w2,w173],[w245,w4,w2,w3,w200],[w226,w4,w2,w3,w22,w202],[w4,w2,w6,w65,w173,w202],[w4,w2,w3,w182,w173,w202],[w191,w4,w2,w3,w173,w202],[w4,w2,w3,w65,w202,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_10 : LevelN true s27_T 5 s27_d_5_10 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 75 [5702376410990977638,11144805529447833125,5733682696749687601,5767199317257523749,5694097250828026287,7490752705857642390,11997404657141987199,124400]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_11 : List (List Nat) := [[w4,w2,w3,w65,w173,w204],[w139,w4,w2,w65,w173,w202],[w226,w4,w2,w3,w65,w202],[w226,w4,w2,w3,w202],[w4,w2,w180,w3,w173,w202],[w159,w4,w2,w6,w173,w202],[w159,w4,w2,w3,w202,w200],[w159,w4,w2,w3,w173,w204]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_11 : LevelN true s27_T 5 s27_d_5_11 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 44 [18024015870932580339,3067231031203463722,1288213453962419714,756342835844790655,3607539702765951]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_12 : List (List Nat) := [[w4,w2,w6,w22,w202,w175],[w4,w2,w3,w31,w202,w175],[w136,w4,w2,w3,w202,w175],[w4,w2,w3,w22,w175,w204],[w4,w2,w3,w22,w202,w258],[w4,w233,w2,w3,w202],[w4,w2,w323,w3,w202],[w324,w4,w2,w8,w3,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_12 : LevelN true s27_T 5 s27_d_5_12 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 52 [34781383051686144,17297429038025964493,17722165891662458866,14776829285921648650,3428099070668893393,20767]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_13 : List (List Nat) := [[w324,w4,w2,w6,w202],[w324,w4,w2,w3,w204],[w4,w2,w248,w3,w65,w173],[w249,w4,w2,w6,w65,w173],[w249,w4,w2,w3,w182,w173],[w249,w191,w4,w2,w3,w173],[w249,w4,w2,w3,w65,w200],[w249,w139,w4,w2,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_13 : LevelN true s27_T 5 s27_d_5_13 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 44 [15911516563040967807,9217780121739849740,12617451044337675485,7710021721222511350,17343564129582874379,2666487]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_14 : List (List Nat) := [[w4,w2,w170,w250,w65,w173],[w191,w88,w4,w2,w250,w173],[w88,w4,w2,w250,w65,w200],[w88,w328,w4,w2,w65,w173],[w88,w4,w2,w251,w65,w173],[w139,w4,w2,w170,w65,w173],[w139,w183,w4,w2,w65,w173],[w139,w191,w88,w4,w2,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_14 : LevelN true s27_T 5 s27_d_5_14 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 39 [11164875528722820884,17706481517942296386,31420695933026692,11736413600036015023,6470278335694578]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_15 : List (List Nat) := [[w139,w88,w4,w2,w65,w200],[w139,w329,w88,w4,w2,w65],[w226,w139,w88,w4,w2,w173],[w4,w2,w170,w3,w173,w253],[w88,w4,w2,w3,w200,w253],[w254,w88,w4,w2,w3,w173],[w88,w4,w2,w225,w3,w173],[w201,w88,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_15 : LevelN true s27_T 5 s27_d_5_15 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 41 [8043695978873466715,18086086268901523969,18017764872836281795,14703114380686372768,13047454888865244079,224717486351864]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_16 : List (List Nat) := [[w226,w4,w2,w170,w3,w173],[w226,w310,w88,w2,w3,w173],[w226,w88,w4,w2,w6,w173],[w226,w88,w4,w2,w3,w200],[w4,w2,w170,w3,w173,w227],[w4,w2,w3,w173,w227,w330],[w88,w4,w2,w6,w173,w227],[w88,w4,w2,w3,w227,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_16 : LevelN true s27_T 5 s27_d_5_16 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 44 [8427203701306102239,17309109496377783744,17921812892088303901,17491722022515936116,2166250873174362939,10315197050559332975,16]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_17 : List (List Nat) := [[w88,w4,w2,w3,w173,w211],[w229,w88,w4,w2,w3,w173],[w212,w4,w2,w170,w3,w173],[w88,w4,w2,w193,w3,w173],[w214,w88,w4,w2,w3,w173],[w88,w212,w4,w2,w215,w173],[w88,w212,w4,w2,w6,w173],[w88,w212,w4,w2,w3,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_17 : LevelN true s27_T 5 s27_d_5_17 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 32 [16135565392164622060,5474619645393173552,15402111665401715755,7777800955555193079,3496402938973168]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_18 : List (List Nat) := [[w88,w4,w2,w256,w173,w242],[w257,w4,w2,w170,w173,w242],[w257,w88,w4,w2,w200,w242],[w4,w233,w2,w170,w3,w173],[w88,w4,w2,w232,w3,w173],[w203,w88,w4,w2,w3,w173],[w247,w88,w4,w233,w2,w173],[w88,w4,w233,w2,w6,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_18 : LevelN true s27_T 5 s27_d_5_18 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 39 [2157669457079884111,16114739238354870066,1450685955324191521,16074177136771516607,2440714544431547425,5704073070696198663,10]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_19 : List (List Nat) := [[w88,w4,w233,w2,w3,w200],[w201,w4,w2,w3,w22,w175],[w226,w4,w2,w6,w22,w175],[w226,w0,w4,w2,w22,w175],[w226,w4,w2,w3,w22,w258],[w262,w4,w2,w3,w65,w175],[w177,w4,w2,w250,w65,w175],[w226,w4,w2,w250,w3,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_19 : LevelN true s27_T 5 s27_d_5_19 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 25 [8222992978566236351,15542924121879546447,289391598535759803]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_20 : List (List Nat) := [[w4,w2,w3,w65,w260,w175],[w177,w139,w4,w2,w65,w175],[w226,w139,w4,w2,w3,w175],[w4,w2,w213,w3,w65,w175],[w196,w4,w2,w3,w65,w175],[w4,w2,w3,w268,w65,w175],[w177,w4,w2,w6,w65,w175],[w177,w0,w4,w2,w65,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_20 : LevelN true s27_T 5 s27_d_5_20 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 25 [17996157745260138418,17310358857821728771,2845569864]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_21 : List (List Nat) := [[w177,w4,w2,w3,w182,w175],[w177,w191,w4,w2,w3,w175],[w177,w4,w2,w3,w65,w258],[w201,w4,w2,w3,w65,w175],[w226,w4,w2,w6,w65,w175],[w226,w0,w4,w2,w65,w175],[w226,w191,w4,w2,w3,w175],[w226,w4,w2,w3,w65,w258]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_21 : LevelN true s27_T 5 s27_d_5_21 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 31 [17535034046794448681,10345811723510874712,8027940879380323286,37157155]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_22 : List (List Nat) := [[w4,w2,w225,w3,w175],[w201,w226,w4,w2,w3,w175],[w201,w4,w2,w3,w175],[w262,w226,w4,w2,w3,w175],[w331,w226,w4,w2,w3,w175],[w226,w4,w2,w3,w6,w175],[w226,w4,w2,w6,w175],[w226,w0,w4,w2,w3,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_22 : LevelN true s27_T 5 s27_d_5_22 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 75 [2269006011587701026,10062154750559820546,10767847194813504290,2243359971546454814,8051292727310163714,8040173938687357750,11053796336288218069,4700556627763]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_23 : List (List Nat) := [[w226,w0,w4,w2,w175],[w226,w4,w2,w3,w258],[w332,w4,w2,w3,w65,w173],[w139,w4,w2,w259,w65,w173],[w332,w4,w2,w259,w65,w173],[w176,w4,w2,w3,w65,w260],[w191,w4,w8,w250,w3,w173],[w128,w4,w250,w3,w65,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_23 : LevelN true s27_T 5 s27_d_5_23 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 46 [15136482278866786893,691496057420290725,11753816743360856880,6558846981924306704,196100319]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_24 : List (List Nat) := [[w4,w179,w2,w250,w65,w173],[w201,w4,w2,w250,w3,w173],[w191,w4,w250,w3,w173,w200],[w191,w4,w250,w3,w200],[w262,w191,w4,w2,w3,w173],[w177,w191,w4,w2,w250,w173],[w262,w4,w2,w3,w65,w200],[w177,w4,w2,w250,w65,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_24 : LevelN true s27_T 5 s27_d_5_24 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 71 [3869255478602838817,18155620556831939363,11172082364035091380,5718176889568966067,6596598204844257832,5309954181589512671,18155306560683720383,17504354515933020639,52498914092061]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_25 : List (List Nat) := [[w226,w4,w2,w250,w3,w200],[w263,w4,w2,w3,w65,w200],[w196,w4,w2,w250,w65,w200],[w201,w4,w2,w250,w3,w200],[w4,w2,w206,w3,w65,w173],[w4,w266,w2,w250,w65,w173],[w4,w2,w213,w250,w65,w173],[w128,w4,w251,w3,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_25 : LevelN true s27_T 5 s27_d_5_25 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 46 [2158503252985229826,2602510750670871316,6596411976071469858,2157606350578486107,16074080453757362163,1006162141995987009,196136756]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_26 : List (List Nat) := [[w191,w4,w251,w3,w173],[w4,w2,w3,w65,w173,w207],[w4,w2,w3,w65,w207],[w177,w4,w2,w251,w65,w173],[w226,w4,w2,w251,w3,w173],[w0,w4,w2,w65,w173,w260],[w191,w4,w2,w3,w173,w260],[w4,w2,w3,w65,w260,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_26 : LevelN true s27_T 5 s27_d_5_26 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 71 [501037845465117730,17424278511874155085,17994008284571181009,4159565115021701750,11194597498187002715,2594864265882099611,17994845843864134477,10319874969859902104,10666969793338]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_27 : List (List Nat) := [[w226,w4,w2,w3,w260],[w4,w2,w8,w3,w65,w260],[w128,w4,w2,w3,w65,w260],[w4,w2,w3,w65,w260,w261],[w333,w4,w2,w3,w65,w260],[w0,w4,w2,w65,w260],[w191,w4,w2,w3,w260],[w4,w2,w3,w65,w260,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_27 : LevelN true s27_T 5 s27_d_5_27 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 68 [17307898389078159282,4391611580522902305,13672825805286604722,11821556792129397565,11186091120962763771,18249113024497205700,11183515524797274908,170803679]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_28 : List (List Nat) := [[w334,w4,w2,w3,w65],[w262,w4,w2,w3,w260],[w139,w191,w4,w8,w3,w173],[w139,w4,w2,w335,w65,w173],[w139,w128,w4,w3,w65,w200],[w196,w139,w4,w2,w65,w173],[w226,w139,w0,w4,w2,w173],[w201,w139,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_28 : LevelN true s27_T 5 s27_d_5_28 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 50 [3679048617906354611,18028932827780865955,14109570984279532573,3481809233643700684,9867978020909957343,100178383147535]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_29 : List (List Nat) := [[w139,w191,w4,w3,w173,w200],[w139,w191,w4,w3,w200],[w177,w139,w191,w4,w2,w173],[w177,w139,w4,w2,w65,w200],[w226,w139,w4,w2,w3,w200],[w4,w2,w3,w65,w200,w207],[w4,w2,w3,w252,w65],[w196,w139,w4,w2,w65,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_29 : LevelN true s27_T 5 s27_d_5_29 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 83 [5899534611898935538,4674626121533600193,2086520519462654134,12785538591015787355,17992492878138777077,150059116581295389,12919971581097095970,6558681386314964473,10018454427234000303,12840299879664758832,666611087541]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_30 : List (List Nat) := [[w201,w139,w4,w2,w3,w200],[w336,w4,w2,w3,w65],[w4,w2,w209,w3,w65,w173],[w191,w264,w4,w2,w3,w173],[w264,w4,w2,w3,w65,w200],[w226,w264,w4,w2,w3],[w4,w2,w225,w3,w265],[w201,w226,w4,w2,w3,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_30 : LevelN true s27_T 5 s27_d_5_30 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 75 [5899534690865246859,11183241833477420468,14931068532995275186,15128166987430089206,9004296547093937396,17310232297180638351,9212106715648887404,2441530602677018877,6265864692542]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_31 : List (List Nat) := [[w201,w4,w2,w3,w265],[w226,w4,w2,w8,w3,w265],[w226,w0,w4,w2,w265],[w226,w337,w4,w2,w3],[w210,w4,w2,w3,w65,w173],[w0,w4,w266,w2,w65,w173],[w4,w266,w2,w3,w182,w173],[w191,w4,w266,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_31 : LevelN true s27_T 5 s27_d_5_31 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 74 [15563237155787463458,2043258036481801599,2495902536749658639,5378195200812315151,1127256769168550474,3761869057671443362,14924456236947469082,2027114349836759225,1003999]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_32 : List (List Nat) := [[w4,w266,w2,w3,w65,w200],[w0,w4,w2,w268,w65,w173],[w4,w2,w3,w65,w267,w173],[w191,w4,w2,w3,w268,w173],[w4,w2,w3,w268,w65,w200],[w4,w2,w213,w3,w253],[w196,w4,w2,w3,w253],[w177,w4,w2,w8,w3,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_32 : LevelN true s27_T 5 s27_d_5_32 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 66 [3815989189020868363,440774152385749471,11175152455740645855,16085084578602796011,229743083236471393,16981309110143792027,12230011002910645004,260737337515931]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_33 : List (List Nat) := [[w177,w0,w4,w2,w253],[w177,w254,w4,w2,w3],[w226,w4,w2,w206,w3,w173],[w201,w262,w4,w2,w3,w173],[w262,w226,w4,w2,w6,w173],[w262,w226,w4,w2,w3,w200],[w226,w4,w2,w269,w3,w173],[w331,w201,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_33 : LevelN true s27_T 5 s27_d_5_33 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 87 [5348629417641091082,2021723999302202112,15686637602266537883,5672763538100826670,13629407460314595780,17992778002309446299,17629166878306555421,7358310465434449437,15634353717395371147,18016491611896100050,480874456]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_34 : List (List Nat) := [[w331,w226,w0,w4,w2,w173],[w331,w226,w4,w2,w3,w200],[w4,w2,w213,w3,w22,w338],[w177,w4,w2,w3,w22,w339],[w4,w2,w3,w6,w227,w175],[w4,w2,w6,w227,w175],[w0,w4,w2,w3,w227,w175],[w0,w4,w2,w227,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_34 : LevelN true s27_T 5 s27_d_5_34 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 52 [10049493097913460879,14194940315127628578,14032761100071399441,6637791025676665531,14191155026718669775,16337303206162534699,273]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_35 : List (List Nat) := [[w4,w2,w3,w227,w175,w211],[w4,w2,w3,w175,w211],[w229,w4,w2,w3,w175],[w4,w2,w3,w227,w258],[w4,w2,w3,w227,w175,w340],[w278,w4,w2,w3,w227,w175],[w4,w2,w6,w173,w227,w253],[w0,w4,w2,w173,w227,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_35 : LevelN true s27_T 5 s27_d_5_35 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 58 [12685244986130559003,3326778167136465584,804766692674432027,3521757863585065739,7354659796052410380,1084469278371421680,6277438153649101580,386359902431]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_36 : List (List Nat) := [[w4,w2,w3,w227,w200,w253],[w4,w2,w3,w173,w211,w253],[w254,w4,w2,w3,w173,w227],[w177,w4,w2,w3,w227,w253],[w4,w266,w2,w3,w227],[w4,w2,w213,w3,w227],[w177,w4,w2,w8,w3,w227],[w177,w4,w2,w6,w227]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_36 : LevelN true s27_T 5 s27_d_5_36 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 96 [2157419650297044466,17902335346449550199,6277437387168555097,11744001924342968799,18280392404601212337,8006751089303000861,12810240640725150968,17455689491612286014,15842274465260748835,2169539979008731921,4549745117581324763,111026]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_37 : List (List Nat) := [[w177,w4,w2,w3,w227,w211],[w177,w4,w2,w3,w211],[w177,w229,w4,w2,w3],[w272,w4,w2,w3,w173,w227],[w0,w4,w2,w173,w227,w340],[w4,w2,w3,w227,w200,w340],[w4,w2,w3,w173,w211,w340],[w276,w4,w2,w3,w173,w227]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_37 : LevelN true s27_T 5 s27_d_5_37 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 72 [15785607908012657419,795746166539995247,13960840820761488364,1008471012927806974,11235898067367641027,4606033545581566957,13990183684360310258,1232857033720312089,797156839882088203,1424928918196187]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_38 : List (List Nat) := [[w4,w273,w2,w3,w173,w227],[w4,w2,w277,w3,w173,w227],[w278,w4,w2,w6,w173,w227],[w278,w4,w2,w3,w227,w200],[w278,w4,w2,w3,w173,w211],[w159,w4,w2,w213,w3,w175],[w177,w4,w2,w180,w3,w175],[w177,w159,w4,w2,w6,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_38 : LevelN true s27_T 5 s27_d_5_38 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 40 [584888784010554575,17343542544783475167,16076487404063612757,9358211349935599745,13565087372314522034,2161111810099133872,60670520]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_39 : List (List Nat) := [[w177,w159,w4,w2,w3,w258],[w264,w4,w2,w180,w3,w173],[w159,w4,w2,w209,w3,w173],[w159,w264,w4,w2,w6,w173],[w159,w264,w4,w2,w3,w200],[w4,w266,w2,w180,w3,w173],[w210,w159,w4,w2,w3,w173],[w159,w4,w266,w2,w3,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_39 : LevelN true s27_T 5 s27_d_5_39 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 39 [12617761178651205113,2159974657888361972,16089142617654117480,14960104199382152833,17978896453830832313,15823148768957501830,17345736663946133983,229681181]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_40 : List (List Nat) := [[w176,w4,w2,w3,w22,w279],[w4,w2,w3,w22,w330,w175],[w341,w4,w2,w3,w22,w258],[w341,w342,w4,w2,w3,w22],[w307,w4,w2,w3,w22,w175],[w4,w2,w6,w22,w173,w279],[w4,w2,w3,w22,w279,w200],[w4,w2,w3,w22,w173,w343]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_40 : LevelN true s27_T 5 s27_d_5_40 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 19 [2159390268673032779,17851004346148188600,1739642909]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_41 : List (List Nat) := [[w281,w4,w2,w3,w22,w173],[w307,w4,w2,w3,w22,w279],[w4,w2,w213,w3,w175,w253],[w196,w4,w2,w3,w175,w253],[w262,w4,w2,w3,w175,w253],[w4,w2,w3,w260,w175,w253],[w177,w212,w2,w3,w175,w253],[w177,w4,w2,w6,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_41 : LevelN true s27_T 5 s27_d_5_41 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 37 [16121896331758139318,11241043772829466241,13905723365883882303,13851735291355729337,63739]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_42 : List (List Nat) := [[w177,w0,w4,w2,w175,w253],[w177,w4,w2,w3,w258,w253],[w177,w4,w2,w3,w175,w289],[w177,w254,w4,w2,w3,w175],[w177,w4,w2,w344,w175,w253],[w177,w345,w4,w2,w175,w253],[w177,w4,w2,w282,w3,w175],[w286,w4,w2,w213,w3,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_42 : LevelN true s27_T 5 s27_d_5_42 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 34 [10511183552148570591,16089071464496178082,14020233375415189377,18289045302925106252,59109423389]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_43 : List (List Nat) := [[w286,w177,w4,w2,w6,w175],[w286,w177,w4,w2,w3,w258],[w286,w0,w4,w2,w173,w283],[w285,w4,w3,w31,w173,w175],[w284,w4,w2,w3,w173,w283],[w4,w2,w3,w173,w230,w283],[w285,w4,w3,w22,w175,w200],[w4,w2,w195,w22,w175,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_43 : LevelN true s27_T 5 s27_d_5_43 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 31 [2159796605720058931,6421557225711595593,1145055563350138635,10511220479555020018,231067814]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_44 : List (List Nat) := [[w286,w4,w2,w3,w200,w283],[w285,w4,w3,w22,w173,w258],[w286,w285,w4,w2,w3,w173],[w4,w2,w282,w3,w173,w283],[w136,w4,w248,w3,w173,w175],[w4,w248,w3,w22,w175,w200],[w4,w248,w3,w22,w173,w258],[w4,w2,w248,w3,w173,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_44 : LevelN true s27_T 5 s27_d_5_44 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 42 [14308462733145117151,12689052338251870397,2158510509948214781,11033247171659893625,16094998686171208145,12186171138186857105,24699965919]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_45 : List (List Nat) := [[w249,w4,w6,w22,w175,w200],[w249,w4,w2,w6,w173,w253],[w249,w4,w2,w3,w173,w289],[w249,w284,w4,w2,w3,w173],[w249,w4,w2,w3,w173,w230],[w249,w4,w2,w3,w200,w253],[w249,w212,w2,w3,w173,w253],[w249,w254,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_45 : LevelN true s27_T 5 s27_d_5_45 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 32 [2157484570045440051,18219821903509577673,2160822620572870941,10511341185732938665,2159682256510235311,55022051289]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_46 : List (List Nat) := [[w249,w345,w4,w2,w173,w253],[w249,w226,w4,w2,w3,w253],[w4,w6,w22,w175,w200,w253],[w254,w4,w6,w22,w173,w175],[w254,w4,w3,w22,w175,w200],[w254,w4,w3,w22,w173,w258],[w212,w2,w6,w173,w175,w253],[w0,w212,w2,w173,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_46 : LevelN true s27_T 5 s27_d_5_46 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 33 [13635875737014575618,14689004271734624011,3637540443593051091,11664070275943670239,60940194]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_47 : List (List Nat) := [[w212,w2,w3,w175,w200,w253],[w212,w2,w3,w173,w258,w253],[w254,w212,w2,w3,w173,w175],[w226,w212,w2,w3,w175],[w4,w2,w3,w175,w346,w253],[w4,w2,w3,w173,w347,w253],[w348,w4,w2,w3,w173,w175],[w103,w2,w3,w173,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_47 : LevelN true s27_T 5 s27_d_5_47 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 51 [11664196591222126768,17301577586242981124,11664070275839515165,144850048892673540,14096793680630252032,7646532082921476361,3153288284]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_48 : List (List Nat) := [[w0,w4,w6,w173,w175,w253],[w4,w3,w6,w175,w200,w253],[w254,w4,w3,w6,w173,w175],[w288,w4,w2,w3,w175,w253],[w270,w4,w2,w3,w173,w253],[w103,w2,w6,w173,w175,w253],[w4,w2,w6,w175,w200,w253],[w4,w6,w175,w200,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_48 : LevelN true s27_T 5 s27_d_5_48 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 80 [17536097763282762559,1436841798196775197,14546503227682976063,17422071663139823089,3700967262988044829,2159935476352983519,10069076574971124906,16125734357225415135,4152845920070319521,6682227071005538483,16108166360355970547,2157421909337357217,12816975287940145146,22257]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_49 : List (List Nat) := [[w4,w2,w6,w173,w258,w253],[w4,w349,w6,w173,w175,w253],[w4,w2,w6,w173,w175,w289],[w254,w4,w2,w6,w173,w175],[w254,w4,w6,w173,w175,w253],[w254,w4,w6,w173,w175],[w288,w4,w2,w6,w175,w253],[w270,w4,w2,w6,w173,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_49 : LevelN true s27_T 5 s27_d_5_49 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 63 [10167079753626657247,11664196640878600671,15970291050909243868,12817136285569120441,15696104295035969009,14396272359223533049,3106405852626147507,17422691593397014044,6645975129754725149,11664142945932664764,1550523902]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_50 : List (List Nat) := [[w226,w4,w2,w6,w175,w253],[w4,w2,w3,w291,w175,w253],[w4,w2,w3,w173,w292,w253],[w4,w2,w3,w293,w173,w175],[w145,w4,w3,w175,w200,w253],[w145,w254,w4,w3,w173,w175],[w4,w2,w3,w173,w297,w253],[w196,w0,w4,w2,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_50 : LevelN true s27_T 5 s27_d_5_50 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 41 [12817124288451686879,12816975779688480179,26005209622733464,12817136309503635935,12817149745752120823,12966635742157283578,640474]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_51 : List (List Nat) := [[w0,w4,w2,w173,w297,w253],[w0,w4,w2,w175,w200,w253],[w0,w4,w2,w173,w258,w253],[w0,w4,w2,w173,w175,w289],[w0,w254,w4,w2,w173,w175],[w226,w0,w4,w2,w175,w253],[w4,w2,w3,w200,w258,w253],[w4,w349,w3,w175,w200,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_51 : LevelN true s27_T 5 s27_d_5_51 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 43 [10199347077842067356,16109578987681832331,13358231442430860721,12817186393986669008,838196212361308349,18094892453078151647,773120]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_52 : List (List Nat) := [[w4,w2,w3,w175,w200,w289],[w254,w4,w2,w3,w175,w200],[w254,w4,w3,w175,w200,w253],[w254,w4,w3,w175,w200],[w4,w2,w195,w3,w175,w253],[w4,w2,w3,w175,w290,w253],[w201,w4,w2,w3,w175,w200],[w201,w4,w2,w3,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_52 : LevelN true s27_T 5 s27_d_5_52 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 66 [13603079504177106315,15716991748239233208,14739132719459774943,14397097358093385867,2158839166672185523,14461831024609025017,11664196634205351945,10055143285346339599,16069011407046226399,454948257]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_53 : List (List Nat) := [[w4,w349,w3,w173,w258,w253],[w4,w2,w3,w173,w258,w289],[w254,w4,w2,w3,w173,w258],[w254,w4,w3,w173,w258,w253],[w254,w4,w3,w173,w258],[w226,w4,w2,w3,w258,w253],[w4,w2,w295,w173,w175,w253],[w350,w4,w2,w173,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_53 : LevelN true s27_T 5 s27_d_5_53 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 43 [16096593618304355469,922870548669526705,12836035054905967071,2029186078643630770,12867278776348388124,450528009723389]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_54 : List (List Nat) := [[w246,w4,w2,w3,w175],[w226,w254,w4,w2,w3,w175],[w201,w254,w4,w2,w3,w175],[w226,w4,w2,w344,w3,w175],[w226,w345,w4,w2,w3,w175],[w0,w4,w282,w3,w173,w175],[w0,w4,w282,w173,w175],[w4,w282,w3,w175,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_54 : LevelN true s27_T 5 s27_d_5_54 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 78 [155730560208245282,12865407675482103707,300648211920427928,1423665094052479492,17734916474354386463,17969909297407188065,13886320843842189648,10195334936788070579,14380521291973868555,3258680771200990]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_55 : List (List Nat) := [[w4,w282,w3,w173,w258],[w286,w103,w2,w3,w173,w175],[w286,w0,w4,w6,w173,w175],[w286,w4,w3,w6,w175,w200],[w286,w288,w4,w2,w3,w175],[w270,w286,w4,w2,w3,w173],[w286,w103,w2,w6,w173,w175],[w286,w4,w6,w175,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_55 : LevelN true s27_T 5 s27_d_5_55 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 69 [16104140530619612569,17535895348228199313,6695968552706229188,12462530041046106332,14251009762563875295,16103847780691080643,13599846258499110593,14251572713039367516,49723522507]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_56 : List (List Nat) := [[w286,w288,w4,w2,w6,w175],[w270,w286,w4,w2,w6,w173],[w286,w4,w2,w3,w173,w297],[w286,w0,w4,w2,w173,w297],[w4,w2,w3,w175,w200,w211],[w176,w4,w2,w351,w22,w304],[w176,w4,w2,w351,w22,w352],[w122,w4,w2,w259,w298,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_56 : LevelN true s27_T 5 s27_d_5_56 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 31 [2160548306446048307,15330779891385884540,9010414355469619893,13334959556748053485,9182708]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_57 : List (List Nat) := [[w353,w4,w2,w259,w298,w173],[w354,w4,w2,w259,w22,w173],[w176,w4,w2,w259,w22,w299],[w355,w4,w2,w259,w298,w173],[w354,w4,w2,w259,w298,w173],[w176,w4,w2,w259,w22,w300],[w176,w4,w2,w3,w298,w260],[w4,w2,w301,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_57 : LevelN true s27_T 5 s27_d_5_57 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 23 [1783952177564860895,17346772784241308124,4591914459102030877,104645087]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_58 : List (List Nat) := [[w356,w4,w2,w3,w22,w173],[w302,w4,w2,w6,w22,w173],[w302,w4,w2,w3,w22,w200],[w4,w2,w357,w3,w22,w304],[w358,w4,w2,w3,w22,w304],[w176,w4,w2,w6,w22,w304],[w176,w4,w2,w3,w22,w359],[w4,w2,w3,w22,w330,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_58 : LevelN true s27_T 5 s27_d_5_58 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 23 [57453870965527392,13973576669347037663,34639081998605534]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_59 : List (List Nat) := [[w4,w2,w3,w22,w173,w360],[w305,w4,w2,w3,w22,w173],[w4,w2,w306,w3,w22,w173],[w361,w4,w2,w3,w22,w173],[w307,w4,w2,w351,w22,w173],[w307,w4,w2,w6,w22,w173],[w307,w4,w2,w3,w22,w200],[w212,w4,w2,w213,w3,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_59 : LevelN true s27_T 5 s27_d_5_59 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 28 [18221495782956166352,16074198102745222429,15122941313883697617,13218609]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_60 : List (List Nat) := [[w177,w4,w2,w193,w3,w22],[w308,w4,w2,w213,w3,w242],[w196,w308,w4,w2,w3,w242],[w177,w4,w2,w362,w3,w242],[w177,w0,w308,w4,w2,w242],[w212,w4,w2,w213,w3,w242],[w196,w212,w4,w2,w3,w242],[w177,w4,w2,w193,w3,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_60 : LevelN true s27_T 5 s27_d_5_60 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 46 [15123012992961817901,16135591598908032274,15122976579841426129,6464022121350033843,16076528085817997745,1864035841489]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_61 : List (List Nat) := [[w177,w0,w212,w4,w2,w242],[w212,w4,w2,w213,w3],[w196,w212,w4,w2,w3],[w177,w212,w4,w2,w193,w3],[w177,w4,w2,w193,w3],[w177,w214,w4,w2,w3],[w177,w212,w309,w4,w2,w3],[w177,w212,w4,w2,w215]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_61 : LevelN true s27_T 5 s27_d_5_61 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 114 [16072223353380000223,16099557175038948817,931096739308222417,12474391292486335502,868275596693326784,2160832680111766171,16276005883611307997,16072254284355252416,16076651231119983329,884361251052712929,16126578769506983725,16275848653228326353,2158017789174920231,16117853045280333710,2159425305513425889,13641152151478463981,16275971798749589937,886452650209496510,1017248026446520799,291638029476643867,15851328]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_62 : List (List Nat) := [[w177,w212,w231,w4,w2],[w177,w212,w4,w2,w8,w3],[w177,w310,w212,w4,w2,w3],[w177,w212,w4,w2,w6],[w177,w0,w212,w4,w2],[w4,w2,w213,w363,w242],[w177,w4,w2,w8,w363,w242],[w177,w128,w4,w2,w363,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_62 : LevelN true s27_T 5 s27_d_5_62 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 92 [4918151596803623948,13975196310258458106,14822730722475646448,13889239917869198656,5598785635174183115,2158594341728280372,17348076874152804399,2157436198847487261,18033609179876297791,16117853075479158301,6195192434106695393,12844616029886847761,1777665]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_63 : List (List Nat) := [[w196,w257,w4,w2,w242],[w177,w4,w2,w256,w242],[w177,w257,w4,w2,w8,w242],[w177,w257,w128,w4,w2,w242],[w308,w4,w6,w200,w242],[w308,w179,w2,w3,w173,w242],[w0,w308,w179,w2,w173,w242],[w196,w0,w308,w4,w2,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_63 : LevelN true s27_T 5 s27_d_5_63 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 74 [11212574774418289489,16112517948445930835,4691424475406664945,15840551729464291820,807567070034342587,3151883309776907147,6728129326973934427,12766893465122348125,12959422]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_64 : List (List Nat) := [[w308,w4,w2,w195,w3,w242],[w4,w2,w193,w3,w215,w173],[w0,w212,w4,w2,w215,w173],[w218,w212,w4,w2,w3,w173],[w212,w4,w2,w3,w215,w200],[w313,w212,w4,w2,w3],[w231,w4,w2,w193,w3,w173],[w212,w4,w2,w219,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_64 : LevelN true s27_T 5 s27_d_5_64 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 62 [16081086661042113557,12961886580957837553,2157559431287479794,11181043879907548942,17604844661104181936,17489084502969880349,3747009024913772061,13542850798215164383,17645630336582765298,16077280870883114781,32628523]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_65 : List (List Nat) := [[w212,w231,w4,w2,w6,w173],[w212,w231,w4,w2,w3,w200],[w128,w4,w363,w3,w200,w242],[w4,w2,w364,w3,w173,w242],[w314,w4,w2,w3,w173,w242],[w0,w4,w365,w2,w173,w242],[w4,w365,w2,w3,w200,w242],[w128,w4,w256,w3,w173,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_65 : LevelN true s27_T 5 s27_d_5_65 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 30 [14924366154484882932,931996576295018267,1080914420235456603,5764658034831396773,843564971983762203]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_66 : List (List Nat) := [[w366,w4,w2,w3,w173,w242],[w257,w128,w4,w3,w200,w242],[w196,w257,w4,w2,w200,w242],[w4,w233,w2,w315,w3,w173],[w203,w316,w4,w2,w3,w173],[w316,w4,w233,w2,w6,w173],[w316,w4,w233,w2,w3,w200],[w4,w233,w2,w317,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_66 : LevelN true s27_T 5 s27_d_5_66 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 45 [13482422752124990208,3310339907242210595,10127505043750751248,3310993310198279667,16078698252788953408,2594882128247125506,14073058824037991135,8400376]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_67 : List (List Nat) := [[w4,w233,w2,w3,w260],[w247,w203,w4,w2,w3,w173],[w247,w0,w4,w233,w2,w173],[w247,w4,w233,w2,w3,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_67 : LevelN true s27_T 5 s27_d_5_67 := levelStep_fast (nl := 339) (nx := s27_x_4) (decHints s27_P 29 [16083236322526831355,8083390424752716290,16118433582710063839,17922077874874132994,3321901]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_5 : List (List Nat) := ((((((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ s27_d_5_3)) ++ ((s27_d_5_4 ++ s27_d_5_5) ++ (s27_d_5_6 ++ s27_d_5_7))) ++ (((s27_d_5_8 ++ s27_d_5_9) ++ (s27_d_5_10 ++ s27_d_5_11)) ++ ((s27_d_5_12 ++ s27_d_5_13) ++ (s27_d_5_14 ++ (s27_d_5_15 ++ s27_d_5_16))))) ++ ((((s27_d_5_17 ++ s27_d_5_18) ++ (s27_d_5_19 ++ s27_d_5_20)) ++ ((s27_d_5_21 ++ s27_d_5_22) ++ (s27_d_5_23 ++ s27_d_5_24))) ++ (((s27_d_5_25 ++ s27_d_5_26) ++ (s27_d_5_27 ++ s27_d_5_28)) ++ ((s27_d_5_29 ++ s27_d_5_30) ++ (s27_d_5_31 ++ (s27_d_5_32 ++ s27_d_5_33)))))) ++ (((((s27_d_5_34 ++ s27_d_5_35) ++ (s27_d_5_36 ++ s27_d_5_37)) ++ ((s27_d_5_38 ++ s27_d_5_39) ++ (s27_d_5_40 ++ s27_d_5_41))) ++ (((s27_d_5_42 ++ s27_d_5_43) ++ (s27_d_5_44 ++ s27_d_5_45)) ++ ((s27_d_5_46 ++ s27_d_5_47) ++ (s27_d_5_48 ++ (s27_d_5_49 ++ s27_d_5_50))))) ++ ((((s27_d_5_51 ++ s27_d_5_52) ++ (s27_d_5_53 ++ s27_d_5_54)) ++ ((s27_d_5_55 ++ s27_d_5_56) ++ (s27_d_5_57 ++ s27_d_5_58))) ++ (((s27_d_5_59 ++ s27_d_5_60) ++ (s27_d_5_61 ++ s27_d_5_62)) ++ ((s27_d_5_63 ++ s27_d_5_64) ++ (s27_d_5_65 ++ (s27_d_5_66 ++ s27_d_5_67)))))))
set_option maxRecDepth 16384 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 s27_l_5_3)) (LevelN_append (LevelN_append s27_l_5_4 s27_l_5_5) (LevelN_append s27_l_5_6 s27_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s27_l_5_8 s27_l_5_9) (LevelN_append s27_l_5_10 s27_l_5_11)) (LevelN_append (LevelN_append s27_l_5_12 s27_l_5_13) (LevelN_append s27_l_5_14 (LevelN_append s27_l_5_15 s27_l_5_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_5_17 s27_l_5_18) (LevelN_append s27_l_5_19 s27_l_5_20)) (LevelN_append (LevelN_append s27_l_5_21 s27_l_5_22) (LevelN_append s27_l_5_23 s27_l_5_24))) (LevelN_append (LevelN_append (LevelN_append s27_l_5_25 s27_l_5_26) (LevelN_append s27_l_5_27 s27_l_5_28)) (LevelN_append (LevelN_append s27_l_5_29 s27_l_5_30) (LevelN_append s27_l_5_31 (LevelN_append s27_l_5_32 s27_l_5_33)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_5_34 s27_l_5_35) (LevelN_append s27_l_5_36 s27_l_5_37)) (LevelN_append (LevelN_append s27_l_5_38 s27_l_5_39) (LevelN_append s27_l_5_40 s27_l_5_41))) (LevelN_append (LevelN_append (LevelN_append s27_l_5_42 s27_l_5_43) (LevelN_append s27_l_5_44 s27_l_5_45)) (LevelN_append (LevelN_append s27_l_5_46 s27_l_5_47) (LevelN_append s27_l_5_48 (LevelN_append s27_l_5_49 s27_l_5_50))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_5_51 s27_l_5_52) (LevelN_append s27_l_5_53 s27_l_5_54)) (LevelN_append (LevelN_append s27_l_5_55 s27_l_5_56) (LevelN_append s27_l_5_57 s27_l_5_58))) (LevelN_append (LevelN_append (LevelN_append s27_l_5_59 s27_l_5_60) (LevelN_append s27_l_5_61 s27_l_5_62)) (LevelN_append (LevelN_append s27_l_5_63 s27_l_5_64) (LevelN_append s27_l_5_65 (LevelN_append s27_l_5_66 s27_l_5_67)))))))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 540 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w220,w4,w2,w3,w173],[w367,w4,w2,w3,w22,w173],[w367,w4,w2,w19,w22,w173],[w367,w4,w2,w22,w173],[w367,w2,w3,w22,w173],[w16,w4,w2,w3,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 208 [144926704463644160,85286991882564046,9834454215641923886,578431584523640955,18295942208815356,2166373539439042577,10777115205520332256,2200428436865976392,9338285299870024729,3601873017336891392,4688584832308076800,3472611008802259217,794429036923523075,18160497763683208,491245339278935056,62]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w16,w4,w2,w3,w173],[w4,w2,w3,w368,w173],[w177,w1,w4,w2,w242],[w222,w4,w2,w3,w173],[w224,w4,w2,w3,w173],[w194,w4,w2,w3,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 172 [1644967382835660288,16176938767197679584,16227649362342207551,221538401004884289,6850256512509544382,123814311966559766,585422820124978046,1347053181067799358,5412447556724673355,6773782177220049183,207748195273809409,3386725869970064126,2616032427651083778,2252696121889391410,18084780193104624]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w226,w4,w2,w3,w19,w173],[w4,w2,w3,w19,w173,w227],[w159,w4,w2,w3,w173,w283],[w194,w159,w4,w2,w3,w173],[w194,w4,w2,w3,w22,w175],[w4,w2,w259,w19,w22,w173],[w194,w4,w2,w3,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 237 [12431357686739971840,1293377724980675122,16154940535032722315,18280638722147893297,17348413660923104131,990280650181848946,13285374469707193118,17636372465540442881,16087983784815100096,16072010822897761104,7151476797664660304,4962979339217973728,4554262594507632704,11094793446015069955,31665209088148480,12469892590024983415,288283197263182495,9896968310707269124,5788055716081043480,8070673970199393619,1135185342406808421,6006499257652412464,3833779888989503315,5]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w212,w4,w2,w3,w19,w173],[w4,w233,w2,w3,w19,w173],[w4,w2,w3,w29,w238],[w4,w2,w3,w369,w29],[w88,w4,w2,w3,w29,w173],[w322,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 167 [4763563710645821188,4629700498775081019,9083182879118849024,819378252890899327,11518501417702656688,14145577741392753918,10421294400601558072,36037907795432275,11768927065929498544,589445848613552136,40955722548240958,3315504810987803169,434102605560955217,4228319311554081250,21961091207133749]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w4,w2,w3,w234,w238],[w4,w2,w3,w234,w369],[w4,w2,w3,w238,w242],[w324,w4,w2,w3,w238],[w88,w4,w2,w3,w22,w238],[w4,w2,w3,w65,w238]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 162 [5746514317571788768,4590288422773460731,5279512146836770784,3834003670220406811,356029919535353824,9170089989793441264,3316341831971636998,3598296387608591878,9174768807713968051,10716473870106554376,3529746852942772992,16211777819624821728,9225704395629609873,541220618240]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w159,w4,w2,w3,w238],[w4,w2,w3,w238,w325],[w326,w4,w2,w3,w238],[w5,w4,w3,w198,w22],[w88,w367,w4,w2,w22,w173],[w177,w5,w4,w2,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 162 [18304018363321094064,575906600734705920,1036840185705781,5787653939388957739,9222240905940960083,11160195921473564602,13393805278893265747,4222174026009788,16169318706488603166,6004362584694186067,10484662511133189555,1737835852080218593,1527034788509851144,16175508056366462639,69791382428876615]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w4,w2,w3,w243,w173],[w245,w4,w2,w3,w173],[w4,w2,w3,w22,w65,w173,w202],[w4,w2,w3,w65,w173,w202],[w159,w4,w2,w3,w173,w202],[w4,w2,w3,w22,w202,w175],[w324,w4,w2,w3,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 218 [4807785374632914912,3819063131235893940,4639236377942351925,16333132951678484486,5697989282273173506,6989675780380487688,72060147940131426,12616550690126081854,70644312478518029,3081202936798215681,72076376229740816,16075055570998157665,702763928765794065,17296760953263022096,12857690203367623467,8074971724428347636,13767786710774608251,923339010516094484,1255362015208210448,1230813990309117137,0]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w249,w4,w2,w3,w65,w173],[w139,w88,w4,w2,w22,w173],[w226,w88,w4,w2,w3,w22,w173],[w88,w4,w99,w2,w3,w65,w173],[w88,w4,w2,w250,w65,w173],[w139,w88,w4,w2,w65,w173],[w88,w4,w2,w3,w173,w253],[w226,w88,w4,w2,w3,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 206 [2476980556103807235,17924067177666830358,5899896866969083688,14064747477791588353,6251349506573541654,17416028888838252053,1243014483080904710,11610879083432458484,4702058182112944369,13784005548997605823,19141485050998842,18082551882499591987,17766490635187059279,11619181735669165878,219004042316341387,3306507801871360,2495348975683521034,71073018199980]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w226,w88,w4,w2,w3,w173],[w88,w4,w2,w3,w173,w227],[w88,w4,w2,w351,w22,w173],[w88,w4,w2,w3,w298,w173],[w88,w212,w4,w2,w3,w22,w173],[w257,w88,w4,w2,w22,w173],[w88,w212,w4,w2,w3,w173,w242],[w88,w212,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 217 [10447435684426984490,11529368624429019210,16154591212402121712,72068593381731313,72407241718963697,16086296025821814257,17384421228824960817,3533002508404270109,16160239597137475728,3317046833364275138,3315813296388082179,3317046965971388943,288253582432219681,14064760333703839765,6251349506573541654,294171183961743637,17487552273175789468,14949963137370790924,8570878131355528433,13323127087004]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w257,w88,w4,w2,w173,w242],[w88,w4,w233,w2,w3,w173],[w177,w4,w2,w3,w22,w65,w175],[w226,w4,w2,w3,w22,w175],[w4,w2,w259,w22,w65,w173],[w4,w2,w3,w22,w260],[w4,w266,w2,w3,w22,w65,w173],[w4,w2,w250,w3,w65,w173,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 215 [1225002212161225909,17591642977287638835,2739052222449618811,17298326770357865570,16077291021248159768,68712819068894529,5404321003990962655,13219947731221548805,7742215682683512582,5899492439640537968,2445548184766718612,5622375158430965538,17949537155025997841,7825987341201738128,13813176654298979180,4826570530793674047,18157197954815868850,3440667803120710946,13326205595009820161,82981329518593600]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_10 : List (List Nat) := [[w139,w4,w2,w3,w65,w173,w175],[w177,w4,w2,w3,w65,w175],[w226,w4,w2,w3,w65,w175],[w226,w4,w2,w3,w175],[w4,w2,w351,w65,w173],[w4,w2,w259,w3,w65,w173],[w4,w2,w259,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_10 : LevelN true s27_T 6 s27_d_6_10 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 202 [5708258790685543567,18181558362570919162,3523255249760474397,2161536364381795296,7052397451531116294,12712254581438271235,10323972121019744262,16068879067259076651,8511225130420925793,327903121387315679,2954368720894101168,3192821855331155343,7052526929655638735,104109488066903294,16161976790605569520,9225704395629609873,1153205170071617536,2377909983888085176,995041595187318002,10446523302665912798,17406677542223513752,132142877]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_11 : List (List Nat) := [[w4,w2,w3,w370,w65,w173],[w176,w4,w2,w250,w3,w65,w173],[w176,w139,w4,w2,w3,w65,w173],[w4,w2,w8,w250,w3,w65,w173],[w128,w4,w2,w250,w3,w65,w173],[w371,w4,w2,w3,w65,w173],[w0,w4,w2,w250,w65,w173],[w191,w4,w2,w250,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_11 : LevelN true s27_T 6 s27_d_6_11 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 200 [9275306232185511936,11254830856388811531,4684937709473553186,15842804980104833473,7584474217966891487,4674476998271898132,1243281984663789040,4689395175582179393,12257128831992380347,1234305230378201567,12976029520176484898,12257131440893542672,807406881008132378,8583289623610602548,4918135024164358587,14968763525289722891,16087459008625450494,4243860849]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_12 : List (List Nat) := [[w4,w2,w250,w3,w65,w173,w200],[w4,w2,w250,w3,w65,w200],[w329,w4,w2,w250,w3,w65],[w262,w4,w2,w3,w65,w173],[w177,w4,w2,w250,w65,w173],[w226,w4,w2,w250,w3,w173],[w4,w2,w251,w3,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_12 : LevelN true s27_T 6 s27_d_6_12 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 267 [2158825311487888219,584893673814364407,18138369688938175252,13852891081713157917,13242184553167109838,17706946152079943099,17706101726985242397,6582903325372131357,410469809557570015,16071942310283371010,13520012448951478544,1181635448924191530,2387227906604892639,8205513569707764623,7502418791274459695,3594437660232916465,18226652794543210529,2603645802905633247,2450837944709095714,11704004727430849074,11538822036963240116,2160516314647503426,17622374992489345160,12991674651552007693,2471662263581400907,17302019574925345211,18239499454770175953,2158556061958930641,3625841864]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_13 : List (List Nat) := [[w4,w2,w3,w65,w173,w260],[w4,w2,w3,w65,w260],[w139,w4,w2,w8,w3,w65,w173],[w139,w128,w4,w2,w3,w65,w173],[w139,w0,w4,w2,w65,w173],[w139,w191,w4,w2,w3,w173],[w139,w4,w2,w3,w65,w173,w200],[w139,w4,w2,w3,w65,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_13 : LevelN true s27_T 6 s27_d_6_13 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 286 [937425050935436027,17507776480516371248,2535731657167772595,17938439977576702770,10511290694409134114,1079530428906937842,3761690489393847795,8727400088980758004,16085093710605917683,4770211557330405777,17970313449882328564,1347970164887398685,16111770461758812347,17528255804609856401,1612534517853837597,9358279987763589297,2267014830968348158,16127937964695336189,17950772033876991633,6980469132151782468,4942733557933772984,8727412586175406603,12975470230960468548,13339082249375300377,13527436974531081403,17634894555464704479,16082455097727203869,6566839922601966209,2158841130118324703,839373705164223066,2356989763547564848,16098712759192368562,13509142986288905089,12916569158442652127,13525916873649763765,13485380763715771893,43380087615250267]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_14 : List (List Nat) := [[w139,w329,w4,w2,w3,w65],[w177,w139,w4,w2,w65,w173],[w226,w139,w4,w2,w3,w173],[w264,w4,w2,w3,w65,w173],[w226,w4,w2,w3,w265],[w4,w266,w2,w3,w65,w173],[w4,w2,w3,w268,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_14 : LevelN true s27_T 6 s27_d_6_14 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 271 [1004302865786597936,12836140794577617702,12878943476765629989,4508630143504474683,158690442794381794,4187769481317122083,2314887747055428063,13852548030197273091,3468487759316856890,3642561347933370610,2468590908384186847,7268822630359042819,288233731044279842,11590609561876122176,12748034612928749572,18022827507097931254,2531764177885770207,1081622431894020770,11664217769703911426,11764426635978425262,72902032356585951,2478352216182698160,17848292449402953222,3927665582775700253,17523033218924700384,16078707992932100893,3616955662021295281,529973800796722]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_15 : List (List Nat) := [[w177,w4,w2,w3,w253],[w262,w226,w4,w2,w3,w173],[w331,w226,w4,w2,w3,w173],[w177,w4,w2,w3,w22,w338],[w4,w2,w3,w227,w175],[w4,w2,w3,w173,w227,w253],[w177,w4,w2,w3,w227]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_15 : LevelN true s27_T 6 s27_d_6_15 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 266 [12817155143497288240,13969889182535909439,4198133994186906368,2158389858926459444,11577277049791990316,2388080030273225183,14192005860043309535,3648597524133715442,2932824250421324802,4089795323998302770,2159970660672926690,62131331643093676,1221280648432463906,482002808678957535,16130800893506366670,12741211094735044289,17416179323456265714,1945560338460065053,1288059648895996383,2157789537460291072,17919995669361319805,15122843504835538205,15790204837214412555,15933156039189463472,301185083969553,2589848090766807393,13865401406255530240,17415719986347971266,16076482820907671069,456004577]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_16 : List (List Nat) := [[w4,w2,w3,w173,w227,w340],[w278,w4,w2,w3,w173,w227],[w177,w159,w4,w2,w3,w175],[w159,w4,w2,w3,w351,w173],[w159,w4,w2,w351,w173],[w159,w4,w2,w259,w173],[w159,w264,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_16 : LevelN true s27_T 6 s27_d_6_16 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 193 [16275729795377385951,17417356958374952372,16275740613752356381,5625244085365969176,12803203711629139440,15122835889918251280,16275758235264983478,12804544200374612412,16069084268052148497,76279735869361889,16171023345465156063,4612233437176077811,2756471588592813056,810850881269416182,17982362625719787656,10973303058054726882,5627266431969656968,16176931036206215136,1005131607006657380,17343432575881895926,17429011784540110621,864697664851955485,0]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_17 : List (List Nat) := [[w159,w4,w266,w2,w3,w173],[w4,w2,w259,w3,w22,w175],[w4,w2,w259,w22,w175],[w176,w4,w2,w3,w22,w25,w175],[w176,w79,w4,w2,w3,w22,w175],[w46,w4,w2,w3,w22,w173,w175],[w341,w4,w2,w3,w22,w175],[w372,w4,w2,w3,w22,w173,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_17 : LevelN true s27_T 6 s27_d_6_17 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 141 [17302292046489724417,1153094059481423133,10232380602856442624,6775507312105615835,8574863071990289592,9840470605177805899,2252386488386745,15856549631623945291,8624144728307229878,2845643853951805218,3298079758293672450,3629041343040188687,3094499619217809955,18]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_18 : List (List Nat) := [[w4,w162,w2,w3,w22,w173,w175],[w4,w2,w3,w22,w173,w175,w279],[w4,w2,w3,w22,w173,w279],[w177,w4,w2,w3,w22,w175,w253],[w177,w4,w2,w3,w175,w253],[w286,w177,w4,w2,w3,w175],[w0,w4,w2,w22,w173,w175,w283],[w4,w2,w3,w31,w173,w175,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_18 : LevelN true s27_T 6 s27_d_6_18 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 145 [3076647011020044034,17450870075051524338,2647819571605861056,12938722108374031,6945872561058275195,3310751286275760672,1082353749568303136,4624619586036183041,3311556257802498528,206932968201183328,17337627309662809592,45880472791658541,16217196188692131312,12690599487427537665,3870361980558086,1360047578832756955,17515307410490503170,3310162850385865997,12246715511840013633,1]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_19 : List (List Nat) := [[w136,w4,w2,w3,w173,w175,w283],[w4,w2,w3,w22,w175,w200,w283],[w4,w2,w3,w22,w173,w258,w283],[w285,w4,w2,w3,w22,w173,w175],[w286,w4,w2,w3,w173,w283],[w4,w2,w248,w3,w22,w173,w175],[w249,w4,w2,w6,w22,w173,w175],[w249,w4,w2,w3,w31,w173,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_19 : LevelN true s27_T 6 s27_d_6_19 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 118 [14753916485583114975,67559818412815324,16094599727639106271,17298053421394037010,13429664768930652461,12775305315385178932,1359930054671523671,1130735508882055114,18162977444117798668,15842306743538442432,13668619006657106655,15789072393184554480,1360053200124829515,6630767286145095423,17308106535149106625,1004621772575740461,16104055540241645367,1110307618]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_20 : List (List Nat) := [[w249,w136,w4,w2,w3,w173,w175],[w249,w4,w2,w3,w22,w175,w200],[w249,w4,w2,w3,w22,w173,w258],[w249,w4,w2,w3,w22,w173,w253],[w249,w4,w2,w3,w173,w253],[w4,w2,w6,w22,w173,w175,w253],[w0,w4,w2,w22,w173,w175,w253],[w4,w2,w3,w22,w175,w200,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_20 : LevelN true s27_T 6 s27_d_6_20 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 108 [15785643364249165629,16126207314604731891,17294089131063836178,17033227269648159277,1403725536008678896,7039735429211312389,13403325992828732706,3310955023090884616,16070570664211439474,16114055390776128290,12839194958290159906,16122108610148691983,2158582968053863249,67566238811554117,17298056789388763871,76]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_21 : List (List Nat) := [[w4,w2,w3,w22,w173,w258,w253],[w254,w4,w2,w3,w22,w173,w175],[w212,w2,w3,w173,w175,w253],[w4,w373,w2,w3,w173,w175,w253],[w4,w2,w3,w6,w173,w175,w253],[w4,w2,w6,w173,w175,w253],[w145,w4,w2,w3,w173,w175,w253],[w0,w4,w2,w3,w173,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_21 : LevelN true s27_T 6 s27_d_6_21 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 167 [16078327977517903887,5545915512738919761,2512775645385942976,12692202358384504317,3314406192712916481,11178829208899215107,8083381008804751568,61681073429602112,3311792528318193440,3665684519893008467,10605409534792892823,206986032522605279,14064161309472011720,6637850511417728816,18141399984606425823,3312734935839470125,17921447721737084147,3310782203168494637,4818662682658004788,9524536365370176966,14686119834996093619,16069023987761460171,3314011896211848002,289038524148277204,6742783617806582495,74060855446667999]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_22 : List (List Nat) := [[w0,w4,w2,w173,w175,w253],[w4,w2,w3,w175,w200,w253],[w4,w2,w3,w173,w258,w253],[w4,w349,w2,w3,w173,w175,w253],[w4,w2,w3,w173,w175,w289],[w254,w4,w2,w3,w173,w175,w253],[w254,w4,w2,w3,w173,w175],[w4,w2,w344,w3,w173,w175,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_22 : LevelN true s27_T 6 s27_d_6_22 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 239 [18015856418242507487,15756454224144766253,2679066118970355189,3311791365701995357,3311784765988986693,13105496655991529317,16137292410445291272,3313878426429815346,17501141487359885349,16115337390475674925,7074580729240091474,16068847880849665520,5971503983388264274,445292669583044094,16078745605793255055,2061443460362562,17537825254006678239,12250599150627800621,8205389393581245347,7043297911365300434,5971639162898669453,17456761173053591566,2453222309668816173,3313876228004520491,17920549891865763636,206922369557276205,17447703907804334043,27829741805213229,17672933298662284156,7124456859949315373,3313748560219784138,14397101791249419446,2500108901749059283,4818767136262643490,11902439126502485494,3312605113718333388,14397102790170102838,9380422759117356236,11818855954068452020,127840159597080048]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_23 : List (List Nat) := [[w345,w4,w2,w3,w173,w175,w253],[w226,w4,w2,w3,w175,w253],[w4,w2,w282,w3,w173,w175],[w286,w4,w2,w3,w6,w173,w175],[w286,w4,w2,w6,w173,w175],[w286,w0,w4,w2,w3,w173,w175],[w286,w0,w4,w2,w173,w175],[w286,w4,w2,w3,w175,w200]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_23 : LevelN true s27_T 6 s27_d_6_23 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 245 [3313998624509526751,15840899259180119008,5777538204427093680,3311327560018698242,699855502126014356,730391558346371625,9016441946820600543,13749737847510258301,14943752693274960833,13641355925513032947,827830100689408960,18252857421583039613,9010432966257282004,15114412341572009295,2823176689467472279,1360012626388808415,15782146771389635345,13929879234693984991,8961104343373431011,15054347991247937372,14443852954487696885,3313459382301277131,12219895758670486679,17355759141930296031,2145353287833073453,6980400461288510175,6705363923231818695,3976106475071263199,10795628781928996284,12952552449396820380,16085798399383279056,8277401070404354162,14471719526937206269,271280798270172659,17046456590033173504,3096482442759616]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_24 : List (List Nat) := [[w286,w4,w2,w3,w173,w258],[w4,w2,w259,w351,w22,w173],[w4,w2,w3,w351,w374,w173],[w176,w79,w4,w2,w351,w22,w173],[w4,w2,w351,w298,w173],[w4,w2,w351,w374,w173],[w176,w375,w4,w2,w351,w22,w173],[w4,w2,w259,w3,w22,w298,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_24 : LevelN true s27_T 6 s27_d_6_24 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 163 [4390190697886761020,2477788100602753084,64115627744063190,652373075497770782,537204119669182,10445274568333767755,9276765114419764737,987431655380615198,12700420193773364766,143568124657071124,576606524726850617,11014556398719874048,2252410497567112,4681739044944461359,1113197527987975344,16116429943442879018,85266562]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_25 : List (List Nat) := [[w4,w2,w259,w3,w298,w173],[w176,w4,w2,w259,w22,w25,w173],[w176,w122,w4,w2,w259,w22,w173],[w4,w2,w259,w22,w298,w173],[w4,w2,w259,w298,w173],[w4,w2,w259,w374,w173],[w176,w4,w2,w259,w22,w376,w173],[w176,w355,w4,w2,w259,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_25 : LevelN true s27_T 6 s27_d_6_25 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 130 [614927762137328096,18055205913064778240,1175467055829227565,589394376974528732,1123798603625528769,12182132025604413593,18303335730230100703,9842776387064728076,6354010149866178560,76986573686624224,1805741003501469824,3391254697189576784,29323965470617086]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_26 : List (List Nat) := [[w176,w4,w2,w377,w3,w298,w173],[w176,w353,w4,w2,w3,w298,w173],[w176,w4,w2,w3,w22,w378,w173],[w176,w46,w4,w2,w3,w22,w173],[w176,w302,w4,w2,w3,w22,w173],[w302,w4,w2,w3,w22,w173],[w176,w4,w162,w2,w3,w22,w173],[w176,w4,w2,w3,w22,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_26 : LevelN true s27_T 6 s27_d_6_26 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 119 [3311043666367520832,13984262914943474456,5422600170910326797,8895215637454930162,4681064756234715871,8530960233493999616,17459233295753488162,4747439567332892480,9430294070623906593,1246343906415095292,17429745238964826658,13727779955141686797,2675974004986142500,2]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_27 : List (List Nat) := [[w4,w2,w3,w22,w173,w330],[w4,w162,w2,w3,w22,w173,w279],[w307,w4,w162,w2,w3,w22,w173],[w307,w4,w2,w3,w22,w173],[w177,w212,w4,w2,w3,w22],[w177,w308,w4,w2,w3,w242],[w177,w212,w4,w2,w3,w242],[w177,w212,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_27 : LevelN true s27_T 6 s27_d_6_27 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 273 [1302990716371328786,17848208286787080927,2679694623867218221,17447527845275459870,2398073511130034880,2482081726361182891,1708151646114936759,17447614881137529567,16083464922161178163,17527768641316007409,10583233871726410029,16098997320237973704,8593642984124299666,13890275667779641456,10583178955521573952,3310146018187226618,14123569919296123081,1967390099780009986,17955287196159258948,13164614629768563712,12921743890285473273,11736171739505099025,873207620208705969,15783991677449604315,61706988886860511,11736180715140068416,4667878619235611061,16071555824115819231,864761547176479394,15721486602216535052]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_28 : List (List Nat) := [[w177,w4,w2,w363,w242],[w177,w257,w4,w2,w242],[w4,w365,w2,w3,w22,w173],[w4,w2,w362,w3,w173,w242],[w308,w4,w2,w6,w173,w242],[w0,w308,w4,w2,w3,w173,w242],[w0,w308,w4,w2,w173,w242],[w308,w4,w2,w3,w200,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_28 : LevelN true s27_T 6 s27_d_6_28 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 281 [1667021126702592993,12889295733927252498,1964205234445097392,5841648258993165329,1958486752080630306,3311606235386814995,17560343754170520363,12980539892489210669,8870757807685694257,11529292021017308268,12274210815100802422,12745943470317634021,2500261955671101873,12738763533801302818,3652615778336496593,13099779630917075779,6641475410911285938,18159802608162026207,5888788496691420929,18166837959716023573,5832922566241415857,12876548575317242591,5835216865811828640,5834745555750562603,337857980227826400,777082175643871,3110680220583243778,17992688768809577216,1894804863277]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_29 : List (List Nat) := [[w212,w4,w2,w3,w215,w173],[w212,w231,w4,w2,w3,w173],[w4,w2,w8,w363,w3,w173,w242],[w128,w4,w2,w363,w3,w173,w242],[w4,w2,w363,w3,w200,w242],[w4,w365,w2,w3,w173,w242],[w4,w2,w256,w3,w173,w242],[w257,w4,w2,w8,w3,w173,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_29 : LevelN true s27_T 6 s27_d_6_29 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 272 [4907588450547588916,4251964087374820379,17488651335916329755,1958575170958379821,12889050637434135263,4733775458320270350,16080949346900751387,1953156726114599106,13961967102322316272,1948962477554019833,122183309967598303,2400704524871458571,12732484334930550555,6578357935186770875,818330611698326347,2471163057951939915,1779240828676037467,5410425508324225371,17524047501016674897,800305601266192288,153134877866509023,3311581688375244119,6531716669579124588,13856500664679399364,18173490364940848991,13989536257516258812,5817068381203286815,16077376896738020215,16083581001477739186,2644461120792507586,50259484443]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_30 : List (List Nat) := [[w257,w128,w4,w2,w3,w173,w242],[w257,w0,w4,w2,w173,w242],[w257,w4,w2,w3,w200,w242],[w316,w4,w233,w2,w3,w173],[w247,w4,w233,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_30 : LevelN true s27_T 6 s27_d_6_30 := levelStep_fast (nl := 540) (nx := s27_x_5) (decHints s27_P 183 [17489943415987383792,12406838296543528461,7795156234058117855,1005809096684778165,17660042631079780710,6900938780713229101,12899853244415693044,16093809121959345232,70004855859444320,6604798973393749173,1971269467723085083,12889227564065823579,6922513894387896913,2489396317328777990,3310746142398022176,17432358775623394012,17924942681568640045,15194902159952121133,2463259948068373025,17569350510257033951,35802413]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_6 : List (List Nat) := ((((s27_d_6_0 ++ (s27_d_6_1 ++ s27_d_6_2)) ++ ((s27_d_6_3 ++ s27_d_6_4) ++ (s27_d_6_5 ++ s27_d_6_6))) ++ (((s27_d_6_7 ++ s27_d_6_8) ++ (s27_d_6_9 ++ s27_d_6_10)) ++ ((s27_d_6_11 ++ s27_d_6_12) ++ (s27_d_6_13 ++ s27_d_6_14)))) ++ ((((s27_d_6_15 ++ s27_d_6_16) ++ (s27_d_6_17 ++ s27_d_6_18)) ++ ((s27_d_6_19 ++ s27_d_6_20) ++ (s27_d_6_21 ++ s27_d_6_22))) ++ (((s27_d_6_23 ++ s27_d_6_24) ++ (s27_d_6_25 ++ s27_d_6_26)) ++ ((s27_d_6_27 ++ s27_d_6_28) ++ (s27_d_6_29 ++ s27_d_6_30)))))
set_option maxRecDepth 16384 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 (LevelN_append s27_l_6_1 s27_l_6_2)) (LevelN_append (LevelN_append s27_l_6_3 s27_l_6_4) (LevelN_append s27_l_6_5 s27_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s27_l_6_7 s27_l_6_8) (LevelN_append s27_l_6_9 s27_l_6_10)) (LevelN_append (LevelN_append s27_l_6_11 s27_l_6_12) (LevelN_append s27_l_6_13 s27_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_6_15 s27_l_6_16) (LevelN_append s27_l_6_17 s27_l_6_18)) (LevelN_append (LevelN_append s27_l_6_19 s27_l_6_20) (LevelN_append s27_l_6_21 s27_l_6_22))) (LevelN_append (LevelN_append (LevelN_append s27_l_6_23 s27_l_6_24) (LevelN_append s27_l_6_25 s27_l_6_26)) (LevelN_append (LevelN_append s27_l_6_27 s27_l_6_28) (LevelN_append s27_l_6_29 s27_l_6_30)))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 228 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w5,w1,w2,w3,w22,w173],[w88,w1,w4,w2,w22,w173],[w1,w4,w2,w3,w133,w173],[w4,w2,w3,w133,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 144 [72336875327041536,9223672486480392574,1187544773629775872,864137584561979664,2478333569865745,13691433275430600891,2251873233803281,2310417780889747937,1474662744910225670,8578778000824692959,16072141390615088624,4260406669145675632,29170]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w379,w1,w4,w2,w3,w173],[w4,w2,w3,w22,w173,w380],[w333,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 133 [16162882575013228560,16148747248202678409,8137969892060135701,1491070193442582528,8133246420388442335,16071009373191532552,80503909226580080,4251967930385893150,8863092895891087456,7052702025188163840,1231785178985528838,138546534942720]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w1,w4,w2,w3,w19,w22,w173],[w1,w4,w2,w19,w22,w173],[w1,w2,w3,w19,w22,w173],[w1,w4,w2,w3,w22,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 201 [5335934489886720,1135051007561760833,16145686418273866014,9315960768315888913,9862916246064730112,72336901656670944,36477679227656574,4472103979694751752,3679968734175298805,6252404831291781969,1373653974645735504,12718693187649024771,15016723001995821312,1157774753364051670,616728506203193620,10356193]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w1,w4,w2,w3,w65,w173],[w159,w1,w4,w2,w3,w173],[w1,w4,w2,w22,w173,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 127 [27285513840919520,4468697326730476911,9842697806572232193,17301387489365198848,620939165203173554,1251439662027770624,896462333117731096,18303971114570745726,14343385698858385666,8133318408309628672,72234964342848092]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w177,w1,w4,w2,w22,w173],[w1,w4,w2,w3,w22,w173,w242],[w1,w4,w2,w3,w173,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 166 [1360104709717165824,16086296039494454769,1287474437750132080,968519111264792799,796942855646937390,33321662523269136,16145434633870384647,5696788885937590599,3319170525643996943,1103168608248332544,16173235984756907264,6043853728235141921,5692632486672407520,18396971333900238863,366217163684634868,16]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w324,w1,w4,w2,w3,w173],[w5,w4,w2,w19,w22,w173],[w88,w4,w2,w3,w19,w22,w173],[w88,w2,w3,w19,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 198 [1576365838283317344,580733458865844465,16172443888684896015,1292798169311338610,13453061928288055297,6023529677489683975,5764748296111560787,12682414824854782803,14323364088792133914,5989246630936711439,6251355551252026677,12357337540114387680,5842104482987630971,6005203967678682419,1375061547634857235,823464931]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_6 : List (List Nat) := [[w4,w2,w3,w19,w65,w173],[w159,w4,w2,w3,w19,w173],[w4,w2,w3,w19,w22,w173,w175],[w176,w4,w2,w3,w19,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_6 : LevelN true s27_T 7 s27_d_7_6 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 252 [5048328749041352832,9286214912808324779,4647960314758003776,1004444412178128686,4846999101119596552,12332020592054304835,17601193253052624902,12709065425644335265,12324868621345712106,72198881462104879,6851107478967430672,6847143464471366528,3314753813808701184,16159757345839243284,68258641070805074,2886226827100086101,1945556352752673021,8576915207446005026,4629700928054872835,12898587544631554219,306250019002847244,9601116975405906608,527521158503762265,112]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_7 : List (List Nat) := [[w4,w2,w3,w22,w173,w283],[w194,w4,w2,w3,w22,w173],[w4,w2,w3,w19,w173,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_7 : LevelN true s27_T 7 s27_d_7_7 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 248 [306332748492834496,6004236514494513652,12739395590195176556,3834089781702392668,5773275239571197104,14643179083699466806,3711211650053140501,3915631390341952379,252446824805577298,4540243327609667692,6006869539315270387,4039152944787021651,9286364172568703988,239535433716534451,14684850787034267851,360565066461809840,3404796282740168016,5989035991951954774,5192083779481367891,2162995417087520971,6004218595913806027,81006879068093616,258063954228311]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_8 : List (List Nat) := [[w324,w4,w2,w3,w19,w173],[w5,w4,w2,w3,w29,w173],[w4,w2,w3,w29,w173],[w5,w4,w2,w3,w234,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_8 : LevelN true s27_T 7 s27_d_7_8 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 211 [15761104097305098928,12874501275381131967,4520989900454586,18301806438875267809,15059471459287906319,3963171189143961839,13474779147591791563,16178041332056458496,6004309718017778930,3949657423098758296,873422400497836085,9286241776193425506,12842898024835279957,9286237773551373811,5787731169556499381,37401481220661253,3315694755323576496,9079676928510527535,30708564414772529,10858502619144]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_9 : List (List Nat) := [[w5,w4,w2,w3,w22,w238],[w4,w2,w3,w22,w173,w238],[w4,w2,w3,w22,w238]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_9 : LevelN true s27_T 7 s27_d_7_9 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 172 [17590502694261392352,16172426824523047043,10686963108797734999,16155889263416707323,15056999432811737407,17294052365771535611,8866759767054385360,1412872497527552,12719836892601830151,6934138276060503823,4646008719153553504,1105666735207024799,13029183084363059037,15055688653369037055,12717954264295228923,11341311]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_10 : List (List Nat) := [[w381,w4,w2,w3,w22,w173],[w5,w4,w2,w3,w369,w22],[w5,w88,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_10 : LevelN true s27_T 7 s27_d_7_10 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 173 [14627826829764309472,28743448844591307,10976208595038818544,239623168259017028,917801938374887646,4746834629553360640,9598641394230890351,9553341102935705600,5331866946327520,1156333357924135040,9296357618834407425,16211841752319983761,5845110534672745777,68177791292441]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_11 : List (List Nat) := [[w5,w88,w4,w2,w22,w173],[w5,w88,w2,w3,w22,w173],[w5,w4,w2,w3,w65,w173],[w5,w159,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_11 : LevelN true s27_T 7 s27_d_7_11 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 194 [14907058667159904000,18303158403972793604,5867636162777596162,1175722435061744881,2166231549966569473,5769414661207294224,5836721205370226028,18022919733305361,482694993172017908,9526301912921539710,3761631623129633865,12682281550951668704,3183492565874421760,135555290452002512,576603243230921182,110]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_12 : List (List Nat) := [[w5,w4,w2,w22,w173,w265],[w177,w5,w4,w2,w22,w173],[w5,w4,w2,w3,w173,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_12 : LevelN true s27_T 7 s27_d_7_12 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 151 [8103996664190517984,7795243888474026720,16171391979270204416,16198054436164416339,221542213022208787,3316758221273644549,16074604971317649527,17312646723800139648,130604973543645349,8583307143930121392,9082528178806399456,38295943643495941,17594231320727814367,6003480754886051853,446467]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_13 : List (List Nat) := [[w324,w5,w4,w2,w3,w173],[w4,w2,w3,w22,w173,w202],[w249,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_13 : LevelN true s27_T 7 s27_d_7_13 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 226 [16168029302236913760,86440774132002069,17293897269337317485,16170719821731397760,3764781818448840561,98936273527391217,1728079339931566431,8091843480613191440,12777098420609813685,6866865039649890068,5410499597297255617,4961065688676987,13907238796674223121,2645320342247118020,10876609938266860129,6998911996406509841,72223554106575889,17370911601518907408,8019786211498582422,299075237577929,70849]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_14 : List (List Nat) := [[w88,w4,w2,w3,w22,w65,w173],[w88,w4,w2,w3,w65,w173],[w20,w88,w4,w2,w3,w22,w173],[w88,w159,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_14 : LevelN true s27_T 7 s27_d_7_14 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 269 [1612570189190077105,2387495360039887138,1156029831325967890,798334588879376400,909524681686577332,4918069391481902126,8972875895004002241,11530965408756928512,9261106176563548543,2162028262761432591,5048333288507576129,17331557125006095887,1873754679517245792,1157318747746156544,17366162740590149803,2738200771417989216,4702090067793076322,1923342903058555009,1360099255569669905,16073735133533901439,9223671855912459136,17370911597086638256,1007540636931438605,4785865111899064]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_15 : List (List Nat) := [[w88,w4,w2,w3,w22,w173,w175],[w176,w88,w4,w2,w3,w22,w173],[w88,w4,w2,w3,w22,w173,w242],[w88,w4,w2,w3,w173,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_15 : LevelN true s27_T 7 s27_d_7_15 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 278 [5404320603779844869,535941957897624354,716203186960663927,63225539421790288,1521658886112348656,13050869874861032416,23913278577573900,360306662339510289,32002543010270089,16179327588714743815,7354378954170542866,16244849402221564449,4616207327297671713,3392407974678904848,1165897043378484425,4802759119593729,1814751960829874448,5482229236856867659,17301504999195718000,3316057065710088338,17660004881088394484,13856611733407995282,661909249381929716,17660104045913328641,70117]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_16 : List (List Nat) := [[w324,w88,w4,w2,w3,w173],[w4,w2,w3,w22,w65,w173,w175],[w176,w4,w2,w3,w22,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_16 : LevelN true s27_T 7 s27_d_7_16 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 202 [78389750781780321,17414031404656959249,8205700293933003136,2235879989614431249,1233424447742937859,50418320172716831,144346351823487775,67785066620325694,52652316288552738,540156125153927693,6946433450490781716,13147828649044963808,12718975099454515974,12710855034452328448,2585114703774484150,3002813089958600876,369941322085959810,7341886]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_17 : List (List Nat) := [[w4,w2,w250,w3,w22,w173],[w139,w4,w2,w3,w22,w173],[w177,w4,w2,w3,w22,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_17 : LevelN true s27_T 7 s27_d_7_17 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 276 [124703370158071739,2572151408721723745,8868739615791821329,5413628272256827873,2743292829155496159,1246115174159629089,5409404941143974258,3921794291394028049,2484673313154740246,8243505975460701746,7853283045693650259,4260908760285969516,1639650224535399698,15083213506776998834,2473412031137784358,4751580434501390930,2406668098344059057,1161929163777719841,17375469307772739858,3612286307140575856,2441068715877474593,13000528089962689643,489142]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_18 : List (List Nat) := [[w226,w4,w2,w3,w22,w173],[w4,w2,w3,w65,w173,w175],[w176,w4,w2,w3,w65,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_18 : LevelN true s27_T 7 s27_d_7_18 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 199 [15141800304710151024,7740318120720628525,482566182493121382,12684354123962495197,12684527991353509558,16333480379348241334,12404796200961379010,30125194467787490,16171026268772807275,1120006185089368280,12752803447442026747,34915057205448448,16209283956052470143,13254193711137681473,10233873829045405184,2165245441774190600,12538803866993098591,9404246688372416684,1116649612170526728,126]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_19 : List (List Nat) := [[w4,w2,w250,w3,w65,w173],[w139,w4,w2,w3,w65,w173],[w4,w2,w3,w65,w173,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_19 : LevelN true s27_T 7 s27_d_7_19 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 250 [316379779093278651,9160622744801657185,12616768679520167929,12842898036884784154,16081154354378357491,1486227134025444865,4878000594798780783,16929658967220491426,18083214950577618994,3468814304074515523,13504892461100502004,3761837614550028767,3422638899890874868,2572183694201861172,13491644011543387963,12842896301392731634,10314283431360676643,11530060372684238880,11641699501686670020,751892515278267203,3762698574714531691,481958974689049212,5473760439856661611,19904124597445792]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_20 : List (List Nat) := [[w177,w4,w2,w3,w65,w173],[w4,w2,w3,w173,w253],[w226,w4,w2,w3,w65,w173],[w226,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_20 : LevelN true s27_T 7 s27_d_7_20 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 254 [4017492978000720640,8002897071287768095,2235672638501625377,17294351435001241348,4751636390430310642,12700700838748693535,3615738587832336886,5093578532725981807,558564030373515115,12881334935728701564,13164139892919494595,5696608259762436899,16725131923700489,3301739393324557931,7710164916272983842,2616314356783974066,15328963405955465900,12744393294874533197,17501809428813757910,2787735524126142472,480872166434290539,16078732336856683229,15928616616056267809,12685372417589158384,482003758856007126,459674009451]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_21 : List (List Nat) := [[w4,w2,w3,w32,w22,w173],[w4,w2,w85,w3,w22,w173],[w4,w2,w3,w22,w173,w338]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_21 : LevelN true s27_T 7 s27_d_7_21 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 223 [12348887816339439744,773124054035030187,12921807368394977566,5812927913861540951,770646235324679532,8100482465789903664,576648928249795411,4504793807675403,4718384688656527873,1235026565085927345,1319462692058288,8075318169110176353,2644175935783378465,5455836100818173441,7569977650761339103,12817360048078508770,135671467165671175,152560558867529502,6944668301878550587,736]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_22 : List (List Nat) := [[w177,w20,w4,w2,w3,w22,w173],[w4,w2,w3,w173,w227],[w159,w4,w2,w3,w173,w175],[w176,w159,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_22 : LevelN true s27_T 7 s27_d_7_22 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 211 [1004669958104297472,17428954894819176825,13164039511043242253,157071214769012854,2306125004115353920,3670649132503007296,16069617537632963312,2737132132484167457,17492022675625996895,17464719599982357541,742828045720558531,938549841119907611,15111842959692190128,3315369509350592944,215616455112145670,7302541794548216,17573057847594189215,13458127945846611971,12389930387722747398,775147283491456143,13959682998188870345,576610941018570250,78]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_23 : List (List Nat) := [[w159,w4,w2,w3,w173,w265],[w177,w159,w4,w2,w3,w173],[w176,w4,w2,w3,w22,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_23 : LevelN true s27_T 7 s27_d_7_23 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 199 [18311375087811521348,14033464864595186145,17998106080501050386,288429447620194529,13040665302785056784,3022689586292891457,811385983223382060,2167040734354644892,1153227783288532502,1152933672711675665,16265046858344239809,16069126157943705862,17294104112836578192,1232738210756165635,1153695752876061376,3960881237781315841,8628342420649411695,586023791604893847,2239408588792529024,32258]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_24 : List (List Nat) := [[w4,w2,w3,w22,w25,w173,w175],[w79,w4,w2,w3,w22,w173,w175],[w177,w4,w2,w3,w22,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_24 : LevelN true s27_T 7 s27_d_7_24 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 220 [2496104861083500754,17446961505689984850,10439074747305150733,5919174830930653372,2741955647949123889,2170737750903498610,3224307124456789615,2471104070103916320,11753829599824474663,2459316287002640866,3283369375897063647,2511053594859462411,7071322276332089893,5785811605110531597,8607876374241170608,17316423395689411915,12683544277483122896,8088202082835201796,1103932443283770231,5904309207264285169,6124988630853349390,10736510381607374923,278419861775]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_25 : List (List Nat) := [[w4,w2,w382,w3,w22,w173],[w4,w2,w3,w22,w173,w175,w283],[w249,w4,w2,w3,w22,w173,w175],[w383,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_25 : LevelN true s27_T 7 s27_d_7_25 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 201 [16071023666455934176,2274563075937603472,10439062534812131118,7052702025187929615,5791594065664280326,2161501183818986828,18168679713369874180,2163135199499845872,12716178259398909445,366204645464352033,5404320603799768011,16198046832466271010,10341423592910826743,16162044713624989704,72406073339011153,1900484374234942,2162767960761630843,16172954924848541798,487202863615004719,16164228531713214144,5]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_26 : List (List Nat) := [[w4,w2,w3,w22,w173,w175,w253],[w4,w2,w3,w173,w175,w253],[w286,w4,w2,w3,w173,w175],[w176,w4,w2,w3,w351,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_26 : LevelN true s27_T 7 s27_d_7_26 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 195 [16437572674331093216,2157240997099938317,15083081964178144261,12729692690933928480,17464397298961240612,17493334464372547719,10328194255626908957,17573266679231634683,14203775486932795516,13771460455355981298,17662537212765675023,17393428624549469986,15111459169670856887,944362896805469680,12685798538589768987,2158176257852898822,28743387370699846,794992945677165023,1186964449729049568,5825675833624266208,748124483117924353,9897092672777553726,2163391336075493406,30072447515]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_27 : List (List Nat) := [[w176,w4,w2,w351,w22,w173],[w4,w2,w3,w351,w22,w173],[w4,w2,w351,w22,w173],[w176,w4,w2,w259,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_27 : LevelN true s27_T 7 s27_d_7_27 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 237 [346089978687685600,778912668160685086,9842768205382747902,6800962464428066816,17654333946575489248,4630827790197026900,6252495275854531263,487202863688405883,6000202133046783179,7278040459392340805,8127656693902550307,5696121694666747056,2163011230124995589,9268653689430663000,45281466338905588,6076705052593020875,584907117682277552,17501226699244483848,3958665240697233340,5447267273902262023,8072450691186034824,16151911525373828939,3]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_28 : List (List Nat) := [[w176,w4,w2,w259,w22,w173],[w4,w2,w259,w3,w22,w173],[w4,w2,w259,w22,w173],[w176,w4,w2,w3,w22,w298,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_28 : LevelN true s27_T 7 s27_d_7_28 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 240 [918047131363738592,8205296703570235166,10991320755105366021,12682277324830840907,10234273882079436276,17365899338745055240,4801975569940657,12777822078711628655,1530975487113768471,1337333965438993,77899781982200161,13907116837969092119,17298521815236215060,319474480567463796,1530969147205162176,4561026291168703807,13835423101217408197,4614413365078136004,775267902792986628,2492886294220496994,5452771371111295404,481157842210]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_29 : List (List Nat) := [[w176,w4,w2,w3,w298,w173],[w4,w2,w3,w298,w173],[w176,w4,w2,w3,w374,w173],[w176,w4,w2,w3,w22,w25,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_29 : LevelN true s27_T 7 s27_d_7_29 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 199 [14192001361297572832,7692163346377601504,9404246688372125664,16078562182316457992,1941122611443272049,16090149671014524592,4263235332991828640,16098964182929187762,12698781212895261344,2337569885914806,2164770883278856203,8061561719477444081,12401673865955739792,16148690744054384640,12943590769497780775,16312338506086429968,7998958233249540801,17073182111049183528,11151539458944443378,2473102976976215842,30642725458]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_30 : List (List Nat) := [[w176,w79,w4,w2,w3,w22,w173],[w45,w4,w2,w3,w22,w173],[w46,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_30 : LevelN true s27_T 7 s27_d_7_30 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 219 [2366393057766404128,5336190105277902368,16312342094107177227,2319299940950895297,17448952987478434015,2395680541495195421,5336196845897649650,36164165834002978,2307532984456054704,4469591762895233083,12834722450923208193,16146003898094588195,8867890715287429671,1306719065114501393,13195846533151925778,2572204170821974512,1238154919908811323,4175418649535714207,2383003520990229407,142332797457]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_31 : List (List Nat) := [[w341,w4,w2,w3,w22,w173],[w4,w162,w2,w3,w22,w173],[w80,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_31 : LevelN true s27_T 7 s27_d_7_31 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 229 [2387514397952188930,16313764574868435579,11592100574164820579,13542923511465712566,17447277151003021858,13034002133247224333,1277724828572012067,12836299330125108395,17851058347654982330,5384817152106372707,13452852674356275888,18028436078015751786,7202407145342445597,3078969262450556692,12874493853945820735,2572155809474259747,553943305987949227,266275741895797510,6439233483990558,2572144835051249696,9079575775878842065]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_32 : List (List Nat) := [[w4,w2,w3,w22,w173,w304],[w384,w4,w2,w3,w22,w173],[w264,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_32 : LevelN true s27_T 7 s27_d_7_32 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 227 [5889452730327556027,17806654458448503317,17659212454470557730,2513557120785680909,9947873762532171999,8242186681400043442,2172474601095983714,2260260365411878,12826357362473304187,6043957008215186947,9842697574933703904,13067159522500413440,5425616684504021932,7638112696625928827,118442074293051979,23925837038411527,13042249556808384677,6458407443369053184,17625415437419148474,11592067570112394765,12251128380649112777,8132755531]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_33 : List (List Nat) := [[w177,w4,w2,w3,w22,w265],[w4,w266,w2,w3,w22,w173],[w385,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_33 : LevelN true s27_T 7 s27_d_7_33 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 226 [1375699263877624113,1296030008124077939,13417694509845779763,3835396810760999700,16226805321494107322,1153783536201981698,12683982700960526081,12913497245454748428,3897617033821932343,1660900047975756370,6850225030716920659,3544837637126736643,16198072081500353280,770239209864169394,459895181513459456,103027667125600263,36477953981624766,8659479363592]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_34 : List (List Nat) := [[w177,w4,w2,w3,w22,w242],[w177,w4,w2,w3,w242],[w308,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_34 : LevelN true s27_T 7 s27_d_7_34 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 201 [7354790993980355553,7354696113935421970,1243523029862387611,9358271403026293793,4774119225426002196,2387718284865113922,1661636197223986193,8139782806721484559,9358227547459023134,8655345096533299013,1100865611675144017,1551522994448699207,2260260372356597,8574959312354410619,16172532229206311024,2572286053584461864,4261033068766174011,2016]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_35 : List (List Nat) := [[w212,w4,w2,w3,w22,w173],[w4,w2,w363,w3,w22,w173],[w257,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_35 : LevelN true s27_T 7 s27_d_7_35 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 298 [1016596474443295522,3187160631543405435,14341150544569283174,291274567484583010,4260409311523505279,5392124881194975276,4268044319731723693,1962210453154349083,3189322709322113970,12424146386715103,124897983901786043,1313680967665254721,1707217730593835809,17632174336118756382,1324377306429110797,1668045000666083959,2383724858382201362,4215896261725932322,2484673313154740309,6012979602613675570,2289736056264876902,2427760921901208403,1313680464373027413,2675741901363892763,5931841391380472635,2]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_36 : List (List Nat) := [[w308,w4,w2,w3,w173,w242],[w212,w4,w2,w3,w173,w242],[w212,w4,w2,w3,w173],[w4,w2,w363,w3,w173,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_36 : LevelN true s27_T 7 s27_d_7_36 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 283 [510176484258784,31631164708683781,16087616395321289787,1045362707835042945,12842896901702950384,2466571276267684275,1953747960298405947,6076564377053305773,16172534865176054555,3170645120708840145,15132159772461105856,3219277733772438858,12948889320658547392,12947963406526458881,4263820002910681889,12514689372280023822,3198330860826476315,1004411502738460678,13852699731163873359,2157473536510446290,12939368572101832824,6075719905653862427,12842898011051467953,5409338498271089075,13011426312281216081,16292681101443025700,2690182135128160017,5920124506215631777,73640584114]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_37 : List (List Nat) := [[w257,w4,w2,w3,w173,w242],[w4,w233,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_37 : LevelN true s27_T 7 s27_d_7_37 := levelStep_fast (nl := 228) (nx := s27_x_6) (decHints s27_P 121 [17677478817894888707,7293331252211575069,2161662629296547382,6868925527522140025,5887245104975074606,12186165725624226643,3828538736319378725,5918386497079170357,17302421189791392690,10089945988784976082,12694681837345300286,1889719550738918]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_7 : List (List Nat) := (((((s27_d_7_0 ++ s27_d_7_1) ++ (s27_d_7_2 ++ s27_d_7_3)) ++ ((s27_d_7_4 ++ s27_d_7_5) ++ (s27_d_7_6 ++ (s27_d_7_7 ++ s27_d_7_8)))) ++ (((s27_d_7_9 ++ s27_d_7_10) ++ (s27_d_7_11 ++ (s27_d_7_12 ++ s27_d_7_13))) ++ ((s27_d_7_14 ++ s27_d_7_15) ++ (s27_d_7_16 ++ (s27_d_7_17 ++ s27_d_7_18))))) ++ ((((s27_d_7_19 ++ s27_d_7_20) ++ (s27_d_7_21 ++ s27_d_7_22)) ++ ((s27_d_7_23 ++ s27_d_7_24) ++ (s27_d_7_25 ++ (s27_d_7_26 ++ s27_d_7_27)))) ++ (((s27_d_7_28 ++ s27_d_7_29) ++ (s27_d_7_30 ++ (s27_d_7_31 ++ s27_d_7_32))) ++ ((s27_d_7_33 ++ s27_d_7_34) ++ (s27_d_7_35 ++ (s27_d_7_36 ++ s27_d_7_37))))))
set_option maxRecDepth 16384 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_7_0 s27_l_7_1) (LevelN_append s27_l_7_2 s27_l_7_3)) (LevelN_append (LevelN_append s27_l_7_4 s27_l_7_5) (LevelN_append s27_l_7_6 (LevelN_append s27_l_7_7 s27_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append s27_l_7_9 s27_l_7_10) (LevelN_append s27_l_7_11 (LevelN_append s27_l_7_12 s27_l_7_13))) (LevelN_append (LevelN_append s27_l_7_14 s27_l_7_15) (LevelN_append s27_l_7_16 (LevelN_append s27_l_7_17 s27_l_7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_7_19 s27_l_7_20) (LevelN_append s27_l_7_21 s27_l_7_22)) (LevelN_append (LevelN_append s27_l_7_23 s27_l_7_24) (LevelN_append s27_l_7_25 (LevelN_append s27_l_7_26 s27_l_7_27)))) (LevelN_append (LevelN_append (LevelN_append s27_l_7_28 s27_l_7_29) (LevelN_append s27_l_7_30 (LevelN_append s27_l_7_31 s27_l_7_32))) (LevelN_append (LevelN_append s27_l_7_33 s27_l_7_34) (LevelN_append s27_l_7_35 (LevelN_append s27_l_7_36 s27_l_7_37))))))
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 129 = s27_d_7.length := by decide +kernel
def s27_d_8_0 : List (List Nat) := [[w1,w4,w2,w3,w22,w173],[w4,w2,w3,w19,w22,w173],[w5,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_0 : LevelN true s27_T 8 s27_d_8_0 := levelStep_fast (nl := 129) (nx := s27_x_7) (decHints s27_P 261 [17361931245776237040,6980844606988423153,356130748387517937,9255040105644585062,2234154378555551984,2238327481318846231,17433714670219369994,17433980611071177201,16281059045784154608,4823355334379653889,211721946346231087,17374695289612087293,12381237667633639266,18167462781521265652,3417384406426176370,17782392554564075472,15001397986959076098,17654951390007460607,6682421230889410419,12338530050570501301,13243950663537622198,8210285776734805834,4572262427591905055,8787754338658244532,462075728272858939,6848461748982284039,2234980618800357129,13114430299242045271,4548075420003696448,5104618436877041492,17815966619898476351,492113741765427059,7895922856137442805,3231]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_1 : List (List Nat) := [[w88,w4,w2,w3,w22,w173],[w4,w2,w3,w22,w65,w173],[w4,w2,w3,w65,w173],[w20,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_1 : LevelN true s27_T 8 s27_d_8_1 := levelStep_fast (nl := 129) (nx := s27_x_7) (decHints s27_P 291 [18306986319736403503,17379135545147453920,5436233131574256113,17518849458494234847,17739418284370825184,11464862816867688402,18011236653666920957,1378067392777994415,1086246986321960463,17636975616908538366,17387355913186370016,3528505181292572500,2192583711276909327,14318719304490870331,7377757317552607047,12842902415189718587,8948919707133604791,13142548503834333035,6862143481730502131,7377941166827718334,9161362289943012923,3421663637389735607,17777509734056690674,14055506802795564935,4265176817696977143,8948919707133604623,12947632579023146859,17506537072448477174,4286026507336807855,17560573415368885407,1108931100735156423,12718288746511795971,461121322790880267,7250595238651411230,843474170139796406,4280116945138640031,1638]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_2 : List (List Nat) := [[w159,w4,w2,w3,w173],[w4,w2,w3,w22,w173,w175],[w176,w4,w2,w3,w22,w173],[w4,w2,w3,w22,w25,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_2 : LevelN true s27_T 8 s27_d_8_2 := levelStep_fast (nl := 129) (nx := s27_x_7) (decHints s27_P 279 [16714800865078349670,18176479705740605030,17866558515983830945,4599298094787643567,18248537254907597820,14605062484202040515,11460569284108496642,16715093320433762063,11743751415357998321,3432570685902486287,8620724740888047866,557056171566922503,2193482196825725487,9435445702683557039,17727267554498969007,2014813220367186938,9777446149634341638,16105418155911745087,2159214197452174609,1287813932233650305,13779634906346825467,8669277987091004164,7273325426040144000,8669279167938561871,16428638370883958903,8639024250952236972,12435835774169480767,6132701406080776167,12840358410228840033,13815621172696529699,4280309643599630630,13182452977538635366,2191967877264815858,13142548669974898235,515872317372524131]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_3 : List (List Nat) := [[w79,w4,w2,w3,w22,w173],[w4,w2,w3,w22,w173,w265],[w177,w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_3 : LevelN true s27_T 8 s27_d_8_3 := levelStep_fast (nl := 129) (nx := s27_x_7) (decHints s27_P 236 [2158266224213210034,12948889921182478962,4263307026823323239,1459654217557850994,1338959349412150118,7377941191399360244,7380396122989119218,7366593908675339835,17634529637165934326,10949625035293152562,6021113821080314356,17675392637930002479,4926738359142102341,5437943028444954143,5424010396095083899,7257804803636942005,17366996664395912117,12774729963662996865,1690955834112032599,1112458884329585430,6125442435821597687,17400495535410978143,6863293930770757546,17397686010672968689,8606908266233952243,2196436609605201983]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_4 : List (List Nat) := [[w4,w2,w3,w22,w173,w242],[w4,w2,w3,w173,w242],[w324,w4,w2,w3,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_4 : LevelN true s27_T 8 s27_d_8_4 := levelStep_fast (nl := 129) (nx := s27_x_7) (decHints s27_P 133 [13143285970620063261,12855793081746078563,7377988912783506211,2123290919546508829,13143224574984442491,17561603067947137891,6803319710724371014,6868818333960402535,17559885822083175416,8592337832183282674,8885354072884344605,15848983802311587439,17431199361085272806,1089436252068290481,5392347657192]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8 : List (List Nat) := ((s27_d_8_0 ++ s27_d_8_1) ++ (s27_d_8_2 ++ (s27_d_8_3 ++ s27_d_8_4)))
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := (LevelN_append (LevelN_append s27_l_8_0 s27_l_8_1) (LevelN_append s27_l_8_2 (LevelN_append s27_l_8_3 s27_l_8_4)))
def s27_x_8 := toC16 s27_d_8
theorem s27_n_8 : 17 = s27_d_8.length := rfl
def s27_d_9 : List (List Nat) := [[w4,w2,w3,w22,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9 : LevelN true s27_T 9 s27_d_9 := levelStep_fast (nl := 17) (nx := s27_x_8) (decHints s27_P 32 [8500085881768451707,17848599311385822454,14048417180621557649,141427086726750767,1966040111]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 10 := lowSearch s27_B s27_l_9 (by decide +kernel)

def stop_T : Nat := 384274113616099190
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[2,3,5,4,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,0,4,2,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,4,5,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,9,[0,1,5,2,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,8,[0,5,1,2,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,10,[1,0,3,4,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[2,3,5,4,1],false),(3689348814741910323,9,[5,0,4,2,3],false),(1085102592571150095,9,[0,1,4,5,3],false),(281470681808895,9,[0,1,5,2,3],false),(71777214294589695,8,[0,5,1,2,4],false),(4294967295,10,[1,0,3,4,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,2,4,8,16,22,25,26,28,32,38,41,52,56],[0,3,23,24,30,33,36,57])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,16,256,65536,4194304,33554432,67108864,268435456,4294967296,274877906944,2199023255552,4503599627370496,72057594037927936]
def stop_QM : List Nat := [1,8,8388608,16777216,1073741824,8589934592,68719476736,144115188075855872]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 6 6 255 14 8 256 (ofL [72340172838076673,17661175009296]) (ofL [1152921504606846975,4503599627370495]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,4,5]]
def stop_d_10 : List (List Nat) := [[w4,w2,w3,w22,w173,w386]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 14 [2178020397290639328,31675476]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 384274113616099190
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 24) (p2 := 25) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127518__k13

theorem PEqualNP.Outside.V_meta_127518__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384274113616099190 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384274113616099190 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127518__k13.upper, PEqualNP.Outside.V_meta_127518__k13.lower⟩
