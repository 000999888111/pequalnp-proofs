import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127366__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 6124988953138320640
def w5 : Nat := 13889313184910721216
def w6 : Nat := 723401728380766730
def w7 : Nat := 18432388630850633676
def w8 : Nat := 9838263505978427528
def w9 : Nat := 17216961135462248174
def w10 : Nat := 17506321826814554866
def w11 : Nat := 9982943851654580874
def w12 : Nat := 15914838024376868060
def w13 : Nat := 18085043209519168250
def w14 : Nat := 3472328296227680304
def w15 : Nat := 18446462603027742720
def w16 : Nat := 18446674533894045888
def w17 : Nat := 4557361348983324672
def w18 : Nat := 14757183328101338124
def w19 : Nat := 14757170082422194176
def w20 : Nat := 225176545447116
def w21 : Nat := 4919131752989213764
def w22 : Nat := 5787213827046133840
def w23 : Nat := 18229723555195321596
def w24 : Nat := 66992066674950382
def w25 : Nat := 18446687779573189836
def w26 : Nat := 18446727516610621680
def w27 : Nat := 18446709855705096416
def w28 : Nat := 12316969972951591662
def w29 : Nat := 18389305796714557488
def w30 : Nat := 18389322083230547712
def w31 : Nat := 18389322289388977968
def w32 : Nat := 273744035641592
def w33 : Nat := 264913582878960
def w34 : Nat := 18413248040372076424
def w35 : Nat := 18446612720724707464
def w36 : Nat := 123626338676848
def w37 : Nat := 8608349214746279936
def w38 : Nat := 9259665749612490992
def w39 : Nat := 7378697629483820646
def w40 : Nat := 9838387132317104376
def w41 : Nat := 18446463479201071308
def w42 : Nat := 16204198715729174752
def w43 : Nat := 1012762419733073422
def w44 : Nat := 17149969068787297792
def w45 : Nat := 18446478056320077326
def w46 : Nat := 18446725308997431022
def w47 : Nat := 71777141280145646
def w48 : Nat := 18379751934020157184
def w49 : Nat := 1229764173535182848
def w50 : Nat := 17216945682169913568
def w51 : Nat := 17216713882784894478
def w52 : Nat := 18446462895085518916
def w53 : Nat := 18427322304606961664
def w54 : Nat := 18446537661876225092
def w55 : Nat := 18427602680072109824
def w56 : Nat := 13527405908887011328
def w57 : Nat := 18446683364346808520
def w58 : Nat := 3978648796731473920
def w59 : Nat := 57984729979158734
def w60 : Nat := 18446479138651836170
def w61 : Nat := 18422801799987261600
def w62 : Nat := 18441902704967994572
def w63 : Nat := 19365474966228172
def w64 : Nat := 14757394966909865096
def w65 : Nat := 3689348741727466274
def w66 : Nat := 47851476196393130
def w67 : Nat := 17216923606038006988
def w68 : Nat := 4919281870686178508
def w69 : Nat := 18422817605466914560
def w70 : Nat := 6149008514797120170
def w71 : Nat := 12297906648934707440
def w72 : Nat := 6148820867675914240
def w73 : Nat := 18446650250148948650
def w74 : Nat := 3689330050029789730
def w75 : Nat := 57421917464559854
def w76 : Nat := 187647121205930
def w77 : Nat := 15987159432502824140
def w78 : Nat := 17723336826295808240
def w79 : Nat := 3689292520605548544
def w80 : Nat := 17365019232399323388
def w81 : Nat := 18389041707765399552
def w82 : Nat := 18446742978492890880
def w83 : Nat := 12259548201515919906
def w84 : Nat := 264965122486524
def w85 : Nat := 12316969680893815466
def w86 : Nat := 18446727568150229244
def w87 : Nat := 12297829674530810606
def w88 : Nat := 18443349816889307376
def w89 : Nat := 57421771435671756
def w90 : Nat := 18229710309516177648
def w91 : Nat := 3689517697150995660
def w92 : Nat := 3689557434188427504
def w93 : Nat := 14757434996005073136
def w94 : Nat := 6148895926524396612
def w95 : Nat := 14757382013288497344
def w96 : Nat := 3689345503322124336
def w97 : Nat := 13527593556008217258
def w98 : Nat := 17578658688232845552
def w99 : Nat := 14700029562624999168
def w100 : Nat := 13889366167627297008
def w101 : Nat := 17940362863843014904
def w102 : Nat := 18441958926089912302
def w103 : Nat := 17216698429492559872
def w104 : Nat := 262705969688302
def w105 : Nat := 18384537154654240546
def w106 : Nat := 18446500132451983906
def w107 : Nat := 15986934255957377024
def w108 : Nat := 2459565876494606882
def w109 : Nat := 18394107449893519172
def w110 : Nat := 19140590478557252
def w111 : Nat := 4919056694140731392
def w112 : Nat := 75058848482372
def w113 : Nat := 14468034567615334600
def w114 : Nat := 3617008641903833650
def w115 : Nat := 18084767257870336000
def w116 : Nat := 275951648832250
def w117 : Nat := 14902075604643794638
def w118 : Nat := 14178673876263027908
def w119 : Nat := 18446473641093696010
def w120 : Nat := 17723071912712929280
def w121 : Nat := 18422818335611355050
def w122 : Nat := 14738254668489084040
def w123 : Nat := 3684563667122271010
def w124 : Nat := 1083695196212432650
def w125 : Nat := 18422537230001766400
def w126 : Nat := 18446743708637331370
def w127 : Nat := 281105609588650
def w128 : Nat := 23925373025976320
def w129 : Nat := 14766965554206919918
def w130 : Nat := 14719114078010526788
def w131 : Nat := 18446463333172183210
def w132 : Nat := 18398611856975790080
def w133 : Nat := 18085032171453214960
def w134 : Nat := 12297641735351828480
def w135 : Nat := 14757320200119158920
def w136 : Nat := 71776119077928960
def w137 : Nat := 71776849222369450
def w138 : Nat := 14757432788391882478
def w139 : Nat := 14757245141270676548
def w140 : Nat := 18374967589559402410
def w141 : Nat := 9838338564826909900
def w142 : Nat := 11574515958619894000
def w143 : Nat := 18398892232440938240
def w144 : Nat := 18229445395933298688
def w145 : Nat := 278159262022908
def w146 : Nat := 18446475848706886668
def w147 : Nat := 17578393774649966592
def w148 : Nat := 6144129543616877892
def w149 : Nat := 18432107379212156928
def w150 : Nat := 18446743854666219468
def w151 : Nat := 281251638476748
def w152 : Nat := 14355223815585792
def w153 : Nat := 57420895262343168
def w154 : Nat := 876173328588
def w155 : Nat := 17216886076613765802
def w156 : Nat := 3472540227093983472
def w157 : Nat := 18432387754677305088
def w158 : Nat := 1085086035472220160
def w159 : Nat := 71776995251257548
def w160 : Nat := 12297904441321516782
def w161 : Nat := 18374967735588290508
def w162 : Nat := 71777149870080240
def w163 : Nat := 14974412466062085324
def w164 : Nat := 13889326430589865164
def w165 : Nat := 6148914326164296960
def w166 : Nat := 14757394382794312704
def w167 : Nat := 3689348595698578176
def w168 : Nat := 12321754755499010730
def w169 : Nat := 14771750482783227084
def w170 : Nat := 14699974363705298124
def w171 : Nat := 17365863605790044400
def w172 : Nat := 868082074056920076
def w173 : Nat := 10127624197330734220
def w174 : Nat := 18446469225867314694
def w175 : Nat := 1085101488764554766
def w176 : Nat := 8608480056630015744
def w177 : Nat := 15453292334606
def w178 : Nat := 434041037028460038
def w179 : Nat := 69806859392385272
def w180 : Nat := 18446736347063384312
def w181 : Nat := 17940361798691125248
def w182 : Nat := 17795682518166861558
def w183 : Nat := 8536140394893047414
def w184 : Nat := 18446740762289765628
def w185 : Nat := 723406143607148046
def w186 : Nat := 12297828652328593920
def w187 : Nat := 17216960113260031488
def w188 : Nat := 18374403840741932784
def w189 : Nat := 267121196069618
def w190 : Nat := 18446729724223812338
def w191 : Nat := 1085097073538173450
def w192 : Nat := 15987177248027172096
def w193 : Nat := 11038065953290
def w194 : Nat := 13527611517561453312
def w195 : Nat := 18085042135777344000
def w196 : Nat := 18085043166569495280
def w197 : Nat := 17578660895846036210
def w198 : Nat := 18446738554676574970
def w199 : Nat := 18446738511726902000
def w200 : Nat := 17651002172490708212
def w201 : Nat := 17361650311591164152
def w202 : Nat := 18374403900871474942
def w203 : Nat := 280375465148160
def w204 : Nat := 70369817935872250
def w205 : Nat := 8246779703540740722
def w206 : Nat := 12587190073825341102
def w207 : Nat := 17361654726817545468
def w208 : Nat := 18446464810640933378
def w209 : Nat := 17361643688751592178
def w210 : Nat := 3327647950551526958
def w211 : Nat := 12297791853048793224
def w212 : Nat := 18085041001905977592
def w213 : Nat := 18085034379066405618
def w214 : Nat := 12659524727630441130
def w215 : Nat := 578721382704613384
def w216 : Nat := 150117696964744
def w217 : Nat := 144680345676153346
def w218 : Nat := 37529424241186
def w219 : Nat := 12153149036796881064
def w220 : Nat := 11719107999768421026
def w221 : Nat := 12288259087233755784
def w222 : Nat := 2459715994191571626
def w223 : Nat := 12297679264776069666
def w224 : Nat := 17361652519204354810
def w225 : Nat := 9838301035402668714
def w226 : Nat := 11574438692158220970
def w227 : Nat := 18379188984066604800
def w228 : Nat := 12249978636421081770
def w229 : Nat := 11574427654092267680
def w230 : Nat := 13902824189954408688
def w231 : Nat := 17294086455919964160
def w232 : Nat := 1152640029898506240
def w233 : Nat := 18442521884633399280
def w234 : Nat := 6147507294877799760
def w235 : Nat := 9862263937852886220
def w236 : Nat := 15625464087345417420
def w237 : Nat := 11936211303777300720
def w238 : Nat := 18062524867779689130
def w239 : Nat := 12320347724212513530
def w240 : Nat := 5787125522518507520
def w241 : Nat := 67555025218437360
def w242 : Nat := 12250071364765024000
def w243 : Nat := 17678299799219466240
def w244 : Nat := 384213343299502080
def w245 : Nat := 6147413492792033280
def w246 : Nat := 12295108391841366000
def w247 : Nat := 17361376567555522560
def w248 : Nat := 18442240478376099840
def w249 : Nat := 17365598692207165440
def w250 : Nat := 18062249259728240640
def w251 : Nat := 18445242875265067690
def w252 : Nat := 12321567108377804800
def w253 : Nat := 18374686483949813760
def w254 : Nat := 16927600444109941482
def w255 : Nat := 18084954904991541930
def w256 : Nat := 4340410370284600380
def w257 : Nat := 18392418574263058238
def w258 : Nat := 6148633211964773716
def w259 : Nat := 258290743306986
def w260 : Nat := 18428447921046224830
def w261 : Nat := 6130618538573190420
def w262 : Nat := 18391292657176084282
def w263 : Nat := 4485090715960753726
def w264 : Nat := 18445336677350834170
def w265 : Nat := 18378344610675883788
def w266 : Nat := 18378907569219370766
def w267 : Nat := 12315844055864617706
def w268 : Nat := 18445899635894321148
def w269 : Nat := 70932776479359228
def w270 : Nat := 14770906264011328764
def w271 : Nat := 12298955299560008366
def w272 : Nat := 18427322003959250874
def w273 : Nat := 18446462594437808126
def w274 : Nat := 23644258826453076
def w275 : Nat := 14761898927315537116
def w276 : Nat := 281397667364846
def w277 : Nat := 187939178982126
def w278 : Nat := 18398611118241414996
def w279 : Nat := 13744632839234567870
def w280 : Nat := 18391855615719571260
def w281 : Nat := 4557430618215890688
def w282 : Nat := 18134583561346022314
def w283 : Nat := 1085102528146640640
def w284 : Nat := 18388477864458649392
def w285 : Nat := 17578660955975578368
def w286 : Nat := 18376092776501935876
def w287 : Nat := 14754017507706719424
def w288 : Nat := 18414373957459050380
def w289 : Nat := 18397485201154441040
def w290 : Nat := 1084258154755919628
def w291 : Nat := 18446556061516125440
def w292 : Nat := 18429010879589711808
def w293 : Nat := 54044020174749888
def w294 : Nat := 18440833009002938346
def w295 : Nat := 3377751260921868
def w296 : Nat := 18423944252698329006
def w297 : Nat := 14703351238792891404
def w298 : Nat := 18014673391583296
def w299 : Nat := 1125917086973956
def w300 : Nat := 17555862178641408930
def w301 : Nat := 14756269341880667336
def w302 : Nat := 1084821113299406606
def w303 : Nat := 14739380585576057996
def w304 : Nat := 17721934948970067440
def w305 : Nat := 9857404096456984780
def w306 : Nat := 15982393049595305420
def w307 : Nat := 6704836252929907980
def w308 : Nat := 65866149587976426
def w309 : Nat := 6076574518398440532
def w310 : Nat := 17510262536618963712
def w311 : Nat := 48977393283367086
def w312 : Nat := 4972049856076989696
def w313 : Nat := 13455272147882261178
def w314 : Nat := 6126114870225294596
def w315 : Nat := 18446743030032498444
def w316 : Nat := 14974414888423640832
def w317 : Nat := 1148435428713435120
def w318 : Nat := 1138302174930669516
def w319 : Nat := 17215835218375274218
def w320 : Nat := 12659248767391674286
def w321 : Nat := 17198946462070664878
def w322 : Nat := 17577817561837401072
def w323 : Nat := 14973571339666640844
def w324 : Nat := 18432387806216912652
def w325 : Nat := 289360691352306692
def w326 : Nat := 4629771061636907072
def w327 : Nat := 14916149568230969088
def w328 : Nat := 18216212550151634124
def w329 : Nat := 922126094231669964
def w330 : Nat := 14699973487531969536
def w331 : Nat := 3674993371882992384
def w332 : Nat := 1080880403494997760
def w333 : Nat := 13892690936171643084
def w334 : Nat := 1085099281151364108
def w335 : Nat := 14757448241684217084
def w336 : Nat := 14757451334060670924
def w337 : Nat := 14757170958595522764
def w338 : Nat := 18446726485818470400
def w339 : Nat := 18446737480934750720
def w340 : Nat := 17524614461899665408
def w341 : Nat := 3689345297163694080
def w342 : Nat := 18014673391583296000
def w343 : Nat := 17361377598347673840
def w344 : Nat := 18442521914697121766
def w345 : Nat := 18446744069414584320
def w346 : Nat := 17361649207515080422
def w347 : Nat := 8606510212828919664
def w348 : Nat := 18374966859430559726
def w349 : Nat := 4293984240
def w350 : Nat := 4008636142
def w351 : Nat := 1085094865924982792
def w352 : Nat := 18446744073423220462
def w353 : Nat := 18446744073709486080
def w354 : Nat := 18446744073701752712
def w355 : Nat := 4294967040
def w356 : Nat := 18446744073692839680
def w357 : Nat := 18446744072850558156
def w358 : Nat := 18446744073706209228
def w359 : Nat := 18446744073695067938
def w360 : Nat := 18446743708633989000
def w361 : Nat := 18446744071705233544
def w362 : Nat := 4294936712
def w363 : Nat := 17361517854799724672
def w364 : Nat := 4294901760
def w365 : Nat := 18446744073709521032
def w366 : Nat := 281470681778312
def w367 : Nat := 4294945450
def w368 : Nat := 71777214286790792
def w369 : Nat := 18446744073709551360
def w370 : Nat := 1085102592571148296
def w371 : Nat := 18446744069414645486
def w372 : Nat := 15597806
def w373 : Nat := 8608480566299468322
def w374 : Nat := 71777214289019050
def w375 : Nat := 281470681787050
def w376 : Nat := 18446744072277895850
def w377 : Nat := 12297923206033633006
def w378 : Nat := 18446744069987246626
def w379 : Nat := 71777214280106018
def w380 : Nat := 18446650249289959560
def w381 : Nat := 71776849219027080
def w382 : Nat := 18446650246712992290
def w383 : Nat := 18446518895732466210
def w384 : Nat := 71776338115690530
def w385 : Nat := 187650557144814
def w386 : Nat := 12297829381900372104
def w387 : Nat := 3689348814455579170
def w388 : Nat := 18446744073456906480
def w389 : Nat := 18446744073591650552
def w390 : Nat := 1085102592453249032
def w391 : Nat := 8608386744170521122
def w392 : Nat := 13527556026583976072
def w393 : Nat := 2459791053040053998
def w394 : Nat := 17216735958916801058
def w395 : Nat := 18446744069414628010
def w396 : Nat := 281470681804526
def w397 : Nat := 18446744069414636748
def w398 : Nat := 2863311530
def w399 : Nat := 18446744072244209832
def w400 : Nat := 18446744070256734770
def w401 : Nat := 18085043208677017800
def w402 : Nat := 18085043206150566450
def w403 : Nat := 2930683566
def w404 : Nat := 18446744072143151778
def w405 : Nat := 17361588498421825728
def w406 : Nat := 18446744072277887112
def w407 : Nat := 18446744070273573410
def w408 : Nat := 2863329006
def w409 : Nat := 18446744072277860898
def w410 : Nat := 14757395257822316680
def w411 : Nat := 1085086035472222730
def w412 : Nat := 2290649224
def w413 : Nat := 4210752250
def w414 : Nat := 18446744069583014410
def w415 : Nat := 17361553176610775200
def w416 : Nat := 18446744073709529770
def w417 : Nat := 43690
def w418 : Nat := 14757395259540303598
def w419 : Nat := 12297829383618359022
def w420 : Nat := 14757395256676992068
def w421 : Nat := 12297829380182385186
def w422 : Nat := 17361641481306831610
def w423 : Nat := 18446462603027786410

def s0_T : Nat := 15625477333024561368
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [2,4,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 18307411834196524560
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[4,9,10,12],[0,5,6,8])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [16,512,1024,4096]
def s1_QM : List Nat := [1,32,64,256]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8391460049216894068
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 4 2 4 85 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 15096296302146802048
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[7,8,14],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [128,256,16384]
def s3_QM : List Nat := [1,8,32,64,512,1024]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 63 3 6 64 4161 262143 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_3 : List (List Nat) := [[w4,w0,w1,w2],[w0,w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 17862674584841811940
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[5,6,9,10,12,15],[1,4,11])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [32,64,512,1024,4096,32768]
def s4_QM : List Nat := [2,16,2048]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 7 6 3 8 37449 262143 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_3 : List (List Nat) := [[w6,w0,w1,w3],[w0,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [12816]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 9114861777597660798
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64]
def s5_QM : List Nat := [1,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 6 2 4 1365 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s5_d_2 : List (List Nat) := [[w8,w9,w2],[w0,w1,w10],[w11,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 3 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w8,w0,w1,w2],[w0,w1,w9,w2],[w6,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 3) (nx := s5_x_2) (decHints s5_P 4 [8448]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 12 [205163978892336]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 1536876823719449940
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,4,6,8,10,12],[0,3,5,9,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,16,64,256,1024,4096]
def s6_QM : List Nat := [1,8,32,512,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 6 5 32 34636833 1073741823 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [53216]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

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
def s7_d_1 : List (List Nat) := [[w0,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w1,w13],[w14,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8608199088459380598
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,2,4,5,6,8,9,10],[0,3,7,11])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,16,32,64,256,512,1024]
def s8_QM : List Nat := [1,8,128,2048]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 15 8 4 16 286331153 4294967295 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [2784]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 8608478957118387712
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[9,10,12,17,18,20,21,22,24],[1,2,4,8,19,23])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [512,1024,4096,131072,262144,1048576,2097152,4194304,16777216]
def s9_QM : List Nat := [2,4,16,256,524288,8388608]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 9 6 64 285942833483841 18014398509481983 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 4563341953505443668
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,4,8,11,13],[0,3,5,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,16,256,2048,8192]
def s10_QM : List Nat := [1,8,32,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 5 4 16 69905 1048575 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [36832]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 17655505840838604036
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,8,13],[0,3,6,7,9])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,256,8192]
def s11_QM : List Nat := [1,8,64,128,512]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 4545539760735977556
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,5,[4,3,2,0],true) := mkSlice (w := 2) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (6148914691236517205,6,[3,1,2,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,5,[4,3,1,0],true),(14757395258967641292,5,[4,3,2,0],true),(71777214294589695,6,[0,1,2,4],false),(6148914691236517205,6,[3,1,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(3689348814741910323,4,[0,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,2)]),(2,[(2,2,3),(3,4,1)]),(3,[]),(3,[(0,1,2)]),(2,[(0,1,2)]),(2,[]),(4,[]),(5,[]),(3,[(0,1,3)]),(2,[(0,1,3)]),(3,[(2,1,3)]),(2,[(2,1,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[2,4,6,16,18,20,25,26,27,28,29],[0,3,5,7,9,10,12,14,17,19,22,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,64,65536,262144,1048576,33554432,67108864,134217728,268435456,536870912]
def s12_QM : List Nat := [1,8,32,128,512,1024,4096,16384,131072,524288,4194304,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 14 14 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,4,0,7,9,8,5,6,3,14,15,10,11,12,19,13],[2,16,18]]
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w3,w15,w16],[w17,w0,w1,w2,w3,w15],[w0,w18,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 5 [8936194]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 3 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w5,w1,w2,w3,w15],[w0,w19,w1,w2,w3,w15],[w20,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 3) (nx := s12_x_5) (decHints s12_P 89 [8295668341043913057,8232703272233047351,5782817308264149330,18084768127857954,6062447975504982276,4630462034952368955,0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 3 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 3) (nx := s12_x_6) (decHints s12_P 23 [729073114765408225,135991663227973739]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 18326552424675081812
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16,512]
def s13_QM : List Nat := [1,2,8,256]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 3 4 16 273 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1446803456761533460
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,16]
def s14_QM : List Nat := [1,8,32,64]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 2 4 16 17 255 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w9,w13],[w21,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w1,w13],[w21,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12306]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 4473268586547527188
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,4,[1,2,0],false) := mkSlice (w := 8) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,4,[1,2,0],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,3,2],false),(1085102592571150095,3,[0,3,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[(1,0,2)]),(1,[]),(0,[]),(2,[]),(0,[(3,1,2)]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[1]],[2,4,9,10,11,12,13],[0,1,3,5,8,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,16,512,1024,2048,4096,8192]
def s15_QM : List Nat := [1,2,8,32,256,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 7 7 127 7 7 128 4432676798593 562949953421311 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[3,4,6,2,8,0,1,5,7,11,10,9]]
def s15_d_3 : List (List Nat) := [[w0,w1,w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [5]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w1,w9,w2,w3],[w6,w0,w1,w2,w3],[w0,w1,w2,w23,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 7 [24199222]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 24 [797665106398943617,8623554849]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 6129750946589261826
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(4222189076152335,4,[1,0,4],false),(5787213827046133840,3,[1,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1),(1,0,2)]),(1,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(1,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,14,16,20,26,28,30],[0,2,3,4,5,6,7,8,9,10,11,12,15,17,18,19,21,22,27,29,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,16384,65536,1048576,67108864,268435456,1073741824]
def s16_QM : List Nat := [1,4,8,16,32,64,128,256,512,1024,2048,4096,32768,131072,262144,524288,2097152,4194304,134217728,536870912,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 7 7 2097151 7 21 2097152 (ofL [4398048608257,35184388866056,64]) (ofL [1152921504606846975,1152921504606846975,134217727]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,3,5,93,6,11,17,24,31,68,103,7,9,8,26],[28,56,88,100,10,12,15,16,18,20,21,40,67,70,72,85],[89,13,19,22,25,27,33,36,43,44,46,50,51,52,53,60],[62,66,77,86,91,94,95,96,97,99,102,104,111,112,123,151],[157,164,165,206,14,23,29,30,32,34,35,38,39,41,48,49],[54,55,57,58,61,63,64,69,71,73,74,75,4,76,78,79],[82,87,90,92,98,101,105,106,107,108,109,110,113,114,115,116],[128,130,138,142,37,42,45,47,59,65,80,81,83,84,117,124],[125,126,146,147,148,149,152,158,159,160,161,162,166,167,168,169],[170,173,175,176,177,178,179,188,189,190,191,192,197,198,200,1],[118,119,120,121,122,127,129,131,132,133,134,135,136,137,139,140],[141,143,144,145,150,153,154,155,156,163,171,172,174,180,181,182],[183,184,185,186,187,193,194,195,196,199,201,202,203,204,205,207],[208,209,210,211]]
def s16_d_3 : List (List Nat) := [[w24,w0,w25,w26],[w24,w0,w1,w27],[w28,w3,w25,w26],[w0,w3,w29,w25],[w0,w30,w25,w26],[w0,w31,w25,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 6 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w32,w0,w1,w3,w15],[w33,w0,w1,w34,w15],[w33,w0,w1,w3,w35],[w36,w0,w1,w3,w35],[w33,w37,w0,w1,w3],[w37,w38,w0,w1,w3],[w39,w1,w2,w3,w15],[w40,w0,w1,w3,w15],[w0,w9,w2,w3,w41],[w24,w0,w2,w15,w25],[w0,w9,w3,w25,w26],[w20,w24,w0,w2,w15],[w0,w1,w9,w3,w27],[w24,w0,w1,w42,w15],[w43,w0,w1,w44,w15],[w24,w43,w0,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 5 [15899564827]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w0,w1,w3,w15,w45],[w24,w0,w1,w2,w15],[w24,w28,w1,w2,w15],[w24,w0,w1,w15,w26],[w33,w24,w0,w1,w15],[w0,w1,w3,w46,w26],[w47,w0,w1,w2,w15],[w0,w1,w2,w48,w15],[w49,w0,w1,w3,w26],[w0,w1,w50,w3,w15],[w0,w1,w51,w3,w15],[w0,w1,w2,w3,w52],[w0,w1,w2,w3,w53],[w0,w1,w3,w54,w26],[w0,w1,w2,w55,w15],[w0,w56,w1,w3,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 3 [27]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w21,w0,w2,w3,w41],[w21,w0,w3,w25,w26],[w0,w1,w2,w3,w57],[w58,w0,w1,w2,w3],[w59,w0,w1,w2,w15],[w0,w1,w3,w15,w60],[w0,w1,w3,w61,w15],[w0,w2,w3,w62,w15],[w63,w0,w2,w3,w15],[w0,w64,w2,w3,w15],[w65,w0,w2,w3,w15],[w66,w28,w1,w2,w15],[w33,w0,w67,w3,w15],[w33,w68,w0,w3,w15],[w33,w0,w1,w69,w15],[w70,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 0 []) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w0,w71,w1,w3,w15],[w72,w1,w3,w73,w26],[w0,w1,w2,w30,w73],[w74,w0,w1,w3,w26],[w75,w0,w1,w2,w15],[w76,w33,w72,w1,w3],[w0,w1,w77,w3,w26],[w0,w1,w78,w3,w25],[w79,w0,w1,w78,w3],[w72,w0,w1,w2,w30],[w72,w0,w71,w1,w3],[w28,w1,w2,w7,w15],[w0,w3,w7,w25,w26],[w0,w1,w2,w30,w15],[w28,w1,w80,w3,w15],[w28,w1,w2,w3,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 0 []) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w28,w1,w2,w3,w81],[w28,w2,w3,w15,w25],[w20,w28,w2,w3,w15],[w28,w1,w3,w15,w26],[w28,w1,w2,w15,w82],[w83,w1,w2,w3,w41],[w83,w1,w2,w3,w81],[w0,w1,w80,w3,w41],[w0,w1,w80,w3,w81],[w84,w0,w1,w3,w15],[w85,w1,w2,w3,w15],[w0,w1,w3,w41,w26],[w0,w1,w3,w41,w86],[w87,w1,w2,w3,w15],[w0,w2,w3,w81,w25],[w0,w1,w3,w81,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 3 [45379371]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w0,w1,w3,w81,w88],[w0,w1,w2,w81,w30],[w89,w0,w3,w25,w26],[w0,w1,w3,w29,w15],[w79,w0,w1,w90,w3],[w0,w1,w90,w3,w25],[w79,w0,w1,w3,w26],[w91,w0,w1,w2,w3],[w91,w0,w2,w3,w15],[w92,w0,w1,w3,w15],[w0,w1,w93,w3,w15],[w94,w0,w1,w3,w26],[w0,w2,w30,w15,w25],[w79,w0,w3,w25,w26],[w0,w95,w3,w25,w26],[w96,w0,w3,w25,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 6 [736160881451]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w0,w1,w3,w25,w26],[w20,w0,w2,w30,w15],[w0,w97,w1,w3,w26],[w0,w1,w98,w30,w15],[w0,w99,w1,w98,w15],[w0,w100,w1,w30,w15],[w79,w0,w1,w30,w26],[w0,w1,w30,w15,w26],[w33,w0,w1,w30,w15],[w79,w0,w99,w1,w26],[w79,w0,w1,w93,w3],[w0,w1,w93,w3,w26],[w0,w1,w2,w31,w15],[w0,w1,w31,w15,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 3 [43878]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := ((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ ((s16_d_4_3 ++ s16_d_4_4) ++ (s16_d_4_5 ++ s16_d_4_6)))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append (LevelN_append s16_l_4_3 s16_l_4_4) (LevelN_append s16_l_4_5 s16_l_4_6)))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 110 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w21,w0,w1,w2,w3,w15],[w0,w1,w101,w3,w15],[w0,w1,w2,w3,w34,w15],[w0,w1,w2,w34,w15],[w0,w1,w2,w3,w15,w35],[w0,w1,w2,w3,w35],[w37,w0,w1,w2,w3,w15],[w37,w0,w1,w2,w3],[w8,w1,w9,w2,w3,w15],[w33,w8,w0,w1,w3,w15],[w21,w1,w9,w2,w3,w15],[w0,w9,w2,w3,w7,w15],[w89,w0,w9,w2,w3,w15],[w0,w9,w2,w3,w15,w25],[w20,w0,w9,w2,w3,w15],[w0,w1,w42,w9,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 47 [1158182921435197713,1091782822869441297,13479555298791275273,66155148718754560]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w43,w0,w1,w9,w3,w15],[w43,w0,w1,w3,w15],[w0,w1,w44,w9,w2,w15],[w0,w1,w2,w3,w102,w15],[w24,w0,w1,w9,w2,w15],[w24,w0,w1,w2,w3,w15],[w24,w0,w1,w2,w15],[w0,w1,w103,w2,w3,w15],[w0,w1,w2,w3,w15,w46],[w104,w0,w1,w2,w3,w15],[w49,w0,w1,w2,w3,w15],[w0,w1,w9,w3,w15,w26],[w33,w0,w1,w9,w3,w15],[w0,w1,w9,w2,w3,w15],[w0,w1,w2,w3,w105,w15],[w0,w1,w2,w3,w15,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 56 [9299845826341294000,5466185952955780784,1228091820453401004,15058167206897565936,76587586419735553]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w0,w1,w107,w2,w3,w15],[w108,w21,w1,w2,w3,w15],[w33,w108,w0,w1,w3,w15],[w0,w1,w2,w3,w109,w15],[w110,w0,w1,w2,w3,w15],[w111,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w54],[w112,w0,w1,w2,w3,w15],[w0,w56,w1,w2,w3,w15],[w21,w0,w2,w3,w7,w15],[w89,w21,w0,w2,w3,w15],[w21,w0,w2,w3,w15,w25],[w20,w21,w0,w2,w3,w15],[w21,w0,w1,w3,w15,w26],[w33,w21,w0,w1,w3,w15],[w0,w113,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 30 [139890928845766913,2238291147588899276,2445749275313901761,2623]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w114,w0,w1,w2,w3,w15],[w0,w1,w2,w115,w3,w15],[w116,w0,w1,w2,w3,w15],[w0,w1,w117,w2,w3,w15],[w0,w118,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w119],[w0,w1,w2,w120,w3,w15],[w0,w1,w2,w121,w7,w15],[w0,w122,w1,w2,w3,w15],[w123,w0,w1,w2,w3,w15],[w124,w0,w1,w3,w121,w15],[w124,w0,w1,w3,w15],[w0,w1,w3,w121,w15,w26],[w0,w1,w2,w121,w15,w82],[w0,w1,w2,w3,w125,w15],[w0,w1,w2,w3,w15,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 29 [76843776139661313,1160873155816059372,272757535]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w127,w0,w1,w2,w3,w15],[w128,w0,w1,w2,w3,w15],[w0,w1,w129,w2,w3,w15],[w0,w130,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w131],[w0,w1,w2,w3,w132,w15],[w66,w89,w0,w1,w2,w15],[w0,w1,w67,w2,w3,w15],[w0,w67,w2,w3,w15],[w68,w0,w1,w2,w3,w15],[w68,w0,w2,w3,w15],[w0,w1,w133,w3,w15],[w0,w1,w2,w3,w69,w15],[w0,w1,w2,w69,w15],[w72,w0,w1,w2,w3,w15],[w134,w1,w2,w3,w15,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 31 [1228780115040665872,1427941248838996433,335632]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w33,w134,w0,w1,w3,w15],[w72,w1,w2,w3,w15,w73],[w0,w1,w2,w3,w73,w25],[w79,w0,w1,w2,w3,w73],[w0,w135,w1,w2,w3,w15],[w74,w0,w1,w2,w3,w15],[w0,w1,w3,w15,w73,w26],[w0,w1,w3,w73,w26],[w33,w0,w1,w3,w15,w73],[w0,w1,w2,w3,w73,w82],[w136,w0,w1,w2,w3,w73],[w137,w0,w1,w2,w3,w15],[w0,w1,w138,w2,w3,w15],[w0,w139,w1,w2,w3,w15],[w0,w1,w2,w3,w140,w15],[w0,w1,w2,w3,w15,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 33 [17372266143096624671,12760581669500551537,954482749849240053,17]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w76,w72,w1,w2,w3,w15],[w76,w33,w0,w1,w3,w15],[w0,w1,w77,w2,w3,w15],[w141,w0,w1,w2,w3,w15],[w72,w0,w1,w78,w3,w15],[w0,w1,w78,w3,w15],[w72,w142,w0,w1,w3,w15],[w0,w1,w2,w3,w143,w15],[w72,w0,w1,w2,w3,w25],[w79,w72,w0,w1,w2,w3],[w72,w0,w1,w3,w15,w26],[w72,w0,w1,w3,w26],[w33,w72,w0,w1,w3,w15],[w72,w0,w1,w2,w3,w82],[w136,w72,w0,w1,w2,w3],[w0,w1,w2,w144,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 35 [17712940535814346015,2283871542931685537,16427321581885940218,4580495633]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w145,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w146],[w0,w1,w2,w147,w3,w15],[w148,w0,w1,w2,w3,w15],[w89,w0,w1,w2,w7,w15],[w0,w2,w3,w7,w15,w25],[w20,w0,w2,w3,w7,w15],[w0,w1,w3,w7,w15,w26],[w0,w1,w2,w3,w149,w15],[w0,w1,w2,w3,w15,w150],[w151,w0,w1,w2,w3,w15],[w152,w0,w1,w2,w3,w15],[w89,w28,w1,w2,w3,w15],[w0,w28,w1,w2,w3,w15],[w28,w1,w2,w3,w15],[w89,w83,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 45 [2017643448663867664,17493901532991590416,2250716630491386577,1364909558131192366,512559]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w83,w1,w2,w3,w15],[w89,w0,w1,w80,w3,w15],[w0,w1,w80,w3,w15],[w153,w0,w1,w2,w3,w15],[w89,w0,w1,w2,w3,w41],[w0,w1,w2,w3,w15,w41],[w0,w1,w2,w3,w41],[w154,w0,w1,w2,w3,w15],[w89,w0,w1,w2,w3,w81],[w0,w1,w2,w3,w81,w15],[w0,w1,w2,w3,w81],[w89,w0,w2,w3,w15,w25],[w20,w89,w0,w2,w3,w15],[w89,w0,w1,w3,w15,w26],[w89,w0,w1,w2,w15,w82],[w0,w1,w155,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 72 [3401044672189231377,3463555082745807124,96034872592838444,5769433232675250107,14993820523261582623,4339134003564788280,5976824254241791052,176125274943885]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w20,w0,w19,w2,w3,w15],[w20,w0,w1,w2,w3,w15],[w0,w19,w1,w90,w3,w15],[w0,w1,w90,w3,w15],[w156,w0,w19,w1,w3,w15],[w0,w1,w2,w3,w157,w15],[w79,w0,w19,w1,w2,w3],[w79,w0,w1,w2,w3,w15],[w0,w19,w1,w2,w3,w25],[w0,w19,w2,w3,w15,w25],[w0,w19,w1,w3,w15,w26],[w33,w0,w19,w1,w3,w15],[w94,w0,w1,w2,w3,w15],[w20,w0,w1,w2,w3,w25],[w79,w0,w2,w3,w15,w25],[w0,w1,w2,w3,w25,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 28 [1860004280571763968,15982514055909687456,37328062767]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w0,w1,w3,w15,w25,w26],[w0,w1,w3,w25,w26],[w33,w0,w1,w3,w15,w25],[w158,w0,w1,w2,w3,w25],[w159,w0,w1,w2,w3,w15],[w0,w160,w1,w2,w3,w15],[w0,w19,w1,w2,w3,w15],[w0,w1,w2,w3,w161,w15],[w0,w1,w2,w3,w15,w25],[w20,w79,w0,w1,w2,w3],[w20,w79,w0,w2,w3,w15],[w20,w0,w1,w3,w15,w26],[w20,w33,w0,w1,w3,w15],[w0,w97,w1,w2,w3,w15],[w79,w0,w1,w98,w3,w15],[w0,w1,w98,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 36 [12996294042197215115,360581587055518456,3389804226234331153,1188950716171]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w79,w0,w100,w1,w3,w15],[w79,w0,w1,w2,w30,w15],[w0,w1,w2,w3,w30,w15],[w0,w1,w2,w30,w15],[w79,w0,w99,w1,w2,w15],[w79,w0,w1,w2,w3,w26],[w79,w0,w1,w3,w15,w26],[w79,w0,w1,w3,w26],[w33,w79,w0,w1,w3,w15],[w158,w79,w0,w1,w2,w3],[w0,w95,w1,w2,w3,w15],[w96,w0,w1,w2,w3,w15],[w0,w95,w1,w3,w15,w26],[w96,w0,w1,w3,w15,w26],[w0,w1,w3,w15,w26,w82],[w136,w0,w1,w3,w15,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 58 [17357713196613427953,17298306042364376050,2373628975742258947,13310866955076371440,5535556246889820912,4612599785625485583,278193692940847]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w162,w0,w1,w3,w15,w26],[w0,w1,w3,w15,w26],[w0,w1,w163,w2,w3,w15],[w0,w164,w1,w2,w3,w15],[w165,w0,w1,w2,w3,w15],[w0,w166,w1,w2,w3,w15],[w167,w0,w1,w2,w3,w15],[w136,w0,w1,w2,w15,w82],[w0,w168,w1,w2,w3,w15],[w0,w1,w169,w2,w3,w15],[w0,w170,w1,w2,w3,w15],[w136,w0,w1,w171,w3,w15],[w0,w1,w171,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 110) (nx := s16_x_4) (decHints s16_P 16 [76572193076808465,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ (s16_d_5_3 ++ (s16_d_5_4 ++ s16_d_5_5))) ++ ((s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8)) ++ ((s16_d_5_9 ++ s16_d_5_10) ++ (s16_d_5_11 ++ s16_d_5_12))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append s16_l_5_3 (LevelN_append s16_l_5_4 s16_l_5_5))) (LevelN_append (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8)) (LevelN_append (LevelN_append s16_l_5_9 s16_l_5_10) (LevelN_append s16_l_5_11 s16_l_5_12))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 205 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w8,w0,w1,w2,w3,w15],[w0,w1,w9,w2,w3,w15],[w108,w0,w1,w2,w3,w15],[w21,w0,w1,w2,w3,w15],[w0,w1,w2,w13,w3,w15],[w6,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w121,w15],[w66,w0,w1,w2,w3,w15],[w134,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w73],[w76,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 205) (nx := s16_x_5) (decHints s16_P 296 [1152940449992913169,13914634182846421803,1995599384241344758,13742678951814394295,43919004381743311,1124790547112504395,1210361224963881933,1292816702657261569,14731871489746845969,18356914677826523153,2238583783177583795,72124858008158707,4611287696736512,2238290603696401921,10516271348351581976,281479272726544,6776545095331213405,14708485971880894015,17433964057735254514,72672290546913760,1454437219107437824,78020318615041009,5480881924657705216,14389437410843891921,9439485022067607476,998903019623787841,1192080417446096940,797453591557369857,241]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w72,w0,w1,w2,w3,w15],[w0,w1,w2,w23,w3,w15],[w172,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w7,w15],[w89,w0,w1,w2,w3,w15],[w0,w19,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w25],[w20,w0,w1,w2,w3,w15],[w79,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 205) (nx := s16_x_5) (decHints s16_P 266 [17348705564685565307,283727819964608978,1085632155260883004,17599807030694067986,1288047093683917108,3320963913082601728,1262962238678761728,6715427452042088464,13776745789475600,17295598409319662832,17394022641403850544,9160163161653735366,1089310904379441152,4564385574600261379,297093023844493304,9581213594493649021,13949883397381377792,1981331494019219710,5832289050039422079,17658404124948233295,10453124943845548020,16500431973489043441,17392744514895017487,5836952498802482981,1589688202925784837,76673292565463183,18119659220218353904,6872761378859732765,13558352442090821112,1481424307453128945,17910667243432183183,8283913365823786851,17969228334391947791,3676906933140152261]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w0,w1,w2,w3,w15,w26],[w0,w1,w3,w15,w26],[w33,w0,w1,w3,w15],[w158,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w82],[w136,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 205) (nx := s16_x_5) (decHints s16_P 148 [6851646363984265488,72460064938633468,4684055885878718782,7273346461919867309,11958006052400597327,17354886269047799135,18365935398177665046,17428997774146259766,428369953252425058,17501302678317560927,1242434322494517752,4597341790000313695,17482873629609896980,1107324135605288787,4545192636394770184,17328145379178273271,3818436759661961353,2163212911]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2))
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 26 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 26) (nx := s16_x_6) (decHints s16_P 39 [7782408587504728859,16968452579073394959,340523840399276800,651913298683079726,3343]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 18398832102898780240
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (281470681808895,5,[0,3,1,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(281470681808895,5,[0,3,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,11,14,16,25,26,28],[0,3,5,9,10,12,17])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,2048,16384,65536,33554432,67108864,268435456]
def s17_QM : List Nat := [1,8,32,512,1024,4096,131072]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 7 7 128 4432676798593 562949953421311 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 4574601124375183228
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,3,4,5,6,8,9,10,12],[0,1,7,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,256,512,1024,4096]
def s18_QM : List Nat := [1,2,128,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 9 4 16 4581298449 68719476735 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [53216]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 17690409270534796672
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[7,8,13],[2,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [128,256,8192]
def s19_QM : List Nat := [4,8,32,64,512]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 18446215281630912272
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,5,[0,2,4,3],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,5,[0,2,4,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,8,9,10,12,17,18,20,21,22,24,29],[0,1,2,5,6,13,14,16])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,256,512,1024,4096,131072,262144,1048576,2097152,4194304,16777216,536870912]
def s20_QM : List Nat := [1,2,4,32,64,8192,16384,65536]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 12 8 256 (ofL [72340172838076673,269488144]) (ofL [1152921504606846975,68719476735]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1248]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 8970181431921507452
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,64]
def s21_QM : List Nat := [1,2,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,3,1]]
def s21_d_1 : List (List Nat) := [[w173,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1 := toC16 s21_d_1
theorem s21_n_1 : 1 = s21_d_1.length := rfl
def s21_d_2 : List (List Nat) := [[w8,w1,w2],[w21,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 1) (nx := s21_x_1) (decHints s21_P 1 [0]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 2 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 2) (nx := s21_x_2) (decHints s21_P 4 [12321]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 8608479017247929870
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (4222189076152335,5,[0,1,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (71777214294589695,6,[2,0,1,4],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (56294136361779,3,[2,3,0],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (187647121205930,3,[3,1,2],true) := mkSlice (w := 1) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (16557098929935,4,[3,0,1],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (1085102592571150095,6,[3,0,1,4],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (47851476196393130,3,[4,1,2],true) := mkSlice (w := 1) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (225176545447116,3,[3,0,2],true) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (57421771435671756,3,[4,0,2],true) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(4222189076152335,5,[0,1,4],false),(280375465148160,4,[0,1,2],false),(71777214294589695,6,[2,0,1,4],false),(56294136361779,3,[2,3,0],false),(187647121205930,3,[3,1,2],true),(16557098929935,4,[3,0,1],false),(1085102592571150095,6,[3,0,1,4],false),(47851476196393130,3,[4,1,2],true),(225176545447116,3,[3,0,2],true),(93823560602965,3,[2,3,1],false),(1080880403494997760,4,[0,1,4],false),(57421771435671756,3,[4,0,2],true)]
set_option maxRecDepth 16384 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[]),(5,[]),(0,[(0,0,2)]),(1,[(1,0,2)]),(2,[(0,1,2),(1,1,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(6,[(2,1,2),(1,4,3)]),(10,[]),(10,[(1,0,2)]),(2,[(0,2,3)]),(5,[(0,0,1)]),(10,[(1,1,2)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(2,[(0,1,2)]),(6,[(3,1,2)]),(2,[(2,1,2)]),(0,[(1,0,1)]),(2,[(1,1,2)]),(0,[(3,0,1)]),(11,[]),(2,[(2,1,3)]),(2,[(2,2,3),(3,4,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[0]],[1,2,3,9,10,12,13,14,16,17,18,20,21,22,24,25,26],[0,4,5,6,7,8,11,15,19,23,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,512,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s22_QM : List Nat := [1,16,32,64,128,256,2048,32768,524288,8388608,134217728]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 31 31 2047 17 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,4,3,5,12,13,2,10,6,21,20,15,25,0,11,31],[22,24,35,16,32,34,36,33,37,39,9,41,48,52,55,56],[54,26,38,8,42,45,46,49,53,59,28,170,40,43,44,47],[57,58,121,60,61,62,63,65,66,67,69,73,84,86,89,23],[157,120,132,74,75,141,77,143,80,87,88,93,151,133,50,51],[122,71,14,142,79,81,144,83,150,90,156,94,175,101,107,131],[160,7,119,64,68,134,70,82,145,149,85,91,92,159,95,99],[116,127,128,130,29,140,152,161,165,125,72,78,146,154,147,222],[216,214,227,96,97,100,106,109,254,112,113,117,129,136,137,139],[285,153,158,163,164,166,167,168,169,171,155,118,18,218,219,210],[212,217,238,98,242,102,103,104,105,108,253,114,258,255,123,267],[257,126,278,138,148,281,289,297,273,282,162,305,300,260,275,276],[309,312,310,311,294,314,172,173,268,174,183,186,189,197,76,110],[111,17,19,207,208,211,213,215,191,240,27,256,262,265,269,135],[288,115,259,298,30,283,263,307,293,303,264,308,266,185,187,188],[190,198,223,225,221,233,234,246,248,252,261,224,237,251,279,124],[226,239,250,270,284,296,228,271,306,229,230]]
def s22_d_3 : List (List Nat) := [[w8,w2,w3,w174],[w8,w3,w45,w26],[w8,w2,w45,w82],[w43,w8,w26,w82],[w175,w8,w2,w82],[w176,w2,w46,w82],[w177,w8,w26,w82],[w176,w9,w3,w26],[w176,w9,w26,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 9 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w43,w8,w101,w3,w15],[w178,w8,w2,w3,w15],[w179,w8,w9,w2,w15],[w32,w0,w1,w3,w26],[w0,w1,w101,w26,w82],[w0,w1,w2,w180,w82],[w0,w1,w2,w181,w15],[w8,w2,w182,w3,w15],[w183,w8,w2,w3,w15],[w8,w2,w3,w15,w45],[w177,w8,w2,w3,w15],[w43,w8,w3,w15,w26],[w43,w8,w2,w15,w82],[w175,w8,w2,w3,w15],[w8,w2,w46,w82],[w8,w9,w2,w26,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 22 [12365701070167493419,12788846018476878795,26]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w177,w8,w3,w15,w26],[w8,w9,w3,w26,w82],[w8,w9,w26,w82],[w176,w9,w2,w3,w15],[w176,w9,w2,w15,w82],[w116,w8,w2,w3,w25],[w8,w2,w13,w25,w82],[w116,w8,w1,w3,w26],[w8,w0,w23,w26,w82],[w8,w0,w2,w184,w82],[w176,w0,w2,w25,w82],[w185,w8,w2,w3,w15],[w0,w1,w26,w180,w82],[w8,w0,w26,w184,w82],[w176,w0,w1,w3,w26],[w176,w0,w1,w26,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 22 [8996818430765882267,13240600753029114811,14]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_2 : List (List Nat) := [[w0,w1,w3,w45,w26],[w0,w1,w2,w45,w82],[w43,w0,w1,w26,w82],[w175,w0,w1,w2,w82],[w186,w1,w2,w46,w82],[w177,w0,w1,w26,w82],[w186,w1,w9,w26,w82],[w0,w1,w187,w26,w82],[w0,w1,w188,w3,w15],[w0,w1,w188,w15,w82],[w189,w0,w1,w3,w26],[w0,w1,w10,w26,w82],[w0,w1,w2,w190,w82],[w167,w0,w2,w54,w82],[w108,w0,w3,w146,w26],[w108,w0,w2,w146,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_2 : LevelN true s22_T 4 s22_d_4_2 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 11 [4049539978641853339]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_3 : List (List Nat) := [[w6,w21,w1,w26,w82],[w191,w21,w1,w2,w82],[w0,w192,w2,w25,w82],[w108,w165,w2,w25,w82],[w0,w1,w26,w190,w82],[w193,w21,w1,w26,w82],[w0,w194,w1,w26,w82],[w108,w165,w1,w26,w82],[w0,w1,w2,w195,w25],[w0,w1,w195,w196,w15],[w6,w94,w1,w2,w82],[w0,w1,w2,w197,w82],[w74,w165,w1,w2,w82],[w0,w1,w196,w25,w82],[w186,w1,w26,w198,w82],[w193,w165,w1,w26,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_3 : LevelN true s22_T 4 s22_d_4_3 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 4 [9209391]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_4 : List (List Nat) := [[w0,w1,w196,w199,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_4 : LevelN true s22_T 4 s22_d_4_4 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 2 [25331]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := ((s22_d_4_0 ++ s22_d_4_1) ++ (s22_d_4_2 ++ (s22_d_4_3 ++ s22_d_4_4)))
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append (LevelN_append s22_l_4_0 s22_l_4_1) (LevelN_append s22_l_4_2 (LevelN_append s22_l_4_3 s22_l_4_4)))
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 65 = s22_d_4.length := by decide +kernel
def s22_d_5_0 : List (List Nat) := [[w8,w9,w2,w3,w15],[w8,w0,w2,w200,w3,w15],[w8,w9,w2,w101,w3,w15],[w179,w8,w0,w1,w2,w15],[w0,w1,w101,w3,w15,w26],[w179,w0,w1,w2,w101,w15],[w0,w1,w2,w3,w15,w180],[w32,w0,w1,w2,w3,w15],[w0,w1,w2,w101,w15,w82],[w8,w9,w2,w3,w34,w15],[w0,w1,w2,w3,w35,w26],[w0,w1,w3,w35,w26],[w0,w1,w2,w3,w35,w82],[w0,w1,w2,w35,w82],[w0,w1,w2,w201,w3,w15],[w39,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 50 [13380558505323442450,7761526293656288447,8578707184490841712,461104054826071808,18]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w39,w0,w2,w3,w15],[w43,w8,w0,w2,w3,w15],[w39,w8,w9,w2,w3,w15],[w39,w8,w2,w3,w15],[w39,w9,w2,w3,w15],[w8,w2,w202,w3,w15],[w43,w8,w9,w2,w3,w15],[w43,w8,w2,w3,w15],[w8,w2,w3,w15,w46],[w104,w8,w2,w3,w15],[w8,w9,w2,w3,w15,w26],[w8,w9,w3,w15,w26],[w33,w8,w9,w3,w15],[w8,w9,w2,w3,w15,w82],[w8,w9,w2,w15,w82],[w203,w8,w9,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 114 [6785156357749334305,7931598367755252193,1020992255928933163,12957175064350763932,16289732204276395043,2171064610558417940,3103738955735090385,12809278711671104043,12403244413199982895,2520884540642343970,31599377]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : List (List Nat) := [[w204,w8,w0,w1,w2,w15],[w205,w8,w1,w2,w3,w15],[w8,w2,w13,w3,w15,w25],[w76,w8,w2,w23,w3,w15],[w8,w0,w23,w3,w15,w26],[w204,w8,w1,w2,w13,w15],[w8,w0,w2,w3,w15,w184],[w116,w8,w1,w2,w3,w15],[w8,w0,w2,w23,w15,w82],[w8,w206,w2,w3,w15],[w8,w0,w2,w3,w25,w82],[w8,w0,w2,w25,w82],[w8,w160,w2,w3,w15],[w8,w0,w2,w207,w3,w15],[w8,w0,w1,w2,w26,w82],[w0,w1,w3,w15,w26,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 65 [1241993977159298065,2649172589162971468,6710966130495859473,15065144119867348444,18142956924351626790,12322952817177777504]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_3 : List (List Nat) := [[w8,w0,w3,w15,w26,w184],[w8,w0,w1,w3,w26,w82],[w8,w0,w1,w26,w82],[w176,w0,w1,w2,w3,w15],[w176,w0,w1,w2,w15,w82],[w43,w108,w0,w2,w3,w15],[w0,w1,w2,w3,w15,w45],[w177,w0,w1,w2,w3,w15],[w43,w0,w1,w3,w15,w26],[w43,w0,w1,w2,w15,w82],[w175,w0,w1,w2,w3,w15],[w0,w1,w2,w46,w82],[w0,w1,w9,w2,w26,w82],[w177,w0,w1,w3,w15,w26],[w0,w1,w9,w3,w26,w82],[w0,w1,w9,w26,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_3 : LevelN true s22_T 5 s22_d_5_3 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 109 [2434705978205337809,13986720301957521956,11327098595991351852,2101964267416985440,18219805685695313853,1928136386248102018,7913184150354317858,3408588374721772486,15141696517041041865,3393795575570699295,4107]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_4 : List (List Nat) := [[w186,w1,w9,w2,w3,w15],[w0,w1,w187,w2,w3,w15],[w186,w1,w9,w2,w15,w82],[w0,w1,w187,w2,w15,w82],[w108,w0,w2,w200,w3,w15],[w0,w1,w10,w3,w15,w26],[w0,w1,w2,w3,w15,w190],[w189,w0,w1,w2,w3,w15],[w0,w1,w2,w10,w15,w82],[w0,w1,w2,w3,w208],[w33,w0,w1,w3,w106],[w0,w1,w2,w3,w106,w82],[w0,w1,w2,w106,w82],[w0,w1,w2,w209,w3,w15],[w204,w108,w0,w1,w2,w15],[w108,w210,w0,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_4 : LevelN true s22_T 5 s22_d_5_4 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 45 [4557640542909325810,17807093219943198470,5638666128545871760,5765212675947755295,42213370501647]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_5 : List (List Nat) := [[w108,w0,w2,w3,w15,w146],[w193,w21,w1,w2,w3,w15],[w6,w21,w1,w3,w15,w26],[w6,w21,w1,w2,w15,w82],[w191,w21,w1,w2,w3,w15],[w108,w0,w2,w25,w82],[w108,w0,w1,w2,w26,w82],[w0,w1,w3,w15,w26,w190],[w193,w21,w1,w3,w15,w26],[w108,w0,w1,w3,w26,w82],[w108,w0,w1,w26,w82],[w0,w194,w1,w2,w3,w15],[w108,w165,w1,w2,w3,w15],[w0,w194,w1,w2,w15,w82],[w108,w165,w1,w2,w15,w82],[w204,w0,w113,w1,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_5 : LevelN true s22_T 5 s22_d_5_5 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 70 [18162896317066836751,11669952813633179537,9292002404880163090,2288379130829934388,2463472367588802807,1356128865013068817,6923423384724370721,36267502927663]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_6 : List (List Nat) := [[w204,w114,w0,w1,w2,w15],[w211,w1,w2,w13,w3,w15],[w116,w0,w1,w2,w3,w25],[w0,w1,w2,w13,w25,w82],[w116,w0,w1,w3,w26],[w0,w1,w13,w26,w82],[w0,w1,w2,w198,w82],[w0,w1,w2,w195,w15],[w76,w0,w1,w2,w3,w146],[w0,w1,w3,w119,w26],[w0,w1,w2,w119,w82],[w6,w94,w1,w2,w3,w15],[w6,w0,w1,w2,w25,w82],[w6,w0,w1,w26,w82],[w0,w1,w2,w69,w73],[w91,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_6 : LevelN true s22_T 5 s22_d_5_6 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 135 [1013065009032512003,1589515675304460545,1175725518055217203,1264154800233123851,16208760819264569684,7377724195088363761,17687606634931888662,7300638773451166144,2612707019192545526,10517324600764092688,11895061]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_7 : List (List Nat) := [[w0,w1,w3,w73,w25,w26],[w0,w1,w2,w73,w25,w82],[w76,w33,w0,w1,w3,w25],[w76,w0,w1,w2,w25,w82],[w0,w1,w2,w212,w3,w15],[w0,w1,w2,w197,w3,w15],[w74,w0,w1,w2,w82],[w0,w1,w73,w26,w82],[w33,w0,w1,w73,w82],[w191,w0,w1,w2,w82],[w186,w1,w2,w73,w82],[w167,w0,w2,w25,w82],[w186,w0,w1,w2,w25,w82],[w167,w0,w1,w2,w73,w82],[w0,w1,w2,w73,w82],[w185,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_7 : LevelN true s22_T 5 s22_d_5_7 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 130 [2235511722017440738,7634813163638095950,9610779665178898,3459667295579799573,4612587694736953681,2489172404305342740,103398854841401429,178442980275912788,17745623807512624962,7883077537876812852]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_8 : List (List Nat) := [[w0,w1,w2,w213,w3,w15],[w76,w0,w1,w26,w82],[w0,w97,w1,w2,w82],[w0,w77,w2,w82],[w0,w1,w98,w82],[w0,w1,w3,w26,w198,w82],[w0,w1,w26,w198,w82],[w193,w0,w1,w3,w26,w82],[w193,w0,w1,w26,w82],[w186,w0,w1,w26,w82],[w167,w0,w1,w26,w82],[w0,w1,w26,w82],[w0,w214,w1,w2,w82],[w0,w1,w196,w3,w15],[w0,w1,w196,w15,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_8 : LevelN true s22_T 5 s22_d_5_8 := levelStep_fast (nl := 65) (nx := s22_x_4) (decHints s22_P 221 [2463472522660942336,2162098709836455957,16146835283671798081,1519160110612751393,3474681447940628960,1161680317613076528,4559780149805586,3535963584536444979,13326155303047936,14994881414314476576,1441555470250680159,17587106311486832721,16146835283671777827,1306045966910235681,3678142317385224197,1104282631883977189,741567]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_d_5 : List (List Nat) := (((s22_d_5_0 ++ s22_d_5_1) ++ (s22_d_5_2 ++ s22_d_5_3)) ++ ((s22_d_5_4 ++ s22_d_5_5) ++ (s22_d_5_6 ++ (s22_d_5_7 ++ s22_d_5_8))))
set_option maxRecDepth 16384 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append (LevelN_append (LevelN_append s22_l_5_0 s22_l_5_1) (LevelN_append s22_l_5_2 s22_l_5_3)) (LevelN_append (LevelN_append s22_l_5_4 s22_l_5_5) (LevelN_append s22_l_5_6 (LevelN_append s22_l_5_7 s22_l_5_8))))
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 143 = s22_d_5.length := by decide +kernel
def s22_d_6_0 : List (List Nat) := [[w108,w8,w1,w2,w3,w15],[w108,w0,w1,w2,w3,w15],[w8,w0,w1,w2,w101,w3,w15],[w0,w1,w2,w101,w3,w15],[w215,w0,w1,w2,w3,w15],[w8,w0,w1,w2,w3,w34,w15],[w0,w1,w2,w3,w15,w35],[w216,w0,w1,w2,w3,w15],[w8,w0,w1,w9,w2,w3,w15],[w8,w0,w9,w2,w3,w15],[w8,w9,w2,w3,w15],[w8,w0,w1,w2,w13,w3,w15],[w8,w0,w2,w23,w3,w15],[w6,w8,w1,w2,w3,w15],[w8,w0,w1,w2,w3,w121,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 276 [2602557298500060964,306350355504370030,10793846430408909074,2482738305395534116,12711015754429002354,2677929872196657163,6930512207071439138,865256423527961117,2581175185645382082,8263104915834953826,15082909520216875014,1301858400427135524,14637858988415508764,13919252263519199922,4328543846999117250,15407653438027932865,3089392210289803958,11490728554327527706,15681274607839035640,11528557510715347501,5521208034668929531,6455722547820714325,92990]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 : List (List Nat) := [[w8,w0,w2,w3,w15,w25],[w76,w8,w1,w2,w3,w15],[w8,w0,w1,w2,w3,w15,w26],[w8,w0,w1,w3,w15,w26],[w33,w8,w0,w1,w3,w15],[w8,w0,w1,w2,w3,w15,w82],[w8,w0,w1,w2,w15,w82],[w203,w8,w0,w1,w2,w15],[w108,w0,w9,w2,w3,w15],[w6,w0,w1,w9,w2,w3,w15],[w0,w1,w2,w202,w3,w15],[w43,w0,w1,w9,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 270 [2576641890373992514,135812715660901662,6140361371673494018,2861842046889624098,17674084096490471623,2606193933351310678,17437975811159425074,2685537232615473668,10530156943005356530,225815675876747159,28678476441722928,17676502930842321622,3669081452256759552,2026338494814868000,2478935093493770706,17487743606946145823,4766409708711060129,2498689661274329890,1663036712452432473,1445466429851766545,1274994899382309572,8147030443381777937,73299087324]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_2 : List (List Nat) := [[w43,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w46],[w104,w0,w1,w2,w3,w15],[w0,w1,w9,w2,w3,w15,w26],[w0,w1,w9,w3,w15,w26],[w33,w0,w1,w9,w3,w15],[w0,w1,w9,w2,w3,w15,w82],[w0,w1,w9,w2,w15,w82],[w203,w0,w1,w9,w2,w15],[w8,w0,w1,w2,w3,w15],[w0,w1,w9,w2,w3,w15],[w108,w0,w1,w2,w10,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_2 : LevelN true s22_T 6 s22_d_6_2 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 291 [17320850838901977623,1222108957154349042,2008871179342911311,1243593915363344143,6998065040449302897,17397476829341749344,1302879570856273696,17404126612665065793,2459366860088520992,1242738415023162132,13193043393505071135,221839810738852273,8003810837875724336,17366026330463798855,5697372531365866497,4543871777437389849,1155295350511235344,434153234629595199,12768059132818362732,8257106108955562033,6422778623725428742,1450758636531755298,2166250138239441687,43292836143]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_3 : List (List Nat) := [[w0,w1,w2,w10,w3,w15],[w217,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w106],[w218,w0,w1,w2,w3,w15],[w108,w21,w0,w1,w2,w3,w15],[w108,w21,w0,w2,w3,w15],[w108,w0,w1,w2,w13,w3,w15],[w108,w0,w1,w2,w3,w121,w15],[w108,w0,w2,w23,w3,w15],[w6,w21,w0,w1,w2,w3,w15],[w6,w21,w1,w2,w3,w15],[w108,w0,w2,w3,w15,w25],[w76,w21,w1,w2,w3,w15],[w108,w0,w1,w2,w3,w15,w26],[w108,w0,w1,w3,w15,w26],[w33,w108,w0,w1,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_3 : LevelN true s22_T 6 s22_d_6_3 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 279 [1676590809561362735,17320851495417693255,11836678815915601698,4955916997398364230,306280256495674368,2519718861909279745,4638817855910661959,5044145169229746724,2471654940705964580,5722687101641965329,1474719383492838844,17415791075685714497,8599030840138220790,4621530978957983567,9170527382552186884,17375486726243307457,5354623697445593572,11709148677762330439,4630829616201867359,17415213334611378287,12269065950414230624,5579753243014140452,129957437444]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_4 : List (List Nat) := [[w108,w0,w1,w2,w3,w15,w82],[w108,w0,w1,w2,w15,w82],[w203,w108,w0,w1,w2,w15],[w6,w0,w1,w13,w3,w15],[w219,w0,w1,w2,w23,w3,w15],[w219,w0,w1,w2,w3,w15],[w114,w0,w1,w2,w13,w3,w15],[w114,w0,w1,w2,w3,w15],[w0,w1,w2,w13,w3,w15,w25],[w76,w0,w1,w2,w23,w3,w15],[w0,w1,w13,w3,w15,w26],[w204,w0,w1,w2,w13,w15],[w204,w0,w1,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_4 : LevelN true s22_T 6 s22_d_6_4 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 284 [17666196388474478598,8012205169541381175,18019085111788363,9173339122386936959,4935171544580355141,11750210589788497588,8206864882919030836,10600931975052210990,8248101115679491095,16542918065155761961,8607582026911000948,306350355504369956,18217593387637555476,2599164055747043699,17335464775924144191,2176400945948619078,4577202767212593,12931838076842607889,3688785753050014512,76615153016182399,17419147111565230563,3593905702203961796,209667]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_5 : List (List Nat) := [[w0,w1,w2,w3,w15,w198],[w116,w0,w1,w2,w3,w15],[w0,w1,w2,w13,w15,w82],[w6,w0,w1,w117,w2,w3,w15],[w0,w206,w1,w2,w3,w15],[w6,w0,w118,w1,w2,w3,w15],[w220,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w119],[w193,w0,w1,w2,w3,w15],[w6,w0,w1,w2,w3,w15,w25],[w76,w172,w0,w1,w2,w3,w15],[w6,w0,w1,w3,w15,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_5 : LevelN true s22_T 6 s22_d_6_5 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 281 [5843574731913958767,1180050171914819761,1258494691800187152,1958803466961183093,16231801575764483886,1202763685570897137,3967410769468801554,12754212982189207731,8440963071518745328,1274837501144605711,432458930282828151,2473619091124785169,382911549169693719,8103472290848463394,6135580015253225296,7301284255503839511,6919236724927123552,5927900277257860437,2326938587806795765,5935556300491735671,1251806426537463813,511967491384]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_6 : List (List Nat) := [[w6,w0,w1,w2,w15,w82],[w221,w0,w1,w2,w3,w15],[w123,w0,w1,w2,w3,w15],[w0,w28,w1,w2,w3,w15],[w83,w0,w1,w2,w3,w15],[w76,w0,w1,w2,w3,w15],[w0,w1,w155,w2,w3,w15],[w222,w0,w1,w2,w3,w15],[w0,w1,w133,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_6 : LevelN true s22_T 6 s22_d_6_6 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 197 [6140083391760187955,5994625902379533568,2178122996917406549,16167929764376896000,12033660416849974337,9082143143580665460,464347358057062434,29091386551165024,1318999101905444358,1162493165751834404,8437285072482214880,7444857283187597318,5927060229171578368,8105318529569259857,1248]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_7 : List (List Nat) := [[w0,w1,w2,w69,w15],[w134,w0,w1,w2,w3,w73],[w76,w0,w1,w2,w3,w73],[w0,w1,w2,w3,w15,w73,w25],[w76,w0,w1,w2,w3,w15,w25],[w211,w0,w1,w2,w3,w15],[w74,w0,w1,w2,w3,w15],[w0,w1,w3,w15,w73,w26],[w33,w0,w1,w3,w15,w73],[w191,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w73,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_7 : LevelN true s22_T 6 s22_d_6_7 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 247 [45304140025635858,1154616964388496416,6774925736783442400,3107414422618898775,5751925628163199553,29030746723197985,4917409023048819206,29072734307885056,2182696891146322950,281622161323260,945474730541715221,9590223507363475504,6553265292160889200,13563580255322642,8502902827556208753,4564597582217566037,360305584845944155,12684665681812142848,460774563014598888,6]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_8 : List (List Nat) := [[w0,w1,w2,w15,w73,w82],[w0,w1,w2,w73,w82],[w203,w0,w1,w2,w15,w73],[w136,w0,w1,w2,w3,w73],[w0,w160,w1,w2,w3,w15],[w223,w0,w1,w2,w3,w15],[w0,w1,w2,w224,w3,w15],[w0,w1,w2,w3,w15,w73],[w76,w72,w0,w1,w2,w3],[w76,w20,w0,w1,w2,w3,w15],[w76,w0,w1,w3,w15,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_8 : LevelN true s22_T 6 s22_d_6_8 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 290 [2357629042091425826,3463814077326296097,1616605350859965745,7346778372784500501,1553319487057948928,17433443709071203871,6390617440242507541,2332975722580545542,3544337447057887234,153409424793338117,2418699159665447952,8498697396568580411,1162524708168925287,306350355495778052,76903089782322466,6994522060204615431,9589326629306630,24513612849741825,6192468180949009679,2599160005930259168,8437213732624667136,1459052282384418,8]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_9 : List (List Nat) := [[w76,w33,w0,w1,w3,w15],[w76,w0,w1,w2,w15,w82],[w76,w203,w0,w1,w2,w15],[w0,w97,w1,w2,w3,w15],[w0,w77,w2,w3,w15],[w225,w0,w1,w2,w3,w15],[w225,w1,w2,w3,w15],[w0,w1,w98,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_9 : LevelN true s22_T 6 s22_d_6_9 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 190 [85571846375765271,3318360177759094865,28445470507607058,3388960158913724966,1379247178702528005,4693841596547727669,8437252088207069522,2599140776589942790,359729573536994581,465303580195032959,13691313755904925792,298405119669904402,2729204554730178814,603251482820477988,30]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_10 : List (List Nat) := [[w0,w1,w2,w30,w15],[w79,w0,w1,w2,w82],[w0,w1,w2,w26,w82],[w0,w1,w3,w15,w26,w198],[w193,w0,w1,w3,w15,w26],[w0,w1,w3,w26,w82],[w0,w1,w15,w26,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_10 : LevelN true s22_T 6 s22_d_6_10 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 250 [298405119669904402,647461844617134846,5622849138134152160,298400721623393298,3686460585882095454,9376362704584012019,17526025350465719176,3246327668945834,7136854316608926475,2387437221990851379,3546738714752423412,6130880070993055792,5841836486135325762,6176112557188798255,3727562185920810885,16179849709000786691,6412192947452785457,3473123255264681480,945474456453870391,986092610983560495,280100604961885871,816]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_11 : List (List Nat) := [[w0,w1,w26,w82],[w203,w0,w1,w15,w26],[w136,w0,w1,w3,w26],[w0,w1,w3,w15,w26],[w33,w0,w1,w15,w82],[w0,w214,w1,w2,w3,w15],[w226,w0,w1,w2,w3,w15],[w0,w1,w2,w227,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_11 : LevelN true s22_T 6 s22_d_6_11 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 197 [18248462199007935007,17347732238405859509,11398766096045111416,5859711035713138896,242634948614430209,5859714334249398483,3621212835335511601,2440984195201359902,3996766758059062308,2233825075410292862,2306743844404686337,29081473761936658,1305496743672479862,2481491503687735076,3882136079983435857,3906360511527510046]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_12 : List (List Nat) := [[w158,w0,w1,w2,w82],[w186,w0,w1,w2,w3,w15],[w167,w0,w1,w2,w3,w15],[w186,w0,w1,w2,w15,w82],[w167,w0,w1,w2,w15,w82],[w0,w1,w2,w15,w82],[w0,w168,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_12 : LevelN true s22_T 6 s22_d_6_12 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 232 [216184392183078656,2162259040178221267,8233741211217560035,6998037980589387957,22717232811763280,365146574818379024,459475043088599920,3622064943399181300,461144193264840885,7345464499472630016,55714500705194720,3750143913038446603,2294852299679621120,563108603016207,2175873183735214091,1796938327098986240,461159575596512480,465303580192932384,8059356768]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_13 : List (List Nat) := [[w228,w0,w1,w2,w3,w15],[w0,w1,w171,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_13 : LevelN true s22_T 6 s22_d_6_13 := levelStep_fast (nl := 143) (nx := s22_x_5) (decHints s22_P 61 [1612295766567817728,1314489240786460672,4774411548419757348,230654947494855139,819]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_d_6 : List (List Nat) := (((s22_d_6_0 ++ (s22_d_6_1 ++ s22_d_6_2)) ++ ((s22_d_6_3 ++ s22_d_6_4) ++ (s22_d_6_5 ++ s22_d_6_6))) ++ ((s22_d_6_7 ++ (s22_d_6_8 ++ s22_d_6_9)) ++ ((s22_d_6_10 ++ s22_d_6_11) ++ (s22_d_6_12 ++ s22_d_6_13))))
set_option maxRecDepth 16384 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append (LevelN_append (LevelN_append s22_l_6_0 (LevelN_append s22_l_6_1 s22_l_6_2)) (LevelN_append (LevelN_append s22_l_6_3 s22_l_6_4) (LevelN_append s22_l_6_5 s22_l_6_6))) (LevelN_append (LevelN_append s22_l_6_7 (LevelN_append s22_l_6_8 s22_l_6_9)) (LevelN_append (LevelN_append s22_l_6_10 s22_l_6_11) (LevelN_append s22_l_6_12 s22_l_6_13))))
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 143 = s22_d_6.length := by decide +kernel
def s22_d_7_0 : List (List Nat) := [[w8,w0,w1,w2,w3,w15],[w0,w1,w9,w2,w3,w15],[w108,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_0 : LevelN true s22_T 7 s22_d_7_0 := levelStep_fast (nl := 143) (nx := s22_x_6) (decHints s22_P 242 [14659800621577254069,6557816884381069995,17428561292789751846,11501171517286583544,1870442682453146960,2971234655005713621,12852132851476014271,2464025126189250965,10312657303571186719,11462489164056641743,4819198045180400050,18178432913863564443,1645455166175003668,17010120051543598791,11319447682461735121,15477983716038220717,15512982464960443677,4682728189350687487,288499704759871152,5940125828608967861,4995735925504496543,14153485140762840906,12279988795375305807,17604341837215167595,5432978312992]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_1 : List (List Nat) := [[w0,w1,w2,w13,w3,w15],[w6,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w121,w15],[w66,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_1 : LevelN true s22_T 7 s22_d_7_1 := levelStep_fast (nl := 143) (nx := s22_x_6) (decHints s22_P 240 [2195996384313778076,17430933944935543567,17383724074200186795,17830163173690434305,3708565099639961392,100071997466424166,3616165107957056497,17711525316282251059,3906645042873003873,5788022015320413742,1114496938624236605,2175774212405557107,8595669538865932021,1949806589357191991,2175766584782381539,2166037004817465830,3688481317247726054,461159393426563174,3330184870994738944,2176282311398547559,2189280611974645350,7364282812945293792,26208]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_2 : List (List Nat) := [[w134,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w73],[w76,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_2 : LevelN true s22_T 7 s22_d_7_2 := levelStep_fast (nl := 143) (nx := s22_x_6) (decHints s22_P 209 [13763003274448158464,6951057566080173839,1297043710128746496,4768757657715938596,14921852316308987970,2238426458056905040,16750849681796613,13968183643952640059,9239979638142619422,8161632434660542015,508698916892448245,1154627973935989279,8642825842945291583,17669294198893904117,17662860529605374258,5859565947472631175,17871513696913588480,17335463313190702899,1117055366724206412,801372517259812746]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_3 : List (List Nat) := [[w79,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w26],[w0,w1,w3,w15,w26],[w33,w0,w1,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_3 : LevelN true s22_T 7 s22_d_7_3 := levelStep_fast (nl := 143) (nx := s22_x_6) (decHints s22_P 201 [17532264909114634720,1022176408165613719,7052867845190874910,2729204554730176518,81009879978738724,17831823487528672286,9261654710157965188,14949549992912895880,9802225456240357238,8590466242328434424,12968171410261665591,15908815271300915939,17743904356325855482,216234513517215904,4091514555612330191,17327022670581069296,15212969321031729955,2266419050140660475,17523600694391726856,209859]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_4 : List (List Nat) := [[w158,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w82],[w0,w1,w2,w15,w82],[w203,w0,w1,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_4 : LevelN true s22_T 7 s22_d_7_4 := levelStep_fast (nl := 143) (nx := s22_x_6) (decHints s22_P 205 [17293969834957598720,7157054370988687368,1330662377713431299,16365643303304161060,17308238777237839361,14925202046959346643,4539740600452652606,2177366372762197512,2165526635523475046,7161680443793606031,8301104861583258422,14784304240965051955,17308915715339517455,891599411039637314,17311079743637121264,1292780611811877149,17436600217757550735,806211674297021711,16203934957440130790,135964642092523063,3708137259738723471,3]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_5 : List (List Nat) := [[w136,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_5 : LevelN true s22_T 7 s22_d_7_5 := levelStep_fast (nl := 143) (nx := s22_x_6) (decHints s22_P 73 [17294025910049435648,17510966989285228712,2766913728769287112,45862837173498433,22832389774777904,7358374087387979360,419334]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7 : List (List Nat) := ((s22_d_7_0 ++ (s22_d_7_1 ++ s22_d_7_2)) ++ (s22_d_7_3 ++ (s22_d_7_4 ++ s22_d_7_5)))
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := (LevelN_append (LevelN_append s22_l_7_0 (LevelN_append s22_l_7_1 s22_l_7_2)) (LevelN_append s22_l_7_3 (LevelN_append s22_l_7_4 s22_l_7_5)))
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 19 = s22_d_7.length := rfl
def s22_d_8 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 19) (nx := s22_x_7) (decHints s22_P 44 [13148182933024774987,14827975457785015739,931239470848788085,14315884878993254199,3424412891]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 6944656592455360608
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [32,64]
def s23_QM : List Nat := [2,4,16,128]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 15 2 4 16 17 255 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,3,2]]
def s23_d_1 : List (List Nat) := [[w229,w5],[w14,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 2 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w229,w1,w2],[w14,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 2) (nx := s23_x_1) (decHints s23_P 2 [16]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 4 [4896]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 2148249801946308048
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,3,[1,2,0],true) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (17361641481138401520,3,[1,3,0],true) := mkSlice (w := 4) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(18374966859414961920,3,[1,2,0],true),(17361641481138401520,3,[1,3,0],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[2]],[4,7,8,11,12],[0,5,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,128,256,2048,4096]
def s24_QM : List Nat := [1,32,512,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 7 7 63 5 6 64 17043521 1073741823 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[2,6,4,1,8,0,3,5,7,10,11,9]]
def s24_d_3 : List (List Nat) := [[w0,w230,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [5]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w0,w5,w1,w2,w3],[w14,w0,w1,w2,w3],[w0,w1,w231,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 7 [24389123]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 3 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 17 [838277840205906688,289]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 8502925840827315712
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[9,10,12,13,14],[1,2,4,8,11,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [512,1024,4096,8192,16384]
def s25_QM : List Nat := [2,4,16,256,2048,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 5 6 64 17043521 1073741823 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2016]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 1535750906632475984
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[4,6,8,10,12],[0,2,5,7,9,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,64,256,1024,4096]
def s26_QM : List Nat := [1,4,32,128,512,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 5 6 64 17043521 1073741823 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2016]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 997566078111977744
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (18374966859414961920,5,[4,1,2,0],true) := mkSlice (w := 8) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (14757395258967641292,5,[2,3,0,4],false) := mkSlice (w := 2) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (17361641481138401520,5,[4,1,3,0],true) := mkSlice (w := 4) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (14757170082422194176,4,[2,3,0],false) := mkSlice (w := 18) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,4,2,3],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (3689348814741910323,5,[0,4,2,3],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (18446462603027742720,6,[0,2,3,1],false) := mkSlice (w := 16) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (5787213827046133840,3,[4,3,1],true) := mkSlice (w := 4) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (1080880403494997760,3,[4,1,0],true) := mkSlice (w := 8) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(1229782938247303441,4,[4,2,3],false),(18374966859414961920,5,[4,1,2,0],true),(71777214294589695,5,[0,1,4,2],false),(14757395258967641292,5,[2,3,0,4],false),(17361641481138401520,5,[4,1,3,0],true),(14757170082422194176,4,[2,3,0],false),(6148914691236517205,6,[1,4,2,3],false),(4919131752989213764,4,[2,3,4],false),(3689348814741910323,5,[0,4,2,3],false),(18446462603027742720,6,[0,2,3,1],false),(1085102592571150095,5,[0,1,4,3],false),(71776119077928960,3,[0,1,2],false),(5787213827046133840,3,[4,3,1],true),(67555025218437360,3,[4,1,0],true),(1080880403494997760,3,[4,1,0],true),(3689292520605548544,4,[0,2,3],false),(6124988953138320640,3,[4,2,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(1,1,3)]),(2,[]),(1,[]),(3,[]),(4,[(2,0,2)]),(5,[(1,0,2)]),(5,[]),(6,[(2,0,1),(0,1,3)]),(7,[]),(8,[]),(6,[]),(9,[]),(10,[(0,1,2)]),(11,[]),(4,[]),(10,[(3,0,3)]),(12,[]),(0,[]),(10,[]),(4,[(1,1,3)]),(13,[]),(6,[(0,2,3)]),(14,[]),(6,[(0,1,2)]),(9,[(1,0,1)]),(6,[(2,1,3)]),(8,[(3,0,3)]),(2,[(3,0,3)]),(15,[]),(9,[(3,0,2)]),(6,[(0,1,3)]),(2,[(0,1,2)]),(9,[(1,1,2)]),(6,[(2,2,3)]),(16,[]),(1,[(2,0,2)]),(9,[(3,0,1)]),(6,[(1,0,2)]),(9,[(2,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[2]],[4,8,12,19,20,22,23,24,26,27],[0,3,5,6,7,9,10,11,13,14,16,17,18,21,25,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,256,4096,524288,1048576,4194304,8388608,16777216,67108864,134217728]
def s27_QM : List Nat := [1,8,32,64,128,512,1024,2048,8192,16384,65536,131072,262144,2097152,33554432,268435456,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 40 40 262143 10 18 262144 (ofL [18014467229220865,281476050456576,4398063288384]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[4,15,11,12,9,2,3,7,19,10,29,18,14,23,21,17],[0,40,42,38,41,6,44,5,45,48,50,16,33,43,46,49],[24,25,1,13,22,26,64,70,71,53,54,47,59,51,69,34],[52,55,58,61,63,65,66,67,72,74,75,77,79,81,57,56],[60,62,68,78,73,39,27,89,97,98,30,76,120,80,93,8],[20,28,90,88,91,94,95,96,101,31,103,112,114,32,87,35],[36,86,92,99,37,107,105,106,108,111,116,117,125,128,83,84],[100,85,129]]
def s27_d_3 : List (List Nat) := [[w232,w0,w77,w233],[w234,w141,w231,w15],[w232,w234,w72,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 3 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w21,w234,w1,w231,w15],[w235,w0,w2,w3,w15],[w0,w236,w2,w3,w15],[w232,w0,w77,w2,w3],[w0,w77,w231,w233,w15],[w141,w0,w231,w233,w15],[w234,w141,w2,w3,w15],[w237,w0,w1,w3,w15],[w232,w72,w0,w1,w233],[w234,w72,w1,w231,w15],[w232,w79,w0,w1,w233],[w232,w234,w0,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 3) (nx := s27_x_3) (decHints s27_P 9 [8906848390157658987,123]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 12 = s27_d_4.length := rfl
def s27_d_5_0 : List (List Nat) := [[w1,w9,w231,w2,w121,w15],[w1,w9,w2,w238,w3,w15],[w0,w1,w9,w231,w233,w15],[w239,w1,w9,w2,w3,w15],[w21,w0,w1,w231,w233,w15],[w21,w234,w1,w2,w3,w15],[w232,w0,w1,w2,w121,w15],[w240,w0,w77,w2,w3,w15],[w0,w77,w2,w78,w3,w15],[w128,w0,w77,w2,w3,w15],[w142,w0,w77,w2,w3,w15],[w0,w77,w231,w2,w3,w15],[w0,w77,w2,w3,w233,w15],[w241,w0,w77,w2,w3,w15],[w240,w141,w0,w2,w3,w15],[w141,w0,w2,w78,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 17 [13598250100240776283,34827834715262666]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w128,w141,w0,w2,w3,w15],[w141,w142,w0,w2,w3,w15],[w141,w0,w231,w2,w3,w15],[w141,w0,w2,w3,w233,w15],[w241,w141,w0,w2,w3,w15],[w240,w0,w1,w78,w3,w15],[w128,w242,w0,w1,w2,w15],[w0,w1,w2,w243,w3,w15],[w244,w0,w1,w2,w3,w15],[w232,w72,w0,w1,w2,w3],[w72,w0,w1,w231,w233,w15],[w245,w0,w1,w2,w3,w15],[w246,w0,w1,w2,w3,w15],[w234,w72,w1,w2,w3,w15],[w0,w19,w1,w231,w233,w15],[w0,w19,w1,w247,w3,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 25 [2093570453845319579,1059698018580873872,9653145320505]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w0,w19,w1,w2,w3,w248],[w0,w19,w1,w2,w249,w3],[w232,w79,w0,w1,w2,w3],[w79,w0,w1,w231,w233,w15],[w0,w1,w2,w250,w3,w15],[w232,w0,w1,w233,w15],[w234,w0,w1,w231,w15],[w234,w0,w1,w247,w3,w15],[w0,w1,w2,w3,w251,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 32 [14651841037064975616,1282342798282660653,5497501017615043596,17575180]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (s27_d_5_0 ++ (s27_d_5_1 ++ s27_d_5_2))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append s27_l_5_0 (LevelN_append s27_l_5_1 s27_l_5_2))
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 41 = s27_d_5.length := rfl
def s27_d_6_0 : List (List Nat) := [[w1,w9,w2,w13,w3,w15],[w0,w1,w9,w231,w2,w3,w15],[w0,w1,w9,w2,w3,w233,w15],[w241,w0,w1,w9,w2,w3,w15],[w21,w0,w1,w231,w2,w3,w15],[w21,w0,w1,w2,w3,w233,w15],[w241,w21,w0,w1,w2,w3,w15],[w0,w1,w231,w2,w121,w15],[w0,w1,w247,w13,w3,w15],[w0,w1,w2,w115,w3,w15],[w136,w0,w1,w2,w13,w3,w15],[w0,w252,w1,w2,w3,w15],[w241,w4,w0,w1,w2,w15],[w136,w4,w0,w1,w2,w15],[w22,w0,w1,w2,w253,w3,w15],[w72,w0,w77,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 41) (nx := s27_x_5) (decHints s27_P 233 [4937153229545030690,13453693688201103748,12830519745375094730,410527383862401286,5006941758562269953,7763557325330944073,6148180684889831748,12328065304145257819,9711369475405128284,2723185954999319425,3946754783494653992,1419673013020856882,12421598847155507560,16511096188914633132,7294535463231169889,14317213842746838033,9562605857099109712,12743298291067880805,2255389685326770686,507981385]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w0,w77,w2,w3,w15],[w72,w141,w0,w2,w3,w15],[w141,w0,w2,w3,w15],[w240,w72,w0,w1,w2,w3,w15],[w72,w0,w1,w2,w78,w3,w15],[w128,w72,w0,w1,w2,w3,w15],[w72,w142,w0,w1,w2,w3,w15],[w72,w0,w1,w231,w2,w3,w15],[w72,w0,w1,w2,w3,w233,w15],[w241,w72,w0,w1,w2,w3,w15],[w1,w254,w2,w3,w15],[w0,w1,w2,w144,w3],[w0,w19,w1,w231,w2,w3,w15],[w0,w19,w1,w2,w3,w233,w15],[w241,w0,w19,w1,w2,w3,w15],[w0,w19,w1,w247,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 41) (nx := s27_x_5) (decHints s27_P 217 [18358311297853833696,1111822271133378465,16209598284629487869,8392902608475683396,810845893496686057,2256569322694983860,5450600309957752749,6348059926846110733,1109028231123193615,6328365752844811030,14780072621336018077,4279464994823147281,10706345580035379180,12876554070521058452,2166759317979012768,8751934942509663716,18288203941912822668,8701287878919183618,8148983154610398650,14826465202462460528,8]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w79,w0,w1,w231,w2,w3,w15],[w79,w0,w1,w2,w3,w233,w15],[w241,w79,w0,w1,w2,w3,w15],[w0,w1,w2,w238,w3,w15],[w232,w0,w1,w2,w3,w15],[w0,w1,w231,w233,w15],[w234,w0,w1,w2,w3,w15],[w0,w1,w247,w3,w233,w15],[w0,w1,w2,w3,w248,w15],[w0,w239,w1,w2,w3,w15],[w0,w1,w2,w249,w3,w15],[w241,w158,w0,w1,w3,w15],[w0,w1,w2,w255,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 41) (nx := s27_x_5) (decHints s27_P 284 [15031327873976979616,1954096637142919695,2238888412487158043,7566208710589793072,6037131329700828723,9606194879790820635,16221503739569419608,1289644792431214834,3337538946381630494,7070953299788042255,7354900782903446822,17370648848407543115,6161432020087936529,17452340380653656152,14830512528676409889,6995891454104121649,2475010116215427782,13287372841955758373,1083407266212883219,1527653849533329849,5851039545892635985,3107067898577104769,2552515183183158315,77868721443]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w0,w168,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 41) (nx := s27_x_5) (decHints s27_P 20 [9302343402705830374,1378165554]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := ((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ s27_d_6_3))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 s27_l_6_3))
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 46 = s27_d_6.length := rfl
def s27_d_7_0 : List (List Nat) := [[w0,w1,w9,w2,w3,w15],[w21,w0,w1,w2,w3,w15],[w0,w1,w2,w13,w3,w15],[w22,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 46) (nx := s27_x_6) (decHints s27_P 236 [3399697315196437474,9430668324731575846,8070556086706376704,8939412694746804272,4918284050959041118,2613006190762148933,10665654232827174946,8621911950055129152,1306446479391094698,76844398994462178,1306684649707189307,6994462826549875487,13169564430844084497,2492746811528261555,9476568147986646402,797568753046793487,1766549326364623028,13819347237124050712,2855666]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w72,w0,w1,w2,w3,w15],[w0,w5,w1,w2,w3,w15],[w0,w1,w2,w23,w3,w15],[w89,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 46) (nx := s27_x_6) (decHints s27_P 266 [18015595810758697522,1886749925238626608,17765975055695578639,5341871407622923730,13591052444989278794,13659621235665809325,9298548120824129828,4813967934630728,10624969629280671120,506383417362944010,12721445715253401624,2931846153856191240,20464708636412736,360817328683867649,229686934679455232,6148053822500773488,8319942916979431014,7368649900810062435,16164836374534687572,8477879335028983633,103]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w14,w0,w1,w2,w3,w15],[w0,w19,w1,w2,w3,w15],[w79,w0,w1,w2,w3,w15],[w0,w1,w231,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 46) (nx := s27_x_6) (decHints s27_P 241 [6917690518948298784,4746917359514570752,1736241015779943441,10890960796170416503,4662363886770718468,1663964833452843787,8102823965941520247,14717043334454472816,135956755491077935,4503819509564418,3315497392813375616,15937729139262240484,14535866851365148943,2240634436269005753,12806483984491317267,6345994471029955025,1253511226503663390,1103681110410483025,33335413904720]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w0,w1,w2,w3,w233,w15],[w241,w0,w1,w2,w3,w15],[w0,w1,w247,w2,w3,w15],[w136,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 46) (nx := s27_x_6) (decHints s27_P 275 [1542009952909622091,13961656614631117074,76844392373362203,1157232797327039549,6202570587430260574,17736883085420654950,6167123364283835936,5558557077806649621,15377089582834928940,7314154402437199061,16237145307200080982,8819566719044520017,16940439704874526887,9359416752451471489,12080749257745334393,3856918038907706423,16362671565551114289,8103772771441402465,3827558724208585056,7373160941313750956,8536387996191288406,5972745028645494327,739]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := ((s27_d_7_0 ++ s27_d_7_1) ++ (s27_d_7_2 ++ s27_d_7_3))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append s27_l_7_0 s27_l_7_1) (LevelN_append s27_l_7_2 s27_l_7_3))
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 16 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 16) (nx := s27_x_7) (decHints s27_P 40 [2869404461600286386,16049091627682247197,3313298355526656248,3732600307016658013,109]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 2238323168904224528
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,256,512,4096]
def s28_QM : List Nat := [1,32,64,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 31 4 5 32 33825 1048575 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 4557103049650083092
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
def s29_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[2,4,8,17,19,21,24,25,27,29],[0,3,5,9,16,23,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,16,256,131072,524288,2097152,16777216,33554432,134217728,536870912]
def s29_QM : List Nat := [1,8,32,512,65536,8388608,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 127 10 7 128 9295997013522923649 (ofL [1152921504606846975,1023]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [126944]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 8602006544481023840
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s30_B s7_B s7_L (by decide +kernel)
def s30_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[5,6,9,10,12],[1,2,4,11])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [32,64,512,1024,4096]
def s30_QM : List Nat := [2,4,16,2048]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 15 5 4 16 69905 1048575 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 4557427680458259540
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,4,[3,4,0,1],true) := mkSlice (w := 4) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s31_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (281470681808895,6,[0,3,1,2],false) := mkSlice (w := 0) s31_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (6148914691236517205,6,[3,1,2,4],false) := mkSlice (w := 0) s31_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (14757395258967641292,4,[3,4,0,2],true) := mkSlice (w := 2) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s31_B s7_B s7_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,4,[3,4,0,1],true),(71777214294589695,6,[0,1,2,4],false),(281470681808895,6,[0,3,1,2],false),(6148914691236517205,6,[3,1,2,4],false),(14757395258967641292,4,[3,4,0,2],true),(12297829382473034410,5,[1,2,3,4],false),(12249977906276641280,4,[1,2,4],false)]
set_option maxRecDepth 16384 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2),(1,1,2)]),(2,[(0,2,3),(1,2,3)]),(3,[]),(3,[(0,1,2)]),(1,[(0,1,2)]),(2,[(0,2,3)]),(4,[]),(1,[]),(2,[]),(3,[(1,1,2)]),(5,[]),(1,[(1,1,2)]),(2,[(1,2,3)]),(6,[]),(2,[(2,2,3)]),(1,[(2,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[],[1]],[2,4,6,10,11,12,13,16,19,21,25],[0,3,5,7,9,14,15,22,23])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,16,64,1024,2048,4096,8192,65536,524288,2097152,33554432]
def s31_QM : List Nat := [1,8,32,128,512,16384,32768,4194304,8388608]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 17 17 511 11 9 512 (ofL [18049651735527937,1075843080]) (ofL [1152921504606846975,549755813887]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,3,8,9,6,7,15,4,2,17,5,1,10,12,13,11],[14,16,18,19,22]]
def s31_d_4 : List (List Nat) := [[w256,w0,w5,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 1 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w0,w5,w23,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 1) (nx := s31_x_4) (decHints s31_P 12 [830947157535820544]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 1 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w0,w5,w1,w2,w3,w15],[w0,w1,w2,w23,w3,w15],[w172,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 1) (nx := s31_x_5) (decHints s31_P 89 [3072111356262642033,1160290728040281155,5887244518997105424,6569344627982532752,73378293179723826,7740333586869067783,439697604710]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 3 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 3) (nx := s31_x_6) (decHints s31_P 27 [10050786496461481953,2458457293829825179,8739]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 4557103324527990100
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (18446462603027742720,5,[1,2,0,3],false) := mkSlice (w := 16) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (57421771435671756,3,[4,2,0],true) := mkSlice (w := 2) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (6148914691236517205,6,[4,1,2,3],false) := mkSlice (w := 0) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (93823560602965,5,[1,2,3],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (23925738098196565,4,[4,1,2],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (71776119077928960,4,[1,2,0],false) := mkSlice (w := 16) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(18446462603027742720,5,[1,2,0,3],false),(67555025218437360,3,[4,1,0],true),(4222189076152335,3,[0,4,1],false),(57421771435671756,3,[4,2,0],true),(6148914691236517205,6,[4,1,2,3],false),(93823560602965,5,[1,2,3],false),(23925738098196565,4,[4,1,2],false),(14355442858917939,3,[0,4,2],false),(217020518514230019,3,[0,4,3],false),(71776119077928960,4,[1,2,0],false),(6148820867675914240,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3)]),(1,[]),(2,[]),(3,[]),(4,[(1,1,2),(0,1,2)]),(5,[(0,0,1),(1,0,1)]),(5,[(2,0,1),(1,3,2)]),(5,[]),(6,[]),(7,[]),(4,[]),(8,[]),(5,[(0,0,1)]),(5,[(1,0,2)]),(4,[(3,1,2),(1,4,3)]),(9,[]),(5,[(0,0,2),(1,0,2)]),(4,[(2,1,2)]),(4,[(0,1,2)]),(4,[(3,1,2)]),(5,[(2,0,1)]),(4,[(1,1,2)]),(5,[(1,0,1)]),(10,[]),(5,[(2,0,2)]),(5,[(1,1,2)]),(5,[(2,0,1),(3,3,2)]),(5,[(2,1,2),(3,3,0)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[],[1]],[2,4,6,8,10,12,17,18,19,20,21,24,25,26,27,28,29],[0,1,3,5,7,9,11,13,14,16,22,23,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,16,64,256,1024,4096,131072,262144,524288,1048576,2097152,16777216,33554432,67108864,134217728,268435456,536870912]
def s32_QM : List Nat := [1,2,8,32,128,512,2048,8192,16384,65536,4194304,8388608,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 28 28 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[8,7,1,2,10,9,3,11,0,23,18,6,17,15,12,4],[13,21,20,31,22,30,53,24,61,28,29,32,5,35,37,77],[39,80,54,57,36,40,43,49,50,92,55,56,58,104,73,33],[41,38,42,44,84,51,45,59,60,62,63,113,67,34,46,64],[68,83,85,89,115,121,48,52,103,105,19,191,65,72,76,86],[111,122,123,131,143,47,91,66,71,74,75,213,79,78,215,81],[82,87,88,90,101,100,106,108,109,110,247,114,116,117,118,124],[126,128,132,138,139,157,160,14,16,164,169,170,168,178,183,181],[199,198,208,211,223,224,221,95,96,97,234,93,235,237,238,107],[120,125,260,129,133,134,140,145,146,137,142,147,148,286,154,248],[156,158,69,127,159,70,152,161,162,190,195,197,202,112,166,173],[25,184,192,201,196,204,205,214,225,228,229,233,236,102,119,262],[130,135,271,272,141,277,144,26,284,150,287,282,288,153,155,283],[27,296,285,151,171,174,175,176,177,180,182,187,163,94,98,99],[217,220,165,219,226,230,231,232,243,239,240,246,249,251,250,252],[253]]
def s32_d_3 : List (List Nat) := [[w0,w5,w257,w15],[w258,w5,w121,w15],[w259,w5,w23,w121],[w0,w5,w260,w15],[w261,w0,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 5 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w0,w5,w1,w262,w15],[w263,w0,w5,w3,w15],[w24,w0,w5,w233,w15],[w89,w0,w5,w264,w15],[w104,w0,w1,w2,w265],[w104,w0,w1,w2,w266],[w267,w1,w2,w121,w15],[w0,w5,w121,w268,w15],[w269,w0,w5,w121,w15],[w28,w5,w2,w121,w15],[w0,w5,w270,w121,w15],[w258,w1,w2,w121,w15],[w271,w1,w2,w121,w15],[w172,w234,w1,w121,w15],[w5,w254,w23,w121,w15],[w259,w5,w1,w2,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 5) (nx := s32_x_3) (decHints s32_P 7 [188755141966059]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w259,w1,w254,w2,w121],[w0,w5,w1,w272,w15],[w256,w0,w1,w121,w15],[w256,w0,w5,w121,w15],[w256,w0,w23,w121,w15],[w0,w5,w121,w273,w15],[w274,w0,w5,w121,w15],[w110,w0,w5,w264,w15],[w0,w5,w275,w121,w15],[w172,w0,w1,w272,w15],[w276,w148,w1,w2,w121],[w277,w110,w1,w2,w121],[w259,w0,w5,w23,w3],[w0,w5,w3,w278,w15],[w0,w279,w5,w3,w15],[w0,w5,w280,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 5) (nx := s32_x_3) (decHints s32_P 7 [220695731829643]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_2 : List (List Nat) := [[w258,w0,w5,w3,w15],[w0,w5,w268,w15,w82],[w281,w0,w23,w3,w15],[w0,w28,w5,w233,w15],[w206,w1,w2,w282,w15],[w283,w0,w1,w284,w15],[w0,w1,w285,w233,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_2 : LevelN true s32_T 4 s32_d_4_2 := levelStep_fast (nl := 5) (nx := s32_x_3) (decHints s32_P 2 [1019]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ (s32_d_4_1 ++ s32_d_4_2))
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 (LevelN_append s32_l_4_1 s32_l_4_2))
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 39 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w104,w0,w5,w1,w2,w3],[w210,w0,w5,w2,w3,w15],[w0,w5,w202,w3,w15],[w0,w5,w9,w3,w233,w15],[w89,w0,w5,w13,w3,w15],[w0,w5,w1,w3,w264,w15],[w24,w0,w5,w2,w3,w15],[w104,w0,w5,w9,w2,w3],[w0,w1,w9,w2,w265,w15],[w104,w172,w0,w1,w2,w3],[w104,w0,w1,w42,w2,w3],[w0,w1,w9,w2,w266,w15],[w104,w43,w0,w1,w2,w3],[w0,w1,w2,w266,w15],[w0,w1,w2,w286,w15],[w89,w0,w1,w2,w264,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 42 [13020401625698733862,12331572159392198191,7264672385188544694,13124088213535765003,8]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w24,w0,w1,w2,w233,w15],[w0,w287,w9,w2,w3,w15],[w0,w5,w12,w3,w15],[w0,w1,w2,w288,w15],[w172,w0,w1,w3,w289,w15],[w290,w22,w0,w1,w3,w15],[w1,w2,w121,w291],[w1,w254,w2,w3,w121,w15],[w0,w1,w2,w121,w292,w15],[w293,w0,w1,w2,w121,w15],[w0,w1,w2,w3,w294,w15],[w0,w5,w23,w3,w121,w15],[w0,w5,w1,w121,w233,w15],[w89,w0,w5,w2,w121,w15],[w0,w1,w2,w121,w268,w15],[w269,w0,w1,w2,w121,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 60 [2356286623979350707,2163511580651823923,4760097548220310307,4335932292962465812,43982950920402112]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w0,w1,w2,w265,w121,w15],[w295,w0,w1,w2,w121,w15],[w0,w1,w2,w3,w296,w15],[w172,w0,w1,w121,w233,w15],[w89,w14,w0,w2,w121,w15],[w148,w1,w2,w121,w15],[w0,w287,w1,w2,w121,w15],[w290,w0,w1,w2,w121,w15],[w28,w1,w2,w121,w15],[w0,w1,w270,w2,w121,w15],[w0,w297,w1,w2,w121,w15],[w5,w1,w254,w2,w121,w15],[w1,w254,w2,w121,w15],[w172,w0,w5,w2,w121,w15],[w0,w1,w2,w121,w294,w15],[w298,w0,w1,w2,w121,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 51 [4901707516396440386,9684502862742603096,13582083177706447816,11334232307817724672,2160659]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_3 : List (List Nat) := [[w0,w5,w1,w23,w121,w15],[w0,w5,w23,w121,w15],[w0,w5,w1,w121,w264,w15],[w110,w0,w5,w2,w121,w15],[w172,w0,w1,w23,w121,w15],[w0,w1,w2,w121,w273,w15],[w274,w0,w1,w2,w121,w15],[w172,w0,w1,w2,w296,w15],[w0,w1,w2,w121,w296,w15],[w0,w1,w2,w296,w15],[w299,w0,w1,w2,w121,w15],[w172,w0,w1,w2,w300,w15],[w172,w14,w0,w1,w121,w15],[w172,w0,w1,w121,w264,w15],[w110,w14,w0,w2,w121,w15],[w148,w1,w2,w121,w102,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_3 : LevelN true s32_T 5 s32_d_5_3 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 51 [17632088630895301391,4381067018465120161,2890402507738952176,17049795906739674588,6704649347463121836,2086339590]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_4 : List (List Nat) := [[w110,w0,w1,w2,w102,w15],[w110,w0,w1,w2,w264,w15],[w0,w301,w1,w2,w121,w15],[w302,w0,w1,w2,w121,w15],[w276,w0,w1,w2,w121,w102],[w110,w28,w1,w2,w121,w15],[w0,w1,w275,w2,w121,w15],[w0,w303,w1,w2,w121,w15],[w89,w0,w1,w2,w304,w15],[w0,w1,w2,w7,w291],[w305,w0,w1,w2,w304,w15],[w0,w1,w306,w2,w291],[w4,w0,w5,w23,w15],[w307,w0,w1,w2,w15],[w0,w5,w254,w23,w3,w15],[w259,w0,w5,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_4 : LevelN true s32_T 5 s32_d_5_4 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 61 [18159776008590181364,7277873073780100111,1307824224067588386,2453093227631430449,15834886943131775755,0]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_5 : List (List Nat) := [[w308,w0,w1,w2,w3,w15],[w259,w0,w1,w254,w2,w3],[w0,w206,w5,w2,w3,w15],[w0,w5,w23,w3,w15],[w0,w5,w1,w284,w15],[w0,w1,w2,w265,w15],[w0,w1,w2,w292,w15,w82],[w0,w267,w1,w2,w3,w15],[w0,w5,w23,w3,w15,w16],[w256,w0,w1,w3,w15],[w309,w0,w5,w3,w15],[w256,w0,w5,w3,w15],[w256,w0,w23,w3,w15],[w0,w5,w3,w268,w15],[w269,w0,w5,w3,w15],[w0,w5,w23,w3,w15,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_5 : LevelN true s32_T 5 s32_d_5_5 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 85 [3617317711904909521,1383180350623831395,2473337487540437519,3634916055013967691,1091897759385242935,15790503424151465003,15847355897222477603]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_6 : List (List Nat) := [[w89,w0,w5,w233,w15],[w0,w5,w1,w233,w15,w82],[w0,w28,w5,w2,w3,w15],[w0,w5,w270,w3,w15],[w281,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w278,w15],[w258,w0,w1,w2,w3,w15],[w0,w1,w2,w268,w15,w82],[w0,w206,w1,w2,w265,w15],[w0,w206,w1,w2,w310,w15],[w0,w206,w1,w2,w296,w15],[w311,w0,w1,w2,w3,w15],[w312,w0,w313,w1,w2,w15],[w172,w0,w313,w1,w3,w15],[w0,w1,w2,w265,w15,w146],[w0,w1,w2,w265,w15,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_6 : LevelN true s32_T 5 s32_d_5_6 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 45 [4385131891050677757,10154828961127280594,1081059724532504004,13529935946602119348,4821]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_7 : List (List Nat) := [[w0,w1,w2,w265,w296,w15],[w314,w0,w1,w2,w15],[w172,w0,w1,w284,w15],[w0,w1,w2,w265,w15,w25],[w0,w1,w2,w265,w15,w315],[w0,w271,w1,w2,w3,w15],[w172,w0,w1,w2,w282,w15],[w172,w234,w0,w1,w3,w15],[w172,w0,w1,w233,w15,w82],[w0,w1,w316,w2,w3,w15],[w172,w167,w0,w2,w3,w15],[w317,w0,w1,w2,w15],[w318,w0,w1,w2,w15],[w89,w234,w0,w1,w2,w15],[w0,w28,w1,w2,w233,w15],[w0,w1,w319,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_7 : LevelN true s32_T 5 s32_d_5_7 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 35 [15378584721510501154,418846877409131202,3329251033670966303,8518955]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_8 : List (List Nat) := [[w0,w320,w1,w2,w3,w15],[w290,w0,w1,w2,w15,w82],[w0,w166,w2,w7,w15],[w0,w1,w321,w2,w3,w15],[w89,w0,w1,w322,w15],[w89,w0,w323,w2,w15],[w0,w1,w2,w324,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_8 : LevelN true s32_T 5 s32_d_5_8 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 34 [5995062133828571147,3593967280188339573,14974296293160291]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_5 : List (List Nat) := (((s32_d_5_0 ++ s32_d_5_1) ++ (s32_d_5_2 ++ s32_d_5_3)) ++ ((s32_d_5_4 ++ s32_d_5_5) ++ (s32_d_5_6 ++ (s32_d_5_7 ++ s32_d_5_8))))
set_option maxRecDepth 16384 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append (LevelN_append (LevelN_append s32_l_5_0 s32_l_5_1) (LevelN_append s32_l_5_2 s32_l_5_3)) (LevelN_append (LevelN_append s32_l_5_4 s32_l_5_5) (LevelN_append s32_l_5_6 (LevelN_append s32_l_5_7 s32_l_5_8))))
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 135 = s32_d_5.length := by decide +kernel
def s32_d_6_0 : List (List Nat) := [[w21,w1,w9,w2,w3,w15],[w0,w5,w1,w9,w2,w3,w15],[w0,w5,w1,w13,w3,w15],[w172,w0,w1,w9,w2,w3,w15],[w172,w0,w1,w13,w3,w15],[w0,w113,w1,w2,w13,w3,w15],[w0,w113,w1,w2,w3,w15],[w0,w1,w2,w202,w3,w15],[w43,w0,w1,w9,w2,w3,w15],[w43,w0,w1,w2,w3,w15],[w325,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w102,w15],[w24,w0,w1,w2,w3,w15],[w104,w0,w1,w9,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 287 [1969780674621674212,12264333423241016934,12853588964601375291,17563826671918249514,2469036605774277124,12833870401992018468,2759068463033711393,2712753889932688162,2455934113132266546,12332662943714011989,9376795699500426786,5388475753593807897,2450559785911861787,2427917466672833117,2473068961682561915,1308720171995091488,1508806274326864305,13115100256511460870,4629704924612072965,14627718394694214404,7341308334632739056,3344703846386622817]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w104,w0,w1,w2,w3],[w0,w1,w9,w2,w3,w233,w15],[w89,w0,w1,w2,w13,w3,w15],[w326,w0,w1,w2,w3,w15],[w0,w1,w12,w2,w3,w15],[w173,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w109,w15],[w110,w0,w1,w2,w3,w15],[w21,w0,w5,w2,w3,w15],[w172,w22,w0,w1,w3,w15],[w21,w0,w1,w2,w3,w233,w15],[w4,w1,w2,w121,w15],[w0,w5,w1,w2,w3,w121,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 267 [16987039623925041121,7771161453553148870,2678331105164709923,4193621670296357986,13130828807947879221,3527272018542805574,9660333368715527734,17676701260675423041,5887641867029337505,310806601227567155,6345672274710065156,96845341230366801,2684784513345673040,6172927956199220303,8589284142646107919,8078080571972395537,1460395561173987875,1288084619838472449,13902669968904937502,17924361684185252027,3631259637012]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_2 : List (List Nat) := [[w0,w1,w2,w23,w3,w121,w15],[w172,w0,w1,w2,w3,w121,w15],[w0,w1,w2,w121,w7,w15],[w89,w0,w1,w2,w121,w15],[w0,w5,w1,w2,w121,w15],[w0,w1,w2,w23,w121,w15],[w172,w0,w1,w2,w121,w15],[w0,w1,w2,w121,w102,w15],[w110,w0,w1,w2,w121,w15],[w0,w1,w306,w2,w3,w15],[w305,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : LevelN true s32_T 6 s32_d_6_2 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 307 [15924853630148874178,8238490895824781531,2235387538107794432,2127941057260840176,411239356268870015,12683262798212634753,4899923315916515323,6935816933073754241,5350874293976742912,17820492202081727210,1419672986069364976,213726632018768671,2788972045543862575,17781557471231785394,4823474064989294386,4414004496863135023,2265585310337775306,2457587813718188788,1122793990173563771,410143890163685368,16713386996376334383,13745202646380380031,16497134950497213189,17590788561362243824,3390278140127407348,4611692547025175281,225796051531128896,6563416006578950212,1481188997070912,8071861419879260484,0]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_3 : List (List Nat) := [[w0,w1,w2,w3,w291],[w4,w0,w1,w2,w7,w15],[w89,w4,w0,w1,w2,w15],[w4,w0,w1,w306,w2,w15],[w4,w305,w0,w1,w2,w15],[w4,w0,w1,w2,w291],[w4,w0,w5,w1,w2,w15],[w4,w0,w1,w2,w23,w15],[w172,w4,w0,w1,w2,w15],[w0,w5,w1,w254,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_3 : LevelN true s32_T 6 s32_d_6_3 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 267 [17294704608850741473,7019309449609362,5796220682397430320,14359639048254896,18018818389517091,733810762201510435,12692815352592085760,3688448370799595765,17295229965483512610,1378717229670989864,1081105872168419670,2467094086065008141,16357929482246837843,4256801270198913604,2450528509675517203,2464368590852932162,4612299610910726945,1954887354991985179,15128527053155054306,1230607899357860]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_4 : List (List Nat) := [[w0,w1,w254,w2,w3,w15],[w172,w0,w5,w2,w3,w15],[w172,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w292,w15],[w293,w0,w1,w2,w3,w15],[w0,w5,w1,w2,w3,w15,w16],[w0,w5,w1,w23,w3,w15],[w0,w5,w23,w3,w15],[w0,w5,w1,w3,w233,w15],[w89,w0,w5,w2,w3,w15],[w0,w5,w1,w2,w3,w15,w25],[w0,w5,w1,w2,w3,w15,w82],[w309,w0,w1,w2,w3,w15],[w172,w0,w1,w23,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_4 : LevelN true s32_T 6 s32_d_6_4 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 302 [11797920430791189333,12737015101039788613,3327906394383036691,2539800608030008370,154024131622220755,1954887762475749154,8954212630349885979,3675785238476444468,2541033992740745279,17378886542561907171,7287478541633348883,3843354247918989887,3744508560436149039,5412283509722369987,3548605838156953372,8222506527149204252,5562180333253107506,6070629226492473907,383918012432097523,3513743619485139715,3694063507713766284,17743962842115339899,2613042307707395953,2478695587370102850,5905669862305786731,9610997688050722]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_5 : List (List Nat) := [[w0,w1,w2,w3,w268,w15],[w269,w0,w1,w2,w3,w15],[w0,w1,w2,w23,w3,w15,w82],[w172,w0,w206,w1,w2,w3,w15],[w0,w206,w1,w2,w3,w15],[w0,w5,w1,w2,w3,w15],[w0,w1,w2,w23,w3,w15],[w172,w0,w1,w2,w265,w15],[w0,w1,w2,w3,w265,w15],[w0,w1,w2,w265,w15],[w295,w0,w1,w2,w3,w15],[w172,w0,w1,w2,w310,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_5 : LevelN true s32_T 6 s32_d_6_5 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 290 [3648183246971355677,4720355708789470050,9372589104915678322,17447616921770208465,2461260112193873777,1088501762433737460,1980206264513536550,1147755931369747525,16353001324386674935,3617414857513126031,3827836564999779075,2674915144071652414,4549060104422564659,4548668811650403111,2172179942139366184,2689268161185975261,10660550291212075778,2356802746002706610,13370941789300978290,6136875162826396128,2819448951145045842,2536701277735401714,17308228031819550494,2500061782026158741,154057190552317071]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_6 : List (List Nat) := [[w0,w1,w327,w2,w15],[w172,w0,w1,w2,w3,w15,w146],[w172,w14,w0,w1,w3,w15],[w172,w0,w1,w2,w3,w15,w25],[w172,w0,w1,w3,w233,w15],[w89,w14,w0,w2,w3,w15],[w172,w0,w1,w2,w3,w15,w82],[w89,w0,w1,w2,w3,w15],[w0,w1,w2,w328,w3,w15],[w329,w0,w1,w2,w3,w15],[w0,w330,w1,w2,w7,w15],[w0,w330,w1,w2,w233,w15],[w148,w0,w1,w2,w3,w15],[w89,w0,w1,w2,w7,w15],[w0,w1,w2,w3,w7,w233,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_6 : LevelN true s32_T 6 s32_d_6_6 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 268 [6775197604481363936,4568077337366569763,17723179827792794418,2320263555709349717,5910677848137539586,3708206462366004515,17524421974618551094,1656919344915423379,1540518260431142916,1130328023380736,1540545542318317619,1360175263731695620,6188069054837686614,7277873084507312240,13803304365637951522,2540034609361593090,22896316120318002,1869081849054106096,6221230331115429979,3612862313512960101]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_7 : List (List Nat) := [[w89,w0,w1,w2,w3,w233,w15],[w89,w0,w1,w2,w233,w15],[w0,w287,w1,w2,w3,w15],[w290,w0,w1,w2,w3,w15],[w0,w1,w2,w7,w15,w82],[w203,w0,w1,w2,w7,w15],[w0,w28,w1,w2,w3,w15],[w0,w1,w270,w2,w3,w15],[w0,w297,w1,w2,w3,w15],[w0,w1,w2,w3,w7,w15],[w89,w331,w0,w1,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_7 : LevelN true s32_T 6 s32_d_6_7 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 298 [8317867255873545010,12877039513942516480,7364322446132509634,4332282329484443651,16362563721860481827,2464313430298160961,14709081907723825696,11813472140276211983,11490360184996738482,17879056695916449796,16146831079961180067,2306740235134857298,14627780581505958162,4899923279985263616,8000193109755846934,8013367356442289155,2306443343207473960,3057702902766772482,1162492693734105139,154704937326162216,2554069097951281216,2805831997935276067,12967839149685158368,0]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_8 : List (List Nat) := [[w89,w332,w0,w1,w2,w15],[w0,w1,w323,w2,w3,w15],[w0,w1,w322,w3,w15],[w0,w333,w1,w2,w3,w15],[w0,w333,w2,w3,w15],[w0,w95,w1,w2,w3,w15],[w334,w0,w1,w2,w3,w15],[w0,w1,w335,w2,w3,w15],[w0,w18,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_8 : LevelN true s32_T 6 s32_d_6_8 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 242 [5764702300581621509,289389275215039599,5820603802867344174,6201462313348904534,16155013304794920705,477133098091328497,16158985832470946595,3612754832940802614,3612734616132538848,16150791437981995488,1378756473778355009,13065541974852194353,2450559703770969171,2460692160146647056,7197712875784543080,8881522947093766680,2392391596746570580,1333347333356998674,360931]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_9 : List (List Nat) := [[w0,w166,w1,w2,w3,w15],[w283,w0,w1,w2,w3,w15],[w0,w1,w336,w2,w3,w15],[w0,w337,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_9 : LevelN true s32_T 6 s32_d_6_9 := levelStep_fast (nl := 135) (nx := s32_x_5) (decHints s32_P 121 [3612825443198653588,17678160157400437072,5936380463715734886,17449638828657676322,3687889560097923705,1540530144859608576,1153010780389377028,33038146919814673]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_6 : List (List Nat) := (((s32_d_6_0 ++ s32_d_6_1) ++ (s32_d_6_2 ++ (s32_d_6_3 ++ s32_d_6_4))) ++ ((s32_d_6_5 ++ s32_d_6_6) ++ (s32_d_6_7 ++ (s32_d_6_8 ++ s32_d_6_9))))
set_option maxRecDepth 16384 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append (LevelN_append (LevelN_append s32_l_6_0 s32_l_6_1) (LevelN_append s32_l_6_2 (LevelN_append s32_l_6_3 s32_l_6_4))) (LevelN_append (LevelN_append s32_l_6_5 s32_l_6_6) (LevelN_append s32_l_6_7 (LevelN_append s32_l_6_8 s32_l_6_9))))
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 113 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : List (List Nat) := [[w0,w1,w9,w2,w3,w15],[w21,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w121,w15],[w0,w1,w2,w121,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 113) (nx := s32_x_6) (decHints s32_P 175 [4486040764707419108,459584824683339771,4367414531347313633,16213148211647384054,1199078728156386772,6444505747057194078,920336265192404845,9062911846952230416,13902680289560117109,4901125517232955655,4291453953786945,1156510706468769932,17501157408115785758,16232171391587643574,15982505699724459597,17302285501193691099,25250537401]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : List (List Nat) := [[w4,w0,w1,w2,w3,w15],[w4,w0,w1,w2,w15],[w0,w5,w1,w2,w3,w15],[w0,w1,w2,w23,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 113) (nx := s32_x_6) (decHints s32_P 243 [80783335747486724,1244192304131841792,5454033163133251841,5832180140426273614,310482975374565632,12029245379140951568,1233176031732496880,16216052818423970276,13095681166683534389,4227743102940123647,4297031331880907183,143674499455013818,4823689687649678083,6989427548825565497,8139420651437896901,7274330666497744723,12948802150430232371,2504642095141844582,12957537679060709236,1150376339094026678,1724913160892714790,9291540823463896674,17474795595211846114,17014926467414033073,2482]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_2 : List (List Nat) := [[w172,w0,w1,w2,w3,w15],[w0,w330,w1,w2,w3,w15],[w0,w1,w2,w3,w7,w15],[w89,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_2 : LevelN true s32_T 7 s32_d_7_2 := levelStep_fast (nl := 113) (nx := s32_x_6) (decHints s32_P 289 [14213842912737779522,5701606947740108020,661794052214045438,13049102034579563311,948807207210406328,8870819250721397723,6135502677184816325,12622234205781102418,4646356021515811622,17294054498676785152,40552053183873172,6220280497490240272,3315267457437986822,630512396123702534,17825307310428400,625830338355376219,456643536682812031,12632802540616153519,13093476289646964588,17487636770174907058,1627371858835927200,14195350478370502208,1104331243301003110,5791653952522376185,12704918439387924688,19692624515812108,4541412178111009013,12876561775533175794,212871948]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_3 : List (List Nat) := [[w332,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w25],[w20,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_3 : LevelN true s32_T 7 s32_d_7_3 := levelStep_fast (nl := 113) (nx := s32_x_6) (decHints s32_P 195 [986154117313519680,2165860887292288798,3612732417019742465,12623033773351760352,18307132669946962703,16210216412446266369,7111947070677586662,1900406245647421921,4724578057092204062,11048578490127434465,16253778668391780799,1265811792279851071,1230621784083737425,12733079329242804500,16571309369500344562,3167423276414245016,17985292495254065840,20954866051]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_4 : List (List Nat) := [[w203,w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_4 : LevelN true s32_T 7 s32_d_7_4 := levelStep_fast (nl := 113) (nx := s32_x_6) (decHints s32_P 50 [17293985228108521793,16238836765479141557,7057144061460734209,16212960166069276672,69892]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : List (List Nat) := ((s32_d_7_0 ++ s32_d_7_1) ++ (s32_d_7_2 ++ (s32_d_7_3 ++ s32_d_7_4)))
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append (LevelN_append s32_l_7_0 s32_l_7_1) (LevelN_append s32_l_7_2 (LevelN_append s32_l_7_3 s32_l_7_4)))
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 17 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 17) (nx := s32_x_7) (decHints s32_P 42 [12340724222295494324,3179806599553270923,15407250128808754076,2076671440093740055,1629121]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 3834027850453038084
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s33_B s0_B s0_L (by decide +kernel)
def s33_Z : List SliceD := [(6124988953138320640,4,[1,2,4],false),(71776119077928960,3,[2,1,0],true)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,1,2)]),(0,[(3,1,2),(1,3,0)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(0,[(3,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,10,12,13,16,20,21,24,26,29],[0,3,4,5,6,8,9,11,15,17,23,25,27,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,1024,4096,8192,65536,1048576,2097152,16777216,67108864,536870912]
def s33_QM : List Nat := [1,8,16,32,64,256,512,2048,32768,131072,8388608,33554432,134217728,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 7 7 16383 10 14 16384 (ofL [72061992352890881,4503874522055680,64]) (ofL [1152921504606846975,1152921504606846975,1048575]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,4,7,8,9,10,11,12,14,17,20,5,13,15,16],[18,19,22,23,25,2,3,21,24,26,27,28,29,30,6,31],[32]]
def s33_d_3 : List (List Nat) := [[w14,w13,w3,w25],[w1,w2,w13,w338],[w1,w2,w13,w339],[w0,w1,w2,w340],[w341,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 5 = s33_d_3.length := rfl
def s33_d_4_0 : List (List Nat) := [[w1,w13,w23,w3,w15],[w14,w1,w13,w3,w15],[w331,w1,w2,w13,w15],[w1,w2,w13,w3,w25],[w79,w1,w2,w13,w3],[w1,w231,w2,w13,w15],[w1,w2,w342,w13,w15],[w203,w1,w2,w13,w15],[w1,w254,w2,w3,w15],[w17,w0,w1,w2,w3],[w0,w5,w2,w3,w25],[w0,w1,w2,w147,w3],[w313,w1,w2,w3,w15],[w14,w0,w2,w3,w25],[w0,w230,w1,w2,w15],[w331,w79,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_0 : LevelN true s33_T 4 s33_d_4_0 := levelStep_fast (nl := 5) (nx := s33_x_3) (decHints s33_P 6 [3489843]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_1 : List (List Nat) := [[w203,w79,w0,w1,w2],[w79,w0,w99,w1,w2],[w79,w0,w1,w231,w2],[w0,w1,w2,w328,w15],[w0,w1,w2,w338],[w1,w2,w255,w3,w15],[w0,w163,w2,w3,w15],[w0,w164,w2,w3,w15],[w0,w1,w336,w2,w15],[w0,w1,w343,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_1 : LevelN true s33_T 4 s33_d_4_1 := levelStep_fast (nl := 5) (nx := s33_x_3) (decHints s33_P 8 [119036097558]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4 : List (List Nat) := (s33_d_4_0 ++ s33_d_4_1)
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := (LevelN_append s33_l_4_0 s33_l_4_1)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 26 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w1,w2,w13,w3,w15],[w0,w5,w1,w2,w3,w15],[w0,w1,w2,w23,w3,w15],[w172,w0,w1,w2,w3,w15],[w14,w0,w1,w2,w3,w15],[w331,w0,w1,w2,w15],[w0,w19,w1,w2,w3,w15],[w0,w1,w2,w3,w25],[w79,w0,w1,w2,w3,w15],[w79,w0,w1,w2,w3],[w0,w1,w231,w2,w15],[w0,w1,w247,w2,w3,w15],[w158,w0,w1,w2,w3,w15],[w203,w0,w1,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 26) (nx := s33_x_4) (decHints s33_P 110 [13330702210384154691,6562026216422969347,5844741030166925419,12734509705650535184,1779503499054223889,576788096224844577,869752253502394859,13912960382596661504,2333118469]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 14 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 14) (nx := s33_x_5) (decHints s33_P 30 [13271553283503174624,1563277524735826194,186517169]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def stop_T : Nat := 8606378889907828590
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3435973836,4,[2,3,4,0],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (23925738098196565,5,[5,4,2,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (723401728380766730,5,[3,4,1,5],true) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (47851476196393130,5,[2,4,1,5],true) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (16557098929935,6,[5,0,1,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,6,[0,1,5,2,3],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,8,[5,0,1,4,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (5787213827046133840,4,[5,1,3,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (67555025218437360,6,[5,0,1,4],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (11068046444225730969,8,[0,5,2,4,3],false) := mkEqSlice (src := 0) (dst := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914691236517205,6,[5,2,1,4,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (65535,6,[2,0,1,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1229782938247303441,4,[5,2,4,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,3,4,5,1],true) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3689348814741910323,6,[5,2,0,4,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18446462598732906495,9,[0,1,4,2,3],false) := mkEqSlice (src := 4) (dst := 5) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (16711935,6,[4,2,0,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (252645135,6,[4,0,1,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757395258967641292,6,[2,3,4,5,0],true) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (868082074056920076,5,[3,4,0,5],true) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (71777214294589695,9,[5,4,0,1,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,3,4,5],true) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,0,1,3,4],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (361700864190383365,4,[5,1,4,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4294967295,8,[4,0,1,2,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3472328296227680304,4,[5,0,3,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2863311530,4,[2,3,4,1],true) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,3,4,5],true) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (57421771435671756,5,[2,4,0,5],true) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,1,3,5],false) := mkSlice (w := 20) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17361393124654452495,9,[5,0,1,3,2],false) := mkEqSlice (src := 2) (dst := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (12297735558912431445,7,[5,1,0,2,3],false) := mkEqSlice (src := 0) (dst := 4) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (14757226376558555955,7,[5,0,1,2,3],false) := mkEqSlice (src := 1) (dst := 4) stop_B s33_B s33_L (by decide +kernel)
def stop_Z : List SliceD := [(3435973836,4,[2,3,4,0],true),(23925738098196565,5,[5,4,2,1],false),(723401728380766730,5,[3,4,1,5],true),(47851476196393130,5,[2,4,1,5],true),(16557098929935,6,[5,0,1,3],false),(18446462603027742720,6,[0,1,5,2,3],false),(1085102592571150095,8,[5,0,1,4,3],false),(5787213827046133840,4,[5,1,3,4],false),(67555025218437360,6,[5,0,1,4],false),(11068046444225730969,8,[0,5,2,4,3],false),(6148914691236517205,6,[5,2,1,4,3],false),(65535,6,[2,0,1,3],false),(1229782938247303441,4,[5,2,4,3],false),(12297829382473034410,6,[2,3,4,5,1],true),(3689348814741910323,6,[5,2,0,4,3],false),(18446462598732906495,9,[0,1,4,2,3],false),(16711935,6,[4,2,0,1],false),(252645135,6,[4,0,1,3],false),(14757395258967641292,6,[2,3,4,5,0],true),(868082074056920076,5,[3,4,0,5],true),(71777214294589695,9,[5,4,0,1,2],false),(2459565876494606882,4,[2,3,4,5],true),(17361641481138401520,7,[5,0,1,3,4],false),(361700864190383365,4,[5,1,4,3],false),(4294967295,8,[4,0,1,2,3],false),(3472328296227680304,4,[5,0,3,4],false),(4294901760,5,[0,1,2,3],false),(2863311530,4,[2,3,4,1],true),(4919131752989213764,4,[2,3,4,5],true),(57421771435671756,5,[2,4,0,5],true),(17361376567555522560,5,[0,1,3,5],false),(17361393124654452495,9,[5,0,1,3,2],false),(12297735558912431445,7,[5,1,0,2,3],false),(14757226376558555955,7,[5,0,1,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(3,0,3)]),(2,[]),(3,[(1,1,3)]),(4,[(0,1,2)]),(5,[]),(6,[]),(7,[]),(8,[(0,1,2),(1,1,2)]),(9,[(1,0,3),(2,5,2)]),(10,[]),(11,[]),(0,[]),(12,[]),(13,[]),(14,[(3,0,2)]),(11,[(1,1,2),(0,1,2)]),(13,[(1,2,3)]),(4,[]),(15,[]),(11,[(3,0,1),(0,4,2)]),(9,[(1,1,3),(3,0,1)]),(3,[]),(9,[]),(16,[(1,2,3),(0,2,3)]),(17,[(0,1,2),(1,1,2)]),(18,[(1,2,3)]),(4,[(1,0,2)]),(19,[]),(20,[]),(21,[(1,0,1)]),(22,[]),(11,[(0,1,2)]),(23,[]),(24,[]),(1,[]),(17,[(0,1,2)]),(15,[(0,0,1),(1,5,2)]),(9,[(1,0,3)]),(8,[(0,1,2)]),(25,[]),(8,[(3,0,1)]),(26,[]),(22,[(1,1,2)]),(9,[(3,0,3)]),(9,[(1,0,1)]),(24,[(0,1,2),(1,1,2)]),(18,[]),(14,[]),(11,[(2,1,2)]),(27,[]),(15,[(0,0,1),(1,0,1)]),(28,[]),(9,[(3,0,1)]),(9,[(2,0,1)]),(4,[(0,1,2),(1,1,2)]),(21,[]),(29,[]),(24,[(2,1,2)]),(11,[(3,1,2)]),(11,[(1,1,2)]),(24,[(1,1,2)]),(30,[]),(17,[(2,1,2)]),(9,[(1,1,3)]),(29,[(1,1,3)]),(30,[(1,0,3)]),(22,[(1,0,2)]),(8,[(1,0,2)]),(30,[(1,1,3)]),(6,[(3,0,2),(3,5,1)]),(6,[(3,0,2),(1,5,1)]),(22,[(1,0,1)]),(6,[(0,1,2)]),(20,[(0,2,3),(3,0,2)]),(20,[(0,2,3),(1,5,1)]),(24,[(0,1,2)]),(20,[(0,2,3),(1,0,2)]),(20,[(0,2,3),(1,5,0)]),(20,[(3,0,2),(0,5,3)]),(6,[(3,0,1),(0,5,2)]),(20,[(3,0,2),(1,2,3)]),(20,[(0,2,3),(1,2,3)]),(31,[(0,1,2),(1,1,2)]),(20,[(3,0,2),(1,0,2)]),(20,[(1,0,3),(0,2,3)]),(24,[(3,1,2)]),(20,[(3,0,2),(3,2,3)]),(6,[(3,0,1),(0,1,2)]),(20,[(1,1,4),(0,2,3)]),(20,[(1,1,4),(3,0,2)]),(20,[(1,0,4),(0,2,3)]),(17,[]),(20,[(1,0,1),(3,5,2)]),(20,[(1,0,1),(0,2,3)]),(6,[(0,1,2),(1,0,3)]),(15,[(1,0,1)]),(6,[(3,0,1)]),(20,[(3,0,2)]),(20,[(1,2,3),(2,5,1)]),(20,[(1,2,3),(2,5,0)]),(20,[(1,1,4),(1,2,3)]),(17,[(1,1,2)]),(4,[(1,1,2)]),(20,[(1,0,4),(1,2,3)]),(20,[(1,0,1),(1,2,3)]),(6,[(1,1,2),(1,0,3)]),(20,[(2,2,3),(1,5,1)]),(20,[(2,2,3),(1,5,0)]),(4,[(2,1,2)]),(15,[(2,0,1)]),(20,[(2,2,3),(1,0,3)]),(20,[(1,1,4),(2,2,3)]),(20,[(1,0,4),(2,2,3)]),(20,[(1,0,1),(2,2,3)]),(6,[(2,1,2),(1,0,3)]),(24,[(3,1,3)]),(20,[(1,0,3),(1,2,4)]),(4,[(3,0,1)]),(24,[(1,2,3)]),(20,[(1,2,4),(2,5,1)]),(20,[(1,2,4),(2,5,0)]),(20,[(2,2,4),(1,5,1)]),(20,[(2,2,4),(1,5,0)]),(4,[(1,0,1)]),(24,[(2,2,3)]),(32,[]),(20,[(1,1,3),(3,0,2)]),(20,[(1,1,2),(1,0,3)]),(20,[(1,1,2),(2,5,4)]),(20,[(1,1,2),(2,5,0)]),(20,[(3,1,2),(1,5,0)]),(20,[(1,0,3),(3,1,2)]),(20,[(3,1,3)]),(20,[(3,1,3),(3,0,2)]),(15,[(1,0,2)]),(20,[(1,0,2),(2,5,3)]),(20,[(1,1,4),(1,0,2)]),(6,[(1,0,1),(1,0,3)]),(20,[(1,0,2),(1,0,1)]),(20,[(1,0,2),(2,5,1)]),(20,[(3,0,3),(1,5,2)]),(20,[(3,0,3),(3,5,2)]),(20,[(3,0,2),(1,5,1)]),(6,[(3,0,1),(1,5,3)]),(20,[(0,2,3)]),(31,[(0,1,2)]),(15,[(0,0,1)]),(20,[(1,2,3)]),(31,[(1,1,2)]),(20,[(2,2,3)]),(31,[(2,1,2)]),(20,[(1,2,4)]),(31,[]),(20,[(2,2,4)]),(20,[(3,1,2)]),(20,[(0,1,2)]),(20,[(1,1,2)]),(20,[(1,1,3)]),(20,[(2,1,3)]),(33,[]),(20,[(1,0,2)]),(20,[(1,1,4)]),(20,[(1,0,4)]),(20,[(1,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[0]],[1,2,3,5,6,8,9,10,13,21,22,24,25,26,28,52,53,54,56,57,58,61,62],[0,4,7,11,17,18,19,20,23,27,33,34,35,36,37,38,40,41,42,43,45,48,49,50,55,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,256,512,1024,8192,2097152,4194304,16777216,33554432,67108864,268435456,4503599627370496,9007199254740992,18014398509481984,72057594037927936,144115188075855872,288230376151711744,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,16,128,2048,131072,262144,524288,1048576,8388608,134217728,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,281474976710656,562949953421312,1125899906842624,36028797018963968,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 165 165 134217727 23 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,2097151]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,14,11,2,5,31,34,7,12,6,48,23,22,47,62,52],[32,50,35,29,42,56,13,28,61,18,60,19,58,97,76,17],[98,74,16,41,57,92,36,26,84,81,15,87,33,46,65,1],[3,93,85,49,64,66,71,109,145,141,142,153,166,168,40,73],[90,139,165,167,175,118,178,59,67,78,94,124,143,4,177,43],[148,150,155,169,170,173,176,179,180,181,192,54,77,82,114,157],[161,164,21,172,174,182,183,189,68,79,0,8,171,184,185,186],[196,198,200,201,206,100,105,108,127,252,138,27,246,247,187,193],[195,197,199,202,203,204,208,209,211,212,218,220,223,227,228,229],[233,88,89,91,239,128,130,131,134,162,163,25,37,39,188,191],[194,55,205,216,221,222,224,226,75,111,121,129,132,136,140,144],[152,154,156,159,190,51,207,210,284,214,63,217,69,70,225,230],[215,232,86,313,314,96,102,330,113,120,122,123,135,261,263,24],[45,282,283,219,231,285,312,315,295,310,316,317,99,101,103,104],[107,309,110,112,334,117,235,338,234,237,238,125,126,240,343,243],[244,245,348,248,249,352,251,241,353,255,256,358,133,259,362,262],[137,361,264,260,266,278,257,258,268,9,20]]
def stop_d_3 : List (List Nat) := [[w8,w344,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w8,w346,w3,w15,w345],[w347,w348,w233,w15,w345],[w349,w8,w348,w233,w15],[w350,w349,w347,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 1 [1807]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 4 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w351,w8,w3,w15,w345,w352],[w8,w2,w3,w35,w352,w353],[w350,w351,w8,w3,w15,w345],[w0,w1,w233,w15,w354,w353],[w8,w2,w348,w233,w15,w345],[w8,w348,w233,w15,w345],[w350,w347,w2,w3,w15,w345],[w350,w349,w8,w2,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 11 [17640898040081610511,554037097458]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w350,w347,w3,w233,w15,w345],[w350,w349,w8,w3,w233,w15],[w350,w355,w8,w2,w3,w15],[w8,w102,w233,w15,w345,w353],[w8,w9,w233,w15,w356,w353],[w8,w121,w233,w15,w357,w353],[w8,w0,w233,w15,w358,w353],[w0,w1,w233,w15,w359,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 6 [2187941243749724431]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w0,w1,w233,w15,w360,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 17 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w350,w8,w2,w101,w3,w15,w345],[w351,w0,w1,w3,w15,w345,w361],[w362,w0,w1,w2,w3,w15,w361],[w8,w2,w3,w15,w35,w345,w352],[w350,w8,w2,w3,w15,w35,w345],[w8,w9,w363,w3,w15,w35,w345],[w351,w8,w9,w3,w15,w35,w345],[w351,w8,w9,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 20 [9291789109493842463,17311816040119760695,2163674883]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w8,w9,w2,w3,w35,w345,w353],[w364,w8,w9,w2,w3,w35,w345],[w8,w9,w2,w3,w15,w345,w365],[w362,w8,w9,w2,w3,w15,w345],[w351,w8,w0,w3,w15,w345,w357],[w8,w0,w2,w3,w35,w357,w353],[w350,w8,w2,w3,w15,w361],[w8,w9,w2,w3,w15,w361,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 22 [15600767244625445135,14183199204314258356,1223]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w366,w8,w9,w2,w3,w15,w345],[w191,w0,w1,w3,w15,w345,w361],[w367,w0,w1,w2,w3,w15,w361],[w0,w1,w3,w233,w15,w361,w353],[w241,w0,w1,w3,w15,w361,w353],[w0,w1,w2,w3,w15,w354,w353],[w368,w0,w1,w2,w3,w15,w353],[w0,w1,w2,w3,w15,w361,w369]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 10 [873978390195583768,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w366,w0,w1,w2,w3,w361,w353],[w370,w0,w1,w3,w15,w345,w361],[w8,w9,w2,w3,w15,w345,w371],[w8,w2,w3,w15,w352,w353],[w8,w2,w3,w348,w15,w345],[w372,w8,w2,w3,w15,w345],[w350,w8,w2,w3,w233,w15,w345],[w350,w8,w3,w233,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 72 [8284302310037475279,5497871561104645452,13267469076960857224,12761099881349353969,12804274364182200496,5585299378303435249,4552888061934907213,3696696227133502675,10098708690079]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w350,w241,w8,w3,w15,w345],[w350,w8,w2,w3,w15,w26,w345],[w350,w8,w2,w3,w15,w82,w345],[w8,w2,w3,w102,w15,w345,w353],[w24,w8,w2,w3,w15,w345,w353],[w8,w9,w3,w233,w15,w345,w353],[w241,w8,w9,w3,w15,w345,w353],[w8,w9,w2,w3,w15,w356,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 22 [5556090853819469935,2260046915281322095,122476027710666203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w8,w9,w2,w3,w15,w345,w369],[w191,w8,w0,w3,w15,w345,w357],[w373,w8,w1,w2,w3,w15,w353],[w8,w2,w3,w121,w15,w357,w353],[w66,w8,w2,w3,w15,w357,w353],[w8,w0,w3,w233,w15,w357,w353],[w241,w8,w0,w3,w15,w357,w353],[w8,w0,w2,w3,w15,w358,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 13 [12749778283964462273,873500815132467037]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w374,w8,w1,w2,w3,w15,w353],[w375,w8,w1,w2,w3,w376,w353],[w8,w377,w2,w3,w15,w345,w357],[w0,w1,w3,w233,w15,w378,w353],[w241,w0,w1,w3,w15,w378,w353],[w0,w1,w2,w3,w15,w359,w353],[w379,w0,w1,w2,w3,w15,w353],[w191,w108,w0,w3,w15,w345,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 11 [2291062408078475980,4301]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w0,w1,w3,w233,w15,w380,w345],[w241,w0,w1,w3,w15,w380,w345],[w0,w1,w2,w3,w15,w360,w345],[w381,w0,w1,w2,w3,w15,w345],[w0,w1,w3,w233,w15,w382,w345],[w241,w0,w1,w3,w15,w382,w345],[w0,w1,w3,w233,w15,w383,w345],[w241,w0,w1,w3,w15,w383,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 5 [629959551633374751]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w384,w0,w1,w2,w3,w15,w345],[w385,w0,w1,w3,w233,w15,w345],[w385,w241,w0,w1,w3,w15,w345],[w386,w377,w1,w2,w3,w15,w345],[w375,w387,w0,w1,w2,w3,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 3 [2670383]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 69 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w1,w2,w101,w3,w15,w345,w361],[w8,w9,w2,w101,w3,w15,w345],[w8,w0,w2,w101,w3,w15,w345,w357],[w0,w1,w2,w3,w15,w35,w345,w361],[w8,w9,w2,w3,w15,w35,w345],[w8,w0,w2,w3,w15,w35,w345,w357],[w8,w0,w1,w363,w3,w15,w35,w345],[w351,w8,w0,w1,w3,w15,w35,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 118 [851662786114871,17544670696946479875,8626393535214977136,1133842905416456060,14149044447095756529,8937323093417652320,1085562174148672379,8327704880483107314,8870819661444366195,10446260938645469979,12750569927307594527,2446707461632770591,319]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w351,w8,w0,w1,w3,w15,w345],[w8,w0,w1,w2,w3,w35,w345,w353],[w8,w0,w1,w2,w3,w15,w345,w365],[w362,w8,w0,w1,w2,w3,w15,w345],[w0,w1,w9,w2,w3,w15,w35,w345],[w37,w8,w9,w2,w3,w15,w345],[w8,w9,w2,w3,w15,w345,w361],[w8,w0,w1,w2,w3,w15,w361,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 163 [8290878915852793205,1222483156910502511,8245940847045999031,3527197228247511375,1091272020787402482,1108102869976936971,1203687103229195704,797430737004343819,14411549024745895795,13837240319809193927,8898124109523417863,6480816737875621755,15832325016080353216,797929932426763186,8319124308912813471,15933589364619836283,1652836591641622466,100449922319963]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w366,w8,w0,w1,w2,w3,w15,w345],[w0,w1,w9,w2,w3,w15,w345,w361],[w0,w1,w2,w13,w3,w15,w345,w361],[w0,w1,w2,w3,w15,w73,w345,w361],[w0,w1,w2,w3,w15,w26,w345,w361],[w0,w1,w2,w3,w15,w361,w388],[w0,w1,w2,w3,w15,w345,w361,w389],[w390,w0,w1,w2,w3,w15,w345,w361]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 74 [16282118638659462576,6584457319161727744,17706517371284708125,16967103498121534386,14516715440123698869,14486268815618467739,207084272033115]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w1,w2,w3,w15,w361,w353],[w0,w1,w2,w3,w15,w345,w361,w365],[w366,w0,w1,w2,w3,w15,w345,w361],[w350,w8,w0,w2,w3,w15,w345],[w8,w0,w9,w2,w3,w15,w345,w353],[w8,w103,w9,w2,w3,w15,w345],[w104,w8,w9,w2,w3,w15,w345],[w8,w2,w3,w15,w345,w352]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 205 [16948156177980981350,14245852319529793515,13889201700481320368,14415817595250543616,5489619689528821168,797331410096163675,3546228127650526904,1261495098260790193,343618477098079921,13482564179609305345,1232784650793791758,1358041702303517624,613364464522826171,12807025554338351883,12806983572439241147,13524839352383912891,12805055030157871153,17403231502934417652,12961797546659894029,14419169313025655265,1166236671360692727]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w350,w8,w9,w2,w3,w15,w345],[w350,w8,w2,w3,w15,w345],[w8,w9,w2,w3,w15,w26,w345],[w8,w9,w2,w3,w15,w345,w388],[w8,w9,w2,w3,w15,w345,w353],[w8,w0,w2,w13,w3,w15,w345,w357],[w391,w0,w1,w2,w3,w15,w345],[w8,w0,w2,w3,w15,w73,w345,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 259 [13514090695773696176,10065829876675087288,1995581837522178835,12695378586662284824,18137209060762289024,8138867749512001622,9367418779339834364,3663956206799060220,7202130349488600399,13958712549641631683,8320537185868262791,3544667429781571443,8031918643084490303,8675893863172731702,3256172036162548595,1982572517972710163,3401069803530633079,17328956328393011959,17853614997657600144,17892550294731783409,8981575373392149652,9834884978288586523,12758893320453212104,2164175036472710544,15758570161971976886,41654661084723896]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w191,w8,w0,w1,w3,w15,w345],[w367,w8,w0,w1,w2,w3,w15,w345],[w0,w392,w1,w2,w3,w15,w345],[w8,w0,w1,w2,w3,w15,w376,w353],[w375,w8,w0,w1,w2,w3,w15,w345],[w373,w8,w1,w2,w3,w15,w345],[w8,w0,w2,w3,w15,w26,w345,w357],[w8,w0,w2,w3,w15,w357,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 154 [1977380914697680181,1636956175260217783,13348575954905143057,144417222799446538,10385868869137451138,12682339637025880405,3007482931201137504,12755355249398271004,624742580186326178,9186071691875352832,17446044165162902155,2504269750413188016,14758049466238171983,17705514790904907764,2858113913]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w375,w8,w1,w2,w3,w15,w345,w376],[w393,w0,w1,w2,w3,w15,w345],[w0,w1,w394,w2,w3,w15,w345],[w0,w1,w9,w2,w3,w15,w345,w395],[w0,w1,w9,w2,w3,w15,w345,w371],[w0,w1,w2,w3,w15,w352,w353],[w396,w0,w1,w2,w3,w345],[w350,w0,w1,w2,w3,w15,w26,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 146 [1044573454390361858,13310764259225897739,12032487219471629242,49727387374386058,12361137814014919179,11271307783808650171,13001729461236474059,2291289968001137599,6722779459737666767,6722832919906020189,935583082529749772,4459089480603450124,3745738128899975966,12848692469347705659,104826206]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w1,w2,w3,w15,w26,w345,w378],[w0,w1,w2,w3,w15,w378,w353],[w108,w0,w2,w3,w15,w73,w345,w357],[w191,w108,w0,w1,w3,w15,w345],[w367,w108,w0,w1,w2,w3,w15,w345],[w108,w0,w1,w2,w3,w15,w376,w353],[w375,w108,w0,w1,w2,w3,w15,w345],[w108,w0,w1,w2,w3,w15,w345,w397]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 95 [7435334522729934719,12722535874232692742,9803352088044175038,6902652294941903880,8842555185757901648,1258395093022558123,13162650254832218545,12110251967047752490,151874261134116]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w108,w0,w2,w3,w15,w357,w353],[w398,w21,w1,w2,w3,w15,w26,w345],[w0,w1,w2,w3,w15,w345,w399],[w219,w1,w2,w3,w15,w345,w376],[w0,w1,w2,w3,w15,w345,w400],[w398,w309,w1,w2,w3,w15,w345],[w0,w1,w2,w401,w3,w15,w345],[w0,w1,w2,w402,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 181 [12332652127366306764,14110864795155350187,338241424385164252,10932408980008732160,14617232728940656021,3676733902229343296,4267964216848496568,12902626387089690624,14126816466698605980,8554424032313247808,10397486866023710737,13623117333700938640,7080829307149547708,6221318886564361898,13306882531989063945,28057945128]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w403,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w345,w404],[w398,w191,w0,w1,w3,w15,w345],[w211,w0,w1,w405,w3,w15,w345],[w191,w0,w135,w1,w3,w15,w345],[w0,w1,w2,w3,w15,w345,w406],[w211,w1,w2,w3,w15,w345,w376],[w191,w74,w0,w1,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 228 [13354749598004981942,1662123223884199608,13021601969837455121,4674679013038084516,15769275732363416984,8175497117319315658,7729433390628648811,4904726857124115217,5448312746958993539,12950250586816767037,6679881382006929859,12329636825402565459,12805627897271411739,13093659563876004938,10779215863984365755,13094137540820449205,459931211524751557,5765810069617227912,1993717213473923923,12760590805781046443,46065273521]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w0,w1,w2,w3,w15,w345,w407],[w398,w94,w1,w2,w3,w15,w345],[w191,w0,w1,w3,w15,w345,w357],[w0,w1,w2,w3,w15,w380,w345,w357],[w0,w1,w2,w3,w15,w380,w345],[w0,w1,w2,w3,w15,w382,w345],[w398,w334,w0,w1,w3,w15,w345],[w398,w160,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 177 [6470436908329082912,9515051342807927641,16145761229817257912,3834200443612935777,12365647725348649279,17419130726991506283,7686425522079701970,17729370675728397489,10022190004565602198,12278419726815775599,11272291001703727622,54056976916198805,8410621323767015558,8703689632366774156,5377697659645293751,54659364561172]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w408,w0,w1,w2,w3,w15,w345],[w0,w160,w1,w2,w3,w15,w345,w357],[w0,w1,w2,w3,w15,w345,w409],[w223,w1,w2,w3,w15,w345,w376],[w0,w1,w2,w3,w15,w383,w345],[w385,w0,w1,w2,w3,w15,w345],[w386,w0,w1,w2,w3,w15,w357,w353],[w375,w0,w410,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 164 [10058043336815587510,18163312258569714539,9372195547390914833,432357315796057014,10779286204527719606,4668466687475628213,12297930225475388428,12369981096171633531,6428310533280260192,882921441608829785,6920637372789537204,904022346117256704,5258158653587196945,1566351947221809567,40326016214052]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w387,w0,w1,w2,w3,w15,w376,w353],[w375,w387,w0,w1,w2,w3,w15,w345],[w387,w0,w1,w2,w3,w15,w353],[w375,w0,w1,w2,w3,w376,w353],[w0,w377,w1,w2,w3,w15,w345,w357],[w398,w411,w0,w1,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 69) (nx := stop_x_6) (decHints stop_P 100 [2604289317077829046,7377394677028793217,16342505231304314060,9287509628600765633,5484861865503104552,2726020049916319071,1349787421261125874,13216788061802165536,16684828877075737462,7385052313265]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 102 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w8,w0,w1,w2,w101,w3,w15,w345],[w8,w0,w1,w2,w3,w15,w35,w345],[w0,w1,w2,w3,w15,w35,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 233 [13869689580050984960,846800906609507080,937275421678899450,756880144403663786,13217010437116623728,32043460120238967,554078003207057568,409863781887269694,80489613336019450,12186635837607946160,8319290990023637883,7816960855842617391,17946663194322731131,4252436675246971825,2594143771297515440,4297483369608913920,2597220506675107578,17429974795933597876,4992602217029843926,5579729323863393609,13381810153460089995,4928144920633411001,412084]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w216,w0,w1,w2,w3,w15,w345],[w37,w8,w0,w1,w2,w3,w15,w345],[w8,w0,w1,w2,w3,w15,w345,w361]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 198 [626158679230554848,698163770382352507,16869998125551322624,4259920892139369393,5024251049333257143,3511295545320692510,16550736076847104887,554201148509782017,11538322429825777787,12083257855922146063,16552900680234982314,554149492669677568,12707818967706693755,270224430341267557,4371441757115595822,11581581745079761578,7799244390487522171,10445452604333583483,925531]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w3,w15,w345,w361],[w412,w0,w1,w2,w3,w15,w345],[w8,w0,w1,w9,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 247 [8866392166182724336,16888889482348464,12248213943280730203,16221396841966578634,4326734088049960378,14848333850984778662,13095275018395050235,17995324573616436165,13695265405769860404,4349136802016507319,1120125138597022587,14246499907838664958,5111802956499436979,10018538867688889860,18027629961601776,18296439726153924800,5827505871929931746,16356562966487194480,12682187520062806875,17006067388938652416,16202555281638437360,1157442765324333233,3144043604290310160,3943512401624408762,12806853818450362673,833731349]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w8,w0,w9,w2,w3,w15,w345],[w8,w9,w2,w3,w15,w345],[w8,w0,w1,w2,w13,w3,w15,w345],[w8,w0,w1,w2,w3,w15,w73,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 249 [3097315677090528,4503668347895824,7930839012519968784,10246167654338847003,5722785515672641051,3463532056559724532,17343626605873530800,12839500515388870849,1355958358337725169,3396544345869186367,5827437256116416306,17416034502764347187,9507893561411967778,12756733539832224383,3390841336934439692,1157707876308904715,13281021959313494192,2095775931514974218,217018306574226865,17335745856615329819,1288048185143468067,17487672016753066256,1373950766013459364,4545732920212899695,25]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w79,w8,w0,w1,w2,w3,w15,w345],[w8,w0,w1,w2,w3,w15,w345,w376],[w8,w0,w2,w3,w15,w345,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 239 [8591226522738096683,13092732292113744563,11289603131339998642,13270747297882579930,13448510129795877506,3463268987954182818,14276581302123819056,1157706652254799363,1158234413781225488,797437003087655215,1640173600351891633,14191147762775429873,12446402331894557440,7648724678162766461,5438373211633203772,15327957165477771343,4344666645977151447,17487806430709566268,13247299482962045779,6583079395848083420,6614427944819047484,9032879707550088573,5718264746406018347,14551889839462397374,2730]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w398,w8,w1,w2,w3,w15,w345],[w8,w0,w1,w2,w3,w15,w26,w345],[w8,w0,w1,w2,w3,w15,w345,w388]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 229 [795729784931223040,58548098376845280,5437927183081669294,18179724698733792108,7803397833390512971,6878790442867025607,8583398400919494518,17831430538113939763,6156543983897309776,14641892053738811472,9867669390100756303,18252855813751141879,8558940689368741680,2447525788668622327,17841420408770993271,4556646833860429701,8576266936735131508,4357337331254735788,11800489920079921415,8312298403471502247,4307541003339263095,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w8,w0,w1,w2,w3,w15,w345,w353],[w134,w0,w1,w9,w2,w3,w15,w345],[w76,w0,w1,w9,w2,w3,w15,w345],[w398,w0,w1,w9,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 247 [12948903068545391773,5273476428161152734,13560157960371592004,289436604865865141,15697366706539143771,13371006651617767673,16861213057408370101,17490340093565488987,8319262376989757424,7952069349240848143,3472550126352904192,761102839751377328,1153204083894369712,4693238014308069376,11532311284153299234,1062879211808665360,4523257072480001,1304831934090903568,49539809353077284,7712045132936704266,941271976175666864,6641737615514009616,14329071007730880193,62]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w1,w103,w9,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w46,w345],[w104,w0,w1,w9,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 176 [16216055639482757809,2287749526139748273,15785658732160687668,4448922837101575163,2458879504632492337,6909080359652227858,3103512868321697328,16443543509421035441,2176669192375834897,18094083076673704420,1252315437014424475,12685408744709167537,17058258714528718783,5704686044953172753,1995430228656864789,1953350556032414139,2179]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w104,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w345,w352],[w350,w0,w1,w9,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 229 [4662391114019418372,17621258528881197632,5310979885168346138,1995430197148235332,3574485574654968251,3333433050535246651,3725519209987046187,16499838504201859503,1289326160055484337,3106974050012099249,1291899442453775032,10457036513688629532,1953431190074642833,12793337964224502779,1207262512982900145,15787543402276524300,15842256928908184321,13515224122455614305,1166183909684220411,1995430251051807105,1963039136765948347,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w350,w0,w1,w2,w3,w15,w345],[w0,w1,w9,w2,w3,w15,w26,w345],[w0,w1,w9,w2,w3,w15,w345,w388],[w0,w1,w9,w2,w3,w15,w345,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 301 [13176245740454483675,3871785694878793917,13304754501530991545,1228633100934762424,9323566278938590129,13482564734283616303,3539179623277076401,13526838058325589176,18032185230478917055,13813391023774364579,6835332955598991853,11777195608173247667,2534105269455394984,3554806106845557316,4589699367640101665,10318638444936424699,12960017172869658875,9957952461163688956,12908243366870079882,5885151326840403491,15851319671773025589,12676579613555405787,5709926129645780916,11367360173514414580,15838206733409377100,7920489498209396987,13026138839942691647,4693590180867339517,15831273363710692273,13492779209906086111,18148340998474039229,16457435]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w1,w2,w3,w15,w106,w345],[w0,w1,w2,w3,w15,w345,w378],[w108,w0,w1,w2,w13,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 255 [770180423304806576,2594112968858009771,12334140150822668976,3117125644936471595,13091715881273863083,4747837758478298691,16840559108418734894,453091443337330689,770303555733031691,126112543466500267,12360892788246315136,13297066512103475896,14635720779912824962,18210230600483470399,12364775446239103894,9860556889989356213,13455699792689110044,2054145483626790792,1432223900754424008,770303570201317465,72064949891543099,13455832144340386048,2076470666033367740,298942749]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w108,w0,w1,w2,w3,w15,w73,w345],[w108,w72,w0,w1,w2,w3,w15,w345],[w108,w0,w1,w2,w3,w15,w345,w376],[w108,w0,w19,w1,w2,w3,w15,w345],[w76,w21,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 302 [4659829991283888128,1152957423530479648,9273205937253912576,1374102644623847775,4103201480265284463,12695700194844799233,12687214851827739402,121908433653903744,72075254951939344,1364594104470448923,770357474744086544,1157425362206989410,800546354984128512,3536224798945358097,17373992138456109339,18098657359016099877,12334140208528964395,792827197624820802,1993346662476456634,3106510295788267656,17369462140826168202,1946402805450277113,399176659697872,12835613303219761457,77089032261141012,795]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w108,w0,w2,w3,w15,w345,w357],[w398,w21,w0,w1,w2,w3,w15,w345],[w398,w21,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 256 [9419326461082086187,9419393118973405227,5433061371319706056,12958191413074021323,3134999882734704116,8055755744340351019,13295391480828193982,9349974810352350162,6853509341073553451,12810537003894211012,3472451281808634114,76678870139078320,2720538509157018624,281501127549259,76562297488736513,822751562469945553,60429367016599728,300626348108557,12775341374319964465,4594994773469389092,5475334793938684685,950489127843548011,12932354340035293965,17777590990093279446,112988096]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w108,w0,w1,w2,w3,w15,w26,w345],[w108,w0,w1,w2,w3,w15,w345,w388],[w108,w0,w1,w2,w3,w15,w345,w353],[w398,w0,w1,w2,w13,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 272 [5834284638248973175,13218153234221245506,1157648526058549038,14131729075792293835,14805332499861552311,12931959712471043379,8336880331122103709,361791032752086114,18208335922493631607,8988260761975135448,8997505372281930627,16995350635617712119,2799500844048530235,7044133870754423364,15144110487063167494,1161021568910031321,14150060217575091984,17420819679565881793,17415915842586228493,14450025361627355954,650091405678480593,482002836600065521,1165309427240145003,14035187086143459328,7116077304389573397]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w219,w0,w1,w2,w3,w15,w345],[w114,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w13,w3,w15,w345,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 255 [1417273450468320,4611838850672659209,27022258927050752,4264354362015539211,3151145693228888800,3151159897680980923,4290925867903036347,4304451187157793595,16501955501941305887,11253241515789563281,3118817176030720696,1237197058773845634,12775327519668588824,12878090681117775891,3136898855999343042,13179163215755812344,4289709004261929905,14649025739350145229,9982703361126830094,13454146256390532043,6438401240621953254,3006630204177977149,9636292241650272966,14684861094962105525,4308603351900682927,43947]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w398,w0,w1,w2,w23,w3,w15,w345],[w116,w0,w1,w2,w3,w15,w345],[w413,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 248 [6156544477372123784,13226079005179342928,8142797318097464179,8269391989490810287,2722645173442387500,10449590769889454519,6438533670562432145,12989763362249855061,1285289827010631000,4689392564361384221,16785392883723246353,12818685565956374159,3179050858937880158,13166868787601642182,10738082987770032594,7779671348278430491,14318134290117431179,1275052034208126288,3175436944601575707,17419764990099973393,13459788938771905440,4268182062720884310,12949738653009492495,996909299]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w0,w206,w1,w2,w3,w15,w345],[w220,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 161 [10428613918567263755,12795541921853345291,1445956852622496024,13411251430142055954,7758781641840577452,12804775741403509221,7726756076782203318,795176704823824864,626000876631265280,4414564988879872,6775883206585101830,11869865346574557669,16558422785833351755,13314813991197063365,16052894935]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w1,w2,w3,w15,w119,w345],[w0,w1,w2,w3,w15,w345,w414],[w6,w0,w1,w2,w3,w15,w345,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 247 [288283360215707696,16514752767162880064,5345289864046246081,6076818132337109806,10029030272555895118,538483928642628,217024120670675684,13514110352426245,11496597304442763523,140653582403504624,5989315482726112940,4290898644851811637,10032551893198184251,14101820194694935347,301955867768763322,5461542160363637504,12421573851934407983,5417971330543453771,5405710439561749683,18211638865809878091,5412012516091148752,5421185700856672075,78843707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w398,w172,w0,w1,w2,w3,w15,w345],[w0,w1,w155,w2,w3,w15,w345],[w222,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 184 [12066646464398848080,13226079004279809835,14351894495601355635,13790718815924438466,861093118252709488,16192459554649458476,11665172823023967766,10471240293404490267,2318835599270811825,16299426122161858082,5805315841729626159,626000876631265280,6917564624514580992,5451503858119385824,16968295349289198778,50210795]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w134,w0,w1,w2,w3,w73,w345],[w76,w0,w1,w2,w3,w73,w345],[w398,w0,w1,w2,w3,w15,w73,w345],[w211,w0,w1,w2,w3,w15,w25,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 197 [2162294061065510624,16293483294001639907,16221442357968614193,144394503470472737,2167562606061151006,4472975184263558322,1234720338443576114,7711010314252910594,72621377248691888,5409310373564252672,10804472786288034587,11837186466330820956,15273036490769414690,9810170062815568962,5448030654835215260,17598883424262964267,5315452297537864747,77284788]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w211,w0,w1,w2,w3,w15,w345],[w74,w0,w1,w2,w3,w15,w73,w345],[w74,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 265 [22676375055938528,2445315924340880,827790622588932,16159725233689899014,13525074377103657970,12877395196869000114,4879504835159569083,6582930440057215860,153199028259748731,300247740576817937,4688574568897125042,11186407886084485601,6625130526140480427,1189402304321360155,6364634318794568210,10028156865947941011,7780082854477739048,1374461557340537528,1491115069068849483,13302554865221974915,12936519022807621186,4265951472908974531,5224661314814876547,1179]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w1,w2,w3,w15,w73,w345,w357],[w398,w0,w1,w2,w3,w15,w25,w345],[w0,w1,w415,w3,w15,w73,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 202 [72658250081106511,11207921607401775649,13429635073224417835,5736408321368046012,11959794467461086002,4477900355307986715,12790675909377745446,9845478679808912265,5463979864236471482,4630943984722521407,2644934919250556592,5413695410886691586,3230203805352374754,13099774271906327627,13697173132586251716,4736293373540011540,13167596091658334494,1289211690477861561,12889613372166649107,1289177481172596401,4726002075]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w191,w0,w1,w3,w15,w73,w345],[w191,w0,w1,w3,w15,w345],[w0,w1,w2,w3,w15,w345,w416]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 159 [10462176683466043873,12329637031574376931,13096236942416274459,3319629143942543798,2180095625051990811,574179341291821489,1950535512921405669,17415866098939862705,17996019411100663559,17996019411235749668,3017774265368517383,6782907786300875694,3725377052741800113,1520269546753483315,2427874579674390053,1188158]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w367,w0,w1,w2,w3,w15,w345],[w76,w0,w1,w138,w2,w3,w15,w345],[w0,w160,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 207 [13167007305983640162,6031845557833742770,13501681299706583955,4548959018074646710,1274829938260938521,17416329309402043874,13111020157079871413,5430778543753377267,8865248159013577904,4899994326677434432,5457038640950778699,827320006863889426,16190972767674949998,12795097427103910658,1445954653599240472,2176960390252008978,16139769963301544378,3765540469434199792,18094086696957442862,5223675]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w76,w0,w139,w1,w2,w3,w15,w345],[w223,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w345,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 231 [12817327002880356352,698128839396571907,13525285154040187919,4799512437632318388,3164427544802484,8865529999005880352,6926536274141032448,5179318656043117552,13424007419961012960,13022804443266698148,15536139173727468407,11203684405732473724,12738696008365094043,2315421612981100291,2359994008454832130,14265063992903533046,12878529785905003615,143093997243177897,11192493575896284255,14265636402432725945,7071325289361148827,34]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w417,w0,w1,w2,w3,w15,w345],[w76,w0,w1,w2,w3,w15,w345,w376],[w76,w0,w1,w2,w3,w15,w345,w357],[w398,w20,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 244 [1417313437922272,144268020306447113,15255789479138353184,8562384916117856742,12701872716211302370,7350452660560134922,144116290842656770,1383085233346314752,11682341703050664753,1101988802970433611,5421572092686283965,9235621353561137762,12847445332685272240,17447590499161539108,17632913841525456663,7711293625668592151,2613970813642203035,18209095341547662242,12330330006319095580,13988191102250883842,5430386593955497842,2498128007051747938,14705262470322]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w97,w1,w2,w3,w15,w345],[w225,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 143 [1972034651293618722,10451467911947197985,12761812766840410449,3325381323771743016,3882713842918825526,810085188631736755,10018538867688255488,2305878195917817776,13105487011886669920,12682171745214902284,9089033374314706812,13478357865314251]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w398,w0,w1,w2,w3,w15,w376],[w386,w0,w1,w2,w3,w15,w345,w357],[w386,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 213 [10837349560288675430,15861174750079357664,4450455699926069790,1359203225628258867,3126564992079499806,13386031476898052710,5434222293248844756,14175575398385234219,13093284081205163187,8988263198708052658,4336115155868301099,4468331433880660827,12722669293335676422,1125937219402504,16143997701560468994,13221636121113266102,13525072410204879794,14662450118796686770,13203557639796406139,16551788309441394613,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w387,w0,w1,w2,w3,w15,w345,w376],[w387,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w26,w345,w376]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 252 [2175538988737521168,14279149370914614236,1788458651784754689,1923531592172691841,17415720694803798846,581462220539239465,3535610149044904385,2878566214728700601,3118816076519092920,1237130248454899330,12775327519233716504,12910556869071817492,9419326460124670850,12909564704787537032,1982459308013206716,2055924138774737535,12691768887193224095,12835877006096794105,18208953857939782074,13674500298451854172,3629042808964382153,11196553693844128226,228649288770608819]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w1,w2,w3,w15,w376,w353],[w375,w0,w1,w2,w3,w15,w345,w376],[w375,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 246 [2158574899815840591,5503667896637669300,2459007617115407887,6989375161882636832,17640405455097422366,6988143234000330537,17002198974127472447,5503669098576038988,877680824876844559,874373873705992738,2316651346157117964,15861179507099688875,43670824306907931,3323974683525693990,1967212226119671329,1950369979539993139,149148825828183842,4912094860823127586,9171779190303003812,2315455086203716675,1274854256682321142,3725518533629714715,16303560732588605211,2603708646063553330,11412590]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w398,w0,w1,w418,w2,w3,w15,w345],[w0,w419,w1,w2,w3,w15,w345],[w398,w0,w420,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 203 [482002852618089952,16202561334779752555,18086692156539430577,14371775575478874112,7105390647182800322,1278351641396604337,821356124412961213,11228904446213795870,1230072800691165361,3728243660045029908,2223647544223657405,15257612717950627261,15789318871646453051,16171018890068885598,482002836602422961,60429572996771947,3170651785525226270,13020571088577113207,556113974858790438]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w421,w0,w1,w2,w3,w15,w345],[w398,w0,w1,w2,w422,w3,w15,w345],[w398,w0,w1,w2,w3,w15,w423,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 211 [362827842061361632,39125089686063360,432346321754521664,12153139516801944110,2950965869983344808,9362939765575854327,7710171478889135613,482046514202281648,6919411599501865067,13221361998113734752,6668834627654545412,481885584279903090,16171026241783509099,16171020669952991267,13483777430477211169,3181531389070371691,1295294428239834219,2747758799787308482,98]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w0,w1,w2,w3,w15,w423,w345],[w398,w0,w1,w2,w3,w15,w26,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 173 [482002836602422960,2477648444154577003,5184241416863359584,4747390019667180347,4268084176070848074,10674133796260017279,2469065872553301140,2171050892491787074,14659821716697391104,5834220866574561527,361791032681185906,1184484398777756535,13220896295652226832,17710225364013165684,107915921599568]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ stop_d_8_15)))) ++ ((((stop_d_8_16 ++ stop_d_8_17) ++ (stop_d_8_18 ++ stop_d_8_19)) ++ ((stop_d_8_20 ++ stop_d_8_21) ++ (stop_d_8_22 ++ stop_d_8_23))) ++ (((stop_d_8_24 ++ stop_d_8_25) ++ (stop_d_8_26 ++ stop_d_8_27)) ++ ((stop_d_8_28 ++ stop_d_8_29) ++ (stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 stop_l_8_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_16 stop_l_8_17) (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append (LevelN_append stop_l_8_20 stop_l_8_21) (LevelN_append stop_l_8_22 stop_l_8_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_24 stop_l_8_25) (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append (LevelN_append stop_l_8_28 stop_l_8_29) (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 104 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w8,w0,w1,w2,w3,w15,w345],[w0,w1,w9,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 206 [4680653370493690032,627915495017515785,180691606445166834,2261871542080082422,63244531512873722,14830597093349853983,15563348525583638278,4682196728357380592,10456789255306730970,14600578867660501242,1111506479260489411,3403640558291231476,7844545824208732411,4111208388266585309,833441700494581564,1386846666120958798,3522009749557810239,2157991417539185451,17491333005919070994,17046497674412110365,8037541183319306635,15789979805941952803,2249008631561264918,17533907445572915701,2300454531430570253,13672582259357646533,58964534525]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w108,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w13,w3,w15,w345],[w6,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 285 [833256025262772400,441083980285676293,12710267215036484363,795737795235684528,8866655778383989510,670764005035280304,2246024267196779292,7706426761577363910,11489560030696119339,7060718561714287051,2051686484386237307,2268514553778977919,18252838723410588102,5902274346451147898,13923756418958209769,6147606257699016474,1970313288275719435,2158789569237695467,10041031940193758212,6147430365034706261,6867801785962025103,1970309163358863030,6127597250642963372,6432299106080866783,1083315067328760585,8022599852058308432,11066920516022850826,13972752302418702384,12948903054433806328,6456693201030216398,14894446024254379497,4317610551162988536]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w134,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w73,w345],[w76,w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 282 [795239235812007712,10520672616397719794,153838315554941104,17322570451674776102,12748299320405389363,2450558539864898311,13222418936708903456,2373035813717630503,1374468970460939006,2548828644857458971,17416329309404393790,16112456991308525378,6194295615374958401,4824396590122785522,16203831768241619699,12896900511903601052,1454408356143047219,17591539734049397643,17994518335003516785,16126249037004300843,4292066735991491153,17325901614079522053,13115659923592280945,17312945696591080441,2340472887787630710,12826901559181981172,13195390742089151422,13741287274465870887,2469137765127385587,2861790320249727803,46]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w79,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w345,w376]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 169 [3152275832007762098,68117986210811378,16324178831661904530,12878904473180750433,11298383488146939378,12879369019266168959,16081829500617867964,13598759725550149792,17426674493257821886,1275042144019149204,16637407419154362658,18285586584238677810,7110054266051833682,12822294652059246366,17533345882588572656,1815485165975297106,13971905218886318357,7291076605905934525,14021378049374080246,250647459867888]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w398,w0,w1,w2,w3,w15,w345],[w0,w1,w2,w3,w15,w26,w345],[w0,w1,w2,w3,w15,w345,w388]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 256 [1036354760622409318,134984874086080267,13861055505363652697,12690573992655369669,16280633871429670128,13899499010076377935,7070728320752573442,13184410145614872422,16584997912415460396,17493605767922959041,17718883164931370204,1089475903122395042,13052630535659054581,16802314195225488990,4910348449206980849,2159140870847589202,1123930642482565703,10040028479313026704,12869478286750592693,17752826159523701294,10096676257425342386,16583295832358780767,6884911580386274385,5901443616417314303,16813601354915440044,13050976776701253987,1103917327743407448,2702240147002704]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w1,w2,w3,w15,w345,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 94 [4317766757560676927,16315805834530384699,2981139026671367777,17788853162739900751,7192079409620594530,2514448893181305446,16301732122315406189,2677712312125300321,3398162071721829918,886752562544544550]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 14 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w3,w15,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 52 [2376178733935556367,3392328856391882783,11743533018956313848,4554250001111030575,13310789123711607284,17942615458235255704,435917836142733617]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9840365183801723025
def wit : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 17) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127366__k13

theorem PEqualNP.Outside.V_meta_127366__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9840365183801723025 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9840365183801723025 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127366__k13.upper, PEqualNP.Outside.V_meta_127366__k13.lower⟩
