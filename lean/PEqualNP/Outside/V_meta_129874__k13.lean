import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129874__k13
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
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_direct {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_split_mono {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (h0 : T.testBit 0 = false)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] Tp V)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with hz | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz g hg)
    obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => hno) (Or.inl h0) correct
    exact excludes hB hm k (by omega) (hTpEq ▸ run)
  · obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xcccccccccccccccc
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xff00ff00ff00ff00
def Jd : Nat := 0xffff0000ffff0000
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0xffffffffaaaaaaaa
def Jh : Nat := 0xfffff0f0fffff0f0
def Ji : Nat := 0xeeeeeeeeeeeeeeee
def Jj : Nat := 0xf0f00000f0f00000
def Jk : Nat := 0x3300330033003300
def Jl : Nat := 0xcc00cc00cc00cc00
def Jm : Nat := 0xfafafafafafafafa
def Jn : Nat := 0xffffaaaaffffaaaa
def Jo : Nat := 0xee00ee00ee00ee00
def Jp : Nat := 4294963440
def Jq : Nat := 0x0000f0f00000f0f0
def Jr : Nat := 0x0f0f00000f0f0000
def Js : Nat := 0x5500550055005500
def Jt : Nat := 0x3333333322222222
def Ju : Nat := 0x8888888888888888
def Jv : Nat := 0x5555000055550000
def Jw : Nat := 0xfafaaaaafafaaaaa
def Jx : Nat := 0x5050505050505050
def Jy : Nat := 0x4444444444444444
def Jz : Nat := 0xcccccccc88888888
def JA : Nat := 0xfcfcfcfcfcfcfcfc
def JB : Nat := 0xff00ff00aa00aa00
def JC : Nat := 0x0000ff000000ff00
def JD : Nat := 0x00ee00ee00ee00ee
def JE : Nat := 0x3333303033333030
def JF : Nat := 0xff000000ff000000
def JG : Nat := 0xffaaffaaffaaffaa
def JH : Nat := 0xffffccccffffcccc
def JI : Nat := 0xf000f000f000f000
def JJ : Nat := 0x0c0c0c0c0c0c0c0c
def JK : Nat := 0x33ff30f033ff30f0
def JL : Nat := 1431654480
def JM : Nat := 0xffccffccffccffcc
def JN : Nat := 1347440720
def JO : Nat := 1431633920
def JP : Nat := 0x00cc00cc00cc00cc
def JQ : Nat := 0x3333000033330000
def JR : Nat := 0x0a0a0a0a0a0a0a0a
def JS : Nat := 0x3030303030303030
def JT : Nat := 0x00ff00f000ff00f0
def JU : Nat := 0x0f000f000f000f00
def JV : Nat := 0x00f000f000f000f0
def JW : Nat := 0xcc00cf00cc00cf00
def JX : Nat := 0x00ff000000ff0000
def JY : Nat := 0xaaaafafaaaaafafa
def JZ : Nat := 0xafafaaaaafafaaaa
def J0 : Nat := 0x0000fafa0000fafa
def J1 : Nat := 0x0f0f0a0a0f0f0a0a
def J2 : Nat := 0xf8f8f8f8f8f8f8f8
def J3 : Nat := 0xff00f000ff00f000
def J4 : Nat := 0xc0c0c0c0c0c0c0c0
def J5 : Nat := 0xcc00ff00cc00ff00
def J6 : Nat := 0xcf00cf00cf00cf00
def J7 : Nat := 0xffffffff00cc00cc
def J8 : Nat := 0x0000cccc0000cccc
def J9 : Nat := 0x0f0ff0f00f0ff0f0
def Ka : Nat := 0x5555505055555050
def Kb : Nat := 0xbb00bb00bb00bb00
def Kc : Nat := 0xfffffafafffffafa
def Kd : Nat := 0xffffff00ffffff00
def Ke : Nat := 0x2222222222222222
def Kf : Nat := 0xaaaaeeeeaaaaeeee
def Kg : Nat := 0xaeaeaeaeaeaeaeae
def Kh : Nat := 0xcccc0000cccc0000
def Ki : Nat := 0x3322332233223322
def Kj : Nat := 0xaaeeaaeeaaeeaaee
def Kk : Nat := 0xfff0fff0fff0fff0
def Kl : Nat := 0xffff0f00ffff0f00
def Km : Nat := 0xffffffffeeeeeeee
def Kn : Nat := 0xfffffffffafafafa
def Ko : Nat := 0xffffffffffffaaaa
def Kp : Nat := 0x11ff10f011ff10f0
def Kq : Nat := 0x3232323232323232
def Kr : Nat := 0x3333222233332222
def Ks : Nat := 0xccccc0c0ccccc0c0
def Kt : Nat := 0xeeaaeeaaeeaaeeaa
def Ku : Nat := 0xff33ff30ff33ff30
def Kv : Nat := 0xffffffff0000cccc
def Kw : Nat := 0xffffffff0c0c0c0c
def Kx : Nat := 0xffffffffaaaaeeee
def Ky : Nat := 0xffffffffaeaeaeae
def Kz : Nat := 0xfffffffffafaaaaa
def KA : Nat := 0x00aa00aa00aa00aa
def KB : Nat := 0x0e0e0e0e0e0e0e0e
def KC : Nat := 0xf0f0fff0f0f0fff0
def KD : Nat := 0xf0fff0f0f0fff0f0
def KE : Nat := 0xf5f5f0f0f5f5f0f0
def KF : Nat := 1145324612
def KG : Nat := 1426085120
def KH : Nat := 0x00fc00fc00fc00fc
def KI : Nat := 0x10f010f010f010f0
def KJ : Nat := 0x1100110011001100
def KK : Nat := 0x11ff000011ff0000
def KL : Nat := 0xcccccccc88cc88cc
def KM : Nat := 0xccccccccddccddcc
def KN : Nat := 0xeaeaeaeaeaeaeaea
def KO : Nat := 0xf0f0f0f0a0a0a0a0
def KP : Nat := 0xfa00fa00fa00fa00
def KQ : Nat := 0xfef0ee00fef0ee00
def KR : Nat := 0xfef0fef0fef0fef0
def KS : Nat := 0xff00aa00ff00aa00
def KT : Nat := 0xff00ff00ee00ee00
def KU : Nat := 0xffff0000aaaa0000
def KV : Nat := 0xffff00f0ffff00f0
def KW : Nat := 0xffffee00ffffee00
def KX : Nat := 858992688
def KY : Nat := 4126535920
def KZ : Nat := 4294922320
def K0 : Nat := 4294966010
def K1 : Nat := 0x0000aaaa0000aaaa
def K2 : Nat := 0x0000fcfc0000fcfc
def K3 : Nat := 0x0000ffff0000aaaa
def K4 : Nat := 0x00ff00cc00ff00cc
def K5 : Nat := 0x00ff00f055ff50f0
def K6 : Nat := 0x0eee0eee0eee0eee
def K7 : Nat := 0x0f0f0f0f0a0a0a0a
def K8 : Nat := 0x2a2a2a2a2a2a2a2a
def K9 : Nat := 0x3300300033003000
def Qa : Nat := 0x33003f0033003f00
def Qb : Nat := 0x4c4c4c4c4c4c4c4c
def Qc : Nat := 0xa0a0a0a0a0a0a0a0
def Qd : Nat := 0xaaaaaaaafffffafa
def Qe : Nat := 0xbabababababababa
def Qf : Nat := 0xbbaabbaabbaabbaa
def Qg : Nat := 0xbbbbaaaabbbbaaaa
def Qh : Nat := 0xc8c8fafac8c8fafa
def Qi : Nat := 0xccffc0f0ccffc0f0
def Qj : Nat := 0xccffccfcccffccfc
def Qk : Nat := 0xeeeeaaaaeeeeaaaa
def Ql : Nat := 0xf0fcf0fcf0fcf0fc
def Qm : Nat := 0xf0ff0000f0ff0000
def Qn : Nat := 0xf3f3f0f0f3f3f0f0
def Qo : Nat := 0xf4f4f4f4f4f4f4f4
def Qp : Nat := 0xf888f888f888f888
def Qq : Nat := 0xfaaafaaafaaafaaa
def Qr : Nat := 0xfc00fc00fc00fc00
def Qs : Nat := 0xff00cc00ff00cc00
def Qt : Nat := 0xff00ffaaff00ffaa
def Qu : Nat := 0xff88ff88ff88ff88
def Qv : Nat := 0xffff5050ffff5050
def Qw : Nat := 3435970752
def Qx : Nat := 0x0000550000005500
def Qy : Nat := 0x0000eeee0000eeee
def Qz : Nat := 0x0000fff00000fff0
def QA : Nat := 0x00eeeeee00eeeeee
def QB : Nat := 0x00fafafa00fafafa
def QC : Nat := 0x0500050005000500
def QD : Nat := 0x0f0a0f0a0f0a0f0a
def QE : Nat := 0x0f0c0f0c0f0c0f0c
def QF : Nat := 0x0f0f0c0c0f0f0c0c
def QG : Nat := 0x0f0f0f000f0f0f00
def QH : Nat := 0x0fff0aaa0fff0aaa
def QI : Nat := 0x3232fafa3232fafa
def QJ : Nat := 0x32fa32fa32fa32fa
def QK : Nat := 0x3333323233333232
def QL : Nat := 0x33ff22aa33ff22aa
def QN : Nat := 0x33ff32fa33ff32fa
def QO : Nat := 0x3f3f2a2a3f3f2a2a
def QP : Nat := 0x8888f8f88888f8f8
def QQ : Nat := 0xaa00aa00aa00aa00
def QR : Nat := 0xc8c8c8c8c8c8c8c8
def QS : Nat := 0xcccc8888cccc8888
def QT : Nat := 0xccccccccdddddcdc
def QU : Nat := 0xcfcf8a8acfcf8a8a
def QV : Nat := 0xee00fef0ee00fef0
def QW : Nat := 0xeeee00eeeeee00ee
def QX : Nat := 0xef0fee00ef0fee00
def QY : Nat := 0xf000f0f0f000f0f0
def QZ : Nat := 0xf0f0a0a0f0f0a0a0
def Q0 : Nat := 0xf0fc00ccf0fc00cc
def Q1 : Nat := 0xf2f2f2f2f2f2f2f2
def Q2 : Nat := 0xf3f33333f2f22222
def Q3 : Nat := 0xf3f3a2a2f3f3a2a2
def Q4 : Nat := 0xf3f3f3f3a2a2a2a2
def Q5 : Nat := 0xf8f88888f8f88888
def Q6 : Nat := 0xfafa0000fafa0000
def Q7 : Nat := 0xfafa3232fafa3232
def Q8 : Nat := 0xfafafefefafafefe
def Q9 : Nat := 0xfcccfcccfcccfccc
def Va : Nat := 0xfcf0cc00fcf0cc00
def Vb : Nat := 0xfcf0fcf0fcf0fcf0
def Vc : Nat := 0xfcfcccccf8f88888
def Vd : Nat := 0xfcfcccccfcfccccc
def Ve : Nat := 0xfcfcf0f0fcfcf0f0
def Vf : Nat := 0xfe00fe00fe00fe00
def Vg : Nat := 0xfefefefefefefefe
def Vh : Nat := 0xff003300ff003300
def Vi : Nat := 0xff005500ff005500
def Vj : Nat := 0xff00ee00ff00ee00
def Vk : Nat := 0xff00fa00ff00fa00
def Vl : Nat := 0xff00ff00aa00af00
def Vm : Nat := 0xff00ff00cc00cf00
def Vn : Nat := 0xff00ffccff00ffcc
def Vo : Nat := 0xff0aff0aff0aff0a
def Vp : Nat := 0xff0cff0cff0cff0c
def Vq : Nat := 0xff0f0000ff0f0000
def Vr : Nat := 0xff22ff22ff22ff22
def Vs : Nat := 0xff44ff44ff44ff44
def Vt : Nat := 0xffaaaaaaffaaaaaa
def Vu : Nat := 0xfff0ff00faf0aa00
def Vv : Nat := 0xffff00ccffff00cc
def Vw : Nat := 0xffff3333aaaa2222
def Vx : Nat := 0xffffaeaeffffaeae
def Vy : Nat := 0xffffcc00ffffcc00
def Vz : Nat := 0xffffeeeeffffeeee
def VA : Nat := 0xfffff0f0fafaf0f0
def VB : Nat := 0xfffff0f0ffffa0a0
def VC : Nat := 0xffffffffaaaafafa
def VD : Nat := 0xffffffffafafaaaa

def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x0ac80ac80ac80ac8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,s1_s_1,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,64,128,512,2048]
def s1_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_3 : List (List Nat) := [[JP,Je,Jb,Jc],[JR,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 2 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[Je,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 2) (nx := s1_x_3) (decHints s1_P 5 [131860]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 1 = s1_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 0x2efe2efe2efe2efe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s2_QM : List Nat := [1,256,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_3 : List (List Nat) := [[Je,Ja,JI,Jb],[Ja,Ji,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[Je,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 5 [8500]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 0xe8e8e8e8e8e8e8e8
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x8e8e8e8e8e8e8e8e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,128]
def s4_QM : List Nat := [1,16,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x08eef8e808eef8e8
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (2863311530,5,[1,2,4,3],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (3435973836,5,[0,2,4,3],false) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (255,4,[0,1,2],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (252641280,4,[0,1,3],false) := mkSlice (w := 16) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_7 : SliceProp true s5_R s5_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_8 : SliceProp true s5_R s5_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_9 : SliceProp true s5_R s5_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_10 : SliceProp true s5_R s5_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_11 : SliceProp true s5_R s5_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_12 : SliceProp true s5_R s5_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(858993459,5,[0,2,3,4],false),(1431655765,5,[1,2,3,4],false),(2863311530,5,[1,2,4,3],false),(3435973836,5,[0,2,4,3],false),(255,4,[0,1,2],false),(983055,4,[0,1,4],false),(252641280,4,[0,1,3],false),(572662306,3,[2,4,3],false),(808464432,3,[0,3,4],false),(1145324612,3,[2,4,3],false),(1347440720,3,[1,3,4],false),(2852170240,3,[1,2,4],false),(3422604288,3,[0,2,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,s5_s_3,s5_s_4,s5_s_5,s5_s_6,s5_s_7,s5_s_8,s5_s_9,s5_s_10,s5_s_11,s5_s_12,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(6,[]),(9,[]),(4,[]),(7,[]),(10,[]),(12,[]),(2,[]),(0,[]),(3,[]),(1,[]),(11,[]),(8,[]),(3,[(0,2,3)]),(1,[(2,1,3)]),(1,[(2,0,2)]),(3,[(1,0,1)]),(2,[(0,2,3)]),(0,[(2,1,3)]),(0,[(2,0,2)]),(2,[(1,0,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6,7,11,12,13,14,15,17,18,19,21,22,23,27],[0,1,2,4,8,9,10,16,20,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,128,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,134217728]
def s5_QM : List Nat := [1,2,4,16,256,512,1024,65536,1048576,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 21 21 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,8,6,7,4,5,9,2,10,11,12,21,22,13],[28,23,24,14,25,26,27,29,31,30,32,36,41,50,51,52],[16,17,18,33,34,37,38,39,43,49,53,15,35,42,44,45],[46,47,48,54,55,56,59,64,65,66,68,69,72,74,78,79],[80,81,20,40,57,58,60,61,62,63,67,70,71,73,75,76],[77,19,86,87,88,89,102,103,115,116,130,82,83,84,85,90],[91,92,93,94,95,96,97,98,99,100,101,104,105,106,107,108],[109,110,111,112,113,114,117,118,119,120,121,122,123,124,125,126],[127,128,129]]
def s5_d_3 : List (List Nat) := [[JD,Jb,Qp,Jd],[K6,J2,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[JC,JD,Ju,Jb,Jd],[JD,Ju,JI,Jb,Jd],[JD,Jb,J2,Jc,Jd],[QA,Ju,Jb,Jc,Jd],[K6,Ju,Jb,Jc,Jd],[Ju,QW,Jb,Jc,Jd],[QP,Ji,Jb,Jc,Jd],[Ji,JI,J2,Jc,Jd],[Ji,Jj,J2,Jc,Jd],[Ji,Jb,Qp,Jc,Jd],[Ji,Jb,Q5,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 7 [0x002b8b3b3b2b4b6b]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 11 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[Jq,JR,Ja,Ji,Jc,Jd],[Jq,JJ,Je,Ji,Jc,Jd],[Jq,KB,Je,Ja,Jc,Jd],[Jq,Ju,Ji,Jb,Jc,Jd],[Jq,Je,Ja,Q1,Jc,Jd],[Jq,Je,Ja,Qo,Jc,Jd],[JC,JD,Je,Ja,Jb,Jd],[JC,Ju,Ji,Jb,Jc,Jd],[0x00aaccee00aaccee,Je,Ja,Jb,Jc,Jd],[0x00ccaaee00ccaaee,Je,Ja,Jb,Jc,Jd],[JD,JR,Ja,Jb,Jc,Jd],[JD,JJ,Je,Jb,Jc,Jd],[JD,Ju,Jb,Jc,Jd],[JD,Je,Ja,JI,Jb,Jd],[QA,Je,Ja,Jb,Jc,Jd],[JX,JR,Ja,Jb,JG,Jd],[JX,JJ,Je,Jb,JM,Jd],[JT,Je,Ja,KD,Jd],[JR,Ja,Jc,JG,Jd,Jh],[0x0aff0a0a0aff0a0a,Je,Ja,Jb,Jc,Jd],[JJ,Je,Jc,JM,Jd,Jh],[0x0cff0c0c0cff0c0c,Je,Ja,Jb,Jc,Jd],[KB,Je,Ja,JI,Jc,Jd],[0x0e0eeeee0e0eeeee,Je,Ja,Jb,Jc,Jd],[K6,Je,Ja,Jb,Jc,Jd],[Ju,Je,Ja,QY,Jc,Jd],[Ju,Je,Ja,Jb,Jc,Vq],[Ju,Je,Ja,Jb,Jc,KV],[Ju,Je,Jb,JF,JM,Jd],[Ju,Ja,Jb,JF,JG,Jd],[Ju,Ji,JI,Jb,Jc,Jd],[Ju,Ji,Jj,Jb,Jc,Jd],[Ju,Ji,Jb,JF,Jc,Jd],[QP,Je,Ja,Jb,Jc,Jd],[0x8888ff888888ff88,Je,Ja,Jb,Jc,Jd],[0x88f888f888f888f8,Je,Ja,Jb,Jc,Jd],[0x88ff888888ff8888,Je,Ja,Jb,Jc,Jd],[0xa8a8fcfca8a8fcfc,Je,Ja,Jb,Jc,Jd],[Je,Qh,Ja,Jb,Jc,Jd],[Je,Ja,0xe0eee0eee0eee0ee,Jb,Jc,Jd],[Je,Ja,QW,Jb,Jc,Jd],[Je,Ja,0xeeee0e0eeeee0e0e,Jb,Jc,Jd],[Je,Ja,0xeeeee0e0eeeee0e0,Jb,Jc,Jd],[Je,Ja,Ji,Jb,Qm,Jc],[Je,Ja,Ji,Jb,J3,Jd],[Je,Ja,Ji,Jb,Jc,Kl],[Je,Ja,JI,Jb,Qu,Jd],[Je,Ja,JI,J2,Jc,Jd],[Je,Ja,Jj,J2,Jc,Jd],[Je,Ja,Jb,Qp,Jc,Jd],[Je,Ja,Jb,Q5,Jc,Jd],[Je,Ja,Jb,JF,Vr,Jd],[Je,Ja,Jb,JF,Vs,Jd],[Je,Ja,Jb,JF,Qu,Jd],[Je,Ja,Jb,Jc,0xff888888ff888888,Jd],[Je,Ja,Jb,Jc,0xffaaf0a0ffaaf0a0,Jd],[Je,Ja,Jb,Jc,0xffccf0c0ffccf0c0,Jd],[Je,Jb,J2,Jc,JM,Jd],[Ja,Jb,J2,Jc,JG,Jd],[Ji,Jb,J2,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 11) (nx := s5_x_4) (decHints s5_P 63 [0x0d2bab2b4bbb8bfb,0xb093b2b0b3b0d6b9,0x4b404049b0460217,0xb7bcbdb3b9b5b9eb,0x5b67070ab704bb04,0xb76b5cdb0ebcb7c9,3253]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 60 = s5_d_5.length := rfl
def s5_d_6_0 : List (List Nat) := [[K1,JP,Je,Ja,Jb,Jc,Jd],[J8,KA,Je,Ja,Jb,Jc,Jd],[Jq,JR,Je,Ja,Jc,Jd],[Jq,JJ,Je,Ja,Jc,Jd],[Jq,Ke,Je,Ja,Jb,Jc,Jd],[Jq,Jy,Je,Ja,Jb,Jc,Jd],[Jq,Ju,Je,Ja,Jb,Jc,Jd],[Jq,Je,Ja,Ji,Jb,Jc,Jd],[JC,Ke,Je,Ja,Jb,Jc,Jd],[JC,Jy,Je,Ja,Jb,Jc,Jd],[JC,Ju,Je,Ja,Jb,Jc,Jd],[JC,Je,Ja,Ji,Jb,Jc,Jd],[KA,Jy,Ja,Jb,Jc,Jd],[KA,Ja,Jb,Jm,Jc,Jd],[JP,Ke,Je,Jb,Jc,Jd],[JP,Je,Jb,JA,Jc,Jd],[JD,Je,Ja,Jb,Jc,Jd],[JV,Ju,Je,Ja,Jb,Jc,Jd],[0x00fa00fa00fa00fa,Je,Ja,Jb,Jc,Jd],[KH,Je,Ja,Jb,Jc,Jd],[JX,JR,Je,Ja,Jb,Jc,Jd],[JX,JJ,Je,Ja,Jb,Jc,Jd],[JX,Ju,Je,Ja,Jb,Jc,Jd],[JX,Je,Ja,Jb,JG,Jd],[JX,Je,Ja,Jb,JM,Jd],[0x00ff00aa00ff00aa,Je,Ja,Jb,Jc,Jd],[K4,Je,Ja,Jb,Jc,Jd],[JT,Je,Ja,Jb,Jc,Jd],[JT,Je,Ja,Jb,Jd],[JR,Je,Ja,Jc,Jd,Jh],[JR,Ja,Ji,Jb,Jc,Jd],[JR,Ja,Jb,Jc,JG,Jd],[0x0aaa0aaa0aaa0aaa,Ja,Jb,Jc,Jd],[JJ,Je,Ja,Jc,Jd,Jh],[JJ,Je,Ji,Jb,Jc,Jd],[JJ,Je,Jb,Jc,JM,Jd],[0x0ccc0ccc0ccc0ccc,Je,Jb,Jc,Jd],[KB,Je,Ja,Jb,Jc,Jd],[JU,Je,Ja,Ji,Jb,Jc,Jd],[QD,Je,Ja,Jb,Jc,Jd],[QE,Je,Ja,Jb,Jc,Jd],[Jr,Je,Ja,Ji,Jb,Jc,Jd],[Ke,Je,Ja,JI,Jb,Jc,Jd],[Ke,Je,Ja,Jj,Jb,Jc,Jd],[Ke,Je,Ja,Jb,JF,Jc,Jd],[Ke,Ja,Jb,Jm,Jc,Jd],[K8,Ja,Jb,Jc,Jd],[JQ,Je,Ja,Jb,Jm,Jc,Jd],[Jy,Je,Ja,JI,Jb,Jc,Jd],[Jy,Je,Ja,Jj,Jb,Jc,Jd],[Jy,Je,Ja,Jb,JF,Jc,Jd],[Jy,Je,Jb,JA,Jc,Jd],[Qb,Je,Jb,Jc,Jd],[Jv,Je,Ja,Jb,JA,Jc,Jd],[Ju,Je,Ja,JI,Jb,Jc,Jd],[Ju,Je,Ja,Jj,Jb,Jc,Jd],[Ju,Je,Ja,Jb,JF,Jc,Jd],[Ju,Je,Ja,Jb,Jc,Jd,Kd],[Ju,Je,Jb,Jc,JM,Jd],[Ju,Ja,Jb,Jc,JG,Jd],[Ju,Ji,Jb,Jc,Jd],[0x88aa88aa88aa88aa,Ja,Jb,Jc,Jd],[0x88cc88cc88cc88cc,Je,Jb,Jc,Jd],[0xa0a0f0f0a0a0f0f0,Je,Ja,Jc,Jd],[Je,0xc0c0f0f0c0c0f0f0,Ja,Jc,Jd],[Je,Ja,Ji,JI,Jb,Jc,Jd],[Je,Ja,Ji,Jj,Jb,Jc,Jd],[Je,Ja,Ji,Jb,JF,Jc,Jd],[Je,Ja,Ji,Jb,Jc,Jd,Jh],[Je,Ja,QY,Jc,Jd],[Je,Ja,Jb,0xf0faf0faf0faf0fa,Jc,Jd],[Je,Ja,Jb,Ql,Jc,Jd],[Je,Ja,Jb,Qm,Jc],[Je,Ja,Jb,KD,Jc,Jd],[Je,Ja,Jb,Q1,Jc,Jd],[Je,Ja,Jb,Qn,Jc,Jd],[Je,Ja,Jb,Qo,Jc,Jd],[Je,Ja,Jb,KE,Jc,Jd],[Je,Ja,Jb,J2,Jc,Jd],[Je,Ja,Jb,0xfafaf0f0fafaf0f0,Jc,Jd],[Je,Ja,Jb,Ve,Jc,Jd],[Je,Ja,Jb,JF,JG,Jd],[Je,Ja,Jb,JF,JM,Jd],[Je,Ja,Jb,Vh,Jd],[Je,Ja,Jb,Vi,Jd],[Je,Ja,Jb,J3,Jd],[Je,Ja,Jb,Jc,Qt,Jd],[Je,Ja,Jb,Jc,Vn,Jd],[Je,Ja,Jb,Jc,Vo,Jd],[Je,Ja,Jb,Jc,Vp,Jd],[Je,Ja,Jb,Jc,Vq],[Je,Ja,Jb,Jc,Vr,Jd],[Je,Ja,Jb,Jc,Vs,Jd],[Je,Ja,Jb,Jc,Qu,Jd],[Je,Ja,Jb,Jc,JG,Jd,Jh],[Je,Ja,Jb,Jc,JM,Jd,Jh],[Je,Ja,Jb,Jc,KV],[Je,Ja,Jb,Jc,Kl],[Je,Ja,Jb,Qt,Jd],[Je,Ja,Jb,Vn,Jd],[Je,Ja,KD,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_0 : LevelN true s5_T 6 s5_d_6_0 := levelStep_fast (nl := 60) (nx := s5_x_5) (decHints s5_P 704 [0x8041cb9504eb160f,0x17c08b2b27c18b06,0x09b969607c3b108b,0xb08d7c0ab696908b,0xb7bd0f906967b218,0x9d969696126b03b2,0xb25bc0f95b216960,0xb061f075c707691b,0xd01b70f1b01b90d0,0x8c61f52140745060,0xd7d9adbb9cfb4db5,0x400b06214040b046,0xc21040780f400b21,0xf20ac2104072d200,0xc0b4010b4045d790,0x240ac40b01414040,0x40b190b120b14614,0x0bc140b10240b072,0xcc1b252701b10b47,0x62b1bdb90769a107,0x270710a0c09cc090,0x601b963101b1c728,0x3ac061c06093b7fb,0x6bdc1b621241b521,0x1241b707cdedb0f9,0x070721241b707062,0x9696960696967192,0x0a65c65c4b6910f0,0x696069093bd69071,0x0f6c9621f0696969,0xa0f9207103970f97,0x6963cf0ffd001f6a,0xf0931f4c200f111f,0xb21ec62c96fc2120,0x0fec0b50b3030f90,0x550f3532c484a064,0xa5b4fc7b4c743c8c,0x63c1028026050328,0x6964c9cdc04d9069,0xb121d4b0fc123d90,0x100b5ddd4e0f7071,0x1207037120701ba2,0x2711b7020201bcd7,0x28712409b1b8a010,0xc721b71240ab7953,0xffd30f1b40f750f5,0xc2c23721b7124000,0x6c4bec26c04b6c06,0xdd710a210624b060,0x904a140b14a2101b,0x6d412406060b1240,0x10f41b606a62100b,0x0b1221f479039212,0xcc212420f740f0f4,0x40701c641f124070,0x1210100b7d451f12,0x0b16141a2101bed7,0x20bc21b270b47141]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_1 : List (List Nat) := [[Je,Ja,Qn,Jc,Jd],[Je,Ja,KE,Jc,Jd],[Je,0xddccddccddccddcc,Jb,Jc,Jd],[Je,0xecececececececec,Jb,Jc,Jd],[Je,Jb,Q9,Jc,Jd],[Qf,Ja,Jb,Jc,Jd],[Ja,KN,Jb,Jc,Jd],[Ja,Jb,Qq,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_1 : LevelN true s5_T 6 s5_d_6_1 := levelStep_fast (nl := 60) (nx := s5_x_5) (decHints s5_P 33 [0x20521b521b27860f,0x5315205102808a18,66128]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6 : List (List Nat) := (s5_d_6_0 ++ s5_d_6_1)
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := (LevelN_append s5_l_6_0 s5_l_6_1)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 109 = s5_d_6.length := rfl
def s5_d_7_0 : List (List Nat) := [[K1,Je,Ja,Jb,Jc,Jd],[J8,Je,Ja,Jb,Jc,Jd],[Jq,Je,Ja,Jb,Jc,Jd],[JC,Je,Ja,Jb,Jc,Jd],[KA,Je,Ja,Jb,Jc,Jd],[JP,Je,Ja,Jb,Jc,Jd],[JV,Je,Ja,Jb,Jc,Jd],[JX,Je,Ja,Jb,Jc,Jd],[JR,Je,Ja,Jb,Jc,Jd],[JJ,Je,Ja,Jb,Jc,Jd],[JU,Je,Ja,Jb,Jc,Jd],[Jr,Je,Ja,Jb,Jc,Jd],[Ke,Je,Ja,Jb,Jc,Jd],[JS,Je,Ja,Jb,Jc,Jd],[Jk,Je,Ja,Jb,Jc,Jd],[JQ,Je,Ja,Jb,Jc,Jd],[Jy,Je,Ja,Jb,Jc,Jd],[Jx,Je,Ja,Jb,Jc,Jd],[Js,Je,Ja,Jb,Jc,Jd],[Jv,Je,Ja,Jb,Jc,Jd],[Ju,Je,Ja,Jb,Jc,Jd],[Qc,Je,Ja,Jb,Jc,Jd],[QQ,Je,Ja,Jb,Jc,Jd],[0xaaaa0000aaaa0000,Je,Ja,Jb,Jc,Jd],[Je,J4,Ja,Jb,Jc,Jd],[Je,Jl,Ja,Jb,Jc,Jd],[Je,Kh,Ja,Jb,Jc,Jd],[Je,Ja,Ji,Jb,Jc,Jd],[Je,Ja,JI,Jb,Jc,Jd],[Je,Ja,Jj,Jb,Jc,Jd],[Je,Ja,Jb,Jm,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7_0 : LevelN true s5_T 7 s5_d_7_0 := levelStep_fast (nl := 109) (nx := s5_x_6) (decHints s5_P 611 [0xf0d3f33f1318af1f,0xf12a1512b921a113,0x3b6216103f0e3f43,0x5bbb103080a05131,0x5020107b106bab9b,0xebcbfbdb103080a0,0x1a5052fa3a8a2102,0x3b92470a09c8ca2a,0x138062f3a3532070,0x32b0b20b1b01d323,0x080a050201b0300c,0x100b4bc73fb3f103,0x82f23282a2521210,0x0b00b4dc042f1f3f,0x202124d2d4023d1c,0xca2a1a053fa53a8a,0x0911b01b91b4ca13,0x380a3531c106b2c1,0x707679d32313063f,0xd107b8d10ad31361,0x2fc3f203080a0502,0x1512121b271bbd77,0x021211bd0f721813,0x2818083f8092f832,0xbcd74e0f1d8eda3a,0x108108a050cb4dd9,0x20802fa054f50813,0x004fa2f8a2528208,0xb2f382821fd9232f,0x38c5352515093f50,0xfab01f1b0b00f10f,0x0515103085eb0b11,0x0252012f3024f851,0x22f014fc2f232852,0x30d2f382120f6252,0x0fa60f8523130a3f,0xb41fbc1b31f40f35,0x34f8adcdb30f51fb,0x308a10a1a1021f30,0x20e2f2328a202a20,0x0f3a64f05021712a,0x203a05010310310f,0xf3211b13a2523203,0xd83c560f352320f2,0x1f5152ac50a0f509,0xfd0f5ba1f81fbd47,0x00fe0f71f31ffb91,0x44f081fc0a74f050,0xd81f41f102190f03,0x102130810a0501fc,0x0b08531b9c50ed50,0x0512cc5010afd160,177]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_d_7_1 : List (List Nat) := [[Je,Ja,Jb,JA,Jc,Jd],[Je,Ja,Jb,JF,Jc,Jd],[Je,Ja,Jb,Jc,JG,Jd],[Je,Ja,Jb,Jc,JM,Jd],[Je,Ja,Jb,Jc,Kk,Jd],[Je,Ja,Jb,Jc,Jd,Jn],[Je,Ja,Jb,Jc,Jd,JH],[Je,Ja,Jb,Jc,Jd,Jh],[Je,Ja,Jb,Jc,Jd,Kd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7_1 : LevelN true s5_T 7 s5_d_7_1 := levelStep_fast (nl := 109) (nx := s5_x_6) (decHints s5_P 203 [0x1904058a710f8f1f,0x80f801030c80320f,0x1fdd91f51f410812,0x1f23080b1f2a0501,0x34640504c50f520c,0x2d1f0b0f50464285,0xb040f82153db1f2a,0x0ad8290b958a0b90,0xc1f232e1f0c0f808,0x120a0500b472184d,0x1215210412030802,0x9185d101813120b2,0xf76d10182851a124,0x51a10d1f72c11ba1,0x12181310e1f1b8d1,0xb430fec7d23f1010,0x0000021812121210]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_d_7 : List (List Nat) := (s5_d_7_0 ++ s5_d_7_1)
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := (LevelN_append s5_l_7_0 s5_l_7_1)
def s5_x_7 := toC16 s5_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_7 : 40 = s5_d_7.length := rfl
def s5_d_8 : List (List Nat) := [[Je,Ja,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_8 : LevelN true s5_T 8 s5_d_8 := levelStep_fast (nl := 40) (nx := s5_x_7) (decHints s5_P 41 [0xb3c2dac8c7d1cc0f,0x90f3dcc9b8ddcbcc,0xd5d9ceb4c4d80f2b,0xec0c3ba0f6d1dab9,0xfcfb6bbd2cdbbbad,95927055]) s5_cfg s5_l_7 s5_n_7 rfl (by decide +kernel)
def s5_x_8 := toC16 s5_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_8 : 1 = s5_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 9 := lowSearch s5_B s5_l_8 (by decide +kernel)

def s6_T : Nat := 0x08e808e808e808e8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (255,4,[0,1,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(255,4,[0,1,2],false),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128,2048]
def s6_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[3,4,5,0,1,6,2,7,8,9,10,11]]
def s6_d_2 : List (List Nat) := [[JV,K8,Ja],[JV,Qb,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[JV,JR,Je,Ja],[JV,JJ,Je,Ja],[JV,Qc,Je,Ja],[JV,Je,J4,Ja],[K8,Ja,Jb,Jc],[Qb,Je,Jb,Jc],[Je,Ja,Jb,Vo],[Je,Ja,Jb,Vp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 5 [65554]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 8 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[JV,Je,Ja,Jb],[JR,Je,Ja,Jb,Jc],[JJ,Je,Ja,Jb,Jc],[Ju,Je,Ja,Jb,Jc],[Qc,Je,Ja,Jb,Jc],[Je,J4,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 8) (nx := s6_x_3) (decHints s6_P 16 [0x762841a09150230b,5]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 6 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Je,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 6) (nx := s6_x_4) (decHints s6_P 12 [0x0000032483176459]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0xeee8eee8eee8eee8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(3855,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,4,16,256,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_4 : List (List Nat) := [[Je,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 1 = s7_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 0x08e8eee808e8eee8
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(4294901760,6,[0,1,2,3],false),(65535,5,[0,1,2,3],false),(2863311530,5,[1,2,3,4],false),(3435973836,5,[0,2,3,4],false),(16711680,4,[0,1,2],false),(251662080,4,[0,1,4],false),(1145324612,3,[2,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,s8_s_4,s8_s_5,s8_s_6,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(6,[]),(1,[]),(2,[]),(3,[(0,2,3)]),(3,[]),(2,[(2,0,1)]),(0,[]),(2,[(0,2,3)]),(0,[(0,0,1)]),(2,[(1,0,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15,19,21,22,23,27],[0,1,2,4,8,12,16,17,18,20,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608,134217728]
def s8_QM : List Nat := [1,2,4,16,256,4096,65536,131072,262144,1048576,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 12 12 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3,4,12,8,5,6,10,13,14,7,9,11,15],[16]]
def s8_d_5 : List (List Nat) := [[Ju,Je,Ja,Jb,JF,Jc],[Je,Ja,Jb,J2,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 5 [3895813]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 2 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[JR,Je,Ja,Jb,Jc,Jd],[JJ,Je,Ja,Jb,Jc,Jd],[Ju,Je,Ja,Jb,Jc,Jd],[Je,Ja,Jb,JF,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 2) (nx := s8_x_5) (decHints s8_P 44 [0x101410141321010b,0x2020a101011b3230,0x02030302b7595149]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 4 = s8_d_6.length := rfl
def s8_d_7 : List (List Nat) := [[Je,Ja,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 4) (nx := s8_x_6) (decHints s8_P 21 [0xa806202540480b5b,1264607746]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 1 = s8_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 8 := lowSearch s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 0xeac8eac8eac8eac8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[Je,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x00aaeca800aaeca8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (65535,4,[0,1,3,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (168430090,3,[1,4,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(252645135,5,[0,1,3,4],false),(65535,4,[0,1,3,2],false),(168430090,3,[1,4,3],false),(572662306,3,[2,4,3],false),(3233857728,3,[0,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,s10_s_2,s10_s_3,s10_s_4,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(1,[]),(0,[]),(0,[(1,1,3)]),(0,[(2,0,2)]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,7,10,11,13,14,15,17,19,21,23],[0,1,2,4,6,8,9,12,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,128,1024,2048,8192,16384,32768,131072,524288,2097152,8388608]
def s10_QM : List Nat := [1,2,4,16,64,256,512,4096,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 7 7 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,7,8,9,10,11,12,13,4,5,6,14,15],[16,17]]
def s10_d_4 : List (List Nat) := [[K2,Je,Ja,Jc,Jd],[JC,Je,Ja,Jc,Jh],[JC,Je,Jb,Jc,JH],[0xaaaaa0a0aaaaa0a0,Je,Ja,Jc,Jd],[Je,Ja,Jb,Vi,Jd],[Je,Ja,Jb,Qt,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [4]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 6 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[K1,Je,Ja,Jb,Jc,Jd],[J8,Je,Jb,Jc,Jd],[JC,Je,Ja,Jb,Jc,Jd],[KA,Je,Ja,Jb,Jc,Jd],[JR,Je,Ja,Jc,Jd],[QQ,Je,Ja,Jb,Jc,Jd],[Je,Ja,Jb,Jc,Jd,Kd],[Je,Ja,JA,Jc,Jd],[Je,Ja,Jc,Jd,Jh],[Je,Jb,Jc,Jd,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 6) (nx := s10_x_4) (decHints s10_P 35 [0x2b01b5621018903a,0x00b5202740101010,1073666]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 10 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[Je,Ja,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 10) (nx := s10_x_5) (decHints s10_P 27 [0x013b34127198316b,0x06a24b30515b0101]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 1 = s10_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 0xfeeafce8feeafce8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (255,4,[0,1,2],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(252645135,4,[0,1,3,4],false),(858993459,4,[0,2,3,4],false),(255,4,[0,1,2],false),(1431633920,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,28,29,30,31],[0,1,2,4,8,9,16,18,20,24])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_QM : List Nat := [1,2,4,16,256,512,65536,262144,1048576,16777216]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,2,4,5,3]]
def s11_d_4 : List (List Nat) := [[KH,Je,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Je,Ja,Jb,JA,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (decHints s11_P 6 [77860]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[Je,Ja,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 1) (nx := s11_x_5) (decHints s11_P 10 [4311889172]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def stop_T : Nat := 0x33ff32f072fe22e0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,9,[2,4,0,3,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,4,5,1,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,7,[2,0,5,3,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[4,0,5,3,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,4,5,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6124988953138320640,6,[2,4,5,1],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (252645135,5,[0,4,1,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4042322160,5,[4,0,1,3],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4294901760,5,[2,0,1,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (5787213827046133840,5,[4,5,1,3],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,5,1,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (56294136361779,4,[0,2,5,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (217020518514230019,4,[0,4,5,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (5570645,4,[1,2,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1145324612,4,[2,4,3],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4785147619639313,4,[2,4,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1224997790627664128,4,[2,4,5],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (61680,3,[0,1,3],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4026593280,3,[4,0,1],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4278190080,3,[2,0,1],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (88304527626320,3,[5,1,3],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (187647121162240,3,[2,3,1],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (361695345157406720,3,[5,1,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (723401728212336640,3,[4,3,1],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (5764695485306654720,3,[4,5,1],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (6124895494649937920,3,[2,5,1],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,9,[2,4,0,3,1],false),(6148914691236517205,8,[2,4,5,1,3],false),(281470681808895,7,[2,0,5,3,1],false),(1085102592571150095,7,[4,0,5,3,1],false),(3689348814741910323,7,[0,2,4,5,3],false),(6124988953138320640,6,[2,4,5,1],false),(252645135,5,[0,4,1,3],false),(4042322160,5,[4,0,1,3],false),(4294901760,5,[2,0,1,3],false),(5787213827046133840,5,[4,5,1,3],false),(6148820867675914240,5,[2,5,1,3],false),(56294136361779,4,[0,2,5,3],false),(217020518514230019,4,[0,4,5,3],false),(3342387,4,[0,2,4],false),(5570645,4,[1,2,4],false),(1145324612,4,[2,4,3],false),(4785147619639313,4,[2,4,5],false),(1224997790627664128,4,[2,4,5],false),(61680,3,[0,1,3],false),(252641280,3,[0,1,3],false),(4026593280,3,[4,0,1],false),(4278190080,3,[2,0,1],false),(88304527626320,3,[5,1,3],false),(187647121162240,3,[2,3,1],false),(361695345157406720,3,[5,1,3],false),(723401728212336640,3,[4,3,1],false),(5764695485306654720,3,[4,5,1],false),(6124895494649937920,3,[2,5,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(15,[]),(10,[]),(25,[]),(9,[]),(17,[]),(20,[]),(2,[]),(5,[]),(23,[]),(14,[]),(3,[]),(12,[]),(8,[]),(22,[]),(27,[]),(4,[]),(24,[]),(10,[(0,2,3)]),(0,[(1,0,2)]),(11,[]),(2,[(1,1,2)]),(7,[]),(1,[]),(2,[(2,3,4)]),(3,[(1,1,2)]),(5,[(0,0,1)]),(13,[]),(4,[(1,1,2)]),(9,[(0,2,3)]),(6,[]),(3,[(2,3,4)]),(4,[(1,1,2),(2,5,3)]),(26,[]),(1,[(0,0,1)]),(0,[(2,3,4),(1,0,1)]),(2,[(1,1,2),(2,5,4)]),(0,[(2,1,2)]),(1,[(0,3,4)]),(0,[(1,0,1)]),(2,[(1,1,4)]),(0,[(1,1,2)]),(0,[(2,3,4)]),(0,[(0,3,4),(1,0,1)]),(0,[]),(2,[(2,0,2)]),(7,[(0,2,3)]),(0,[(1,1,4)]),(0,[(1,0,4)]),(2,[(2,0,4)]),(3,[(1,1,2),(2,5,4)]),(2,[(2,3,4),(1,1,4)]),(21,[]),(2,[(2,0,3)]),(0,[(3,0,1)]),(0,[(2,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(1,2,4)]),(0,[(3,1,3)]),(0,[(2,1,3)]),(0,[(3,0,3)]),(0,[(1,2,3)]),(0,[(2,0,2)]),(0,[(0,0,1)]),(0,[(0,3,4)]),(0,[(3,1,4),(1,5,2)]),(0,[(3,0,4),(1,5,2)]),(0,[(2,1,4)]),(3,[(1,3,4)]),(0,[(0,3,4),(1,0,1),(3,5,6)]),(0,[(2,0,4)]),(2,[(0,0,3)]),(0,[(3,2,3)]),(0,[(3,2,4)]),(3,[(1,1,4)]),(0,[(3,0,1),(2,3,4)]),(0,[(2,0,1),(2,3,4)]),(0,[(2,3,4),(0,0,1),(1,0,1)]),(0,[(1,3,4)]),(9,[(1,0,1)]),(0,[(3,1,4)]),(0,[(3,0,4)]),(3,[(2,0,2)]),(0,[(0,1,4)]),(0,[(3,3,4)]),(0,[(0,0,4)]),(1,[(0,3,4),(0,0,1)]),(0,[(1,2,4),(0,5,3)]),(0,[(3,3,4),(1,5,2)]),(0,[(0,3,4),(3,0,1)]),(0,[(0,3,4),(2,0,1)]),(0,[(0,3,4),(0,0,1),(1,0,1)]),(0,[(2,3,4),(0,0,1)]),(0,[(2,0,3)]),(3,[(2,0,3)]),(0,[(1,1,3)]),(2,[(2,0,4),(3,5,3)]),(0,[(0,1,3)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(1,2,4),(2,5,3)]),(1,[(2,1,2)]),(1,[(2,0,2)]),(0,[(1,2,4),(1,0,1)]),(19,[]),(18,[]),(0,[(0,3,4),(1,1,3)]),(0,[(0,0,1),(0,3,4),(1,0,1),(3,6,7)]),(0,[(0,3,4),(0,0,1)]),(0,[(0,3,4),(1,0,3)]),(0,[(1,0,1),(0,0,1),(1,6,2)]),(0,[(0,0,1),(1,5,2)]),(0,[(2,1,4),(3,5,3)]),(0,[(2,0,4),(3,5,3)]),(0,[(3,0,1),(1,1,2)]),(0,[(2,0,1),(1,0,2)]),(3,[(2,3,4),(1,1,4)]),(0,[(2,1,4),(1,5,3)]),(2,[(1,3,4)]),(0,[(2,0,4),(1,5,3)]),(1,[(0,0,1),(1,5,2)]),(0,[(3,0,1),(1,5,2)]),(0,[(2,0,1),(1,5,2)]),(0,[(0,1,4),(1,5,2)]),(0,[(0,0,4),(1,5,2)]),(2,[(2,1,4)]),(3,[(1,2,4)]),(0,[(3,0,4),(1,1,2)]),(0,[(3,2,3),(1,0,1)]),(3,[(2,0,4)]),(3,[(0,0,3)]),(2,[(1,2,4)]),(3,[(2,1,4)]),(0,[(3,1,4),(1,0,2)]),(0,[(1,0,1),(3,2,4)]),(0,[(0,0,1),(1,0,1),(2,6,3)]),(3,[(2,0,4),(1,5,3)]),(0,[(2,3,4),(1,0,1),(2,6,3)]),(0,[(2,3,4),(1,0,1),(3,5,6)]),(0,[(2,3,4),(0,0,1),(1,0,1),(2,7,3)]),(0,[(0,0,1),(2,3,4),(1,0,1),(3,6,7)]),(0,[(0,0,1),(3,3,4)]),(0,[(1,3,4),(0,0,1)]),(0,[(1,0,1),(2,5,3)]),(0,[(0,3,4),(0,0,1),(1,5,6)]),(0,[(0,3,4),(1,0,3),(2,6,1)]),(0,[(3,0,1),(2,1,2)]),(0,[(1,0,1),(2,1,2)]),(0,[(3,0,4),(1,1,2),(3,5,6)]),(5,[(2,0,2)]),(0,[(2,0,2),(1,0,1)]),(0,[(1,0,1),(2,5,2)]),(0,[(3,1,4),(1,0,2),(3,5,6)]),(5,[(2,1,2)]),(0,[(1,0,1),(1,2,4),(0,6,3)]),(0,[(1,2,4),(2,1,2)]),(0,[(1,2,4),(2,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,6,7,9,13,17,18,19,20,21,22,23,25,28,29,30,36,37,38,39,41,44,45,48,49,50,51,52,53,54,55,56,57,60,61],[0,1,2,3,4,8,10,11,12,14,15,16,24,26,27,31,32,33,34,35,40,42,43,46,47,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,128,512,8192,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,268435456,536870912,1073741824,68719476736,137438953472,274877906944,549755813888,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,16,256,1024,2048,4096,16384,32768,65536,16777216,67108864,134217728,2147483648,4294967296,8589934592,17179869184,34359738368,1099511627776,4398046511104,8796093022208,70368744177664,140737488355328,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 157 157 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,5,4,9,10,7,8,14,11,6,17,12,15],[13,16,18,27,21,22,20,25,26,33,28,24,52,29,104,19],[31,105,32,23,34,40,49,74,36,53,71,159,165,46,157,158],[160,164,177,179,595,35,37,68,161,162,163,172,173,193,38,45],[94,166,167,168,170,175,176,181,192,197,199,200,203,388,436,30],[41,50,130,174,183,184,186,187,188,189,190,191,194,198,210,223],[242,268,279,289,295,389,420,118,169,171,180,185,202,222,225,252],[253,265,276,278,280,281,282,287,290,296,297,298,304,332,341,343],[390,391,395,421,428,39,42,51,129,178,182,195,196,201,204,211],[217,218,221,224,226,227,228,229,230,231,233,234,235,249,250,254],[255,256,257,260,267,269,272,283,285,288,292,293,294,305,315,316],[317,320,322,323,326,327,331,333,335,339,340,342,350,356,375,382],[386,392,393,396,400,401,403,404,405,418,422,425,426,427,430,431],[432,47,57,58,62,75,82,87,96,97,153,212,216,232,237,238],[240,241,243,246,248,251,258,264,266,270,277,284,286,291,299,309],[310,318,321,324,325,330,334,336,338,344,345,347,348,349,351,353],[354,355,357,360,376,378,380,381,383,384,385]]
def stop_d_4 : List (List Nat) := [[Kp,Ja,Jo,Jj,Jg],[JK,Ja,Jw,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 2 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[JN,Jt,Ja,Jc,Jn,Jh],[JO,Jt,Ja,Jm,Jc,Jh],[JL,Jk,Ji,Jb,Jc,Jd],[JL,Jl,Ji,Jb,Jc,Jd],[JL,Ja,Jo,Jb,Jc,Jd],[JL,Ja,Jo,Jb,Jd],[Jp,JK,Je,Ja,Jj,Jc],[Jq,KK,Ja,Jo,Jb,Jg],[JT,Jk,JE,Je,Jj,Jf],[K5,Ja,Jb,Jc,Jn,Jg],[K5,Ja,Jm,Jc,Jd,Jg],[Jr,KI,Ja,Jo,Jd,Jg],[J9,Je,Ja,0xfc00cf00fc00cf00,Jh,Jf],[J9,Je,Ja,Jc,Jh,0xffffffff0c0cc0c0],[J9,0xaeaeeaeaaeaeeaea,Ja,Jc,Jh,Jf],[Kp,Je,Ja,Jo,Jj,Jf],[Kp,Je,Ja,Jj,Jc,Jf],[Kp,Ja,Jo,Jb,Jd,Jg],[Jk,Jy,Jw,Jc,Jh,Jf],[Jk,Ja,Jw,Jc,Jh,Jg],[Jk,Ji,Jj,Jc,Jh,Jg],[0x3333323277777272,Ja,Jb,Jc,Jd,Jg],[Jt,Ja,Jw,Jc,Jh,Jg],[JK,Je,JW,Ja,Jj,Jf],[JK,Je,Ja,Jj,Jc,Jg],[JK,Je,Ja,Jw,Jc,Jf],[JK,Ja,Jb,Jc,Jn,Jg],[JK,Ja,Jm,Jc,Jd,Jg],[QN,Ja,Jb,Jc,Jd,Jg],[Je,Jz,Ja,Jc,Jh,Kz],[Je,Ja,Q2,Jc,Jh,Jg],[Je,Ja,Vc,Jc,Jh,Jg],[Je,Ja,JB,Jc,Jh,Kz],[Je,Ja,Jc,Vu,Jh,Jg],[Kb,Ja,Jw,Jc,Jh,Jf],[Jl,Ja,Jw,Jc,Jh,Jg],[Jl,Ji,Jj,Jc,Jh,Jg],[Jz,Ja,Jw,Jc,Jh,Jg],[Ja,Jo,QV,Jb,Jd,Jg],[Ja,Jo,QX,Jb,Jd,Jg],[Ja,Jo,Jj,Jb,KW,Jg],[Ja,Jo,Jj,KR,Jd,Jg],[Ja,Jo,Jj,Jc,Jh,Jg],[Ja,Jo,Jj,Jh,Jg],[Ja,Jo,Jb,KQ,Jd,Jg],[Ja,Jb,KQ,Jc,Jd,Jg],[Ja,Jw,JB,Jc,Jh,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 20 [0x3dc34d4d7b3d3d0d,0x07b37b33d7ba34d2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 47 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[KX,Jp,Jk,Je,Jb,Jc,Jd],[KX,Jp,Je,Jl,Jb,Jc,Jd],[JN,JO,Je,Ja,Jc,Jh],[JN,Jt,Je,Ja,Jc,Jd,Jh],[JN,Jt,Ja,Jb,Jc,Jd,Jn],[JN,Jt,Ji,Jb,Jc,Jd],[JN,Ja,Jo,Jb,Jd,Jg],[JN,Ja,Jc,Jn,Jh,Jg],[JO,Jt,Je,Ja,Jb,Jc,Jh],[JO,Jt,Ja,Jb,Jm,Jc,Jd],[JO,Jt,Ji,Jb,Jc,Jd],[JO,Ja,Jo,Jb,Jd,Jg],[JO,Ja,Jm,Jc,Jh,Jg],[JL,Jk,Je,Ja,Jb,Jc,Jd],[JL,Jt,Je,Ja,Jb,Jc,Jd],[JL,Js,Ja,Jb,Jc,Jd],[JL,Je,Jl,Ja,Jb,Jc,Jd],[JL,Je,Jz,Ja,Jb,Jc,Jd],[JL,Je,0xcccccccc88888c8c,Ja,Jb,Jc,Jd],[JL,Je,Ja,QT,Jb,Jc,Jd],[JL,Je,Ja,Jb,JB,Jc,Jd],[JL,Je,Ja,Jb,Vl,Jc,Jd],[JL,Ja,Ji,Jb,Jc,Jd],[Qw,Jp,Jk,Je,Jb,Jc,Jd],[KY,Jk,Je,Ja,Jb,Jc,Jd],[KY,Je,Jl,Ja,Jb,Jc,Jd],[4281593904,Je,Ja,Jb,Jc,Jd],[KZ,Jk,Je,Ja,Jb,Jc,Jd],[KZ,Je,Jl,Ja,Jb,Jc,Jd],[Jp,JD,Je,Ja,Jb,Jd],[Jp,JT,Jk,Je,Ja,Jb,Jd],[Jp,K9,Je,Ja,Jb,Jc,Jd],[Jp,Jk,JE,Je,Jb,Jc,Jd],[Jp,Jk,Jy,Je,Jb,Jc,Jd],[Jp,Jk,Je,Ks,Jb,Jc,Jd],[Jp,Jk,Je,Ja,Jj,Jc,Jh],[Jp,Jk,Je,Ja,Jb,J3,Jd],[Jp,Jk,Je,Ji,Jb,Jc,Jd],[Jp,Qa,Je,Ja,Jb,Jc,Jd],[Jp,Ki,Je,Ja,Jb,Jc,Jd],[Jp,JE,Je,Jl,Jb,Jc,Jd],[Jp,JE,Je,JW,Ja,Jb,Jd],[Jp,JE,Je,Ja,Jb,Ku,Jd],[Jp,JK,Je,Ja,Jb,Jc,Jd],[Jp,Je,Kb,Ja,Jb,Jc,Jd],[Jp,Je,Jl,Ja,Jj,Jc,Jh],[Jp,Je,Jl,Ji,Jb,Jc,Jd],[Jp,Je,JW,Ja,Jb,Jc,Jd],[Jp,Je,JW,Ja,Jb,Jd],[Jp,Je,Ja,0xccccccccccffccfc,Jb,Jc,Jd],[Jp,Je,Ja,QT,Jb,Jc,Jd],[Jp,Je,Ja,Qi,Jb,Jc,Jd],[Jp,Je,Ja,Qj,Jb,Jc,Jd],[Jp,Je,Ja,Jo,Jb,Jc,Jd],[Jp,Je,Ja,Jo,Jb,Jd],[Jp,Je,Ja,Jb,0xff00ff0033003f00,Jc,Jd],[Jp,Je,Ja,Jb,Vl,Jc,Jd],[Jp,Je,Ja,Jb,Vm,Jc,Jd],[Jp,Je,Ja,Jb,Vm,Jd],[Jp,Je,Ja,Jb,0xff00ff00ff33ff30,Jd],[Jp,Je,Ja,Jb,Ku,Jd],[Jp,Kj,Ja,Jb,Jc,Jd],[K0,Jk,Je,Ja,Jb,Jc,Jd],[K0,Je,Jl,Ja,Jb,Jc,Jd],[Jq,KK,Je,Ja,Jo,Jb,Jf],[Jq,Jk,Ja,Jm,Jc,Jd,Jg],[Jq,Jk,Ji,Jb,Jc,Jd,Jg],[Jq,Jt,Ja,Jm,Jc,Jd,Jg],[Jq,Jl,Ja,Jm,Jc,Jd,Jg],[Jq,Jl,Ji,Jb,Jc,Jd,Jg],[Jq,Jz,Ja,Jm,Jc,Jd,Jg],[Jq,Ja,Jo,Jb,Jc,Jd,Jg],[Jq,Ja,Jo,Jb,Jd,Jg],[Jq,Ja,Jm,JB,Jc,Jd,Jg],[J0,Jk,Ja,Jb,Jc,Jd,Jg],[J0,Jt,Ja,Jb,Jc,Jd,Jg],[J0,Jl,Ja,Jb,Jc,Jd,Jg],[J0,Jz,Ja,Jb,Jc,Jd,Jg],[J0,Ja,Jb,JB,Jc,Jd,Jg],[0x0000fafa5050fafa,Ja,Jb,Jc,Jd,Jg],[JD,Je,Ja,Jj,Jh,Jf],[JD,Ja,Ji,Jb,Jd,Jh,Jg],[QB,Ja,Jb,Jc,Jd,Jg],[JT,Jk,JE,Je,Jb,Jd,Jf],[JT,Jk,Je,Ja,Jj,Jh,Jf],[JT,JE,Je,Ja,Jj,Jc,Jf],[JT,Je,JW,Ja,Jb,Jd,Jf],[K5,Je,Ja,Jb,Jc,Jd,Jg],[0x0303303003033030,J9,Je,Ja,Jc,Jh,Jf],[0x0c0cc0c00c0cc0c0,J9,Je,Ja,Jc,Jh,Jf],[0x0f00f0000f00f000,J9,Je,Ja,Jc,Jh,Jf],[Jr,KI,Je,Ja,Jo,Jd,Jf],[Jr,Jk,Ja,Jb,Jc,Jn,Jg],[Jr,Jk,Ji,Jb,Jc,Jd,Jg],[Jr,Jt,Ja,Jb,Jc,Jn,Jg],[Jr,Jl,Ja,Jb,Jc,Jn,Jg],[Jr,Jl,Ji,Jb,Jc,Jd,Jg],[Jr,Jz,Ja,Jb,Jc,Jn,Jg],[Jr,Ja,Jo,Jb,Jc,Jd,Jg],[Jr,Ja,Jo,Jb,Jd,Jg],[Jr,Ja,Jb,JB,Jc,Jn,Jg],[J1,Jk,Ja,Jb,Jc,Jd,Jg],[J1,Jt,Ja,Jb,Jc,Jd,Jg],[J1,Jl,Ja,Jb,Jc,Jd,Jg],[J1,Jz,Ja,Jb,Jc,Jd,Jg],[J1,Ja,Jb,JB,Jc,Jd,Jg],[0x0f0f0a0a5f5f0a0a,Ja,Jb,Jc,Jd,Jg],[J9,Jk,Je,Ja,Jc,Jh,Jf],[J9,Je,Jl,Ja,Jc,Jh,Jf],[QH,Ja,Jb,Jc,Jd,Jg],[KI,Ja,Jo,Jb,Jd,Jg],[KJ,Ja,Jb,Jc,Jd,Jh,Jg],[KK,Ja,Jo,Jb,Jd,Jg],[Kp,Je,Ja,Jo,Jb,Jd,Jf],[Kp,Je,Ja,Jb,Jc,Jd,Jf],[Kq,Kh,Jb,Jc,Jd,Jg],[0x3232323272727272,Ja,Jb,Jc,Jd,Jg],[QI,Ja,Jb,Jc,Jd,Jg],[QJ,Ja,Jb,Jc,Jd,Jg],[K9,Je,Ja,Jj,Jc,Jh,Jf],[Jk,JE,Je,Jj,Jc,Jh,Jf],[Jk,JE,Je,Jb,J3,Jd,Jf],[Jk,Jy,Je,Jj,Jc,Jh,Jf],[Jk,Jy,Jb,Jw,Jc,Jd,Jf],[Jk,Jx,Ji,Jc,Jd,Jh,Jf],[Jk,Jv,Ji,Jb,Jc,Jh,Jf],[Jk,Ka,Ji,Jb,Jc,Jd,Jf],[Jk,Je,Qd,Ja,Jb,Jc,Jd],[Jk,Je,Ks,Jj,Jc,Jh,Jf],[Jk,Je,Ja,Jj,J3,Jh,Jf],[Jk,Je,Ja,Jj,Jc,Jh,Jg],[Jk,Je,Ja,Jw,Jc,Jh,Jf],[Jk,Je,Ji,Jj,Jc,Jh,Jf],[Jk,JY,Ja,Jb,Jc,Jd,Jg],[Jk,JY,Ji,Jb,Jc,Jd,Jf],[Jk,JZ,Ja,Jb,Jc,Jd,Jg],[Jk,JZ,Ji,Jb,Jc,Jd,Jf],[Jk,Ja,Jb,Jw,Jc,Jd,Jg],[Jk,Ja,Jb,Jc,Jd,Kc,Jg],[Jk,Ja,Jb,Jc,Jn,Jh,Jg],[Jk,Ja,Jm,Jc,Jd,Jh,Jg],[Jk,Ji,Jj,Jb,Jc,Jd,Jg],[Jk,Ji,Jb,Jc,Jd,Jh,Jg],[Qa,Je,Ja,Jj,Jc,Jh,Jf],[Ki,Je,Ja,Jj,Jc,Jh,Jf],[Kr,J4,Jb,Jc,Jd,Jg],[0x3333222277772222,Ja,Jb,Jc,Jd,Jg],[JE,Je,Jl,Jj,Jc,Jh,Jf],[JE,Je,JW,Ja,Jj,Jh,Jf],[JE,Je,Ja,Jj,Ku,Jh,Jf],[0x3333303077777070,Je,Ja,Jb,Jc,Jd,Jg],[QK,Jb,Jc,Jd,Jg],[Jt,Je,Ja,Jj,Jc,Jh,Jg],[Jt,Je,Ja,Jb,Jc,Jd,VC],[Jt,Je,Ja,Jb,Jc,Jd,VD],[Jt,JY,Ja,Jb,Jc,Jd,Jg],[Jt,JZ,Ja,Jb,Jc,Jd,Jg],[Jt,Ja,Jb,Jw,Jc,Jd,Jg],[Jt,Ja,Jb,Jc,Jd,Kc,Jg],[Jt,Ja,Jb,Jc,Jn,Jh,Jg],[Jt,Ja,Jm,Jc,Jd,Jh,Jg],[Jt,Ji,Jb,Jc,Jd,Jh,Jg],[QL,Ja,Jb,Jc,Jd,Jg],[JK,Jx,Je,Ja,Jc,Jd,Jf],[JK,Jv,Je,Ja,Jb,Jc,Jf],[JK,Je,JW,Ja,Jb,Jd,Jf],[JK,Je,Ja,Jj,Jc,Jh,Jf],[JK,Je,Ja,Jj,Jc,Jf],[JK,Je,Ja,Jb,Jc,Jd,Jg],[JK,Je,Ja,Jb,Jc,Jn,Jf],[JK,Je,Ja,Jm,Jc,Jd,Jf],[QN,Je,Ja,Jb,Jc,Jd,Jf],[QO,Ja,Jb,Jc,Jd,Jg],[Jy,Ja,Jw,Jc,Jh,Jf],[Jx,Jl,Ji,Jc,Jd,Jh,Jf],[Js,Ja,Jj,Jc,Jh,Jg],[Js,Ja,Jb,JB,Jd,Jh,Jg],[Js,Ja,Jw,Jc,Jh,Jf],[Jv,Jl,Ji,Jb,Jc,Jh,Jf],[Ka,Jl,Ji,Jb,Jc,Jd,Jf],[Ka,Ja,Jo,Jb,Jc,Jd,Jf],[Ka,Ja,Jo,Jb,Jd,Jf],[Je,Qd,Jl,Ja,Jb,Jc,Jd],[Je,Kb,Ja,Jj,Jc,Jh,Jf],[Je,Jl,Ja,Jj,Jc,Jh,Jg],[Je,Jl,Ja,Jw,Jc,Jh,Jf],[Je,Jl,Ji,Jj,Jc,Jh,Jf],[Je,JW,Ja,Jj,Jc,Jh,Jf],[Je,JW,Ja,Jj,Jh,Jf],[Je,0xccccc0c0ddddd0d0,Ja,Jb,Jc,Jd,Jg],[Je,Jz,Ja,Jj,Jc,Jh,Jg],[Je,Jz,Ja,Jb,Jc,Jd,Kz],[Je,KL,Jb,Jc,Jd,Jh,Jg],[Je,Ja,Qi,Jj,Jc,Jh,Jf],[Je,Ja,Qj,Jj,Jc,Jh,Jf],[Je,Ja,Jo,QV,Jb,Jd,Jf],[Je,Ja,Jo,QX,Jb,Jd,Jf],[Je,Ja,Jo,Jj,Jb,KW,Jf],[Je,Ja,Jo,Jj,KR,Jd,Jf],[Je,Ja,Jo,Jj,Jc,Jh,Jf],[Je,Ja,Jo,Jj,Jh,Jf],[Je,Ja,Jo,Jb,KQ,Jd,Jf],[Je,Ja,Jj,JB,Jc,Jh,Jg],[Je,Ja,Jj,Jc,Jh,J7],[Je,Ja,Jj,Ku,Jh,Jf],[Je,Ja,Jb,Q2,Jc,Jd,Jg],[Je,Ja,Jb,0xf3f3f3f3f3f3a2a2,Jc,Jd,Jg],[Je,Ja,Jb,Va,Jc,Jd,Jg],[Je,Ja,Jb,Vc,Jc,Jd,Jg],[Je,Ja,Jb,KQ,Jc,Jd,Jf],[Je,Ja,Jb,JB,Jc,Jd,Kz],[Je,Ja,Jb,KT,Jd,Jh,Jg],[Je,Ja,Jb,Jc,Vu,Jd,Jg],[Je,Ja,Jb,Jc,Jd,0xffff3333fafa3232,Jg],[Je,Ja,Jb,Jc,Jd,0xfffff0f0aaffa0f0,Jg],[Je,Ja,Jb,Jc,Jd,0xfffff0f0eeeee0e0,Jg],[Je,Ja,Q0,Jc,Jh,Jf],[Je,Ja,Jc,Jh,Jg,Kz],[Je,KM,Jb,Jc,Jd,Jh,Jg],[JY,Jl,Ja,Jb,Jc,Jd,Jg],[JY,Jl,Ji,Jb,Jc,Jd,Jf],[JY,Jz,Ja,Jb,Jc,Jd,Jg],[JY,Ja,Jb,JB,Jc,Jd,Jg],[Kj,Ja,Jj,Jc,Jh,Jf],[JZ,Jl,Ja,Jb,Jc,Jd,Jg],[JZ,Jl,Ji,Jb,Jc,Jd,Jf],[JZ,Jz,Ja,Jb,Jc,Jd,Jg],[JZ,Ja,Jb,JB,Jc,Jd,Jg],[Kb,Ja,Jb,Jw,Jc,Jd,Jf],[Qh,Ja,Jb,Jc,Jd,Jg],[Jl,Ja,Jb,Jw,Jc,Jd,Jg],[Jl,Ja,Jb,Jc,Jd,Kc,Jg],[Jl,Ja,Jb,Jc,Jn,Jh,Jg],[Jl,Ja,Jm,Jc,Jd,Jh,Jg],[Jl,Ji,Jj,Jb,Jc,Jd,Jg],[Jl,Ji,Jb,Jc,Jd,Jh,Jg],[J5,Ja,Jb,Jm,Jd,Jg],[Jz,Ja,Jb,Jw,Jc,Jd,Jg],[Jz,Ja,Jb,Jc,Jd,Kc,Jg],[Jz,Ja,Jb,Jc,Jn,Jh,Jg],[Jz,Ja,Jm,Jc,Jd,Jh,Jg],[Jz,Ji,Jb,Jc,Jd,Jh,Jg],[KL,Jb,Jm,Jc,Jd,Jg],[KL,Jb,Jc,Jd,Jn,Jg],[Ja,J6,Jb,Jd,Jn,Jg],[Ja,QU,Jb,Jc,Jd,Jg],[Ja,Jo,Ji,Jb,Jd,Jh,Jg],[Ja,Jo,Jj,Jb,Jc,Jd,Jg],[Ja,Jo,Jj,Jb,Jd,Jg],[Ja,Jo,Jb,KR,Jd,Jg],[Ja,Jo,Jb,Jc,Jd,Jh,Jg],[Ja,Jo,Jb,Jd,KW,Jg],[Ja,Jo,Jb,Jd,Jh,Jg],[Ja,Jo,Jb,Jd,Jg,Kn],[Ja,Jo,Jb,Jd,Jg,Ko],[Ja,Kt,Jb,Jc,Jd,Jh,Jg],[Ja,Ji,Jj,Jc,Jh,Jg],[Ja,Jb,Q3,Jc,Jd,Jg],[Ja,Jb,Q4,Jc,Jd,Jn],[Ja,Jb,Q7,Jc,Jd,Jg],[Ja,Jb,Jw,JB,Jc,Jd,Jg],[Ja,Jb,Jm,KT,Jd,Jg],[Ja,Jb,Jm,Jc,Jd,Vw],[Ja,Jb,Jm,Jc,Jd,Kx],[Ja,Jb,Q8,Jc,Jd,Kx],[Ja,Jb,Vf,Jd,Jg],[Ja,Jb,Vj,Jd,Jg],[Ja,Jb,Vk,Jd,Jg],[Ja,Jb,JB,Jc,Jd,Kc,Jg],[Ja,Jb,JB,Jc,Jn,Jh,Jg],[Ja,Jb,KT,Jd,Jn,Jg],[Ja,Jb,Jc,Jd,Jn,Ky],[Ja,Jb,Jc,Jd,Vx,Ky],[Ja,Jw,Jc,Jh,Jg],[Ja,Jm,JB,Jc,Jd,Jh,Jg],[Ja,Jm,Jc,VB,Jg],[Ja,Jc,Jn,VA,Jg],[KM,Jb,Jm,Jc,Jd,Jg],[KM,Jb,Jc,Jd,Jn,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 736 [0x6dca3a3a32d1b35f,0x6767160133d1dc3d,0x1f4d3dc353d32b31,0x1376371373734d16,0xb64b320d32124d3a,0x53232323235d7b3e,0xb0d2d4beddd60d5d,0x3dd7b1b5dfdfd7b1,0x3046242a146d4bed,0x60305f017b040a2b,0x67b613a636d7b32c,0xb1b31b6762b62ba2,0xf1d1d7b62b6131b7,0x0f70f4b31d3bb80d,0xb90fbc2e2f3bd2f6,0x0435452b1480fec1,0x0615f012c0402ba2,0x2c3162b680f2c67b,0xc8b50731021a2b53,0x37b80f3030767b32,0x6d6060732c37b031,0xb0720a110f00f81f,0xfa0f1d2c12062b12,0x7d320d4c4f4c4fa0,0x17dc4fb0fa0f2b0f,0xb0d147d7d0147b0f,0x2125122d1b7a07a2,0x2b578d13dc8dc1f3,0xf2f3ba1a3134d63d,0xf2f7b3bfdb60df7b,0xbb60dfc0f7b3bf4f,0xf91fa1f7b3b60df3,0x03f2bba1f3b91fc0,0x3b2a0f3b3202f327,0x4b3b3132323234b4,0xfed3dd5d7b3b2323,0xb3bc0fd0f20f7b02,0x1b20f7b3bf4fd0f7,0x32302dd9ff2f7b3b,0x36b1fdcb1fd1f12f,0xf15f05fc80df3130,0x1f310ff0f22f7be0,0xf25f7b37b300f7b0,0x4b1b31be1ff1f311,0x3030c1f301b880df,0x303e1f613fd1f230,0x613036030f1f3031,0xf3f40df31b4b3603,0xdfe1f3b1f41ff40d,0xa23067b313036f40,0x62b53032c31b31b3,0x0d0f162b3562b02f,0x41a1f91f7b7103f2,0x3a605d17b20f20f0,0x6062ba3571e4f12f,0x3137b07213073060,0x0101f0f04025013f,0x32c7b6e0f22f325f,0x67b6722f2c3001f6,0x0f60dd147b0f0f27,0x2c017b072c7b37be,0x37b17b3601f7b81f,0x137b6371632c71ed,0x3201ff0f37d20f23,0x5b04b21750750532,0xb0605b020606011f,0x17207207a062b605,0x0730460f2b5762b5,0x0f4bd0fa3a30a303,0xf23234ba8d312f2b,0x17271470fa24b311,494022297431]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 279 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[16711920,Jp,Je,Ja,Jb,Jc,Jd],[KX,Jp,Je,Ja,Jb,Jc,Jd],[KF,Je,Ja,Jb,Jc,Jd,Jh,Jg],[KF,Ja,Jb,Jm,Jc,Jd,Jg],[KF,Ja,Jb,Jc,Jd,Jn,Jg],[JN,JO,Je,Ja,Jb,Jc,Jd],[JN,Jt,Je,Ja,Jb,Jc,Jd],[JN,Js,Ja,Jb,Jc,Jd,Jg],[JN,Je,Ja,Jb,Jc,KU,Jd],[JN,Je,Ja,Jb,Jc,Jd,Km],[JN,Je,Ja,Jc,Jd,Jh,Jg],[JN,Ja,Ji,Jb,Jc,Jd,Jg],[JN,Ja,Jb,Jc,Jd,Jn,Jg],[KG,Je,Ja,Jb,Jc,Jd,Jh,Jg],[KG,Ja,Jb,Jm,Jc,Jd,Jg],[KG,Ja,Jb,Jc,Jd,Jn,Jg],[JO,Jt,Je,Ja,Jb,Jc,Jd],[JO,Js,Ja,Jb,Jc,Jd,Jg],[JO,Je,Ja,KO,Jb,Jc,Jd],[JO,Je,Ja,Jb,Jc,Jd,Km],[JO,Je,Ja,Jb,Jc,Jh,Jg],[JO,Ja,Ji,Jb,Jc,Jd,Jg],[JO,Ja,Jb,Jm,Jc,Jd,Jg],[JL,Jp,Je,Ja,Jb,Jc,Jd],[JL,Je,Ja,Jb,Jc,Jd],[JL,Je,Ja,Jb,Jc,Jd,Jg],[Qw,Jp,Je,Ja,Jb,Jc,Jd],[4029739056,Je,Ja,Jb,Jc,Jd,J7],[4042272816,Je,Ja,Jb,Jc,Jd,Kv],[4092788736,Je,Ja,Jb,Jc,Jd,Kw],[4092850416,Je,Ja,Jb,Jc,Jd],[KY,Je,Ja,Jb,Jc,Jd],[4278251520,Jp,Je,Ja,Jb,Jc,Jd],[4281532416,Je,Ja,Jb,Jc,Jd,J7],[4294914096,Je,Ja,Jb,Jc,Jd],[KZ,Je,Ja,Jb,Jc,Jd],[Jp,JP,Je,Ja,Jb,Jc,Jd],[Jp,JT,Je,Ja,Jb,Jc,Jd],[Jp,Jk,Je,Ja,Jb,Jc,Jd],[Jp,Jk,Je,Ja,Jb,Jc,Jd,Jh],[Jp,JE,Je,Ja,Jb,Jc,Jd],[Jp,Jy,Je,Ja,Jb,Jc,Jd],[Jp,Js,Je,Ja,Jb,Jc,Jd],[Jp,Je,Jl,Ja,Jb,Jc,Jd],[Jp,Je,Jl,Ja,Jb,Jc,Jd,Jh],[Jp,Je,Ks,Ja,Jb,Jc,Jd],[Jp,Je,Ja,Ji,Jb,Jc,Jd],[Jp,Je,Ja,Jj,Jc,Jh],[Jp,Je,Ja,Jb,J3,Jc,Jd],[Jp,Je,Ja,Jb,Jc,JG,Jd],[Jp,Je,Ja,Jb,Jc,JM,Jd],[K0,Je,Ja,Jb,Jc,Jd],[4294966524,Je,Ja,Jb,Jc,Jd],[Qx,Ja,Jb,Jc,Jd,Jg],[J8,Je,Ja,Jb,Jc,Jd,Jg,Kn],[J8,Ja,Jb,Jm,Jc,Jd,Jg],[Qy,Ja,Jb,Jc,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 279) (nx := stop_x_6) (decHints stop_P 705 [0x1b4b37cec0df331f,0xf6d0df61af1b31b3,0x0df3d4d5b35b7d0d,0x5015031303612076,0x2012031606060601,0xda3a3a1613530301,0xd1a1dc0161f161f0,0x90df61f5ddd761fe,0x5676516743010ab5,0x60165a1641f6a616,0x62bcbaba36761610,0x5150d32b5d656d65,0x73ed176043031031,0x39b32304301316fd,0xf16d2bdd6159b3ab,0xf38f1b341f67590d,0x0313036371df202c,0x50cb05f81df2b1df,0x3b1df09606061cb0,0x049b0209b020398f,0xf123761f1dc1dc73,0xf9fdc1d7dc760f70,0x32376a127430105b,0x0373032313abd131,0x2fa3a9b5b6376161,0x0312120d321d323d,0x0f7370f173743031,0xb35b3cb656016368,0x2faf9f60f612740c,0xb37cfc0df6bda73d,0x35b35b35b25d0df1,0xa0fb0f35b3535b4b,0xf55b00f8d56e4f4b,0x0105b2eb290f4b10,0xb7d3e2f81f656043,0xf2f7c60af1b31b64,0xb1c8b68b43b590df,0xc38bab8b33c68b31,0xf1b40f11b7c5ab56,0xb2c0f1bf4f5ab240,0x9f1b31b61b31b321,0x5b28b38b38b438bf,0x5b2b9f214b7cb9f2,0x35b1c52a1f4b03f5,0xb7c265f4b1b91f4b,0xdf4b5b21c1b7c4b1,0x1b325c1f4b57c1d0,0x323df2f90f0bf1b3,0xf1f12f6267c3534b,0xdf5bd1f11b7c1b7c,0xf20fd0fe1f02f0d0,0x5f1bf0fd1f51b2c1,0xf55bdc0df35f22f5,0xc625f1b3232e1fe0,0x4b6eb34b00f3f1f7,0x2d4d7c31b310fe7f,0x7c357c7b11f7c232,0x17b2c7c1b7c626ad,0x7b13fe0f7c01f27c,0xf7c5205f1b7c55b2,0x11f23237c8d35b02,0x3b1f1b45f32f312f,0x2d0f1b13f40f25b2,0x0fd1f1b7c21b240f,0x1b4b15f37c4b1b22,0x55b21c1bad1b7c4b,0x1c52bd0df1bcd0df,0x1313720120504b51,0x2b65b9b3c271df30,0x70b2f3200a1df2b5,0x0505b014b603a1df,8613179410]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jq,JD,Je,Ja,Jb,Jd,Jf],[Jq,Jk,Jy,Je,Jb,Jc,Jd,Jf],[Jq,Jk,Je,Ja,Jb,Jc,Jd,Jg],[Jq,Jk,Je,Ja,Jm,Jc,Jd,Jf],[Jq,Jk,Je,Ji,Jb,Jc,Jd,Jf],[Jq,Ki,Je,Ja,Jb,Jc,Jd,Jf],[Jq,Jt,Je,Ja,Jb,Jc,Jd,Jg],[Jq,Js,Ja,Jb,Jc,Jd,Jg],[Jq,Je,Kb,Ja,Jb,Jc,Jd,Jf],[Jq,Je,Jl,Ja,Jb,Jc,Jd,Jg],[Jq,Je,Jl,Ja,Jm,Jc,Jd,Jf],[Jq,Je,Jl,Ji,Jb,Jc,Jd,Jf],[Jq,Je,Jz,Ja,Jb,Jc,Jd,Jg],[Jq,Je,Ja,Jo,Jb,Jc,Jd,Jf],[Jq,Je,Ja,Jo,Jb,Jd,Jf],[Jq,Je,Ja,Jb,JB,Jc,Jd,Jg],[Jq,Je,Ja,Jb,Jc,Jd,J7],[Jq,Je,Ja,Ql,Jc,Jd,Jf],[Jq,Je,Ja,Jc,Jd,Jg,Kn],[Jq,Kj,Ja,Jb,Jc,Jd,Jf],[Jq,Ja,Ji,Jb,Jc,Jd,Jg],[Jq,Ja,Jm,Jc,Jd,Jg],[0x0000f0f05050f0f0,Je,Ja,Jc,Jd,Jg],[J0,Jk,Je,Ja,Jb,Jc,Jd,Jf],[J0,Je,Jl,Ja,Jb,Jc,Jd,Jf],[J0,Ja,Jb,Jm,Jc,Jd,Jg],[J0,Ja,Jb,Jc,Jd,Jg],[JC,KH,Je,Ja,Jb,JA,Jd,Jf],[JC,Ja,Jb,Jm,Jc,Jd,Jg],[Qz,Je,Jl,Ja,Jb,Jd,Jf],[K3,Ja,Jb,Jm,Jc,Jd,Jg],[K3,Ja,Jb,Jc,Jn,Jg],[JP,Je,Ja,Jj,Jc,Jh,Jf],[JP,Je,Ja,Jb,KC,Jd,Jf],[JP,Je,Ja,Jb,Jd,Kl,Jf],[0x00ccf0fc00ccf0fc,Je,Ja,Jb,Jc,Jd,Jf],[JD,Jr,Je,Ja,Jb,Jd,Jf],[JD,Jx,Ja,Ji,Jb,Jd,Jf],[JD,Jv,Ja,Ji,Jb,Jd,Jf],[JD,Je,Ja,Ji,Jb,Jd,Jh,Jf],[JD,Je,Ja,Jj,Jb,Jd,Jf],[JD,Je,Ja,Jb,Jd,Jh,Jf],[JD,Ja,Ji,Jb,Jd,Jg],[JV,Je,J5,Ja,Jb,Jd,Jf],[QB,Je,Ja,Jb,Jc,Jd,Jf],[0x00fcfcfc00fcfcfc,Je,Ja,Jb,Jc,Jd,Jf],[JX,Je,Ja,J6,Jb,Jd,Jf],[K4,JU,Je,Ja,Jb,Jd,JH,Jf],[JT,Jk,Je,Ja,Jb,Jd,Jh,Jf],[JT,JE,Je,Ja,Jb,Jc,Jd,Jf],[JT,Je,Ja,Jj,Jc,Jh,Jf],[QC,Ja,Jb,Jc,Jd,Jg],[JJ,Je,Ja,Jb,Jc,Jd,Jg,Ko],[JJ,Ja,Jb,Jc,Jd,Jn,Jg],[KB,Ja,Jb,Jc,Jd,Jg],[JU,Ja,Jb,Jc,Jd,Jn,Jg],[Jr,Jk,Jy,Je,Jb,Jc,Jd,Jf],[Jr,Jk,Je,Ja,Jb,Jc,Jd,Jg],[Jr,Jk,Je,Ja,Jb,Jc,Jn,Jf],[Jr,Jk,Je,Ji,Jb,Jc,Jd,Jf],[Jr,Ki,Je,Ja,Jb,Jc,Jd,Jf],[Jr,Jt,Je,Ja,Jb,Jc,Jd,Jg],[Jr,Js,Ja,Jb,Jc,Jd,Jg],[Jr,Je,Kb,Ja,Jb,Jc,Jd,Jf],[Jr,Je,Jl,Ja,Jb,Jc,Jd,Jg],[Jr,Je,Jl,Ja,Jb,Jc,Jn,Jf],[Jr,Je,Jl,Ji,Jb,Jc,Jd,Jf],[Jr,Je,Jz,Ja,Jb,Jc,Jd,Jg],[Jr,Je,Ja,Jo,Jb,Jc,Jd,Jf],[Jr,Je,Ja,Jo,Jb,Jd,Jf],[Jr,Je,Ja,Jb,JB,Jc,Jd,Jg],[Jr,Je,Ja,Jb,Jc,Jd,J7],[Jr,Je,Ja,Jb,Jc,Vv,Jf],[Jr,Je,Ja,Jb,Jc,Jg,Ko],[Jr,Kj,Ja,Jb,Jc,Jd,Jf],[Jr,Ja,Ji,Jb,Jc,Jd,Jg],[Jr,Ja,Jb,Jc,Jn,Jg],[0x0f0f00005f5f0000,Je,Ja,Jb,Jc,Jg],[J1,Jk,Je,Ja,Jb,Jc,Jd,Jf],[J1,Je,Jl,Ja,Jb,Jc,Jd,Jf],[J1,Ja,Jb,Jc,Jd,Jn,Jg],[J1,Ja,Jb,Jc,Jd,Jg],[QG,Je,Jl,Ja,Jb,Jd,Jf],[K7,Ja,Jb,Jc,Jd,Jn,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 279) (nx := stop_x_6) (decHints stop_P 737 [0xf040631c6014b31f,0xbf23f423f42f32d3,0xf12a1442f470df22,0x1f85f35325bf831d,0x3234b34b60102426,0x5f7b3042a9cf0432,0x71df6233f42a33f9,0x0acf4b95f7b3b049,0x0402a35a5f32302a,0x603061df01382b5f,0x1df6375f7bc5f32c,0x1c3b353d5fa2a0b7,0x41f653564b3b634b,0x128b10634b1c3b3a,0xf342f95f23504302,0xb12429c2632c5fb5,0xa5f223f4b33f2b32,0x4b3d5f264b2b85f3,0x26e5f04719b71cb2,0x642b520106f5f7b4,0x6254b2b654b2b52b,0xf5f2b52b12029212,0xb2b2af606f2e5f4b,0x4b16f62ba62b5254,0x20792b030cb05052,0x12c190df404205b7,0x51674b1376131315,0x3b2bcf4b9b727197,0xb4b5b8cf1b8571df,0x3ba1b01c01c3b1b3,0x01306364b01eba1c,0x367b301301306016,0x010db3131b04af30,0x6311b04b3af63eb3,0x0f9b1f1b11ceb3af,0xc04164af31010193,0x4a1c0fe0df601b7e,0xf5af4207b02750f0,0xfb1fb1c1f980df6a,0x3b3cf52f5af7af4b,0x1bec52f6af4b1bec,0x137a0720402780df,0x3abcb6cb61df2013,0x1094f3e91dfa2a01,0x01018beb030f91df,0x9b02040131050102,0x62f6f0475907a020,0x4f207f26f426f36f,0xf931df152b1436fc,0x45dcaaf621b2731d,0x0463656eb6eb0105,0x3f53f2c60452bccf,0xc0448f3543f452b4,0x052b0dcf1b53fbb2,0x6f04052b6246f626,0xf67b064cf0160b55,0xb52b0ecf69af2c66,0x061b61bbb6276f62,0x2b290df32b62321b,0x05158b161b61bbb6,0x6f65636f53f26045,0x3f5159c5456366f5,0xaaf646fa2a26feb4,0xcb19b3eb376fa2a5,0x86f2c353baf04717,0x235a2a3250403103,0x6f5159505153eb2a,0xf3501dfa2abaf1b8,0x3601dfa2a525301d,0x27317b2d40423a1b,2050040161]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[K7,Ja,Jm,Jc,Jd,Jg],[J9,Je,Ja,Jc,Jh,Jf],[0x0fcf00cc0fcf00cc,Je,Ja,Jb,Jc,Jd,Jf],[QH,Je,Ja,Jb,Jc,Jd,Jf],[0x0fff0ccc0fff0ccc,Je,Ja,Jb,Jc,Jd,Jf],[KI,Je,Ja,Jo,Jb,Jd,Jf],[KJ,Je,Ja,Jb,Jc,Jd,Jh,Jf],[KJ,Ja,Jb,Jc,Jd,Jg],[KK,Je,Ja,Jo,Jb,Jd,Jf],[JS,Js,Ja,Jb,Jc,Jd,Jg],[JS,Je,Ja,KC,Jc,Jd,Jf],[JS,Je,Ja,KD,Jc,Jd,Jf],[JS,Ja,Jb,Jc,Jd,Jn,Jg],[0x3030ff303030ff30,Je,Ja,Jb,Jc,Jd,Jf],[0x30f000f030f000f0,Je,J5,Ja,Jb,Jd,Jf],[0x30ff000030ff0000,Je,Ja,J6,Jb,Jd,Jf],[0x30ff303030ff3030,Je,Ja,Jb,Jc,Jd,Jf],[Kq,Je,Kh,Jb,Jc,Jd,Jf],[Kq,Ja,Jb,Jm,Jc,Jd,Jg],[Kq,Ja,Jb,Jc,Jd,Jg],[QI,Je,Ja,Jb,Jc,Jd,Jf],[QJ,Je,Ja,Jb,Jc,Jd,Jf],[K9,Je,Ja,Jb,Jc,Jd,Jh,Jf],[Jk,JE,Je,Jb,Jc,Jd,Jh,Jf],[Jk,Jy,Je,Jj,Jb,Jc,Jd,Jf],[Jk,Jy,Je,Jb,Jc,Jd,Jh,Jf],[Jk,Jx,Je,Ja,Jc,Jd,Jh,Jf],[Jk,Jx,Ji,Jb,Jc,Jd,Jf],[Jk,Jv,Je,Ja,Jb,Jc,Jh,Jf],[Jk,Jv,Ji,Jb,Jc,Jd,Jf],[Jk,Ka,Je,Ja,Jb,Jc,Jd,Jf],[Jk,Je,JY,Ja,Jb,Jc,Jd,Jf],[Jk,Je,JZ,Ja,Jb,Jc,Jd,Jf],[Jk,Je,Ks,Jb,Jc,Jd,Jh,Jf],[Jk,Je,Ja,Jj,Jb,Jc,Jd,Jg],[Jk,Je,Ja,Jj,Jc,Jh,Jf],[Jk,Je,Ja,Jb,KE,Jc,Jd,Jf],[Jk,Je,Ja,Jb,Jw,Jc,Jd,Jf],[Jk,Je,Ja,Jb,J3,Jd,Jh,Jf],[Jk,Je,Ja,Jb,Jc,Jd,Qv,Jf],[Jk,Je,Ja,Jb,Jc,Jd,Jh,Jg],[Jk,Je,Ja,Jb,Jc,Jd,Kc,Jf],[Jk,Je,Ja,Jb,Jc,Jn,Jh,Jf],[Jk,Je,Ja,Jm,Jc,Jd,Jh,Jf],[Jk,Je,Ji,Jj,Jb,Jc,Jd,Jf],[Jk,Je,Ji,Jb,Jc,Jd,Jh,Jf],[Jk,Ja,Jb,Jm,Jc,Jd,Jg],[Jk,Ja,Jb,Jc,Jd,Jn,Jg],[Jk,Ji,Jb,Jc,Jd,Jg],[Qa,Je,Ja,Jb,Jc,Jd,Jh,Jf],[Ki,Je,Ja,Jj,Jb,Jc,Jd,Jf],[Ki,Je,Ja,Jb,Jc,Jd,Jh,Jf],[JQ,Js,Ja,Jb,Jc,Jd,Jg],[JQ,Je,Ja,Jb,Jc,KV,Jf],[JQ,Je,Ja,Jb,Jc,Kl,Jf],[JQ,Ja,Jb,Jm,Jc,Jd,Jg],[Kr,Je,J4,Jb,Jc,Jd,Jf],[Kr,Ja,Jb,Jc,Jd,Jn,Jg],[Kr,Ja,Jb,Jc,Jd,Jg],[JE,Je,Jl,Jb,Jc,Jd,Jh,Jf],[JE,Je,Jl,Jb,Jc,Jd,Jf],[JE,Je,JW,Ja,Jb,Jd,Jh,Jf],[JE,Je,Ja,Jj,Jc,Jh,Jf],[JE,Je,Ja,Jb,J3,Jc,Jd,Jf],[JE,Je,Ja,Jb,Ku,Jd,Jh,Jf],[QK,Je,Jb,Jc,Jd,Jf],[Jt,Je,Ja,Jj,Jb,Jc,Jd,Jg],[Jt,Je,Ja,Jb,Jc,Jd,Jh,Jg],[Jt,Ja,Jb,Jm,Jc,Jd,Jg],[Jt,Ja,Jb,Jc,Jd,Jn,Jg],[Jt,Ji,Jb,Jc,Jd,Jg],[0x33f300f033f300f0,Je,Ja,Jb,Jc,Jd,Jf],[QL,Je,Ja,Jb,Jc,Jd,Jf],[JK,Je,Ja,Jb,Jc,Jd,Jh,Jf],[JK,Je,Ja,Jb,Jc,Jd,Jf],[0x3f330f003f330f00,Je,Ja,Jb,Jc,Jd,Jf],[QO,Je,Ja,Jb,Jc,Jd,Jf],[Jy,Je,Ja,Jj,Jc,Jh,Jf],[Jy,Ja,Jb,Jw,Jc,Jd,Jf],[0x5050101050501010,Kf,Ja,Jb,Jc,Jd,Jf],[Jx,Je,Jl,Ja,Jc,Jd,Jh,Jf],[Jx,Je,J5,Ja,Jb,Jd,Jf],[Jx,Je,Ja,Jb,Jc,Jd,Kv],[Jx,Kf,Ja,Jb,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 279) (nx := stop_x_6) (decHints stop_P 750 [0xdfa8af275127531f,0xf25b8a1b7f0df5f0,0xc1bbb2b5bcaf1b63,0x2b8b2b0daf7302b3,0xf303096f767b32c0,0xf143162f34207b9a,0xc37b07662f307430,0x30475f6060a6f732,0x02b5312bab162104,0xf019354650f4505b,0x0291df3219b121a8,0xc0770df2b030431a,0x0f2b0a7ec0a02b03,0x1b413750f48b2b75,0x512b042bb6f6ca2b,0x101912b04012b561,0x2b012b040b6f1512,0xb72b0211df66c014,0x1f173f42c311df73,0xe1f15af83ffaf02d,0x1f14072f172f93f0,0x3f07c4f04a3f0c4f,0xdf04b3f0c4470dfa,0x32320c4fb3f07470,0xd3f2bf23c6f90f10,0xb40d6f1f6f07f530,0x117f04f3043202f8,0x273f3b0c4b32c3f0,0x6f72f82fd40df18f,0xb3b0cd40dfc3f0ce,0xd40dffafd6f1b3b1,0x6af1bfd40dfcaf0c,0x3f43a3c0f1420d0f,0xbf83f02e6f0117f9,0x62f2a1f14220f741,0x192fe3ff3f3bf420,0x0192f4290f140c3f,0x3f45ce3f4bd0df14,0x82f0104fc4fdb0cf,0xf13bfc6f0b3fa3f2,0x02b0304512f14082,0xe5f92f23ff3f7142,0xe3f7074020420350,0xf04f714baf92f26f,0x0c21df4236f42f3b,0x2d21df0130405f74,0x43510415fd21df14,0xa245bec42b406a10,0x1958f651cb15108b,0x3c2b1206461678f7,0x04a12b1a04ae21df,0x12e21df191015142,0x14f7b01b14201a40,0x7b2c2151411be0f1,0xfbc222f127f7b01b,0x7f961df1b231df73,0x4fbc25b3bfbfebf2,0xb052f5bbc23bfaf1,0xf1b47b83f1b01b01,0xb1b431dff0f1231d,0xa31df3a61df15b25,0xf21a2bab24bfdc01,0x37f47f57f6bfa51d,0x3135e2f1d5d4bf10,0x85f57f70716272b1,0x0f761f2af37f761f,0x47f17a1216273516,0xdc7dd301df37faaf,0xfed766bf37101dc1,0xc4b4131ecad4f470,0xbb7bf31df7bb7a06,0x001f540df3b7b87f,0xf02077f27b05fb13,0xf97f7b67fa7f540d,0x3b2cfb540df9bf7b,0x7b540dfbb3b8bfbb,0xc08b570dfa0540df,0xb3b941df33c1ba06,0x2f3babf33b32f7f1,0x3f3b31fcf6132327,0x7b63b4b2b60abf69,0x2b6060a60a67fb7f,20178142539]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jx,Jl,Ji,Jb,Jc,Jd,Jf],[Jx,Ja,Jo,Ji,Jb,Jd,Jf],[Jx,Ja,Kt,Jb,Jc,Jd,Jf],[Jx,Ja,Qk,Jb,Jc,Jd,Jf],[Jx,Ja,Ji,Jc,Jd,Jh,Jf],[0x5151000051510000,Kg,Ja,Jb,Jc,Jd,Jf],[Js,Ka,Ja,Jb,Jc,Jd,Jf],[Js,Je,Ja,Jj,Jc,Jh,Jf],[Js,Ja,Ji,Jb,Jc,Jd,Jh,Jf],[Js,Ja,Jj,Jb,Jc,Jd,Jg],[Js,Ja,Jb,Jw,Jc,Jd,Jf],[Js,Ja,Jb,JA,Jc,Jd,Jg],[Js,Ja,Jb,JB,Jd,Jg],[Js,Ja,Jb,Jc,Jd,JH,Jg],[Js,Ja,Jb,Jc,Jd,Jh,Jg],[Js,Ja,Jb,Jc,Jd,Jg,Km],[Js,Ja,Jb,Jc,Jd,Jg,Kn],[Js,Ja,Jb,Jc,Jd,Jg,Ko],[Jv,Je,Jl,Ja,Jb,Jc,Jh,Jf],[Jv,Je,Ja,J6,Jb,Jd,Jf],[Jv,Je,Ja,Jb,Jc,Jd,Kw],[Jv,Kg,Ja,Jb,Jc,Jd,Jf],[Jv,Jl,Ji,Jb,Jc,Jd,Jf],[Jv,Ja,KN,Jb,Jc,Jd,Jf],[Jv,Ja,Jo,Ji,Jb,Jd,Jf],[Jv,Ja,Kt,Jb,Jc,Jd,Jf],[Jv,Ja,Ji,Jb,Jc,Jh,Jf],[Ka,Je,Jl,Ja,Jb,Jc,Jd,Jf],[Ka,Ja,Ji,Jb,Jc,Jd,Jf],[0x5555555500004444,Je,Ja,Jb,Jc,Jd],[0x5555555504040404,Je,Ja,Jb,Jc,Jd],[Je,Qd,Ja,Jb,Jc,Jd],[Je,JY,Jl,Ja,Jb,Jc,Jd,Jf],[Je,JZ,Jl,Ja,Jb,Jc,Jd,Jf],[Je,Kb,Ja,Jj,Jb,Jc,Jd,Jf],[Je,Kb,Ja,Jb,Jc,Jd,Jh,Jf],[Je,Qf,Ja,Jb,Jc,Jd,Jh,Jf],[Je,Qh,Ja,Jb,Jc,Jd,Jf],[Je,Jl,Ja,Jj,Jb,Jc,Jd,Jg],[Je,Jl,Ja,Jj,Jc,Jh,Jf],[Je,Jl,Ja,Jb,KC,Jd,Jf],[Je,Jl,Ja,Jb,KE,Jc,Jd,Jf],[Je,Jl,Ja,Jb,Jw,Jc,Jd,Jf],[Je,Jl,Ja,Jb,Jc,Jd,Qv,Jf],[Je,Jl,Ja,Jb,Jc,Jd,Jh,Jg],[Je,Jl,Ja,Jb,Jc,Jd,Kc,Jf],[Je,Jl,Ja,Jb,Jc,Jn,Jh,Jf],[Je,Jl,Ja,Jb,Jd,Kl,Jf],[Je,Jl,Ja,Jm,Jc,Jd,Jh,Jf],[Je,Jl,Ji,Jj,Jb,Jc,Jd,Jf],[Je,Jl,Ji,Jb,Jc,Jd,Jh,Jf],[Je,Jl,Jb,Vd,Jc,Jd,Jf],[Je,JW,Ja,Jb,Jc,Jd,Jh,Jf],[Je,JW,Ja,Jb,Jd,Jh,Jf],[Je,JW,Ja,Jb,Jd,Jf],[Je,0xcc00fcf0cc00fcf0,Ja,Jb,Jc,Jd,Jf],[Je,J5,Ja,Jb,Jm,Jd,Jf],[Je,J5,Ja,Jb,0xfcf0fff0fcf0fff0,Jd,Jf],[Je,J5,Ja,Jb,Kk,Jd,Jf],[Je,J5,Ja,Jb,Jd,Jg],[Je,0xccc0fff0ccc0fff0,Ja,Jb,Jc,Jd,Jf],[Je,Ks,Ja,Jj,Jc,Jh,Jf],[Je,Jz,Ja,Jj,Jb,Jc,Jd,Jg],[Je,Jz,Ja,Jb,Jc,Jd,Jh,Jg],[Je,KL,Jb,Jc,Jd,Jg],[Je,Ja,Qi,Jb,Jc,Jd,Jh,Jf],[Je,Ja,Qj,Jb,Jc,Jd,Jh,Jf],[Je,Ja,J6,Jb,Jd,Jn,Jf],[Je,Ja,J6,Jb,Jd,0xffffcf00ffffcf00,Jf],[Je,Ja,J6,Jb,Jd,Kd,Jf],[Je,Ja,J6,Jb,Jd,Jg],[Je,Ja,0xcf0fcc00cf0fcc00,Jb,Jc,Jd,Jf],[Je,Ja,QU,Jb,Jc,Jd,Jf],[Je,Ja,0xcfcfcf00cfcfcf00,Jb,Jc,Jd,Jf],[Je,Ja,Jo,Ji,Jb,Jd,Jh,Jf],[Je,Ja,Jo,Jj,Jb,Jc,Jd,Jf],[Je,Ja,Jo,Jj,Jb,Jd,Jf],[Je,Ja,Jo,Jb,KR,Jd,Jf],[Je,Ja,Jo,Jb,Jc,Jd,Jh,Jf],[Je,Ja,Jo,Jb,Jd,KW,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 279) (nx := stop_x_6) (decHints stop_P 696 [0xb7f3b47bb043b31f,0xb6043b6306010174,0xf65ac603ba03b603,0xbb234a3fb7f6480d,0x3212b34b4eba3050,0xbbf323234b34b00f,0xdb313404b3224f32,0x635db3013db30343,0x34bbf6316db3b24f,0xc7f3012601404104,0x14051314094b0476,0x231205b424b62feb,0x0f32723c7feb624f,0x7eb1647131474310,0x27234b6437351343,0xd7f7b33b64273124,0x5030d9f130d9f7bf,0x43b020a305020a30,0xb300bbb4bbd7f047,0x1730bb3601301062,0xd7f3d70df32ac036,0x0f17b10320246b3f,0x28d305b03cbf7b31,0xbdbf151df3c6fcbf,0xb2050ab5ab205b25,0x21b20bf1be7fab25,0x67b3239cf971df23,0xfcf32c353ccf48f5,0x140f7f420f7f3040,0xdf64058f1313225f,0x61df0381df64f650,0x3b23234f04162bac,0xb50df34f7b08f44f,0xf8bf87f3b23b0c3b,0x0df14f3b1b3bb50d,0xdf7bb50df63f3bb5,0x1032477b7013fb50,0x1df650df3bf4f17b,0x2408f0182b32b538,0x7bc91df03f17b106,0xbf2021fa2f54f68f,0xf221f10f7434f109,0x2fcd0df14010841d,0x54f2d707b3b97f2a,0x4f650df3b7bbba7f,0x7f7bb7f44f0db016,0xb44f101b68fcbf0d,0x2bb143b0c3b11f17,0xb35f17af7b0ebffb,0xd9f2c17b077f7b07,0xc0df2d12d7b2dfbf,0xc23ba8b2c7bd9f0d,0x46c0a0a06078f1a6,0x070df9b78f06c403,0xb3b26c46c40a41a0,0x2d6f3b5b3bc21df1,0x1df0a81df3235b3b,0xf25b0cf11cf013d6,0x074f88fd81dfe81d,0x0cf10331df20a2b5,0xf30798ff81df081f,0xd0dfa80df18f762c,0xf31d0df3cf124140,0x3c0843cd9f03c0a8,0x2bb2b12b0a8f7cb0,0xb43c4a291df13c50,0xb01bb8f30363c402,0x2ba0e61dfc8f3137,0xf0101d8f328f8b46,0x2c7b65cf6cf3661d,0xf2c30691df77cf63,0x1df151df767b676c,0x747b028ff01df279,0x37b5cf60891df32f,470139]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Je,Ja,Jo,Jb,Jd,Jh,Jf],[Je,Ja,Kt,Jb,Jc,Jd,Jh,Jf],[Je,Ja,Ji,Jj,Jc,Jh,Jf],[Je,Ja,Jj,Jb,JB,Jc,Jd,Jg],[Je,Ja,Jj,Jb,Jc,Jd,J7],[Je,Ja,Jj,Jb,Jc,Vy,Jf],[Je,Ja,Jj,Vb,Jc,Jd,Jf],[Je,Ja,Jj,J3,Jc,Jh,Jf],[Je,Ja,Jj,Jc,JG,Jh,Jf],[Je,Ja,Jj,Jc,JM,Jh,Jf],[Je,Ja,Jj,Jc,Jh,Jg],[Je,Ja,Jb,Q0,Jc,Jd,Jf],[Je,Ja,Jb,0xf0ffa0aaf0ffa0aa,Jc,Jd,Jf],[Je,Ja,Jb,0xf0ffc0ccf0ffc0cc,Jc,Jd,Jf],[Je,Ja,Jb,0xf0fff0fcf0fff0fc,Jc,Jd,JH,Jf],[Je,Ja,Jb,0xf333f000f333f000,Jc,Jd,Jf],[Je,Ja,Jb,Q3,Jc,Jd,Jf],[Je,Ja,Jb,Q4,Jc,Jd],[Je,Ja,Jb,0xfafa00fafafa00fa,Jc,Jd,Jf],[Je,Ja,Jb,Q7,Jc,Jd,Jf],[Je,Ja,Jb,0xfafac8c8fafac8c8,Jc,Jd,Jf],[Je,Ja,Jb,Jm,Jc,Jd,Kv],[Je,Ja,Jb,Qr,Jd,Kd,Jf],[Je,Ja,Jb,0xfc00fcfcfc00fcfc,Jc,Jd,Jf],[Je,Ja,Jb,Va,Jc,Jd,Jf],[Je,Ja,Jb,0xfcfc00fcfcfc00fc,Jc,Jd,Jf],[Je,Ja,Jb,0xfcfca8a8fcfca8a8,Jc,Jd,Jf],[Je,Ja,Jb,0xfcfcfc00fcfcfc00,Jc,Jd,Jf],[Je,Ja,Jb,JA,Jc,Jd,0xffff00fcffff00fc,Jf],[Je,Ja,Jb,Vf,Jd,Jf],[Je,Ja,Jb,Qs,Kk,Jd,Jf],[Je,Ja,Jb,Vj,Jd,Jf],[Je,Ja,Jb,Vk,Jd,Jf],[Je,Ja,Jb,JB,Jc,Jd,Jh,Jg],[Je,Ja,Jb,KT,Jd,Jg],[Je,Ja,Jb,Jc,0xff0fcc0cff0fcc0c,Jd,Jf],[Je,Ja,Jb,Jc,0xff303030ff303030,Jd,Jf],[Je,Ja,Jb,Jc,0xff33f030ff33f030,Jd,Jf],[Je,Ja,Jb,Jc,0xfff0ccc0fff0ccc0,Jd,Jf],[Je,Ja,Jb,Jc,Jd,Vw],[Je,Ja,Jb,Jc,Jd,Jn,Kw],[Je,Ja,Jb,Jc,Jd,0xfffff0f0aaaaa0a0],[Je,Ja,Jb,Jc,Jd,Jh,J7],[Je,Ja,Jb,Jc,Jd,Jh,Jg,Km],[Je,Ja,Jb,Jc,Jd,0xffffffff00000f00],[Je,Ja,Jb,Jc,Jd,Kv,Kx],[Je,Ja,Jb,Jc,Jd,Kv,0xfffffffff0f0fcfc],[Je,Ja,Jb,Jc,Jd,0xffffffff0000eeee],[Je,Ja,Jb,Jc,Jd,J7,0xfffffffff0fcf0fc],[Je,Ja,Jb,Jc,Jd,J7,0xffffffffffff00cc],[Je,Ja,Jb,Jc,Jd,Kw,Ky],[Je,Ja,Jb,Jc,Jd,Kw,0xffffffffffff0c0c],[Je,Ja,Jb,Jc,Jd,0xffffffff0e0e0e0e],[Je,Ja,Jb,Jc,Jd,Jg,Kx],[Je,Ja,Jb,Jc,Jd,Jg,VC],[Je,Ja,Jb,Jc,Jd,Jg,Ky],[Je,Ja,Jb,Jc,Jd,Jg,VD],[Je,Ja,Jb,Jc,Jd,Jg,0xffffffffeaeaeaea],[Je,Ja,Jb,Jc,Jd,Jg,0xffffffffeeeeaaaa],[Je,Ja,Jb,Jc,Jd,Jg,Kz],[Je,Ja,Jb,Jc,Jd,Kx]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 279) (nx := stop_x_6) (decHints stop_P 462 [0xa90dfdbf7b07b31f,0xbeaf2c017b0991df,0xdf7ba90df7b67cf7,0xbc91df303645fa90,0xf3232ac33b313207,0x82f44f3d70dfd91d,0x323233af1b7cf28f,0x40171df3db1a1df2,0xb3bdb761dff61df7,0x03b28cf63ebdb4bd,0x1b3b23bab03b523c,0xf33b4b1bfc1bf73f,0x1b0c1b3b4b1bd21d,0x239f9bd91df21bcd,0x2c3f4b34f9b5b24f,0x71df9b29b4bf30cf,0xb3bdb24b3761df26,0xb31bdb571dfbb3bd,0x102bb8b4b5107501,0x90dfa08b570df1b0,0x0490df0505e91df4,0x7202015f91df0ab5,0x00a1df890df2b12b,0xf312042b132b04b2,0x06c48ba064b2b0b2,0xc3b090dfc61df303,0x3b131210090dfbb5,0x123b501b014eb104,0xa1df71c0348b5f8f,0x249f5b08a1df7207,0xf2b5009f19fc7f1b,0xd1404f0df20a761d,0x6071df3029f7e8f7,0xfb4b1c71f01c2b47,0xb91f1b14b11bfb1b,0x5b3a1df01c54bbb4,0x7ab1303094f67207,0xf4b3fb4b7514c15b,0x03691f1b8b1cbb8c,0x3134b071df6680df,0x8b20605b05b471df,0x8b35b068b3c8b603,0x038b6531c38b61b6,0xb060ab05068b38b6,0x1305bf35b3a60305,0xb656030ab6564303,0xb4302b130731df3a,0xb060603041f61609,0x0df6870df60308b9,0xf6313031cf41f687,0xf06430f61df3671d,138278187698]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Je,Ja,Jb,Jc,Jd,Ky],[Je,Ja,Jb,Jc,VB,Jg],[Je,Ja,Jb,Ku,Jd,Jh,Jf],[Je,Ja,Jw,Jc,Jh,Jf],[Je,Ja,Jc,Jd,VA,Jg],[Je,KM,Jb,Jc,Jd,Jg],[Kf,Ja,Jb,Jm,Jc,Jd,Jf],[Kf,Ja,Jb,Q8,Jc,Jd,Jf],[Kf,Ja,Jb,Jc,Jd,Jg],[Kf,Ja,Jb,Jc,Jd,Kx],[JY,Ja,Ji,Jb,Jc,Jd,Jf],[JY,Ja,Jb,Jc,Jd,Jg],[Kj,Ja,Jj,Jb,Jc,Jd,Jf],[Kj,Ja,Jb,Jc,Jd,Jh,Jf],[Kg,Ja,Jb,Jc,Jd,Jn,Jf],[Kg,Ja,Jb,Jc,Jd,Vx,Jf],[Kg,Ja,Jb,Jc,Jd,Jg],[Kg,Ja,Jb,Jc,Jd,Ky],[JZ,Ja,Ji,Jb,Jc,Jd,Jf],[JZ,Ja,Jb,Jc,Jd,Jg],[Qe,Ja,Jb,Jc,Jd,Jn,Jf],[Qe,Ja,Jb,Jc,Jd,Jg],[Qg,Ja,Jb,Jm,Jc,Jd,Jf],[Qg,Ja,Jb,Jc,Jd,Jg],[J4,Ja,Jb,Jc,Jd,Jn,Jg],[QR,Ja,Jb,Jm,Jc,Jd,Jg],[Jl,Ja,Jb,Jm,Jc,Jd,Jg],[Jl,Ja,Jb,Jc,Jd,Jn,Jg],[Jl,Ji,Jb,Jc,Jd,Jg],[Kh,Ja,Jb,Jm,Jc,Jd,Jg],[QS,Ja,Jb,Jc,Jd,Jn,Jg],[Jz,Ja,Jb,Jm,Jc,Jd,Jg],[Jz,Ja,Jb,Jc,Jd,Jn,Jg],[Jz,Ji,Jb,Jc,Jd,Jg],[Ja,KN,Jb,Jc,Jd,Jg],[Ja,Jo,Ji,Jb,Jd,Jg],[Ja,Jo,Jb,Jc,Jd,Jg],[Ja,Jo,Jb,Jd,Jg],[Ja,Kt,Jb,Jc,Jd,Jg],[Ja,Qk,Jb,Jc,Jd,Jg],[Ja,Ji,Jj,Jb,Jc,Jd,Jg],[Ja,Ji,Jb,Jc,Jd,Jh,Jg],[Ja,Ji,Jb,Jc,Jd,Jg,Kn]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 279) (nx := stop_x_6) (decHints stop_P 567 [0x6050ab94f0ab031f,0x4b27cb15b759fcb1,0xceb961df4b1b11b4,0xbbf28abf255f1b11,0x4b08fa3a39fe60df,0xdf234bae60df2e6f,0xdf9b712e60df2e60,0x72b1df15157151b1,0x30b37638f303b1df,0x4b2b084f32020b2f,0x284f060320120506,0xdf2b37303203205b,0x12029212362bf971,0xf6acf2d3f4b9cfcb,0x64b3b71df2cb831d,0xbcfbb3ebdb4bdb3b,0x8b1cbbbcf4b3fb4b,0xf603094f38665f1b,0x501020103030da1d,0x050abda1df0ab060,0x15607f48f5605056,0xbf6febccf5ab9b05,0xb39beb931df6dcf9,0x191431386eb3ecf9,0x130b3142b0cb1210,0x19b1a4019b0151a4,0x0941df3209b02015,0x2b011b30e21df305,0x05012b012b52b513,0x7620311df2b050cb,0x5f21f433f54f7471,0xa0209b020350741f,0x43fa2f04707f31df,0x4f7410140486f21f,0xb0507453f95f68f6,0xb6f6060211df650c,0x0a0a13190a606020,0x620111df2b050351,0x6f74fa5fd81df707,0xf21dfa0206203500,0x501df74f46f88f17,0x209076e81df30710,0x101010107060cb10,0xc8f747205016b8f3,0x0740456fb5f791df,0x96f691df71010101,0x991dfd8fa6f891df,0x1dffda91df66fc5f,0xf3720c9f05080fb9,0x03a019b05076c91d,0x303104f64f301026,0x1df6350432d8fc8f,0x81df1203bf68f2d9,0x1df791dfb8f56bfe,0x235b120262f4af99,0x8d321234206d91df,0x5106a91df7310307,410371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[Ja,Ji,Jb,Jc,Jd,Jg,Ko],[Ja,JI,Jb,Jc,Jd,Jn,Jg],[Ja,QZ,Jb,Jc,Jd,Jn,Jg],[Ja,KO,Jb,Jc,Jd,Jn,Jg],[Ja,KO,Jm,Jc,Jd,Jg],[Ja,Jb,KP,Jm,Jc,Jd,Jg],[Ja,Jb,KP,Jc,Jd,Jg],[Ja,Jb,Qq,Jc,Jd,Jg],[Ja,Jb,Q6,Jm,Jc,Jd,Jg],[Ja,Jb,Jw,Jc,Jd,Jg],[Ja,Jb,Jm,JF,Jc,Jd,Jg],[Ja,Jb,Jm,JB,Jc,Jd,Jg],[Ja,Jb,Jm,Jc,KU,Jd,Jg],[Ja,Jb,Jm,Jc,Jd,JH,Jg],[Ja,Jb,Jm,Jc,Jd,Jg,Km],[Ja,Jb,Jm,Jc,Jd,Jg,Ko],[Ja,Jb,JA,Jc,Jd,Jn,Jg],[Ja,Jb,Vg,Jc,Jd,Jg],[Ja,Jb,KS,Jc,Jd,Jn,Jg],[Ja,Jb,KS,Jc,Jd,Jg],[Ja,Jb,JB,Jc,Jd,Jn,Jg],[Ja,Jb,Jc,Vt,Jd,Jg],[Ja,Jb,Jc,KU,Jn,Jg],[Ja,Jb,Jc,Jd,Jn,Jg,Km],[Ja,Jb,Jc,Jd,Jn,Jg,Kn],[Ja,Jb,Jc,Jd,Vz,Jg],[Ja,Jb,Jc,Jd,Kc,Jg],[Ja,Jb,Jc,Jn,Jh,Jg],[Ja,Jm,Jc,Jd,Jh,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 279) (nx := stop_x_6) (decHints stop_P 427 [0x6b91df731020731f,0x209b020406420310,0x204a30139034daf3,0x19b1276132a2b235,0x60df1a1a7701df32,0x1b2b9072b759f276,0x72b0901b72b0372b,0xb6010720cb907972,0xb62b6040265db292,0x7fdb381df1a313ac,0xcba31df6a81df9b1,0x1f9b03db0a339f9b,0x5a09bdb31a1df9b4,0x26fe0df02b560cba,0x5f49f7cb03505096,0x7146216f09f72b3d,0xce0dfa5676acba5a,0x12b012b4621672b1,0x053cb36417141013,0x6914e8f1053cb316,0xb62b53cb324b1201,0x12a405130642053c,0x4040121f8f0518b4,0x8c7a905079279a01,0x09f76f19f0350797,0x507a0209b02601df,0xa1b1df157175b7a0,0x429f104317560df7,0x301239b31269b691,0x9b3269b6437eb351,0x1df1021520401623,0x21292f1b21f5107a,0x202537f674f431df,0xf54c21b309f8a1df,0xb47f388f2e3f4ba2,0x512eb319f426d52e,0xf6d81df2f3f1b54f,0x1d2f21b649f42557,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 438 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[KF,Je,Ja,Jb,Jc,Jd,Jg],[JN,Je,Ja,Jb,Jc,Jd,Jg],[KG,Je,Ja,Jb,Jc,Jd,Jg],[JO,Je,Ja,Jb,Jc,Jd,Jg],[Jp,Je,Ja,Jb,Jc,Jd],[Jp,Je,Ja,Jb,Jc,Jd,Jh],[0x00000f0000000f00,Je,Ja,Jb,Jc,Jd,Jf],[0x0000330000003300,Je,Ja,Jb,Jc,Jd,Jf],[Qx,Je,Ja,Jb,Jc,Jd,Jf],[J8,Jx,Je,Ja,Jb,Jc,Jd,Jf],[J8,Je,Ja,Jb,Jm,Jc,Jd,Jf],[J8,Je,Ja,Jb,Jc,Jd,Jg],[Qy,Je,Ja,Jb,Jc,Jd,Jf],[Jq,JP,Je,Ja,Jb,Jc,Jd,Jf],[Jq,Jk,Je,Ja,Jb,Jc,Jd,Jf],[Jq,Jy,Je,Ja,Jb,Jc,Jd,Jf],[Jq,Js,Je,Ja,Jb,Jc,Jd,Jf],[Jq,Je,Jl,Ja,Jb,Jc,Jd,Jf],[Jq,Je,Ja,Ji,Jb,Jc,Jd,Jf],[Jq,Je,Ja,Jb,Jc,JG,Jd,Jf],[Jq,Je,Ja,Jb,Jc,JM,Jd,Jf],[Jq,Je,Ja,Jb,Jc,Jd,Jg],[Jq,Je,Ja,Jm,Jc,Jd,Jf],[J0,Je,Ja,Jb,Jm,Jc,Jd,Jf],[J0,Je,Ja,Jb,Jc,Jd,Jf],[K2,Je,Ja,Jb,JA,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 620 [0xd1210cb05079f09d,0x10160d3017dd18b5,0x590df70cb1cb4ccb,0x0f660df59bcb2cb7,0x99fd2f6d660dfcb8,0x60f12b61590df7cb,0xd61d762b770fcbfd,0x1df012df0d30df0e,0x2f0db9b020cb05eb,0x1f9b7690f30700fe,0xf7cb9b59b09b19b5,0x1f8de4f560df27f9,0x19b1f9f71a3bd9b8,0x37d9b7f9f310fb0f,0x1dfab21279beda0f,0xe1f4d91fc0ff2fd9,0xec0df22f11f55b3d,0xdf01fb9f5b9f2f0f,0x40f240f05f20ffc0,0x240f240f5b9f5b9f,0x5f1b25f54c5b240f,0x535f40f5e0f13f21,0xf5b05012fdc0df5b,0xb00b0505b04caf1d,0x032f7400b0505b05,0xc03b5ccf00b05072,0x203b3c03b41fbcf3,0xb0502b65112df04b,0x1df580df201e1df2,0x4b600af580df2b3e,0x509312df0580df20,0x7a02df302df20cb0,0xb0205b20af05f1df,0xb00b0506b20145f2,0x5d0df5b24cdf1df5,0xb4b6ba226f3b05b0,0xf3b2f5f4b1c03b43,0xb3b4b5bd5f1c0be5,0xdf5c8b5c45c1c3b4,0xdfad5c045c010941,0xdf8283b5c4b32c40,0x5c55f7d0df65fc40,0x4b3b4b3bc40df1af,0x12c40df0c5cc40df,0x3f4b3b35043b26b2,0xb24267d0df3b2322,0x3234b34b34b60128,0x20e91df3b675f34b,0x3b43b7a25b1df3b0,0xf3b232a50dffb3b0,0xba50df42f7b85f33,0x3ba50df83b23b5c3,0x0dfbb3ba50df3b4b,0x212010512df27ba5,0x3ac32cc33b350430,0xf65f33f3480df06f,0x63236d0df4bb5fa5,0x3b4b1c02424b6012,0xbc2f014b1cbd0df3,0xc4b3b4b1c0cd1cd4,0x129612df21ccd4b5,0xf21402df2024cb02,0xfcb5b75f216fcb06,0xd0df395f21af4b42,0x4b3c5f22afcb2cbc,0x6f370df20b2429c2,0xf255f4b85f2b32b1,0x2370df234b2b370d,0xc6408652012370df,0xb54b2b52bfe0df63,0x4282920212ab64b2,0xf2b52b5af5b25b02,0x5254b2b5b3af4b4a,0xa4b3b56c4083b55b,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[K2,Je,Ja,Jb,Jc,Jd,Jf],[JC,JP,Je,Ja,Jb,Jd,Jf],[JC,JS,Je,Ja,Jb,Jc,Jd,Jf],[JC,Jx,Je,Ja,Jb,Jc,Jd,Jf],[JC,Je,Jl,Ja,Jb,Jd,Jf],[JC,Je,Ja,0xf0f000f0f0f000f0,Jb,Jc,Jd,Jf],[JC,Je,Ja,Jb,KC,Jc,Jd,Jf],[JC,Je,Ja,Jb,Jm,Jc,Jd,Jf],[JC,Je,Ja,Jb,JA,Jc,Jd,Jf],[JC,Je,Ja,Jb,Jc,Jd,Jg],[0x0000ffaa0000ffaa,Je,Ja,Jb,Jc,Jd,Jf],[0x0000ffcc0000ffcc,Je,Ja,Jb,Jc,Jd,Jf],[Qz,Je,Ja,Jb,Jc,Jd,Jf],[K3,Je,Ja,Jb,Jc,Jd,Jg],[JP,JU,Je,Ja,Jb,Jd,Jf],[JP,Jr,Je,Ja,Jb,Jc,Jd,Jf],[JP,Je,Ja,Jj,Jb,Jc,Jd,Jf],[JP,Je,Ja,Jb,Jc,Jd,Jh,Jf],[JD,Je,Ja,Ji,Jb,Jd,Jf],[JD,Je,Ja,Jb,Jd,Jf],[JV,JQ,Je,Ja,Jb,Jc,Jd,Jf],[JV,Je,Ja,Jb,Jc,Jd,JH,Jf],[KH,Je,Ja,Jb,JA,Jc,Jd,Jf],[JX,JS,Je,Ja,Jb,Jc,Jd,Jf],[JX,Je,Ja,Jb,JA,Jc,Jd,Jf],[K4,Je,Ja,Jb,Jc,Jd,JH,Jf],[JT,Je,Ja,Jb,Jc,Jd,Jh,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 501 [0x0242826b2020b29d,0x254b3b1214b3b25b,0xbbb08047f0df05b5,0x00b0731df2b8bbb4,0x02b3cbc0b431df2b,0x0b050bc02b3c092b,0x203c03c03c60b050,0x7bbb8b804f8f0809,0xb05b02b052b08bbb,0x05ba0b2b0ec01c05,0x0500b0505b05b05b,0x052f73c790e1df2b,0xf3b0100b05027202,0x96af02b08b4a7e1d,0xcb0532f09a8b8280,0x2972075b52f0749b,0x0b0507205b00b050,0x98252021203c05b0,0xb295b7af92b5425b,0x1f7cb1514c195b9a,0x15f0df5b74f0df15,0x3b9af0400b012727,0xc21df1b58beb3b1b,0xbb1bbb5e6feb81b0,0xbbbebabd6f1b81bf,0xb1bbbeb1b3b0bb41,0xb03b9c712dfdb1bb,0xfbbcd3b8db9d1df3,0xbdb3bdb2d1dfd80d,0xbb3bd80dfeb03b43,0x4b5fb2812df4b8af,0xf1bfb2fb81b21b0b,0xbfb4b5b8f1df3f1d,0xb44b1b8afbb1bfb1,0x030f920f1b8b1c01,0x1066f460df43faaf,0x460df653f3101010,0xf56f46f101010109,0xfec4460df36f6d0d,0x613cfec40484171d,0x376f8bec4d4f4b41,0x2406b4b14a44b41b,0xbec41f1df1c41484,0xaae1df40a41c2b02,0x50f6af414b3b13b1,0xb4bf50f40b4a31df,0x6f050f450f4138b2,0x1a2b41b41b61bbc8,0xdf1b4140b4546b1b,0xf4a06c450f46c5e1,0x01df4bb1022bcd1d,0xb0c1df4b5bbb1bb5,0x54601df4b5b04b5f,0xf24babcafec701df,5085329421]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[0x0300030003000300,Je,Ja,Jb,Jc,Jd,Jf],[QC,Je,Ja,Jb,Jc,Jd,Jf],[JJ,Jv,Je,Ja,Jb,Jc,Jd,Jf],[JJ,Je,Ja,Jb,Jc,Jd,Jn,Jf],[JJ,Je,Ja,Jb,Jc,Jd,Jg],[KB,Je,Ja,Jb,Jc,Jd,Jf],[JU,JQ,Je,Ja,Jb,Jc,Jd,Jf],[JU,Jv,Je,Ja,Jb,Jc,Jd,Jf],[JU,Je,Jl,Ja,Jb,Jd,Jf],[JU,Je,Ja,Jb,Qm,Jc,Jd,Jf],[JU,Je,Ja,Jb,Jc,Jd,Kl,Jf],[JU,Je,Ja,Jb,Jc,Jd,Jn,Jf],[JU,Je,Ja,Jb,Jc,Jd,JH,Jf],[JU,Je,Ja,Jb,Jc,Jd,Jg],[0x0f00ff000f00ff00,Je,Ja,Jb,Jc,Jd,Jf],[QD,Je,Ja,Jb,Jc,Jd,Jf],[QE,Je,Ja,Jb,Jc,Jd,Jf],[Jr,Jk,Je,Ja,Jb,Jc,Jd,Jf],[Jr,Jy,Je,Ja,Jb,Jc,Jd,Jf],[Jr,Js,Je,Ja,Jb,Jc,Jd,Jf],[Jr,Je,Jl,Ja,Jb,Jc,Jd,Jf],[Jr,Je,Ja,Ji,Jb,Jc,Jd,Jf],[Jr,Je,Ja,Jb,Jc,JG,Jd,Jf],[Jr,Je,Ja,Jb,Jc,JM,Jd,Jf],[Jr,Je,Ja,Jb,Jc,Jd,Jg],[Jr,Je,Ja,Jb,Jc,Jn,Jf],[J1,Je,Ja,Jb,Jc,Jd,Jn,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 544 [0x20408b518020409d,0x8f080207a063f780,0xbbbd291df6c0132b,0x2912df050bb6c050,0x0dfed1dfa020a013,0x96ff70dfa6f1dff7,0xb12df0f70df05030,0xf502df09b0201cb9,0x6f0ab0fd1df7b02d,0xbab1dafa05050ab9,0x4c202dfab8020106,0x1dfa1ab05062fab5,0x8061dfad4f408057,0x8020a4a08b9a0a8b,0x906c07506c802040,0x8b0bda1df0400b05,0xba02a08b2c3b2c3b,0x0ab8a04b08b5050a,0xdfa0208020417505,0x407590a6f76c7ad1,0x8bbd1dfbb0108020,0x1df050b50b02b0a0,0xb020463f08c8b950,0x0b07a90a6f7ab079,0xb8020408b80b08b8,0x8ba0ab8020107a0a,0xc010abf0c8b0c40c,0xbeb62a9f5c040ad0,0x111dfa9f0cbb0b50,0xa9ff01df0cb6feaf,0xc5c0ca9f1bbb1bbb,0x6045bb56b515a9f0,0x63eafbb56faf1b65,0xeb6eb6eb0158b545,0xf91dfbb6373f6eb6,0xbb72b55c1dfbb050,0x2950df3b0bb4bbfb,0x3fbb72f2c93fbb26,0xfbb0bbb5bb950df8,0xfbb1bbb950dfbba9,0x50dfbb3bbb2c950d,0x450515010d12df59,0x3f582f6ac656bb60,0xf1bc6fb3f6111df9,0xeb605451b0163636,0xb01eb62211df1bbb,0xbeb1bcd0c2f1c2f1,0xf51b2bb4b1b0c1bb,0xf9b054505159e12d,0x3f9b73f82f51602d,0x9bf01dfeb83f5abd,0xbf9b525311df6a3f,0x859c545c3f9beb60,0xfeb72f5d3f270df5,0xdfa2a5270dfa2ab6,0xc30b325040315270,0x3eb2a235a2a17f36]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[J1,Je,Ja,Jb,Jc,Jd,Jf],[QF,Je,Ja,Jb,Jc,Jd,JH,Jf],[QF,Je,Ja,Jb,Jc,Jd,Jf],[QG,Je,Ja,Jb,Jc,Jd,Jf],[K7,Je,Ja,Jb,Jc,Jd,Jg],[KJ,Je,Ja,Jb,Jc,Jd,Jf],[JS,Js,Je,Ja,Jb,Jc,Jd,Jf],[JS,Jv,Je,Ja,Jb,Jc,Jd,Jf],[JS,Je,Ja,Jb,JF,Jc,Jd,Jf],[JS,Je,Ja,Jb,Jc,JG,Jd,Jf],[JS,Je,Ja,Jb,Jc,Jd,Jn,Jf],[JS,Je,Ja,Jb,Jc,Jd,Kd,Jf],[JS,Je,Ja,Jb,Jc,Jd,Jg],[Kq,Je,Ja,Jb,Jm,Jc,Jd,Jf],[Kq,Je,Ja,Jb,Jc,Jd,Jf],[Jk,Jy,Je,Jb,Jc,Jd,Jf],[Jk,Jx,Je,Ja,Jb,Jc,Jd,Jf],[Jk,Jv,Je,Ja,Jb,Jc,Jd,Jf],[Jk,Je,Ja,Jj,Jb,Jc,Jd,Jf],[Jk,Je,Ja,Jb,Jm,Jc,Jd,Jf],[Jk,Je,Ja,Jb,Jc,Jd,Jn,Jf],[Jk,Je,Ja,Jb,Jc,Jd,Jh,Jf],[Jk,Je,Ja,Jb,Jc,Jd,Jg],[Jk,Je,Ji,Jb,Jc,Jd,Jf],[0x3300ff003300ff00,Je,Ja,Jb,Jc,Jd,Jf],[Ki,Je,Ja,Jb,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 568 [0xab8325054505159d,0x2af6f1b07f92fab5,0x2b4015b1b26c2aba,0x5855b1b1bb1bb10b,0xbb15ab856b505450,0x55b1b26c2abbb11b,0x4e3f95ab85259051,0x14c19ab952a4aba2,0x3f704fab19b1274c,0x7802030f4540751f,0x438b48b614f3027f,0xf18b42b0318b6210,0x8f0193181210331d,0x4302b304313bc21a,0xf871f2f1df071fa6,0x2b71f0a08bbc0971,0x03162104043bc8b4,0x019352f12df32b04,0xdf3c12181211c1df,0x316b3035bf12b6c1,0x3c1df02b42b14304,0x6b42b7c1df3c412b,0x2df13c50f2b02b14,0x214c1df019cb5902,0x55bf331df1cb19b1,0x12b0401b142b0cb1,0x2b5652b47f1480df,0xdf18121040912b04,0xb04037f1557f1480,0xf87f77f70142b012,0x205c43454eaf7d0d,0xf10c151df5c05c14,0x080205c8bf715c9b,0x5cbbf0c00c142035,0xdb0c97f100ca7f07,0xb5c00c040c40cdb3,0xf077f08fc50df0c3,0x0c10c50df24f0cd7,0xdfdb3bdb3b100c01,0x5cc50df0c045cc50,0x14204540450c7f0c,0xf0c55f34f7ebf15c,0x142404203513afe7,0x5cb6ff7f19fbf70c,0xb14fe8f4b7f6fe7f,0x02467f0828fb0b50,0xf87f44fadfb1df42,0xfe7f097ff7f8bf34,0xbfb1bfbaddbf841d,0xc5cad7bf101b7f01,0x04cbf0ad0c5cc7f0,0x05f15fad5c601df4,0xf19b020cb0527f09,0x24f70fbf7ebfa51d,0x9bf09f01df1afdbf,0x4f08f70a51df7a7f,0xb80b050111df65f4,0x180200b050847808,0x1dfbd0df2cf1cf70,33]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[0x3330333033303330,Je,Ja,Jb,Jc,Jd,Jf],[JQ,Jx,Je,Ja,Jb,Jc,Jd,Jf],[JQ,Js,Je,Ja,Jb,Jc,Jd,Jf],[JQ,Je,Ja,JI,Jb,Jc,Jd,Jf],[JQ,Je,Ja,Jb,Jm,Jc,Jd,Jf],[JQ,Je,Ja,Jb,Jc,JG,Jd,Jf],[JQ,Je,Ja,Jb,Jc,Kk,Jd,Jf],[JQ,Je,Ja,Jb,Jc,Jd,Jg],[Kr,Je,Ja,Jb,Jc,Jd,Jn,Jf],[Kr,Je,Ja,Jb,Jc,Jd,Jf],[JE,Je,Ja,Jb,Jc,Jd,Jh,Jf],[JE,Je,Ja,Jb,Jc,Jd,Jf],[0x3333330033333300,Je,Ja,Jb,Jc,Jd,Jf],[Jt,Je,Ja,Jb,Jc,Jd,Jg],[0x3f003f003f003f00,Je,Ja,Jb,Jc,Jd,Jf],[Jy,Je,Ja,Jj,Jb,Jc,Jd,Jf],[Jy,Je,Ja,Jb,Jc,Jd,Jh,Jf],[Jx,Je,Jl,Ja,Jb,Jc,Jd,Jf],[Jx,Je,Kh,Ja,Jb,Jc,Jd,Jf],[Jx,Je,Ja,Jb,JF,Jc,Jd,Jf],[Jx,Je,Ja,Jb,Jc,Jd,JH,Jf],[Jx,Je,Ja,Jc,Jd,Jh,Jf],[Jx,Ja,Ji,Jb,Jc,Jd,Jf],[0x5454545454545454,Je,Ja,Jb,Jc,Jd,Jf],[Js,Je,Ja,Jj,Jb,Jc,Jd,Jf],[Js,Je,Ja,Jb,JA,Jc,Jd,Jf],[Js,Je,Ja,Jb,Jc,Jd,JH,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 588 [0x4141812140b4519d,0xf510b1514ab5c55c,0x04016b71df7191d4,0x8b43518b402420a6,0xf0fc2b018f6064a0,0xb08b9fcd4ffcdd1d,0x22df18ba8bfc0402,0x3a1df61510b15151,0xb604cf616b1df019,0x60404351a4024616,0xb1df0a4a4a604020,0x146b4ab1df6c41a8,0x9222df16cec04a0a,0xf19b1df0191cb151,0x9b1a401219b18f4c,0x6cf1d70df10204a1,0x10400b1514204a2a,0x25cf28f1d70df109,0x1df67f514201a401,0xdf761dfd02df1ba6,0xcf55bfb23b1df2b1,0x5bbc8cf25fb27bf7,0xe0f5b1701df961df,0xfb2bc31f0191fb51,0x4f5d4f12661df151,0x4541bc2bcab2bc5d,0xc20c412414104848,0x127cb1514c191410,0xdf7e61df071df19b,0x61dfc61df7171f61,0x10ffd311dfcd0dfd,0xb370b6b780200b6b,0x0a1dfdb313031303,0x477f3b9c9cf3b9c6,0xdf1bfb5fb38f6350,0xb680df1212fb21a1,0x420638f2387ffb2f,0x22f680df2680df3b,0x9f3b040b3b53b03b,0x05048f3b9ecf7bb0,0x04acf3b47176200b,0x3b5fcf600b65603b,0x1f560a020600b050,0xc0962071f5a0a607,0x2b152b10b2b04013,0x20b58514102b4160,0x90df28bf4bacf58f,0x2690df0b690df426,0xfaccc0cc6bcc6bcc,0x019bf48f0cc5c90d,0x406aafdcf0cc0cc1,0x51c90df404058fcc,0x1404051ab1218140,0x623db03db8db3db3,0xb30164f3db68f3db,0x040417eb4a2f635d,0x401260178f8b08b4,0x131674f18b4174b0,2229]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Js,Je,Ja,Jb,Jc,Jd,Jh,Jf],[Js,Ja,Ji,Jb,Jc,Jd,Jf],[Js,Ja,Jb,Jc,Jd,Jg],[Jv,Je,J4,Ja,Jb,Jc,Jd,Jf],[Jv,Je,Jl,Ja,Jb,Jc,Jd,Jf],[Jv,Je,Ja,JI,Jb,Jc,Jd,Jf],[Jv,Je,Ja,Jb,JA,Jc,Jd,Jf],[Jv,Je,Ja,Jb,Jc,Jh,Jf],[Jv,Ja,Ji,Jb,Jc,Jd,Jf],[0x5555444455554444,Je,Ja,Jb,Jc,Jd,Jf],[Ka,Je,Ja,Jb,Jc,Jd,Jf],[0xaa00ff00aa00ff00,Je,Ja,Jb,Jc,Jd,Jf],[Je,Kf,Ja,Jb,Jc,Jd,Jf],[Je,JY,Ja,Jb,Jc,Jd,Jf],[Je,0xaaaaffaaaaaaffaa,Ja,Jb,Jc,Jd,Jf],[Je,Kg,Ja,Jb,Jc,Jd,Jf],[Je,0xaf00af00af00af00,Ja,Jb,Jc,Jd,Jf],[Je,0xafaaafaaafaaafaa,Ja,Jb,Jc,Jd,Jf],[Je,JZ,Ja,Jb,Jc,Jd,Jf],[Je,Qe,Ja,Jb,Jc,Jd,Jf],[Je,Kb,Ja,Jb,Jc,Jd,Jf],[Je,Qf,Ja,Jb,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 438 [0xb204b14febfb1b9d,0x1f204b54f080df44,0x2f2312088f080df2,0x8bf0f32080df4b6a,0xb654f38b04ac4cc9,0xf094c32f63f27f98,0x1df18f74f331df78,0x3f75f88f64f747d8,0xf7a81df96de81df7,0xb083230bb81ff81d,0x3802010bb2d8f302,0xfbb78bb2bb0bb2b0,0xf02791df743b7a1d,0x047178020350bbc8,0xb0fc230fc04bb98f,0xceb03fc2040fc072,0xc50a18b402a18a16,0x1df5820b246c405b,0x390df297f4b98f89,0xac2390df42390df5,0x0df0acccac6bac6b,0x12a7fc8f010102b9,0x04320243f691df03,0x90dfac403891dfac,0x4015b12401510b1b,0x4c24205120212120,0xfa91df5c0f790df2,0x41df4b991df55b21,0x50790df25790df28,0x12df0897207800b0,0x0312df140df2ccf1,0xa02df140df200b05,0x0df20b512df20320,0x2420b0212612dfa7,0x4be91df0ba70df20,0xdf20ba70df2941df,0x720790b0505b0a70,0x40dfb8f912df056b,0xdf0802056bb12df2,0x0906056bb02df240,0x2050ab08b0b8b802,0xdf58d12df57a0780,0x05450515e12df970,0xbfebf91df5970df8,0x70df838eb970df8a,0x9022dff12df10b19,0x5142b00b18121040,0xdf0a1df8b80200b0,0x200b050faf23f1a1,510714382208]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[Je,Qg,Ja,Jb,Jc,Jd,Jf],[Je,J4,Ja,Jb,Jc,Jd,Jn,Jf],[Je,J4,Ja,Jb,Jc,Jd,Jg],[Je,QR,Ja,Jb,Jm,Jc,Jd,Jf],[Je,Jl,Ja,Jj,Jb,Jc,Jd,Jf],[Je,Jl,Ja,Jb,Jm,Jc,Jd,Jf],[Je,Jl,Ja,Jb,Jc,Jd,Jn,Jf],[Je,Jl,Ja,Jb,Jc,Jd,Jh,Jf],[Je,Jl,Ja,Jb,Jc,Jd,Jg],[Je,Jl,Ja,Jb,Kk,Jd,Jf],[Je,Jl,Ja,Jb,Jd,Kd,Jf],[Je,Jl,Ji,Jb,Jc,Jd,Jf],[Je,J5,Ja,Jb,Jc,Jd,Jf],[Je,J5,Ja,Jb,Jd,Jf],[Je,Kh,Ja,Jb,Jm,Jc,Jd,Jf],[Je,Kh,Ja,Jb,Jc,Jd,Jg],[Je,QS,Ja,Jb,Jc,Jd,Jn,Jf],[Je,Ks,Ja,Jb,Jc,Jd,Jh,Jf],[Je,Jz,Ja,Jb,Jc,Jd,Jg],[Je,Ja,0xccccfcfcccccfcfc,Jb,Jc,Jd,Jf],[Je,Ja,0xccccffccccccffcc,Jb,Jc,Jd,Jf],[Je,Ja,0xccfcccfcccfcccfc,Jb,Jc,Jd,Jf],[Je,Ja,0xccffccccccffcccc,Jb,Jc,Jd,Jf],[Je,Ja,J6,Jb,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 513 [0x5222df18122df19d,0x30181a40180400b1,0xf3020802015322df,0xf03c05cf3050671d,0x1f322df0cb09d22d,0x51702df09b020154,0x1422dfab2b310cb0,0x2ab2b02b52bab2b0,0xf3b08a1df49f3b23,0xb03bc60dfb2f650d,0xd1df3b83b06e1df3,0xf83d1dfbb5c3b0b4,0xdb3b01b1df3bc60d,0xfbb03b43bc60df3b,0xf73b084fbb3bc60d,0xdf2b0500b050522d,0x5f39f04707620f31,0x7bb0474af29fbb48,0xa0208020350622df,0x72f94f04707271df,0x1df2740407f29f3b,0xf7bacf39f59ffbfc,0x9f991df29f098f94,0x8adfb0b5fbb20df1,0x71df371dffb2fb82,0xf7cffb1bfbb20df4,0xfbb3b2cb20df661d,0xb407bb20dfbb3b84,0x5fb20df3b407b047,0x2df08c132df001f2,0x622df730f522df72,0xf747079b020cb050,0x0b47483f42f19fb2,0x42d3b2c3b0d60df4,0xa60df484d60df7af,0x0a60dfe3f4bb7bbb,0xc8f730f48f0a60df,0x9f49f747090722df,0xb80b0507493f33f5,0x8070df876f8b1df8,0xb71df6b1df0070df,0xb1df09b1df070df8,0xf8181018b8831df7,0x0b050822df60070d,0x037f60606bf2b050,0xdf09232df06c0202,0x0cb050350df9b822,0x0161a0201802df9b,0x35b190a922df5b26,0xfb20cf1bfb55b0a2,0xfbb5fb2b7ffbab12,0xf5b8b5b420abbb1d,0x2dfc22df0904c013,0xb020cb051b22dfa2,0x5fdb1dfcb1df7079,0x41010b121cb1a3f9,0x1510171a2a0b1201,0x148bc2f2c2f01208,0x4140b12140b141db,0xb0841841890b4541,0x1df70b170df80200,552764]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[Je,Ja,J6,Jb,Jd,Jf],[Je,Ja,0xcfcccfcccfcccfcc,Jb,Jc,Jd,Jf],[Je,Ja,0xcfcfcccccfcfcccc,Jb,Jc,Jd,Jf],[Je,Ja,0xdcdcdcdcdcdcdcdc,Jb,Jc,Jd,Jf],[Je,Ja,0xddddccccddddcccc,Jb,Jc,Jd,Jf],[Je,Ja,KN,Jb,Jc,Jd,Jf],[Je,Ja,Jo,Ji,Jb,Jd,Jf],[Je,Ja,Jo,Jb,Jc,Jd,Jf],[Je,Ja,Jo,Jb,Jd,Jf],[Je,Ja,Kt,Jb,Jc,Jd,Jf],[Je,Ja,Qk,Jb,Jc,Jd,Jf],[Je,Ja,Ji,Jj,Jb,Jc,Jd,Jf],[Je,Ja,Ji,Jb,Jc,Jd,Jh,Jf],[Je,Ja,JI,Jb,Jc,Jd,Jn,Jf],[Je,Ja,JI,Jb,Jc,Jd,JH,Jf],[Je,Ja,JI,Jb,Jc,Jd,Jg],[Je,Ja,0xf000ff00f000ff00,Jb,Jc,Jd,Jf],[Je,Ja,Jj,Jb,Jc,JG,Jd,Jf],[Je,Ja,Jj,Jb,Jc,JM,Jd,Jf],[Je,Ja,Jj,Jb,Jc,Jd,Jg],[Je,Ja,Jj,Jc,Jh,Jf],[Je,Ja,QZ,Jb,Jc,Jd,Jn,Jf],[Je,Ja,0xf0f0c0c0f0f0c0c0,Jb,Jc,Jd,JH,Jf],[Je,Ja,KO,Jb,Jc,Jd,Jg],[Je,Ja,Jb,0xf0f0fcfcf0f0fcfc,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 518 [0xdfa8f1c1df00b09d,0xb10100b04c1df170,0xdf0b931df2c1df70,0xcd012100b1501170,0x015019b1510abcd5,0xb183c52b52b18141,0x4040512181400b1c,0x04012401510b19b1,0x70dfd8f00b6b1212,0xdf80200b6bd22dfc,0x691dfdcf0600bc70,0x10101090e22dfc9f,0x2df7c9f68c1df310,0xdf74780200b050f2,0x04b3fa5fcc1df9c1,0x0032dfc9f30fc9f4,0x1dfbc1df01010101,0xfc9f231dfdc1dff2,0xbc6fb5fec1dfac1d,0x0132df791dfecf76,0x1df37802030f0b05,0xfb70df08fcf076fc,0xb70df800b050232d,0x69ccc9c3b9c80380,0x8f49fac0102332df,0x1df9c1df3ac03130,0xdf635043646fdbac,0xdf254f58f5fb20d1,0xf760dfa91df20891,0xf512044f59f2432d,0x1bec1dfcc1df8c1d,0x212020214f56f53f,0x2060d1df23760df1,0x1f760df2760dfcc4,0x20802040732df301,0x4fc039034d21df30,0x2b4e21df3c0102b0,0x2df7cb8cd32df08b,0x507cb979b0204073,0x010db8b83c057840,0x503db08db1cf33b1,0xb1010db626d1df63,0xcd1cddb4bdb0cdb3,0x1dfc2fcde80dfeb0,0xdf9ce80dfc2f3b7d,0x9ccb9cf32df9b332,0x09b19b830df9b64f,0xb1df9b24fdbb2fcb,0xf9b09b4cbc61df6c,0xb38d1df9bcb1902d,0x0d1df26db31d1df9,0xf6d1df2e02df838f,0x84f88d1df830dfa2,0xbb1dfc7f8af7d1df,0x0df3bf8830df8cf2,0x830dfcaf25d1df83,0xa2a01832df39c35f,0x23db2a2b255b5204,0xbb1bb5b52b042bbb,0xdf7a32dfcb1914c1,0xb1c02df2799f1932,0x406b5a0f7cb12bf9,0xb1b20ab285402d2a,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[Je,Ja,Jb,KC,Jc,Jd,Jf],[Je,Ja,Jb,Ql,Jc,Jd,Jf],[Je,Ja,Jb,KD,Jc,Jd,Jf],[Je,Ja,Jb,0xf300f300f300f300,Jc,Jd,Jf],[Je,Ja,Jb,0xf3f0f3f0f3f0f3f0,Jc,Jd,Jf],[Je,Ja,Jb,Qn,Jc,Jd,Jf],[Je,Ja,Jb,Qo,Jc,Jd,Jf],[Je,Ja,Jb,KE,Jc,Jd,Jf],[Je,Ja,Jb,KP,Jm,Jc,Jd,Jf],[Je,Ja,Jb,KP,Jc,Jd,Jf],[Je,Ja,Jb,Qq,Jc,Jd,Jf],[Je,Ja,Jb,Q6,Jm,Jc,Jd,Jf],[Je,Ja,Jb,Jw,Jc,Jd,Jf],[Je,Ja,Jb,Jm,JF,Jc,Jd,Jf],[Je,Ja,Jb,Jm,Jc,Jd,JH,Jf],[Je,Ja,Jb,Qr,JA,Jc,Jd,Jf],[Je,Ja,Jb,Qr,Jc,Jd,Jf],[Je,Ja,Jb,Q9,Jc,Jd,Jf],[Je,Ja,Jb,Vb,Jc,Jd,Jf],[Je,Ja,Jb,0xfcfc0000fcfc0000,JA,Jc,Jd,Jf],[Je,Ja,Jb,Vd,Jc,Jd,Jf],[Je,Ja,Jb,Ve,Jc,Jd,Jf],[Je,Ja,Jb,JA,JF,Jc,Jd,Jf],[Je,Ja,Jb,JA,Jc,JG,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 397 [0xff8f0150431df59d,0x5450ab258ba27f0d,0xf596b95b1b20ab28,0x4bf5ab9ab25859e5,0xab89ab9b9ab89150,0x201b5c55c0504089,0xb4ab258450474780,0xbab811bfb15fb15a,0xc1fab4c585450ab9,0x4040121814051ab8,0x2bbf1b7a1df12051,0x1fab4c2420ab9bab,0x2b90b32df1b5ab2d,0x2df8b972b0ab2b34,0x70b79780272b09c3,0x9c780200b90d32df,0xb292b52b01e32df6,0xab25db2b6040265d,0xf9c868f9c0b9cf9c,0x3130a0bf32dff60d,0xdf8d7fdb8a1df1a0,0xdb0a3e02df80bf60,0x60f60df8f60df803,0x560200ba5a0042df,0xdf12b67969baf02b,0xe1df2b042b462342,0x1b043b1410152b12,0x3b4501b3b13b01a0,0xdf780201b3b53b05,0x58b80200b00b14e1,0x2585404d1dfab06b,0x104023b5ab4040ab,0xb1df1cb13b13b13b,0x51818141010b19b1,0xb8ab8040ab9b506b,0x1df03b1a0a071f0a,0x6040510a06c06c30,28327954]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[Je,Ja,Jb,JA,Jc,Jd,Jn,Jf],[Je,Ja,Jb,JA,Jc,Jd,Kd,Jf],[Je,Ja,Jb,JA,Jc,Jd,Jg],[Je,Ja,Jb,Vg,Jc,Jd,Jf],[Je,Ja,Jb,JF,Jc,Jd,Jg],[Je,Ja,Jb,0xff000f00ff000f00,Jc,Jd,Jf],[Je,Ja,Jb,Vh,Jc,Jd,Jf],[Je,Ja,Jb,KS,Jc,Jd,Jn,Jf],[Je,Ja,Jb,KS,Jc,Jd,Jf],[Je,Ja,Jb,Qs,Jc,Jd,JH,Jf],[Je,Ja,Jb,Qs,Jc,Jd,Jf],[Je,Ja,Jb,J3,Jc,Jd,Jh,Jf],[Je,Ja,Jb,J3,Jc,Jd,Jf],[Je,Ja,Jb,JB,Jc,Jd,Jg],[Je,Ja,Jb,Jc,Vt,Jd,Jf],[Je,Ja,Jb,Jc,JG,Jd,JH,Jf],[Je,Ja,Jb,Jc,JG,Jd,Jh,Jf],[Je,Ja,Jb,Jc,0xffccccccffcccccc,Jd,Jf],[Je,Ja,Jb,Jc,JM,Jd,Jh,Jf],[Je,Ja,Jb,Jc,0xfff0f0f0fff0f0f0,Jd,Jf],[Je,Ja,Jb,Jc,Kk,Jd,JH,Jf],[Je,Ja,Jb,Jc,KU,Jd,Jg],[Je,Ja,Jb,Jc,Jd,Vv,Jf],[Je,Ja,Jb,Jc,Jd,KV,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 379 [0xfa40513642df1a9d,0xb411b04041218e1d,0xdf1b2844e1df1b42,0x511b04a1b11b49e1,0xb642df78f19742df,0x140401219b14051c,0x1be1df05742df1cc,0x42df014040121819,0x0cb05079b9b42df0,0xc2740200b079747a,0x470c270c20c40401,0x95b9a0842df5b28b,0x97a900b050942df7,0xb1bb04b04bbb2797,0x1df00b0501c5b42b,0xb272746b7bb2bbce,0x961df50cbf67f1bf,0x1c5b44b1b5d1dffc,0x05071f50dc0df1b7,0xf01c27fc2fcab2fc,0xfa81df74c08c142d,0xf1d1df7cb050a42d,0x879b020bfc5ffe1d,0x787800b050b42df7,0xb1c4174b51304010,0x1df251202cf1bfb4,0xf1b71c41b204b66d,0x4b188b801080ec0d,0x2f1b11b01bad1bfb,0xb04b41b01b7d1dfc,0x0df1b11c11b01b11,0x50ab9b58b81505fc,0x4b0b042ba4ab81c4,0x4f1df4b4ce1df4b5,0x914c7242df11c414,0x02df1571c42df9b1,0x2bd1d7ce0df9bcbf,0x93c520b1bf296b21,0xb5b1203cf290b25b,23440]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[Je,Ja,Jb,Jc,Jd,0xffff0c0cffff0c0c,Jf],[Je,Ja,Jb,Jc,Jd,Kl,Jf],[Je,Ja,Jb,Jc,Jd,0xffff3030ffff3030,Jf],[Je,Ja,Jb,Jc,Jd,0xffff3300ffff3300,Jf],[Je,Ja,Jb,Jc,Jd,0xffff4444ffff4444,Jf],[Je,Ja,Jb,Jc,Jd,Qv,Jf],[Je,Ja,Jb,Jc,Jd,0xffffc0c0ffffc0c0,Jf],[Je,Ja,Jb,Jc,Jd,Vy,Jf],[Je,Ja,Jb,Jc,Jd,JH,Jg],[Je,Ja,Jb,Jc,Jd,Vz,Jf],[Je,Ja,Jb,Jc,Jd,0xfffff000fffff000,Jf],[Je,Ja,Jb,Jc,Jd,Jh,Jg],[Je,Ja,Jb,Jc,Jd,Kc,Jf],[Je,Ja,Jb,Jc,Jd,0xfffffcfcfffffcfc,Jf],[Je,Ja,Jb,Jc,Jd,Kv],[Je,Ja,Jb,Jc,Jd,J7],[Je,Ja,Jb,Jc,Jd,Kw],[Je,Ja,Jb,Jc,Jd,Jg,Km],[Je,Ja,Jb,Jc,Jd,Jg,Kn],[Je,Ja,Jb,Jc,Jd,Jg,Ko],[Je,Ja,Jb,Jc,Jn,Jh,Jf],[Je,Ja,Jb,0xff30ff30ff30ff30,Jd,Jf],[Je,Ja,Jb,0xff33ff00ff33ff00,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 469 [0x2ab282520406b29d,0xa1df02b5025b4204,0xb8b120061df29afd,0x5b42020ab2825204,0x0b12fb1214bfb0b2,0xb2402f5b4c5b4202,0x10b204015b43c520,0xdf4b09f55b4105b5,0x5b420255b1202151,0x20200b6b2d0f5b4c,0xb3d1df20406b25b4,0x2df15b420203c520,0x19b19f42df274f34,0xdf14102151cb2040,0x2040f42df1ac1050,0x914de1df105b510b,0x200b5b120200b25b,0x252df432df55b420,0x29052df152df288f,0xf1202dbf4b19f55b,0xd61df0d9f1dfdb1d,0x420270f58d1df9b5,0xdf17d290febfe1df,0x52dfabc0ff4f27f1,0x126b202e7f1b29f0,0x4ee1df202b61dfab,0x2510d0df5b4c5b92,0xdf01d0df14c5b410,0x02dfbf1df2bcf3e1,0x0df0406bb91df5ba,0xfcf1df8b380df238,0xf96b96b95b8b4203,0xbd6fd5f8f1df2d1d,0xf1df8b9a1fef1df8,0x1df6f1df056bf1ff,0xdfabb02df002df29,0xdf5e70df0406bc91,0x102df8b4040abe70,0xdfd81df442df1b1f,0xf3040171940dfd42,0x04051cb60f169f1d,0x0f19140f1df17014,0x81df532df50219bb,0xeb7599f54ce42dfe,0x512af5150545f161,0x2cb259b645767eb6,0xbf81df542df632df,0x21214b7daf13bd25,0x52cb3c3f274b3120,0x52df5b2bd2124272,0x0b255bf7f4b94f51,0x14140b95b95b45b5,0x18914149770df90b,36866940809]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[Je,Ja,Jm,Jc,Jd,Jh,Jf],[Kf,Ja,Jb,Jc,Jd,Jf],[Kj,Ja,Jb,Jc,Jd,Jf],[Kg,Ja,Jb,Jc,Jd,Jf],[Ja,Ji,Jb,Jc,Jd,Jg],[Ja,Jb,Jm,Jc,Jd,Jg],[Ja,Jb,Jc,Jd,Jn,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 438) (nx := stop_x_7) (decHints stop_P 231 [0xf1b39f252dfab59d,0xdfab42ab858ab234,0x971df212df0ab370,0x0406b412df140df2,0x0df420140dfac2ac,0xdf712df96b96b914,0xf9850dfe6ff5f812,0x1dfa12df056b850d,0x406bc12df240df38,0x40df4040abcc5cc0,0x51df722df0101092,0x10071dfc22df101a,0xe22df0162f0742df,0x27f66f032dff22df,0x14c15d0df0f42df1,0xf432df332df0404c,0x4080f532df182f06,0xcbe4f632df104040,0x7f742df5422dfcb5,0x2dfebf9522df57f4,0x2df4cf0af342df82,0xcbe61df5d442dfa2,0x516fcb252df5cb59,0xdf04f5cb5a32dfcb,0x2df63f59c32dfb32,0xc5affe0df052dfe3,0xdf52f9042df4ccb4,0x542df242dfe2f142,0x42df322df4f0df8d,0xbfbf622df5bf96f6,0xff42df2922df9b29,0xdd42dfb22df28f6c,0xba6f9732dff61dfd,0x32dfd3f9b152df29,0x2df92f17f052df28,0x99bf3fd2fe42df93,0x32f2942df842df92,0xc42df9b00fa42df9,0x1f9b51f5f0df29b2,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 282 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[J8,Je,Ja,Jb,Jc,Jd,Jf],[Jq,Je,Ja,Jb,Jc,Jd,Jf],[JC,Je,Ja,Jb,Jc,Jd,Jf],[JP,Je,Ja,Jb,Jc,Jd,Jf],[JV,Je,Ja,Jb,Jc,Jd,Jf],[JX,Je,Ja,Jb,Jc,Jd,Jf],[JJ,Je,Ja,Jb,Jc,Jd,Jf],[JU,Je,Ja,Jb,Jc,Jd,Jf],[Jr,Je,Ja,Jb,Jc,Jd,Jf],[JS,Je,Ja,Jb,Jc,Jd,Jf],[Jk,Je,Ja,Jb,Jc,Jd,Jf],[JQ,Je,Ja,Jb,Jc,Jd,Jf],[Jy,Je,Ja,Jb,Jc,Jd,Jf],[Jx,Je,Ja,Jb,Jc,Jd,Jf],[Js,Je,Ja,Jb,Jc,Jd,Jf],[Jv,Je,Ja,Jb,Jc,Jd,Jf],[Je,J4,Ja,Jb,Jc,Jd,Jf],[Je,Jl,Ja,Jb,Jc,Jd,Jf],[Je,Kh,Ja,Jb,Jc,Jd,Jf],[Je,Ja,Ji,Jb,Jc,Jd,Jf],[Je,Ja,JI,Jb,Jc,Jd,Jf],[Je,Ja,Jj,Jb,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 282) (nx := stop_x_8) (decHints stop_P 801 [0xb1dfe21df6b7b1df,0xf6b96b0b8cf6b8c1,0xa1df050df6b69f64,0x0f050df260f70f07,0x050df828048b86b8,0x9f21df0b050df420,0xf54f0b90b6bb7f0b,0x0b00fa0f2730dfa4,0x4f730df10fb0f28d,0x28e2f90f7d81f0be,0x28730df80b730df8,0xb091d14f09730df8,0xfe1f0b06b6d24f06,0x9f980bd1ffd0961d,0x0d0f89f2b1ff1f08,0x8b82a1fc1f03f02f,0xf989f89889f82809,0x90ba61df6b8c2b1d,0xa1df450df98791df,0x1ff0fe0f96b96b98,0xa1f9450df22f90f0,0xdf90b6bc7f9450df,0x35f40b9d50df8891,0xdf90b90bd50df11f,0xbb61df86bbbf9d50,0xc0df49b30dfe9f90,0xdf89b30df8ec0dff,0xf27f6bb30df89b30,0x96b030df6b8c3b1d,0xf6b8991dfc61df6b,0x5d0df056b09f150d,0xb6b6d0df150df0af,0x040ab0b50b0406b0,0x45f331df09150df4,0x96b32f151df06b09,0xd0a91dfcd0df800b,0xf050c30df8bd0dff,0xb5042fc30df55f75,0xb1af23fe0f65f8b0,0x9090ab0b50b90b90,0xdbf89431df8c30df,0xdf061df898a4f86b,0xc5f2afb5fe5f5630,0xb50b06f630df16f8,0xdf8a5f22ff5fd5f0,0x8ab80b850b50b630,0x0df0b94bf0b630df,0xcbfd7f0b39f90b03,0xf10b1640df8b91df,0xf4f0df7f0df7af8a,0x16b0b6b0b640df26,0x5f0df0b16b16b16b,0x640dfec0df03f9af,0xf40b0952f731df09,0x4806b0b432f0d61d,0x6f0b4f846d0c91df,0x46f76f53f66f43f8,0xb96b1010301dfb4f,0xf56f040b4f101096,0xf4040b4fa5fe2fba,0xdf869f89831df8b4,0xbf8bf849f980be61,0x62fcaf96f1340df9,0xb16beaf340df863f,0xdaf186b816b16b16,0x8340df81af11fa6f,0x61df6b79f6b340df,0xd91df5bf6b96b0bf,0x043f6b8c6b940df8,0xdfb5f00f72f83f04,0x4c0b940df4040940,0x31df0b90b6be7f0b,0xbd6f8c99f8e91df2,0xfa3f53f993f0b8c0,0x0b9cb99fcaf60fc6,0x6b999fb1f9b3f0bf,0xdf1d9845f90b52f9,0xbf6f840df2bf9840,0x3f963f82f7afe6f8,0x9840dfc5f10fd3fc,0xf86bf7f88c8840df,0xbdd21df8980b071d,0xafe3f07f8c804f8c,0xbd846f917f4f0df0,0x99bbdf3f855f992f,0xdf00b6b934f0bbd8,0xa31df550df07f931,0x8f91dffaf0b90b6b,0x0400b6b0b6b550df,0x7f6b9fbf6b550df4,0xf030f093f57f30f8,0xf6b67f040df17f6b,0x1df6bb4f6b0bb71d,0x0df6b96b040df80a,0xdf47f65f07bf4004,0x40040dfd5f81ff31,0xdf8040df4c1f077f,0x0df8a3f97f089a51,0xf8980b48f6ba7f35,0x048b86b350df501d,0x6b8c350df8350df8,0x1f79f04f2bfd6f8c,0x10186f87f0101093,0x0b17d0df021f10b0,0x3f25f9ebf44f08f0,0x81d2f0e8f1852f01,0xfa0f1cf0cf04079f,0xf0b079f404079fe5,0xdf92f2cf00b9371d,0xb0b6bacf0b3cf260,0x0bc30df0bdaf18f8,0x0b90b260df83a1df,0x3f0cf9c260df9090,0xf4cf9c0b9571df88,0xbccf86cff30df8c3,0x856ff0f5cf47f0b6,0x30df85f890bf30df,0x0f30df80b28f80bf]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[Je,Ja,Jb,Jm,Jc,Jd,Jf],[Je,Ja,Jb,JA,Jc,Jd,Jf],[Je,Ja,Jb,JF,Jc,Jd,Jf],[Je,Ja,Jb,Jc,JG,Jd,Jf],[Je,Ja,Jb,Jc,JM,Jd,Jf],[Je,Ja,Jb,Jc,Kk,Jd,Jf],[Je,Ja,Jb,Jc,Jd,Jn,Jf],[Je,Ja,Jb,Jc,Jd,JH,Jf],[Je,Ja,Jb,Jc,Jd,Jh,Jf],[Je,Ja,Jb,Jc,Jd,Kd,Jf],[Je,Ja,Jb,Jc,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 282) (nx := stop_x_8) (decHints stop_P 456 [0x1df4c8c0b8c7b1df,0x21f56b37f0b50b5b,0xf66f957faaf36f6b,0x0b94c96f70f38f97,0xdfab8d0b59f50b59,0x1df45f59271df171,0x4c8c0ff2f84f5847,0xf19514cf1f9671df,0xfcfe6fecf1bf5921,0xb6b381df030dfe3f,0x6b16b16b16b0b6b0,0xab0b50b50b50b6b1,0xf1dc0df9971df9cf,0x91ff4ff8f18bcf32,0xf02f58fdcf030df8,0xdf8b3f671df0fc0d,0xcf0a2fe9f8089f81,0x086b291df85f0dfd,0xf809080bc8f8e9f8,0x9e9f89e9f989f8e9,0x0601df96b8afecf0,0xf90b9d30df62f98f,0xdf2afb0fa8f4cf33,0x09d30df20f989d30,0xb910109b4f96b101,0xf5f7db8f5cf95f90,0xe40df12f989e40df,0x01df96b7bf90b549,0x90b360dfa6fd8f47,0x989ab0b50b9c30df,0x51f8c88c360df05f,0x0dffcf931df6b1df,0x2876f96bf7f0df5d,0xdf6be8f26b841df8,0x75f92cf51fb6ff01,0x0b7cf16f8da1df28,0x1f3afce0df0b84f2,0xf91d278f68f92985,0x98fc6f38f151f951,0x9f3bf29e8f19282f,0xb16b16b16b1a1df6,0xfd8f18f186b86b16,0x10b661df82823f35,0x69ffe0df4af0bf8f,0x6d19174fa81df828,0xf569f6b69f90d0df,0x3fa8f0bf59f72f1c,0x984f29f3fda1df2d,0xb50bb2fa4fc21df2,0x8baf01fb8ff31df0,0xf6bf8f26b941df82,0xb50ba4f211df111d,0x28a4f80b28f80b50,0xdffd292d81df88f8,0xddeda4f0ba4f91d0,0x4824977f9af58f49,0x289f50df311df96b,0x989f50df5af90b98,0xdf31f8cf50df989f,0x1df4c6b1dff6f5b1,0xf26f6d0df381dfa3,0x1a1dfa7f301df967,0x3f3d19fabfeaf80f,0xe4fb2f6cf42f3cf7,0x6af4d29f761df06f,0x1df0de81dfd0fa2f,94318972777]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 33 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Je,Ja,Jb,Jc,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 33) (nx := stop_x_9) (decHints stop_P 36 [0x90f8dd2fb0f8cf1f,0x20df00f03fe2ff4f,0xf60ffdf2f10fe1fc,0xb1fa0f70f5d91f81,0x4f6ddda1f7d80f3d,0x0dd1fc0f1d4dc1fe,237]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3746769423298339552
def wit : Circuit := ⟨[⟨.or, [2,4]⟩,⟨.or, [3,6]⟩,⟨.and, [6,5]⟩,⟨.or, [0,8]⟩,⟨.or, [1,9]⟩,⟨.and, [10,7]⟩,⟨.and, [2,4]⟩,⟨.not, [9]⟩,⟨.and, [12,13]⟩,⟨.and, [1,3]⟩,⟨.not, [15]⟩,⟨.and, [16,11]⟩,⟨.or, [14,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 6) (p1 := 14) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129874__k13

theorem PEqualNP.Outside.V_meta_129874__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746769423298339552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746769423298339552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129874__k13.upper, PEqualNP.Outside.V_meta_129874__k13.lower⟩
