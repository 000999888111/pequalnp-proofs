import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129273__k13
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


def wBank : List (List Nat) := [[0xa0a0a0a0a0a0a0a,0xffaaffaaffaaffaa,0x3333000033330000,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xfffff0f0fffff0f0,0x4444444444444444,0xf0f00000f0f0,0x5500550055005500,0xaaaa0000aaaa0000,0xf5f50000f5f50000,0xcececececececece,0xfcfc0000fcfc0000,0xffff0a0affff0a0a,0x3333303033333030,0xaaaa0000aaaa],[0xcccceeeecccceeee,0x8888aaaa8888aaaa,0x2222222222222222,0xf0f00000f0f0000,0xa8a8a8a8a8a8a8a8,0x5555000055550000,0xf5f5f0f0f5f5f0f0,0xffffccccffffcccc,0xf4f4f4f4f4f4f4f4,0xf3f3f0f0f3f3f0f0,0xeeeecccceeeecccc,0xffaaf0a0ffaaf0a0,0xcc88ffaacc88ffaa,0xf0f00000f0f00000,0x202020202020202,0xeeee0000eeee0000],[0xcccc0000cccc0000,0xaaaaa0a0aaaaa0a0,0xfcfcf0f0fcfcf0f0,0xa0a0a0a0a0a0a0a0,0xecececececececec,0xfafafafafafafafa,0xc4c4c4c4c4c4c4c4,0xfcfc0000fcfc,0xfca8fca8fca8fca8,0xfafaf0f0fafaf0f0,0x3030303030303030,0x8888888888888888,0x303000003030000,0xff0aff0aff0aff0a,0xa0a00000a0a0000,0xff33ff00ff33ff00],[0x2222000022220000,0xbbbbaaaabbbbaaaa,0xccccfcfcccccfcfc,0x7777000077770000,0xe0e0e0e0e0e0e0e,0xa0aaaaa0a0aaaaa,0xcececccccececccc,0xf500f500f500f500,0xfc00fc00fc00fc00,0xfc00fc00fc00fc,0xfdfd0000fdfd0000,0xfcfcccccfcfccccc,0xaaaa0a0aaaaa0a0a,0xcc00ff00cc00ff00,0xaaaa8888aaaa8888,0xbbbb0000bbbb0000],[0xffaafaaaffaafaaa,0xeeee0000eeee,0xbbbbb0b0bbbbb0b0,0x3b3b0a0a3b3b0a0a,0x5454545454545454,0xc0c0f0f0c0c0f0f0,0xff00f000ff00f000,0x5555aaaa5555aaaa,0xffffaaaaffffaaaa,0x5757000057570000,0xfeaafeaafeaafeaa,0xfdfdccccfdfdcccc,0xf8f8f8f8f8f8f8f8,0xff00f000ff00f0,0xcccc4444cccc4444,0xffffa0a0ffffa0a0],[0xeeeeaaaaeeeeaaaa,0xfafa0000fafa0000,0xcccccececccccece,0xc0c0c0c0c0c0c0c,0xfca8f0a0fca8f0a0,0xf4f40000f4f4,0xeeaaffaaeeaaffaa,0x3232303032323030,0x3333cccc3333cccc,0x7733550077335500,0xf4f40000f4f40000,0xa0a00000a0a,0xffaaff00ffaaff00,0xa8fca8fca8fca8fc,0xeeeee0e0eeeee0e0,0xeeeeececeeeeecec],[0xf5f5f4f4f5f5f4f4,0xf5f5c4c4f5f5c4c4,0xccccc0c0ccccc0c0,0xcece0000cece0000,0xcccc0000cccc,0xf5a0f5a0f5a0f5a0,0xeeee4444eeee4444,0xa2a2a0a0a2a2a0a0,0x8a8a8a8a8a8a8a8a,0xf3f30000f3f30000,0xffaa5500ffaa5500,0x4444cccc4444cccc,0xcece0a0acece0a0a,0x202aaaa0202aaaa,0xfafa0000fafa,0x5555444455554444],[0x7777444477774444,0xf7f70000f7f70000,0xfefe0000fefe0000,0xffff3030ffff3030,0x5555505055555050,0x5500ff005500ff00,0x5050505050505050,0x2020a0a02020a0a,0x303f0f00303f0f0,0x8888a8a88888a8a8,0x6666444466664444,0xe4e4e4e4e4e4e4e4,0xaaaaf0f0aaaaf0f0,0xa8a8aaaaa8a8aaaa,0xf1f1f0f0f1f1f0f0,0xaaaaa8a8aaaaa8a8],[0x808080808080808,0x3333020233330202,0xf0f0fafaf0f0fafa,0xfffffcfcfffffcfc,0xceceeeeececeeeee,0x5f5f00005f5f0000,0xe0e0e0e0e0e0e0e0,0x1111000011110000,0xa0a0f0f0a0a0f0f0,0xa0af0f00a0af0f0,0x4e4e4e4e4e4e4e4e,0x4444f4f44444f4f4,0xdd00dd00dd00dd00,0xf400f400f400f400,0xf400f400f400f4,0x4444eeee4444eeee],[0xe0eeeee0e0eeeee,0xfefef0f0fefef0f0,0xecec0000ecec0000,0xff22ff22ff22ff22,0xddddccccddddcccc,0xfefefefefefefefe,0x3232323232323232,0xcc00fc00cc00fc00,0xeeaafeaaeeaafeaa,0xfca80000fca80000,0xff88ffaaff88ffaa,0x3333f0f03333f0f0,0xccccf0f0ccccf0f0,0xf1f10000f1f10000,0xb0b0a0a0b0b0a0a,0x3131303031313030],[0xf8f8fafaf8f8fafa,0xb0b00000b0b0000,0x3131000031310000,0xf0ff0f00f0ff0f0,0x8a8aaaaa8a8aaaaa,0xb3b3a0a0b3b3a0a0,0xececeeeeececeeee,0xececccccececcccc,0x5050f0f05050f0f0,0xeeee0e0eeeee0e0e,0xeeeececeeeeecece,0xa0a0aaaaa0a0aaaa,0x2222aaaa2222aaaa,0x3030000030300000,0xb0b0b0b0b0b0b0b0,0xf000f000f000f00],[0xfff0fff0fff0fff0,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0xfcecfcecfcecfcec,0x4646464646464646,0xf4a0f4a0f4a0f4a0,0x88cca8fc88cca8fc,0x5511550055115500,0xeeeee4e4eeeee4e4,0xffaaffa0ffaaffa0,0xeeeeeaeaeeeeeaea,0xa8a8fcfca8a8fcfc,0xaafeaafeaafeaafe,0x8080a0a08080a0a,0x8888f8f88888f8f8,0xf0f0fcfcf0f0fcfc],[0xaaaaeeeeaaaaeeee,0xf4f44444f4f44444,0x5500ffaa5500ffaa,0xaaffa0f0aaffa0f0,0xf8f88888f8f88888,0xfcfc0c0cfcfc0c0c,0x5a5a5a5a5a5a5a5a,0xffff0e0effff0e0e,0xf2f2f0f0f2f2f0f0,0xf8f80000f8f80000,0xffff0202ffff0202,0x222200002222,0xf0f0c0c0f0f0c0c,0xcfcf0000cfcf0000,0xa0a00000a0a00000,0xff005500ff005500],[0xff00ffaaff00ffaa,0x2a2a2a2a2a2a2a2a,0xaa00aa00aa00aa,0xaaa0aaa0aaa0aaa0,0xf000f000f000f0,0xfca80000fca8,0x440c4c00440c4c,0x357000003570000,0xffaa0000ffaa0000,0xffeefcecffeefcec,0xfca8ffaafca8ffaa,0xfefe0a0afefe0a0a,0xe0e0a0a0e0e0a0a,0xe0e0c0c0e0e0c0c,0x6666666666666666,0xa8a8a0a0a8a8a0a0],[0xffffa8a8ffffa8a8,0xfdfdf0f0fdfdf0f0,0xfdfdfcfcfdfdfcfc,0xf500f000f500f0,0xfc00f000fc00f0,0x202f2f20202f2f2,0xa0acece0a0acece,0xa0afafa0a0afafa,0x3b3b00003b3b0000,0xbaba3030baba3030,0xf5005500f5005500,0x1313000013130000,0x7700550077005500,0x55005f0055005f00,0xfefeaaaafefeaaaa,0x5500f5005500f500],[0xffa8ffa8ffa8ffa8,0xbbbbbababbbbbaba,0xffffe0e0ffffe0e0,0xfbfbf0f0fbfbf0f0,0xff02ff02ff02ff02,0xfcfcf4f4fcfcf4f4,0xdddd0000dddd0000,0xc0c0e0e0c0c0e0e,0xf0f0a0a0f0f0a0a,0x3030f0f03030f0f0,0x4c4c4c4c4c4c4c4c,0xffff8888ffff8888,0xf2f2f2f2f2f2f2f2,0xaa00aa00aa00aa00,0xf0faf0faf0faf0fa,0x5544544455445444],[0xb0bf4f40b0bf4f4,0xa0f4a0f4a0f4a0f4,0x808fcfc0808fcfc,0xa0afefe0a0afefe,0xc080f0a0c080f0a,0x3322302033223020,0x3b3b30303b3b3030,0xcc88c080cc88c080,0xcc88fda8cc88fda8,0xfffffca8fffffca8,0xffaafca8ffaafca8,0x2222888822228888,0x4444e4e44444e4e4,0x4747444447474444,0x4e4e44444e4e4444,0xce0aff0ace0aff0a],[0xf733f500f733f500,0xcece4444cece4444,0xcecec4c4cecec4c4,0xcececacacececaca,0xfdfd0808fdfd0808,0xfdfd8888fdfd8888,0xcece0000cece,0xfd00fd00fd00fd00,0x5700570057005700,0x202eeee0202eeee,0x303fcfc0303fcfc,0x505f0f00505f0f0,0xa0a08080a0a0808,0x4444545444445454,0xccccc4c4ccccc4c4,0xfda8fda8fda8fda8],[0xffaa3322ffaa3322,0xffaaf5a0ffaaf5a0,0xffff0808ffff0808,0x2a2a0a0a2a2a0a0a,0xff33ffccff33ffcc,0x8888eeee8888eeee,0xdd88ffaadd88ffaa,0x3333202033332020,0x4444666644446666,0x4444ecec4444ecec,0x6666cccc6666cccc,0x9999aaaa9999aaaa,0x8a8a88888a8a8888,0xa8fca0f0a8fca0f0,0xaaaa0808aaaa0808,0xc3c3f0f0c3c3f0f0],[0xc6c6c6c6c6c6c6c6,0xcecec0c0cecec0c0,0xf500ff00f500ff00,0xff0aff00ff0aff00,0xe2e2e0e0e2e2e0e0,0xeeeef0f0eeeef0f0,0xf5f50a0af5f50a0a,0xffbbff00ffbbff00,0xfffff4f4fffff4f4,0xf8f8f0f0f8f8f0f0,0xfafac8c8fafac8c8,0xfafaf8f8fafaf8f8,0xfeaafaaafeaafaaa,0xfefe0000fefe,0x808aaaa0808aaaa,0xa2a2a2a2a2a2a2a2],[0xaaaa2222aaaa2222,0xf5f5a0a0f5f5a0a0,0xffff5050ffff5050,0xaeaeaeaeaeaeaeae,0xe0e00000e0e0000,0x7373505073735050,0xc8c8fafac8c8fafa,0xccccaaaaccccaaaa,0x88888a8a88888a8a,0x5555f0f05555f0f0,0x5555545455555454,0x7575000075750000,0xf7f7f0f0f7f7f0f0,0x8888000088880000,0xa8a88888a8a88888,0xaaaaccccaaaacccc],[0xeaeac0c0eaeac0c0,0xeaeaeaeaeaeaeaea,0xfafaaaaafafaaaaa,0xffaaff88ffaaff88,0xcfcfcccccfcfcccc,0xf500f000f500f000,0xfefeccccfefecccc,0xfc00f000fc00f000,0xfcfca8a8fcfca8a8,0xfcfcfefefcfcfefe,0xffff0c0cffff0c0c,0xffff4444ffff4444,0x505000005050000,0xaaa0aaa0aaa0aaa,0xcf00cf00cf00cf00,0xfcccfcccfcccfccc],[0xf5e4f4e4f5e4f4e4,0xfeaa0a0afeaa0a0a,0xb0bb0b00b0bb0b0,0xcc883322cc883322,0xdd99ffaadd99ffaa,0xfcf80000fcf80000,0xcfcecccccfcecccc,0xfffff0a0fffff0a0,0x332200003322,0x202323202023232,0x202cece0202cece,0x202fafa0202fafa,0x202fefe0202fefe,0x303cccc0303cccc,0x808f8f80808f8f8,0x3a3a30303a3a3030],[0xc4c4f4f4c4c4f4f4,0xcecefefececefefe,0xff0af000ff0af000,0xb1b1a0a0b1b1a0a0,0xf7a2f7a2f7a2f7a2,0xa0acccc0a0acccc,0xe0efefe0e0efefe,0xe0ecccc0e0ecccc,0xf0a00000f0a0000,0x1111222211112222,0x1111f0f01111f0f0,0x2222cccc2222cccc,0x2222f0f02222f0f0,0x3232f0f03232f0f0,0x7474444474744444,0xcccc0a0acccc0a0a],[0x8888222288882222,0xc400f500c400f500,0xff3bff0aff3bff0a,0x4400f4004400f400,0x4400ffaa4400ffaa,0x44444e4e44444e4e,0x4444cece4444cece,0x4e4e4c4c4e4e4c4c,0x4e4ecccc4e4ecccc,0xddddeeeeddddeeee,0x5656565656565656,0x5702570257025702,0x5703550057035500,0x5757444457574444,0x5a5a00005a5a0000,0x5a5af0f05a5af0f0],[0x5f0a55005f0a5500,0x7722550077225500,0xf7f3f5f0f7f3f5f0,0x7777020277770202,0x7777202077772020,0xddddaaaaddddaaaa,0xa0f5a0f0a0f5a0f0,0xa2a2f0f0a2a2f0f0,0xfdfda8a8fdfda8a8,0xa8a8cccca8a8cccc,0xa8a8ececa8a8ecec,0xa8fc0000a8fc0000,0xffaaffa8ffaaffa8,0xb8b8aaaab8b8aaaa,0xb8b8babab8b8baba,0xbbbb0a0abbbb0a0a],[0xbbbb8a8abbbb8a8a,0xbbbba0a0bbbba0a0,0xbbbba8a8bbbba8a8,0xc2c2c2c2c2c2c2c2,0xc3c3c0c0c3c3c0c0,0xc4c4cecec4c4cece,0xc4c4e4e4c4c4e4e4,0xc4c4f0f0c4c4f0f0,0xc8c8cacac8c8caca,0xc8c8eaeac8c8eaea,0xcacac0c0cacac0c0,0xfcf8fffafcf8fffa,0xceceaaaaceceaaaa,0xe2e2f0f0e2e2f0f0,0xe4e4cccce4e4cccc,0xe4e4eeeee4e4eeee],[0xeeee0202eeee0202,0xeeee0a0aeeee0a0a,0xeeee2020eeee2020,0xeeeea0a0eeeea0a0,0xf1f1c0c0f1f1c0c0,0xf5f5aaaaf5f5aaaa,0xf7f70202f7f70202,0xf7f7a0a0f7f7a0a0,0xf8f8aaaaf8f8aaaa,0xfbfb0a0afbfb0a0a,0xfcfcaaaafcfcaaaa,0xfdfd0c0cfdfd0c0c,0xfefe0202fefe0202,0xfefe3030fefe3030,0xff03fc00ff03fc00,0xff0af500ff0af500],[0xff22dd00ff22dd00,0xffeeddccffeeddcc,0xffaadd88ffaadd88,0xf5a0f0a0f5a0f0a0,0xf5f5c0c0f5f5c0c0,0xfefe0e0efefe0e0e,0xe2e2c0c0e2e2c0c0,0xf3f3e0e0f3f3e0e0,0xfcfc1010fcfc1010,0xe0e00000e0e,0xf8f80000f8f8,0x202000002020000,0x202222202022222,0xfc00ff00fc00ff00,0xff03ff00ff03ff00,0x303020203030202],[0x707000007070000,0x808cccc0808cccc,0xc4c4ccccc4c4cccc,0xa0a02020a0a0202,0xa0a0e0e0a0a0e0e,0xc4c44444c4c44444,0xc0caeae0c0caeae,0xcdcdcccccdcdcccc,0x1010f0f01010f0f0,0x1111101011111010,0x1f1f00001f1f0000,0xdd00ff00dd00ff00,0xff22ff00ff22ff00,0x2222020222220202,0x2222202022222020,0xdfdf0000dfdf0000],[0xffff2020ffff2020,0x2323000023230000,0x2a2a00002a2a0000,0x3232000032320000,0xe0e0f0f0e0e0f0f0,0xbabaaaaababaaaaa,0x3333101033331010,0x4040f0f04040f0f0,0x4400ff004400ff00,0x44444c4c44444c4c,0x4444c4c44444c4c4,0x4c4ccccc4c4ccccc,0x5454444454544444,0x5454fcfc5454fcfc,0x5500770055007700,0x5500ddcc5500ddcc],[0x7070f0f07070f0f0,0x7500750075007500,0x7575303075753030,0x7722772277227722,0x8080f0f08080f0f0,0x7777707077777070,0x8a8a00008a8a0000,0xa2a20000a2a20000,0xa8a80000a8a80000,0xaaaa0202aaaa0202,0xaaaa2020aaaa2020,0xaaaa8080aaaa8080,0xabab0000abab0000,0xaeae0000aeae0000,0xaeae0c0caeae0c0c,0xb8b8b8b8b8b8b8b8],[0xbaba0000baba0000,0xc8c8c0c0c8c8c0c0,0xccccfefeccccfefe,0xdd88dd88dd88dd88,0xe0e0c0c0e0e0c0c0,0xe0e0eeeee0e0eeee,0xeaea0000eaea0000,0xececa0a0ececa0a0,0xf0f0fefef0f0fefe,0xf2f20000f2f20000,0xfafa5050fafa5050,0xfcfc5454fcfc5454,0xfefefcfcfefefcfc,0xc0c00000c0c0000,0x2020202020202020,0x3333222233332222],[0x3f3f00003f3f0000,0xaaaafafaaaaafafa,0xafaf0000afaf0000,0xafafaaaaafafaaaa,0xbabababababababa,0xdcdcdcdcdcdcdcdc,0xffff2222ffff2222,0xffffc0c0ffffc0c0,0xffffeeeeffffeeee,0xfffffafafffffafa]]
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
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1818181818181818
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x10]
def n1_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[3,0,6,13,8,7,9,2,12,5,1,4,11]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d2_0 := decStates n1_I wBank 10 8 [0x4b0d34470ec0012,0x595c2c141c018565,0x241a7e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2_0 : LevelN true n1_T 2 n1_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_d2 : List (List Nat) := n1_d2_0
theorem n1_l2 : LevelN true n1_T 2 n1_d2 := n1_l2_0
def n1_x2 := toC16 n1_d2
set_option maxHeartbeats 0 in
theorem n1_len2 : 8 = n1_d2.length := by decide +kernel
def n1_d3_0 := decStates n1_I wBank 10 7 [0x2c78543c121e000f,0x9478063c231e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 8) (nx := n1_x2) (decHints n1_P 10 [0x7806504321]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
def n1_x3 := toC16 n1_d3
set_option maxHeartbeats 0 in
theorem n1_len3 : 7 = n1_d3.length := by decide +kernel
def n1_d4_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4_0 : LevelN true n1_T 4 n1_d4_0 := levelStep_fast (nl := 7) (nx := n1_x3) (decHints n1_P 12 [0x7531b6120b4a90]) n1_cfg n1_l3 n1_len3 rfl (by decide +kernel)
def n1_d4 : List (List Nat) := n1_d4_0
theorem n1_l4 : LevelN true n1_T 4 n1_d4 := n1_l4_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 := lowSearch n1_B n1_l4 (by decide +kernel)

def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,0x10]
def n2_QM : List Nat := [1,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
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
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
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
def n4_d3_0 := decStates n4_I wBank 10 1 [7]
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
def n5_d2_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 := lowSearch n5_B n5_l2 (by decide +kernel)

def n6_T : Nat := 0xacacacacacacacac
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,0x20,0x80]
def n6_QM : List Nat := [1,2,0x10,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d2_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 := lowSearch n6_B n6_l2 (by decide +kernel)

def n10_T : Nat := 0x2dc02dc02dc02dc
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0x3333333333333333,5,[3,0,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xa0a0a0a0a0a0a0a,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n10_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n10_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n10_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n10_B n0_B n0_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(3,0,1)]),(0,[(3,0,1),(1,2,3)]),(0,[(0,0,1)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[2,3,4,6,7,9],[0,1,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,0x10,0x40,0x80,0x200]
def n10_QM : List Nat := [1,2,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 10 10 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0,1,2,3,10,12,7,4,9,5,6,8,11,13,15,14]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 10 6 [0x2b3f8d22b3f4d22e,0x6069971a63c5815e,0xfe1b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 13 [0xe0b323aaa30130]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
set_option maxHeartbeats 0 in
theorem n10_len4 : 6 = n10_d4.length := by decide +kernel
def n10_d5_0 := decStates n10_I wBank 10 4 [0x7cfd1f2bc7cd21f,0x58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5_0 : LevelN true n10_T 5 n10_d5_0 := levelStep_fast (nl := 6) (nx := n10_x4) (decHints n10_P 96 [0x11333b31b1066024,0x3223362224326222,0x5117137311150770,0x8222133108802411,0xb4b3319338242223,0x5111909019232322,0x1151]) n10_cfg n10_l4 n10_len4 rfl (by decide +kernel)
def n10_d5 : List (List Nat) := n10_d5_0
theorem n10_l5 : LevelN true n10_T 5 n10_d5 := n10_l5_0
def n10_x5 := toC16 n10_d5
set_option maxHeartbeats 0 in
theorem n10_len5 : 4 = n10_d5.length := by decide +kernel
def n10_d6_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l6_0 : LevelN true n10_T 6 n10_d6_0 := levelStep_fast (nl := 4) (nx := n10_x5) (decHints n10_P 16 [0xb17e0242513213e0,0x1b12]) n10_cfg n10_l5 n10_len5 rfl (by decide +kernel)
def n10_d6 : List (List Nat) := n10_d6_0
theorem n10_l6 : LevelN true n10_T 6 n10_d6 := n10_l6_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 7 := lowSearch n10_B n10_l6 (by decide +kernel)

def n18_T : Nat := 0xae00ae00ae00ae0
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n18_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n18_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n18_B n0_B n0_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [0x20,0x40,0x80,0x200,0x800]
def n18_QM : List Nat := [1,2,4,8,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0,2,1,3,4,5,6]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d3_0 := decStates n18_I wBank 10 3 [0x34c795d1e2bcd423,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 0 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxHeartbeats 0 in
theorem n18_len3 : 3 = n18_d3.length := by decide +kernel
def n18_d4_0 := decStates n18_I wBank 10 4 [0x7cb11f2bc7cd41f,0x58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 := levelStep_fast (nl := 3) (nx := n18_x3) (decHints n18_P 14 [0x20150241302320]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxHeartbeats 0 in
theorem n18_len4 : 4 = n18_d4.length := by decide +kernel
def n18_d5_0 := decStates n18_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 4) (nx := n18_x4) (decHints n18_P 21 [0x20022e05e1000200,0x4365000]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0xaea0aea0aea0aea
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800]
def n19_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 := lowSearch n19_B n19_l3 (by decide +kernel)

def n20_T : Nat := 0x1aca1aca1aca1aca
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0x3333333333333333,4,[3,0,2],false),(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[1,0,3],false),(0x5050505050505050,3,[1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3300330033003300,3,[0,2],false),(0xff00ff00ff00ff,3,[1,0,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n20_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n20_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n20_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n20_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 8) n20_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 2) n20_B n5_B n5_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,0x40,0x80,0x200,0x800,0x1000]
def n20_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 8 8 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[2,3,0,4,1,5,8,9,7,6,13,11,12,10,15,14]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d4_0 := decStates n20_I wBank 10 2 [0x57cb1275782a2d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 0 []) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxHeartbeats 0 in
theorem n20_len4 : 2 = n20_d4.length := by decide +kernel
def n20_d5_0 := decStates n20_I wBank 10 8 [0x7c2a1d0a87cd417,0x1622e018f9643a04,0xb11f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 := levelStep_fast (nl := 2) (nx := n20_x4) (decHints n20_P 148 [0x1e10301e3111311,0x125335222041147e,0x1e10052522201e21,0x3e01e11e06558222,0x3441441001255243,0xe11e03e211351144,0x2224223e01e20221,0x5335100125124241,0x4034e095751e07e1,0x353350052522e141,0x333e0]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
def n20_x5 := toC16 n20_d5
set_option maxHeartbeats 0 in
theorem n20_len5 : 8 = n20_d5.length := by decide +kernel
def n20_d6_0 := decStates n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l6_0 : LevelN true n20_T 6 n20_d6_0 := levelStep_fast (nl := 8) (nx := n20_x5) (decHints n20_P 28 [0x1b20b434140424a2,0x6304b3b52322b720,0]) n20_cfg n20_l5 n20_len5 rfl (by decide +kernel)
def n20_d6 : List (List Nat) := n20_d6_0
theorem n20_l6 : LevelN true n20_T 6 n20_d6 := n20_l6_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 7 := lowSearch n20_B n20_l6 (by decide +kernel)

def n22_T : Nat := 0xa8eca8eca8eca8ec
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 := lowSearch n22_B n22_l3 (by decide +kernel)

def n31_T : Nat := 0x246f4e40246f4e4
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xff00ff00ff00ff,7,[1,2,0,4],false),(0xff00ff00ff00ff00,7,[0,2,1,4],false),(0xf0000000f0000,3,[0,1],false),(0x3333333333333333,6,[0,3,2,4],false),(0xf000f000f000f00,5,[4,0,1],false),(0xff000000ff,3,[2,1,0],false),(0x5050505050505050,3,[1,3,4],false),(0xf000f000f000f0,3,[1,0,4],false),(0x22002200220022,3,[2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xcccccccccccccccc,4,[4,0,3,2],true),(0xaa00aa00aa00aa00,4,[2,1,4],false),(0x3300330033003300,4,[0,2,4],false),(0x2200220022002200,3,[2,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n31_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 8) n31_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 16) n31_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 8) n31_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 4) n31_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n31_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 2) n31_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 9) n31_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 8) n31_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 9) n31_B n0_B n0_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(2,2,3),(3,2,3)]),(4,[(0,0,2)]),(4,[(0,0,2),(1,1,3)]),(6,[]),(4,[(2,0,1)]),(4,[(2,0,2)]),(4,[(0,1,2),(2,0,3)]),(4,[(0,0,1)]),(4,[(1,1,2),(0,0,3)]),(7,[]),(8,[]),(9,[]),(3,[(3,2,3)]),(10,[]),(4,[(1,0,2)]),(4,[(1,0,2),(0,1,3)]),(4,[(3,0,1)]),(4,[(3,0,1),(1,2,3)]),(3,[(1,2,3)]),(4,[(3,1,2)]),(3,[(0,2,3)]),(4,[(2,1,2)]),(4,[(1,1,2)]),(4,[(0,1,2)]),(3,[(1,2,3),(0,0,4)]),(11,[]),(12,[]),(3,[(2,2,3)]),(4,[(0,0,2),(2,1,3)]),(4,[(2,1,2),(3,1,2)]),(1,[(3,2,3)]),(0,[(0,2,3)]),(0,[(3,0,3)]),(13,[]),(0,[(1,0,1)]),(1,[(0,0,3)]),(4,[(1,0,1)]),(0,[(3,1,2)]),(0,[(3,1,2),(2,3,4)]),(0,[(0,1,2)]),(3,[(0,2,3),(2,0,4)]),(1,[(1,2,3),(3,2,3)]),(1,[(1,2,3)]),(1,[(1,2,3),(0,0,4)]),(1,[(2,0,3)]),(1,[(2,0,3),(1,2,4)]),(4,[(1,0,2),(3,1,3)]),(4,[(3,0,2)]),(0,[(2,2,3)]),(1,[(2,0,3),(0,0,3)]),(4,[(0,0,1),(1,0,1)]),(0,[(0,2,3),(1,1,4)]),(4,[(2,0,1),(1,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[2,5,6,7,10,12,13,14,15,17,18,22,25],[0,1,3,4,8,9,11,16,19,20,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,0x20,0x40,0x80,0x400,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x400000,0x2000000]
def n31_QM : List Nat := [1,2,8,0x10,0x100,0x200,0x800,0x10000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 59 59 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[16,2,4,17,9,15,5,0,1,19,28,11,3,25,32,13],[29,39,27,31,10,24,7,33,26,14,37,36,12,51,41,18],[30,40,38,43,272,299,334,50,20,611,49,48,60,22,8,62],[34,83,53,65,70,67,71,63,79,46,59,64,66,68,200,81],[154,93,157,89,74,75,90,92,42,61,156,250,82,73,76,80],[84,149,155,116,137,131,133,91,23,170,173,176,305,561,164,35],[145,72,88,21,158,159,160,99,161,105,120,231,123,136,162,175],[205,181,247,212,898,867,1057,284,282,342,189,215,178,198,115,113],[94,95,97,98,107,103,106,185,142,122,244,251,138,252,146,202],[169,168,163,239,246,257,263,545,306,383,69,191,165,77,78,174],[86,179,229,102,166,112,100,101,104,201,135,213,124,221,109,110],[119,232,234,127,132,129,134,130,111,230,140,143,204,152,147,148],[153,172,150,177,171,180,206,245,214,372,303,323,260,470,478,285],[276,279,344,397,403,572,227,222,241,190,108,114,117,118,96,183],[121,199,196,203,228,223,128,141,248,139,144,182,151,195,167,193],[194,184,192,220,85,400,579,1009,292,320,363,253,261,339,280,452],[291,278,283,298,375,314,341,347,302,386,262]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d3_0 := decStates n31_I wBank 10 13 [0x5077380380004e62,0x40a0980e401662,0x79c00d0040b03900,0xd814131881b010f,0x31b0a4068160e190,0x140c25206d602903,0x50a00b382c214148,0xd0a0033801]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 2 [0x10]) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxHeartbeats 0 in
theorem n31_len3 : 13 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n31_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 13) (nx := n31_x3) hs n31_cfg n31_l3 n31_len3 rfl
def n31_d4_0 := decStates n31_I wBank 10 192 [0x18073480c3680e78,0x2405d01807388920,0x200e591280401807,0x1cd201892039a4b,0x107c1401cd405866,0xc00e7200c5d01ce,0x1154a6800aa4b128,0x372084a060553920,0x1aa720040a000,0x274100a141aa630a,0x9ce400804000,0x6b1c81c09c8e14,0x4a40d8086b1c41b0,0x64560182c3a0a83b,0x4e4018f059018782,0x485435ca6140006b,0x1120020801001023,0x100281800720040a,0x15c0039038820007,0x1c81b4140039002,0xd804001c8280080,0x410021301c00240,0xe000e4008140700,0x821000e000e40d8,0x1c002400d0040e00,0x607000900040b0,0xe800a0c001c801,0x6c06000e40e00c0,0x2800720a006000e0,0x3912e3c8007206c1,0x4098003a00221000,0x1c01b098003903,0x40da0e001c828098,0xa07000332100015,0x1c80d07000330,0x6402038001c81907,0x41c000e802838001,0x7206c20000e405,0x130190007206c620,0x2c00390500580072,0x1c81b00c00390360,0x4014001c8282d400,0xe40d814001882,0x20a099000e40d814,0x6050001c854000a,0xe406850001c8,0x7242428000e40b85,0x6c000821280c000,0x6420036001c80510,0x41b000c46c836001,0x16001c10a000a406,0x4b414006001c0280,0x68800ed621d8841a,0x45842ce80e00c181,0x4840040615ce800,0xde011d001028060,0x8e84d0f4011d01c,0x15870008e8008f40,0x1210010282600908,0x33004740340102c0,0x2068020180484004,0xa0980e349140716,0x6071640d02c0e348,0x582a8800181c741e,0x64d9641c160aab18,0x36018aa2b0865602,0x6031d03d19c063a1,0x680e012031d02f19,0x456018e84c064031,0xc741280c018e80c,0x22580c740043a0,0x608b2b00801a1878,0x2871582f434aa4,0x6cff2b0200896e74,0x162c95470164aa0,0x590f044ac4c0f256,0xac0802274590112,0x587c050b40196c55,0x4cc0e07c561587d2,0x6424108b2201b010,0x1c23a10370ec422,0x180e11d650708e05,0x410070aa06838470,0x260d0385502c1c2a,0x24706d6629836059,0xa298b45a94cda26,0x4c98c54264a60d8,0x54298182a14c050a,0x21414d67150a60d8,0xb270b20d8185303,0x60c16a714400b2a8,0x5428844598a8712c,0x4823641b010e2598,0x74131d0050040a09,0x4cc00896131d0010,0x14011b0e40680231,0x28915801444ac0,0x4363300a00a2672,0x208051000b3901a0,0x83e660140d0040b,0x68cc0d8a0560340,0x415840178ac06802,0x2e8ac00970562e4b,0x403a721005f2b036,0x454ac00a28561281,0x41c84a0605a39002,0x8c0051c8010281,0x13902e008c005208,0x10106139002300c,0x4081d00136c04390,0x119]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := n31_g4 (decHints n31_P 173 [0x1d0005021fdfd025,0xe0fbb22dc0b010b0,0xf52220a44d4de0f,0x8dbbfd28d5122050,0x100f51020025510f,0xe05bb020f5f14b11,0x100520f559d00bb2,0x21512dcad1120020,0x59d001dc5110012,0x8d5457b04bd02b7b,0x20cd50404004de0f,0xd00254bb0bb40211,0xd1e01d01d010424b,0xd0510f5000fe0f2c,0x20f1055454]) (by decide +kernel)
def n31_d4_1 := decStates n31_I wBank 10 2 [0xd20068020201690,0x1a008080]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_1 : LevelN true n31_T 4 n31_d4_1 := n31_g4 (decHints n31_P 2 [0xbd9d]) (by decide +kernel)
def n31_d4 : List (List Nat) := (n31_d4_0 ++ n31_d4_1)
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := (LevelN_append n31_l4_0 n31_l4_1)
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 194 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n31_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 194) (nx := n31_x4) hs n31_cfg n31_l4 n31_len4 rfl
def n31_d5_0 := decStates n31_I wBank 10 192 [0xc5b3b002058b676,0x1e94071682b8020,0x30380795c0100c02,0x7c0f3b0020581e7,0x79d8011980f3b002,0x834079d85c0680,0x603ce435006079d8,0x100c1003d280082,0x68b1ac1c008643a8,0x121a00e209ac0b01,0x41368080180e20a,0x26d274412783e01,0xc0f00e79030031,0x7807398880f00e7a,0x1e414078073d0100,0x603c039cc2607807,0x1ce61b83c039cc8,0x145c1e01ce61c03c,0xf00e7902c1e01cf,0x501cb63b80e5b00c,0x39e4060b0073c8d,0x419800039ac030b0,0x1cd608800039e,0x66b07c0001cd6318,0x620000e7a1c40001,0x4dc01cb64f00e5b0,0x101a00e73374072d,0x4074483e1a00e6b0,0x401301cd60184009,0xe790501201cf42,0x1cd64f80e5b02c12,0x2c0201cf20b0040,0x39e4040200601d22,0x1c00c03a44140180,0x74c0180300e79010,0x801cce020062200,0x6730500801ce6198,0x3e0400e6702c0801,0x7398300400e730,0x1003020074889804,0xe730501501cf40,0x58282480e6b05118,0x12407258082480e6,0x1866039b4de01cba,0x1cb605856039e40,0x39cc09050073d1be,0x70028039ac380500,0x401cf401828039e4,0x400c1401d300182,0x65d80e5b1f4072d8,0x5d01ca6020ba039c,0x6039ac0b080073c8,0x72d8c60392c0b18,0x6039cc3601cb6360,0x360203e039ac3702,0x41823407398fc039,0x140200e73280072d,0x4072d8e40200e6b1,0x440396ce101cb625,0x4f2020060f80e893,0x300301cf20203403,0x1e4040e00301d222,0x1006039e40c00c07,0x238553991c2a95c2,0x8aa5b2845525830,0x154e60c0102a9cca,0x29cc5a154b60c11a,0x5000371ac010605,0x354ae00800371c8,0x139ac000e4273985,0x422000139e802000,0x9ce60a000139e,0x6920040009ce6168,0x139c8010100009,0x27338681396c010,0x4e57124272780201,0x272b83e1393cbc0,0x366b15c7209c9e14,0x5a238e62d11c570,0x48730580a38ce60c,0x1803072750880c3,0x5c7f0e4ac2487257,0x4406072730e8392,0x10393980a0607273,0x1cc0c00c393a81a0,0x301c269d40e0004d,0x134ec0181c269d40,0x69cc42134ae1080c,0x2b8bc2695c0502c4,0x71d0e5078b62f89a,0x84c0f1d0010181,0x11dcac068020f1d8,0x3496c01088773900,0x52e018030da7c001,0x560040c1b4ec030d,0x11f816b5174011b4,0x1ca5b00d192ea3,0x60fd6b1f8087296c,0xb0ea2280c161e56,0x70bc060b0ea1e80c,0x278ac1615c1c0b0a,0x416c0c1e09e062da,0x2d808060f06b0647,0x62344f1e076020f0,0x13c2835cae8d0bc0,0xec0b2365b1451b,0x15c2a2f4b6008144,0x8b6002dc5b0bcbd,0x10182e3b0008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := n31_g5 (decHints n31_P 389 [0x6f04de0df05b9f0,0xdf00030f0f0f000,0x1500012e001f002e,0xb032f01f3e010001,0xd2242f5b42fcd10e,0xb228d16d11f5dfd5,0xb03d13d21cebeb6e,0x4fd04d1d2e0f16fe,0xd1c6142ad426627b,0xc1d00f41c1c661c1,0x24f3f1c208dcd361,0xc1410f00fcd1c162,0xb04fe0fad51111c1,0xf10f6ebeb3d6eb6e,0x4002432eb24d420,0x52f54551e15f5f55,0xf41412b0505bd59d,0x1e062f1013e02262,0xa0f47d90f21f0202,0x517d31f141017d7d,0xf1151e17d122172f,0xf021ca0f26f17da0,0x400dd36f2124431,0x150b00b5082f51c2,0x46f303000314425,0xf30300030042f41e,0x5d9f30042f51e0c9,0x5005d52e030003,0x5d50041f0500050,0xd4ed433ed3fd47b0,0xd40e5d300335d40f,0x5055d7beded780e5,0xb2e9f024f214f40f,0x1f6d10b1615140f0,0x24145115116110b1,0x81501d9f0b0b51f,0x5366f56f5b0]) (by decide +kernel)
def n31_d5_1 := decStates n31_I wBank 10 192 [0x42e330021305c76,0x760051c2b01a0,0x5814448006b004e6,0x20e7000e6448005,0x18005b0dce7000e6,0xec08854001e90,0x25057000b600944,0x10006b004060080,0x40084c01000941cc,0x2000ec0e004001d,0x1028020010c2b0,0x92034010080043,0x40024801064020,0x2802010009200404,0x4a00205804002500,0x1000ec0080601000,0x730180e000f20090,0x70007a0200e000,0x3c842070007a1d,0x437038003984c070,0x1c001cc0a0380035,0x3581c0016c460,0x4c2d038003981a07,0x1c001e401038003,0xe40181c001e40b,0x40e001240081c0,0x78005b26c002d80a,0xec009d0001d96,0x1e506000b600886,0x3280c001d8320180,0x3e00a0080c00248,0x401800480200300,0x5e0c91d000f4008,0x399160016c8f00,0x4010540049064040,0x66001d859000ae02,0xf4190f2001e8010,0x7411000ec2282200,0x5b0bc11000ec1,0xe41c028001c8be,0x16c7c000b6230420,0xf2210005b3a400,0x1cd70000b61904c0,0x58380015c3225c00,0xdc32000e64e0005,0x1a200015d71000b6,0x28003585e0c8007,0x14c0c0e000398e6,0xa6b9000530a00,0x1e40b0c8003c836,0x3b2e600178030c80,0x50c4003d0021f800,0x1e8190c4003d08,0x43284c001d8050c4,0x4800a0084c0024,0x1c000ac00808130,0x94014010800049,0x9c001d00102c200,0x200a008c40024801,0x148003b0028f0007,0x1d801040003b002,0x8d8001d80118c0,0x3000ec0086c001d8,0x10100b001243281,0x760140102c00490,0x20d000760041f00,0x400490ca01800760,0x40a0010c0280201,0x15801184003b02e0,0x300238800665d000,0x47c002b002388007,0x5800760043a000ec,0xac90000560044,0x1c9220040033242,0x97e001c8012080,0xe400832001c8,0x7209465000e40083,0x4050009201065000,0x212814002480105,0x1240080805000920,0x28004100a0081400,0x416000e4028020,0x4800720044c000e4,0x680212800920042,0xa402050001c8,0x7200404030004905,0x4020007200422000,0x2406802020009212,0x4002902e00808002,0x720141b000e40d,0x1060080072014400,0xe80281a0080082,0x410000e8008a40,0x240010100b00120,0x106a7c0040400c0,0x53b0100306a76018,0x5018353d1d40306,0x6052ea4f0c4352f0,0x3b0a4892d8144493,0x6278b6211425b224,0xe208571149e2d81,0x35d8342d8026e158,0x240babb8fc730d0b,0x1205d020902b804,0x6d782980a4816c2,0x38840996c8b04cb6,0x1d81b04ca60e0265,0x58245196c0114013,0x16c2b28cb6031465,0x687e23af25e00ca3,0x418250063acbab,0x3802030607400406,0x13c06048f80e0605,0x42165d03401048ec,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_1 : LevelN true n31_T 5 n31_d5_1 := n31_g5 (decHints n31_P 1066 [0x5131313376f53b9f,0x313131830df11511,0x11220182f1151153,0xf02224b114b750df,0xf461f3b0f1220272,0x34f2f9f550f30b86,0xf150b210596f00b,0xb20af571f344f055,0xa0fc0f81f22134f0,0xaf5371f60fbb1af2,0xb92fa6f2204370f2,0x4fa2f0b54fa2f1e0,0x10b84fb2f0b74f6,0xb6fd2fc2fb2fb6f,0x164f84f1154fc2f0,0xaf10b0b11220b0b1,0x12254b0b616f00b3,0x442532bac6f1220,0x25b0040a1a4f94f1,0x222b0421e0d6f042,0x526104af22e2f4b0,0x620b9c4f122b4f22,0x2224040505225b2,0x4b21222451152200,0x4f5af02b2b94f04b,0x6f07af6af0e6f11b,0xdf00a020bb04f08,0x9b0b6602612808d,0x407f4e04022f6f1,0x50004d6f000d4f00,0x5055001e2040400,0x4440100448af2201,0xf04a4f417f4fc0df,0xba22e2f114101091,0x530200b6022252a2,0x7f54fc6f1027f552,0xe047f05225005053,0x4f0af00f9f2af111,0xb81f0b080f0b4,0x57f0b51e0df0b1af,0x111e013031e053,0x13031e0f2f0b59af,0xf0514251500111e0,0x576f3200eb250e0d,0xf03fe4f21e020525,0xeb2567f3d13f00c2,0x17f0b6f0425477f3,0xb51e022000320153,0xe01c500030003005,0xb7b52200331c5251,0x1aaf5200c9f7b507,0x21300113e0100020,0x31e012d115115332,0x33132200111e0130,0x22010012d005115,0xb15511005500110,0xf5051e00b0b2250b,0x1e200110010522f4,0x2211502255102200,0x62f2051211100111,0x4b15e70df56f0f4f,0xb164f51e127f5baf,0x5587f59b5750df9,0x22001010011011e,0x2001100220322030,0x4b2214bb0f533132,0xe25500105520134b,0xcafe4f0531f5a1f3,0x51d70df500047f05,0xb1f03e2e70df597f,0x51f21fb7fa7fc0f0,0x12e05a1f109f0df,0x50002200c7f0522,0x20202001011016e,0x97f505f00511f6f0,0x3f5211b1fdaf5101,0xf15111091f537f51,0xf15fd7f87fbaf1ea,0x3e260f1157fc1f36,0x3af11f2f51155111,0x1015151e15e7f4e2,0x91f123f74f010010,0xb0100152e1201022,0x3f1e1f7f1dc1dc10,0xf1d0f84f1e151150,0x3313132211eaf1d0,0x3313001d1f115115,0x50001d1f11d1f114,0x55cafa51e2505fa5,0x1e2425f040002baa,0x1208f2241e0d4f04,0x3d55e080f21614b5,0x42113e2418f141e0,0xfaf161123d3e2411,0x335f0028f008b12,0x335f045f76e0334,0x38f03b]) (by decide +kernel)
def n31_d5_2 := decStates n31_I wBank 10 192 [0x465e5f07e0d2f65d,0x42a2d8861516c314,0x221516c5e0a8b633,0x401288ae16944572,0x3a030ae5d0149f2d,0x657020572b8d62b9,0x572b8462b96c7515,0x6be8fc0115cae2e0,0x24160023a8368295,0x4011d401160023aa,0x785200c011f05901,0x406009283380c011,0x5421018023e00204,0xc011b41c018023,0x8e80680c011b40a,0x1748f008ba2b00c0,0x8ea450045d43402,0x440800928380100,0x11f00b020023a806,0x8de011d0111bc0,0x2008ba088f4011f0,0x76004945f8022e8f,0x2018b2011d403044,0x70008ea1e8e0011d,0x47c00470008ea178,0x2c08804763001100,0x1284d00608804941,0x14022e8020182201,0x78011f05d008ae9,0x8da0087c011d803,0x3426008da0504c0,0x60047500c1c008ea,0x8aebf8044f05c1,0x500467498022ba1e,0x2b80205004670b40,0x119cda008ae14004,0x685a0119c010300,0x3008ae0685e0119c,0x11ac0d004023383,0x24d020011d40d010,0xb008ea00820011d,0x46d0280b008da1b8,0x5a05804750340b00,0x4023c80205804750,0x45d1ec022e80a05,0xda00834011d4660,0x3403008da0500601,0x38011d8c1008ba0,0x18812e80c4097425,0x24095c2d204ae1,0x2006038ea0324e5d,0x1c791d006038f80,0x28420301c7c08c06,0x180e3a88c0301c7,0x71e4030200e3a802,0x2b8140713c0308c0,0x716c40038ae0d81c,0x3a80a0581c790580,0x100c0e3a88c0181c,0x400b05d0600e2c80,0x50bc582a8222c175,0x2e8022c15524160a,0x195c0d3a09e01936,0x10caec0886570204,0x38863f0dc432b87a,0x15c2f10cae168865,0xcb6008865760843,0x3085722d832b8082,0x18ea10810031d83f,0x3008018ea190100,0x680c760ec08018ea,0x2e8126100c76084e,0x317059018aa2480c,0x18f82e80c5519c0,0x609009018f808012,0x1080c7611821018e,0x62b8021080c762e4,0x31d4a5018ba6180,0x20c87a031d43225c,0x5d06c062b8380315,0x63c9240317452018,0x79298062e80a1200,0x60c80c750641d018,0x62a8181c00c750b,0x45d0040c018ea140,0x63c896031743a01,0x4050ec063c80a060,0x8031e40d010063c,0xec00814031d84f0,0x380c018f80085203,0x30a3f12804018e87,0x74104a0ba1f2505e,0x50c2f30c3f29c6b2,0x3a122525d4a47e01,0x5e0208b2b820479,0x341e8165a174142d,0x5228b6c38fd0e1f9,0x2db103f0108a2c80,0x21780a110bc1b150,0x2b818018887c0e84,0x700c3c020ec5f010,0x6c0415c42020a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_2 : LevelN true n31_T 5 n31_d5_2 := n31_g5 (decHints n31_P 400 [0xf248f51802080222,0xf000bc1f422b0f48,0xe1f065f55f0bf032,0x8f61f0400035ff0f,0xe011e040f68f0005,0x6b334af0bf4314f2,0x6b01bf6e078f06b,0x6b0058f3b10028f,0xf0315116b28f1bf0,0x78f0030f050f0506,0xf04505081558c4f0,0xb4c0f2dc2461f7a,0x360fbb242524f708,0x3330f030f070f6af,0x35371f305338d0df,0x345f7f0f0404fe6f,0x152bf8080270f304,0xf42592f34355d2f5,0x333f174f33f0443a,0x103b003b2e54b6f,0x75f0038f1e01100,0x896f7896f8721e01,0x88f818277878787,0x1d3452033bf24508,0x1e0335c435c011e0,0xf34ce0df4544e0f4,0x8f98f2341534de0d,0x1f86f035f2e065f6,0x33154a4f424000e,0xf1f55f11f4144bf1,0xd6f2b000221e0404,0x46f30432b4000440,0x1f4f5bf11f443f40,0x3048f455061f43f,0x4f1f004d41e0400,0x6b9027202f334230,0xf042266f20cd41e0,0x405002a1e0422092,0x424]) (by decide +kernel)
def n31_d5_3 := decStates n31_I wBank 10 192 [0x10082b80a0581073,0x1540415ca9020ae4,0x4c5f020ae2f01057,0x1820415c18074083,0x4c4b020ae6201057,0x18a041cc18168083,0x20ea01864041d404,0xec03020ea060060,0x1878779d85f3b4ae,0xd8752b9547795c0,0x38225b9581a308ae,0x1f079054bc0c96e5,0x28280a9e81004415,0x54ae120280a9f00,0x393401024473b036,0x11cbcc488e5e0404,0x88e56170472b034,0xdd8a1f02c239680,0x5cf0124aec60dd8b,0x4ba120925d004492,0xcc716d8d1f80624,0x3763c760518c5b3,0x111e8bc0c10a5b64,0x62e8f43d0687a2e8,0x150f41a4a8ba0e9b,0x495c11164aec88dd,0x164aec90b2570645,0x68664f00c592a808,0x2c332e820199740,0x6806199b4240ccba,0xe0556507ec98fc1,0x64ae00814159d82f,0x22754ac112f12e3,0x44ea0e022570403d,0x5c2f044ea178200,0x50ac0895995044bc,0x17416044b43f0225,0x58ae0197c5d04125,0x296158b61b8645,0x44a42f00a018d07a,0x4b6958f819290b41,0x4c0100cab3b08411,0x4ae0b32c53061012,0x4e5e0bc672b87a33,0xbc050accb8fc311,0xa018287a07c142f,0x51050bc050285e0,0x2ccc0285e0e8142f,0x5e1c814270940a1,0x7d2d82c0a1687205,0x63e95c3d1f4ae228,0x5b0919a2eb323f0b,0x51b8bacd95c052ec,0x60ba570892d29a5,0x700c5d2a80a2e94c,0x89c049d01c024a,0x1198093b0f604978,0x49c80d004093300,0x42f0029715801060,0x5e00c200f0f81887,0x20061e1e8500f0,0x1a0f8ec020061e1e,0x21097831084bc008,0x38084bc280425e3c,0x420042562e8212f1,0x560307f270301096,0x42d8023f9599c1fc,0x5e15c041f0b60b0f,0x430ca60198657030,0x194a5d010a52d80,0x687e4f6787ece8fc,0x403f2e89e1f93c0,0x7ecf8fc240fcba,0x4312eb443f6847ed,0xc2115c1d108b61d,0x404108b200884571,0x3a5008a5b1f8452d,0x65b065a42d816d19,0xa098d6978ec194b,0x41317452098ba028,0x4098f22584c5d0e,0x60834c5d6947e068,0x3d02d302e82cd396,0x3041a92eb503f4c0,0xc8061e9d4296a8b,0x70641c2b8368395c,0x2b8080e15dab070a,0x615405070ae0b838,0x80f20d8405700c1,0x2816]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_3 : LevelN true n31_T 5 n31_d5_3 := n31_g5 (decHints n31_P 458 [0xf0343202cb0df032,0x244f3f440a8fab0d,0x408b4e0110010e2f,0x21144885b5007740,0x332200f1c241c21c,0x771e06b9101177,0x8d10001611100108,0x72012f0df0001c24,0x30f06b09b4f6bf2,0xa8f100030f7bb0df,0xbb0df06b06b3b1,0x40404043e05506,0x3bfcb0df8870d1f4,0x182f1182f1133111,0x4bf06b092210b12,0x225e09d5223e066f,0x42355f08265f078b,0xe0406b00010f05b0,0x40404041e011051,0x261819e9f170b150,0xe0115e0881000278,0xad40011441110117,0xe033100e1f045f07,0x114131331377f036,0x455001830df830df,0xe033100440004000,0xe24a4402f2b3d426,0x85f3d3ce0df3da41,0x5417bf1141001e14,0x2f82f1133115142e,0xf2182f82f1133118,0x15110011444060f3,0x7802240d1f278232,0xbffaf08f27837878,0xb1e400444294f425,0xaf50c9f5a2f27f10,0x4d7f413009b0403a,0x2281f05c0df34f02,0xbb1af0006f26f24f,0x6f2457f49e0df4e0,1]) (by decide +kernel)
def n31_d5_4 := decStates n31_I wBank 10 192 [0x74aa080ba420405d,0xae3509c5517c202,0x740502c623c83631,0xae050a44f17c622,0x204f004522b85a29,0x322b8d40815c0a0,0x1a3193c160c8b64c,0x40118cae168c6570,0x2c1fa223f0146c2d,0x21f80a9896d311fb,0x1b86c57015132da2,0x70283627a641b15c,0x2ba661b15c0d0d89,0x315c5c0d8ae1686c,0xd8b60b06c5b0043,0x281657014362d852,0x2cb60286e059cc6,0x3016732440b2d852,0x2cd6028165b0144,0x30142d02ce60281a,0x75108570140102ce,0x316d261b80a4216c,0xfdad1fa683f2448,0x6daf1f80a3d96dae,0xae148485b0a4a72,0x3e4f064562b80253,0x41f2781a0f93d350,0x640f93c4f07c9e63,0x5496db11fb603f3,0xd13db31fb643f01,0x2068ae068344f028,0x2b8bc3f1185e2b8d,0x40fc04178b6008bc,0x2e45f2b88c2f95cb,0x78360195c0117cae,0x15c182341d39a6a3,0x3cc82bb683f0049d,0x961b95c01168ae1,0x1db50289e9b0144f,0x20519c170b40a3,0x5c2d184ae9b0bc17,0x7e068e24f004612,0x7e00992576dc7edb,0x6dc8fc2f280aedc0,0x370a0992ba6e7995,0x70a0ae0605057150,0x279b437424282b82,0x619c4a030aedd018,0xe8ae8f8dc170040,0x1874570b43a2b9e8,0xfd141f8021d15c9,0x5c2d12cae8a8fdbb,0x4db1fb783f0044b2,0x3e1b9947a15dbd1f,0x224caee00ddbf1bb,0x201b067380f02b99,0x77086ee08d457014,0x1b9b20d95c4006ca,0x18140c92d0a1ba42,0x60b5298302d11a7,0x40b45b00418168e6,0x28182d80a6096d3,0x189e0c16c0d060b6,0x1ac04194a60b3865,0x682c051cc170580a,0x28b60082c051cc2,0x51cc171800a358c0,0x2802051cc050b40,0x3180612d82ce216c,0x2d8760b16c04184b,0x616c05310b62582c,0xa496278985b0344,0x6070630ec292d818,0x2980862870730140,0x28505315066110a8,0x30d600844061cc0,0x301401030e627808,0x39b8a0216cdb010b,0x306c042981a16808,0x28744b03401010e,0x5028522680a2596c,0x2e802291542d148a,0x13466040ba0f820,0x40aa060204d0281,0x302059060102c8d4,0x3d4102c844081641,0x3270ba]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_4 : LevelN true n31_T 5 n31_d5_4 := n31_g5 (decHints n31_P 516 [0x4f2f4ee0df7e0444,0x4825af06bf98f402,0x20eb2eb0e0df9b00,0x202e0df001e0dfeb,0x6f9af0b9febeb3d2,0x2f03f0e7f2042357,0x400307700228af2b,0x568f30d2f20225c0,0xdf477f3d67f0050,0x285f140de0df02be,0xf0df872424017f33,0x1153331150200020,0xb0240a7f0321e020,0x7f53e01d0dfbb20b,0xb2e0bb1e0757070c,0xb1f42040a1f4bb4b,0x755444204b7f4204,0xf1f10b53f0b440b7,0x773000440140f6f,0x40346f4050507b40,0x43f2f0df505d9f,0x3f31e7005108703d,0xf007700082207bf2,0x3f115f1204207191,0x14773112dc428bf6,0x1771f7f141112d41,0x3f0df6554441dc41,0xd0df040152e052e0,0x8f42b0411b8f4e09,0x12e050f4ffaf52fb,0x1e14e01100112e0,0xb0112e0220100220,0xdf4b24b95fc8f19,0x45655444daf73ffc,0x2e052e0162e14144,0xdf4e0ad0df041f5,0xf4e041f7e04bb42d,0xb83f0d0df4e0bd0d,0x1d0df00221e49bfb,0xd0df40224004090f,0x1e49f0dfd8f0b412,0x4003d0df0dd8bf22,0x7f2425f2244d8f4,0x513315331e565444,0x1f1d1fd1f11331,0x2c1e03114141433,0xe01441e01e400400,0x4400011011e01442,1]) (by decide +kernel)
def n31_d5_5 := decStates n31_I wBank 10 77 [0x747102c9a348165d,0x4ba060165d1c40b2,0x16790880b2c87405,0xf2061085d034040,0x741a718ba0c80643,0xf2020f65900d342,0x6403248ba1104849,0xf20f8485d0a4a72,0x643a090ba0280612,0xb20c04859064242,0x48590a4242c82c12,0x41f3680253154220,0x740400ca93c81801,0xb29c834590ec502,0x640400c5e3c8440d,0x3a019e419074033,0x64033ab8e0197422,0x65d324032e85e0,0xcaa06070019d4c4,0x675030032e8500,0xcbae40065d0040c,0x1e422030033c8740,0x218a019e40503003,0xcf202876019e40,0x131c0400cf206808,0x20067913c0400cf,0x10c4bc640625e3c8,0x131d81900c313e05,0x42b04a0e15801028,0x560340102cec008d,0x402802281d801198,0x200cec028025d1d,0x6760144000cec009,0x2c25030560340100,0x56100162b002309,0x3b2b0029d1580118,0x456004ee030ec00a,0x16290940c1493c08,0x2301c801180a4200,0x103a278111481700,0x2128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_5 : LevelN true n31_T 5 n31_d5_5 := n31_g5 (decHints n31_P 258 [0xe05c405f52e053e0,0x420eb242233022b2,0x4112b004002210b,0x2bb2e02233229b1e,0x41d1f11d1f113312,0xa2e04006d46e03da,0x30a4007b00040d4f,0x4faa25f246d40004,0xb1e027f050faaf1f,0x5f003d1e0dfae00,0x43003f00e0df71f,0x9e0df53e055f0f1e,0x3f045500ee0df540,0x7f70f25f0be0df53,0x520f50f0df9e03d6,0x73f0111daf001100,0x30df1e1430df1010,0x19e011001e19e014,0x1151333e0314e02e,0x11e01e1de030182f,0x5bd53f0df02fe01e,0x101fe0511606fe0,0x11016e0511c8f3e,0xafe051173f195f00,0x4e033e051160]) (by decide +kernel)
def n31_d5 : List (List Nat) := ((n31_d5_0 ++ (n31_d5_1 ++ n31_d5_2)) ++ (n31_d5_3 ++ (n31_d5_4 ++ n31_d5_5)))
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := (LevelN_append (LevelN_append n31_l5_0 (LevelN_append n31_l5_1 n31_l5_2)) (LevelN_append n31_l5_3 (LevelN_append n31_l5_4 n31_l5_5)))
def n31_x5 := toC16 n31_d5
set_option maxHeartbeats 0 in
theorem n31_len5 : 1037 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n31_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1037) (nx := n31_x5) hs n31_cfg n31_l5 n31_len5 rfl
def n31_d6_0 := decStates n31_I wBank 10 192 [0x185b2f802000b676,0x162d97c2616cbe0,0x5c0a16c9e018b65f,0x4b6008b6570b45b2,0x165700dc92f8082d,0xf3f0026595c933,0x70010000f3b00c00,0x24079d8060480f3,0x3cee03004079f401,0x40203cee178040,0x301e7e00c0203cfa,0x3f0200301e7d0240,0x623c0f2f8123581e,0xa81e6d0241503cd,0x73d0020a81e76040,0x4f11c0f2782c0a81,0x73f0660797c3303c,0x30240f3f0340481,0x2079d85c0240f3b0,0xf3a87e0797c0102,0x4f51380f3c802270,0x160797c010400f3b,0x46603cbe0f81e5f0,0x1e0501e4f0680f2f,0x65b1a80f2b818079,0xf2d82c0796c1803,0x79f4f503cb6110,0x6c00820079d40304,0x42503cec00806079,0x487d00400190ec00,0x5e010c875044021,0x2d162f802010c875,0x825f00c07104de0,0x841368042093c34,0x17c03008413e8060,0x383a018826f07c41,0xc10104fa008825,0x700e7b01003104fa,0x3d8240f00e7b0001,0x3078072d8080f00e,0x1600e5b0102c01cf,0x601cf600100039ec,0x39ec2e01cb60005,0x601000039ec12000,0x1ce603000039e,0x67b0540001cf6040,0x120000e7b0ac0001,0x73d84c0000e7b0,0x6c0b000073d84000,0x39cc03000073,0x1cf605000039ec37,0x1ec3401cb6018680,0x3026039ec1204c07,0x1cf60a826039ac0,0x30801301cd615826,0x4380e5f00c1301cf,0x6048073e8600397c,0x39dc08048073b80,0x202024039ec8c048,0x2c01cbe01824039f,0x4039bc06008073e9,0x7a02004039ec1500,0x601cee01804039,0xe7b0100601cf204,0x560400e77010440,0x2007398060400e77,0x1ec0905407378080,0x202a039ec1605407,0xcc072f8660393c0,0x80e5f00c2b01cfa,0x1cb602028039ec1,0x39ec200240737828,0x2f87e0397c040240,0x300c2001cfa1880e,0x2f9ec0397c0b01cb,0x700c1f01cde4a00e,0x2f83e0397c1f01c9,0x39ec1a01cbe2800e,0x2d8300396c0400c0,0x396c1601cb60500e,0x3d8081c00e731300,0x3030072d8080600e,0x4a808039ec2201cb,0x154be02006039e4,0x263945f060552d83,0x60046e2b8003716c,0x1c84e77004251b8e,0x609cbe1c84e57010,0x4e7b0b0272783,0x209cbe0004e5b010,0x304e7d008272782,0x409cbe2204e5f010,0x184e5f024272782,0x509cbe00808139dc,0x204e6b004272b92,0x5278080184e7d014,0xc11c574f45e0227,0x3058e32b8304714c,0x298447215c1638ca,0x495c1e0e4ae111c8,0x3a80800072730b03,0x7050392b80803072,0x6072570100c0e4e,0x501039399061c95c,0x400c393a80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := n31_g6 (decHints n31_P 2817 [0x33f81dfd51df3033,0xdf2d3e8f13c51df0,0x133313133fd13271,0x5c162df12d115115,0xdf5c41502b0e42df,0x951502b0523df923,0xdf0915fd0a153df0,0x243df33341d0a583,0xf193df31333ee3df,0x3df3033151e3593d,0x53133b033fe3df34,0x33511533138b3df,0x300330f3df443df3,0x3131d131c3df2d31,0x104112d2d1141313,0x3e14441e10011001,0x3fc0340a93f09155,0xe09b3df0323422c0,0xf0323122c03fc031,0xf8f2b3e03000eb3d,0x3222334132bc21df,0xdf033abfe51df303,0x2d3233e8f132a51,0x11413331300300f0,0x2f30331e012d112d,0x38e030034e03b034,0x30033e033400030,0x3b90303b9d1df5e,0xdcd00360302df006,0xbf04d306bb02df04,0xb0bbf962df3148bb,0x8b0962df03031406,0xe03003030001e300,0x130003792df03031,0x10b92df016e03,0x1e032e09d13e0111,0x13e0101c92df01,0x92df03003008b010,0x4e08b03013131e07,0x31c300030033e03,0xad03003b07b2df7e,0x313ad12e38338b00,0x3307001730df1313,0x20f00fb3312f2df0,0x1730df410013313,0x302d03003b0313df,0x313132c032f2df0,0x16e030032e0e33df,0xb01041419f3df010,0x14400011e017e03,0x9303bd643df00300,0xf00f30ad43df2a30,0xf3df08d3008b00cb,0x2e09010f3008b002,0xf543df33320f306b,0x33293df331333f3d,0xf3df914100143300,0x40044116a3df2e14,0xdf643df303300141,0x1313e33df0335f3,0x31003313f5f00070,0x6f3df040040cc100,0x5e03b0404552b1e0,0xdf01001004441e04,0x8b01041511e07f3,0x441e01009d00015e,0x1e08f3df01001001,0x1e017e03b0104151,0x9f3df0100100144,0x17e03b01041511e,0xf3df00014400011e,0x3131300033bd06b2,0x13313bd005f3df2c,0xf000bd012c411003,0xf1d734df434df010,0xd00404d1e042e0f5,0x121e0744df013e08,0x1e012e032e010121,0x71df1020030ef0df,0x71df002220022005,0x110013e0100101,0x9e1df0de1df722df,0xe16b822df6103b6b,0xdffc1df4e0116b62,0x100062f012e0a22,0xeb021f9190a6091e,0x452a190f1a0f0090,0x100090f26f10aa5,0x1f6e090110100010,0x6b3e09109006b03,0x1f0008b0cbf031f1,0x20002c014e09eb03,0x1000fb0188800211,0x6bcbf000110014e0,0xf10a324df44a1e0,0x72f125b1e0df36fa,0xf94f2007b9bf7b6d,0xa2e0df51f7b80ff9,0xf7b7b56f41f11f12,0xba72f5b11f553d0d,0xf7bdd80f66750df7,0x1160b1121ee0df40,0x610b11eaf61185f6,0x11166110bc0f60f1,0xf5b84f1127b7bdaf,0x614b6114b121001d,0x614b638f1e1b91df,0x27b02011166114b1,0x6d7f66dbf7b12f9f,0x2031df0b1264fc2f,0x2a5f22bdda921df,0xf57f2e212212f20,0x931df9b614222114,0xf5b54f112a1f7b22,0x2ebf14b12621c31d,0x35f09f2b6daf31df,0xdfd41dfbb608fb0f,0x13afa48fa72f2541,0x2174fa2b80f20bc0,0x2022441df20201df,0x2e211229bf48f221,0x80f00909b1619b50,0x9001a1dfa90fd6f2,0xfa65657ba225500a,0x1df611216ea1dfa4,0xf16c0f6129a1dffa,0xe16262124111600d,0xf19b11600df61161,0x1661116112610b1d,0xe2f6b4f161126212,0xf1b1df2e1bb600df,0x8f3b1df16e2f1660,0x1262cb1dfeb1227,0x242f42fdda7f033,0x30300340f25b3032,0x4f127b2a42051f12,0x130320280f230309,0xcc0fab5dcb12b0f2,0x2df611212ab47f61,0x2df260f1fe1df0b2,0x6f25af0a32df02a6,0xb42bdb2b42b2bcba,0xf2bdd44f225bcbac,0x424c0f34f2b0afa6,0xdf241f81f215b22b,0x1af12e4f7b02772,0xdf2020782df872df,0x211f2fa4f213fd72,0xe12212682df20242,0x2afa6f13fd4fcaf2,0xf46424642112240f,0x3341c617ff7f70,0x4f1ccbc7f5650e1c,0x61c6241ccb1af1c5,0x7fb2fa7f300ac2df,0x1c12228f1303202c,0xf87f1122b244264f,0x11f43e5bb7f11f15,0x70df5b44f2225b7b,0x3fbaf6e70dff6f6d,0xf2af5b44f94f91f2,0x2f903df46eb17fb1,0x262ab6b1f1266cba,0xf513df2028f2df01,0xdf9f2df012b6f2c2,0xa3f2eae2f175faf3,0x2f7b57fa22f9fa1f,0x1f52f6fafd7f08f7,0xf02420962f0f462,0xd6feb192f009027,0xebeb473dfebeb90,0xeb61ff2feb74feb0,0x6eb62a83df565eb,0x23da73df202af2df,0x2f029209b4febc6f,0xdf20bf2dfeb86f2a,0xb161f7b291fcbb73,0xb0db2b02bcb04002,0xf225af2b225502b2,0x19b2211061662b1b,0xf040011661671f16,0x221101106101843d,0x147f137f70f1419b,0x55db5b003315119b,0x22e4f5b7b5bcbb2f,0x120e3df202426556,0x56fb7f158f0afd2f,0x106161bb150113e2,0x161bbc1f634f33f1,0x101cb04001166122,0xf97fcb75f1101106,0x1bb1cb122141bbb0,0xf217b7b8e3df151,0x14dfacf2df4aaa15,0x23fcb2b4a724dfa4,0x22a13fa81f80f15f,0xad2fa0f92f22280f,0x15562b002b60f33f,0x2bcb04002b5132f,0xf115502b2b0dbe1f,0x55fcbcb114465f98,0x5b96f3bf55e1f16f,0x8b013e01e251560,0x12227e0f1f0068f1,0x1f15e088023122e0,0x21123e0114e0100f,0x100f1f014e022001,0x85151bb022e01001,0x1201202204001805,0x1443f1517dab0df1,0x151517d7b9af1191,0x441515114511d9f5,0x14f1cb1011511451,0x1df5143f163f88f,0x5166f1e100220013,0x2f114110bf1a8f1,0x4400ab11417d3002,0x16bf02f1cb9191e1,0x400340441db02b11,0x3003488f417d11cb,0x14fc4f117d115b30,0x1149110001014144,0x973df2010a144114,0xfbb021bb0df4af19,0xb3df417dcb0df463,0x30031f3f7d14af3,0xf1e17d8812002022,0xd16bf114110bf1a8,0x145444225117d117,0x441b3f0a1e155e14,0x8b055e0101ae03e1,0x1e05510fe01e16e0,0x2b05002020502b7,0xf506f52b52b00202,0x1e02b5051e02b532,0x40502b1e052b52b,0x7bf3b03b02b05004,0x9b71e05500516f5,0x6b0509b050020205,0x9b5229b59b59b00,0x59b59b1e09b5051e,0xb05004040509b1e0,0x59b54bf6b06b06,0x504050bb4471e055,0xb5bb002020bb0500,0xb5051e0bb522bb5b,0x6b005bb5bb1e0b,0xbb050040405043b,0x52e05bb55bf3b03b,0xb54424f11500a55b,0x5551140050b51117,0x3e202200b544bb,0x5e6f3b5500055022,0xe02243f522500544,0x2b5b3b222b42a3b1,0xc45842bf2b400444,0x5550ad2df0508086,0xf1142052042225b0,0x515b46b45544947a,0x858bba03df55152,0x204404042bf45f55,0x50bb23b6af529920,0xb3df15dc1e5bb30f,0x8b10105c0df14517,0x54445211e252e10b,0xb1e530f550502254,0xa3b2b00220022503,0xa4002422a242a2e4,0x445f]) (by decide +kernel)
def n31_d6_1 := decStates n31_I wBank 10 192 [0x384d2b80a0009a73,0x9a5701406134ee0,0x34e602806269dc21,0x3c7b72c7e028082,0x68020003c760a800,0x15c44078bc0303c5,0x78ba0a03c5e0201e,0x3c572301e2b84c0,0x601e2b8140f17c37,0x22e0f15c0c078be1,0x3c5f0787e1d03c5f,0x1e2b81a0f17cca0,0x260f15c2d078ae7a,0x405078b60083c572,0x3a1203c5d02c1e2e,0x43b96c771f8060f1,0x3f0306d2fb983f08,0x43b80c010587d1b4,0x50382c3d8020105,0x604058570182c2e8,0x571142c2d8621617,0x42b8701615c3d0b0,0x160fc0c0b09ee685,0x70bc2c2bb9c1615c,0x2d8321616c010b0a,0x6174050b0b611058,0x1d9d01fb9e3f00c2,0x78144017c0100080,0x17c0b200ba069005,0x253e2f97a3f008bd,0xf6053a25f4f87e3,0x4000b8ec1500017,0xd61717c060b8be0,0x5c080b8ae5405c5b,0xbe1305c5f1d42e2,0x5c5f0d82e2fba417,0x42e2f8341717c0b0,0x641715c370b8ae01,0x44f0b87e0505c4f4,0x2e2ba661715c0d0b,0x21715c5c0b8ae168,0x290b8b60b05c5b00,0x41fba63f0142e2d8,0x738005b398002fa3,0x2000f600824001d8,0x7b0202a000e60105,0x6150007b0242a000,0x3d86e150007302,0x7d288002f814150,0x1001000770180200,0x3d822010007e0,0x5c26008003e88a01,0x4001dc3d008003,0xbe05004001bc37,0x1dc0d00800378040,0x7804001dc2d00800,0xf600804001dc2,0x301002000f60c804,0x10007d01402000f,0x3f006010007d02c,0x1008003b0620100,0x6070005f204002f8,0x5038003d81c0016,0x6218005f3a0002f8,0x6000f20280c001e,0x5f00406000ec020,0x3c050ec001ec8a00,0x404110003d088001,0x10001dc0b020003b,0xe602010001cc0a0,0x1415000f60281000,0x5e00415000ec0,0xb6028e8001e874,0x760cc002f98c0,0xbc088005e0042b,0x7a050002f27e0,0x3006048007e01014,0x500002f002048007,0x2842001e821000bc,0x98003d87e0017c0,0x1ec04098003c80a,0x5840001f4050800,0x5188003d89c00174,0x290005f478002e80,0x70c8002d8200017c,0x2f8d80017c63000b,0x70dc0b000ee1b000,0x16816001dc0b000b,0x3000f600816001dc,0x5f0140b000f60201,0x2f83e0017c7b000,0x5f01403000f60d00,0x60506e001dc69000,0x6f028002f8ca0015,0x2050007705c0a000,0x2f80205000770b,0x20013c61000bea08,0x388005f1c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_1 : LevelN true n31_T 6 n31_d6_1 := n31_g6 (decHints n31_P 3204 [0xd0df22011e21221,0x114118b151115115,0xb4110b11818228af,0x3f122121121148b8,0x3b2501e18af118f5,0xf3b48bb8ffc0df11,0x14b1e184b8111818,0x121123b42d0df411,0x3b40141e1b8f4122,0x218b111d0df5253f,0x13b221454441211e,0x3322113b15111511,0xe363773888375393,0x3007b00025b00651,0xf313e61df7b3000a,0x7b30007f0330f61d,0x30e7b557b7b53d8f,0x2df3030003d62df0,0x300083f00031e075,0x50005d92df05dd4,0x41f50054e0572df5,0x313000303e92df03,0x3009370040f51e06,0x311f51e3fd2df33,0x23df30300d23df03,0x6d51e007f0003006,0x1e06313002030303,0x133b0300030351f5,0xdfdd2df9bf53e063,0x5057b03319b993,0x56f57e061158b050,0x151bb3b3dfef3df,0x63138030003037b,0x3dffd2df750df51e,0x357b0336aa3df1ff,0x3137708883700030,0x63316b3df7b51e06,0xfea3df331d0f7b05,0xdf371e0a3337b5d8,0x7b50033aa3df36b3,0x3ba3df3132e0a333,0x30003037b550003,0x3e0ca3df3ab3df31,0x9a3df030003037b4,0x3083f1e0da3df313,0x3f545007b4003000,0x405005ce3df62e5a,0x3007003357b55544,0x372f53300ff3df33,0xdf31310322233e03,0x3037b4339003c04,0xf41e0424df303002,0x70888374e0300380,0xf53e004f3e063137,0x54e0004df05005b0,0x2e050061151e03b0,0x33b0f5054e08d0df,0x3773888372002a3,0x204df7b433933360,0xbf63ad0df151bb01,0x20033a3033c1f448,0x3600377388837200,0x327f5d3bd0dfed33,0xb03bad1dfc1f4633,0xdf012e7f03f76f4d,0x67f0b0b4cf1dfbf1,0x49db2e4334c4ab12,0x92df157c0f4444c4,0x115151130037711f,0x8bf03df0611440b,0x3df165e2df610b49,0x10b76f91610b1132,0x12156e2df0051611,0x1e7f919e0df15151,0x7b3df15151140051,0x1140052e14514415,0x1451114441581515,0x365544455711551,0x1577188857151130,0x1551145451110b44,0x60b550b44bb571,0xbb61110b6117e2df,0x30030b61160b03f9,0x3df0b48880e0b411,0x40b0b115544bb45a,0x44655571e1450e0b,0x3b5502e140051154,0x51511e5444650055,0x2e14440151515114,0x4b3f2e4191133443,0x5700011e060f4449,0x3111e01311770888,0x4657887550110300,0x81df50003061e544,0x371df100fbf000,0x32e03c61dfd61df,0xa3df005b51e0c8f3,0xbd3df50c8f6119be,0x993df893df11d0f,0xe050d23dfc23df00,0x2f1e0cf3dfdf3df2,0x3033573f0100b012,0x773888375303311,0x195f51e3003313,0x1030030030000b,0x8e07708883723520,0xf106606119b92e03,0x1df0334b1021521d,0xb3113181df530316,0x3325f13135305f39,0xe62df0e4b554b4b5,0x272df01f1502b30,0x2df337a2df1303b3,0xf13111e31111e337,0x1303a72df0338a2d,0x82df033213113113,0x153df1133131303d,0x303b309505f02b30,0x53df753dfc53df03,0x3df923df30553df4,0xdf06bd63df300a06,0xf0330af63df30e73,0x38b3df131303353d,0x3453df0331133131,0xdf33113313813130,0x33651e3713533553,0x1377388837130390,0x33133653df331133,0x3325f1333593df13,0x33b3753df3332e15,0xf0334b5339b37135,0x339b31135303853d,0x303953df0334b555,0xe4b431339b31134b,0x134b303a53df0330,0x4b31133501f39b31,0xb53df01110e4b44b,0x46500558b5501105,0x133c53df331511e5,0x5d53df1e13363337,0x74e032e140151515,0x3110013137708883,0x3773888371303903,0x5330cf1313130003,0xdf02202006b0111,0xdf2211201df2e2ef,0xf1e200229d0df541,0x32e0302002023a5,0x20300020039b1df,0xb1df007b42e03030,0x801df2c3f1095fe,0x211003e200b0219f,0xd31df112e2102200,0x2220a05004b022,0x13e210202201122,0x2c1df22f9b841df2,0xd1df331cf0220206,0x5f4329f7d1df03bb,0x1039f0b63d22df3b,0x1630b25300331df6,0xdf831df631df4069,0xdf151df69660b731,0xdf03b9330b125631,0x5901df531f1df2f1,0x10906f1df65f22df,0x3b01df152731df06,0x10b0402df63032df,0xf330b0641df25306,0x68f1df11f1df502d,0x96322f3c01df053,0xf330b0225306100b,0x61df1df2f1df602d,0xdf3232df3d01df53,0xdf1df03b702df2c1,0xf60b522538b8f1df,0xdf60b3b9673f332d,0x741df831df8b6ef1,0x3c1df3532df30b02,0xf1df002df10802df,0x1df241df22430039,0x251df609650b5f21,0x2dfe01df5741df24,0xf022140102df0563,0x902df6502f0f01d,0xf03309c09f1242cf,0xdf602df402df702d,0x2df33111df533502,0x3d02dfe02df06ba0,0x251df36966211df4,0x721df30b08b151df,0x901df111df1cf3,0xf211c01dfd01df11,0xb220b5671df5e01d,0x1df0ba01df2220b0,0xb10100bf01df0075,0x96022f00e0b9c0b0,0x220301312df212df,0x10bab90303311df0,0x110050b152e12df1,0x1dfe11df3cf021df,0x22001100d3f49f91,0xf0bf11df59f121df,0xcf511511df0b221d,0xf69f5cfc5f222df4,0xb6322f38af7cf16c,0xdf0225306c22df03,0x20032df232df6621,0x4072df721df0220,0xdf04059face31df1,0x4b52df040002b172,0xd21df0004224000,0x83f03000a40400,0x200d52df01f08cf,0xf010022022009cf5,0xf2e0d21df2b0051d,0x20a031e02bac00b5,0xe054246a2df4a202,0x202002472df5052,0xe050005052b50022,0x8f55000502202051,0x9b3319b205a030a8,0x222114e0502e2520,0xe2112200050053e0,0x100115115b72df2,0x1df1100110010222,0x10d5fc31df012251,0xe5f5021e011012e0,0xd5f1e03002202200,0x200211052e01009b,0x51151e10022020,0xe21e16cf11422421,0x2df3130202e21e01,0x313021122001e26a,0x66b2df03b08b2df1,0x3202054f431df253,0xeb2df3032e0320,0x10002200081df502,0x32005b41e0431df0,0x23362e3003393232,0xf40019f432223233,0x32e0302070264,0x27b52e022202002,0xd2df333003393237,0x5b532223203233d,0x44555055225b50,0x5acf01e55b52224,0x34af8f3f2dfa14f5,0x2df13131e0233232,0xf53203661df0335f,0xe4b400132233181d,0x31e0202020e4b40,0x2112e02220200231,0x2331333135c32373,0x15222e1532223233,0x169f114122245151,0x3513df31e1b31df1,0x51df06113df03b6,0xcf0423df5a3f0225,0x50503cf821df1b,0xf0005005823df050,0x5c43df50225000e3,0x300dbf79f06a33df,0x35e035951df06b0,0x1df2e0313131e03b,0x3df5253df113e0a5,0x35e030c3fccf004,0x1df2e0313131e03b,0x3523df393113e0c5,0xf243df11343df030,0xb3a303902515d51d,0xc21df3543df102c2,0x41df222514e51df3,0xf2ebf541dff31dfd,0x531df921dfbc441d,0x111e212f1e2dcf00,0xf0303112202141df,0xf51df6943df6a43d,0x61df06b003af25,0x53df853df0303332,0x161df553df653df3,0xa030205aa030255,0xf030205a0033205a,0xe02040020233e53d,0xf563df5020361df1,0xf461df0463dff53d,0x2b202b0031e0021d,0xf08b63a73df32042,0x74f25561df6573d,0xdff73df06b2b3a33,0x63df4254661dfe73,0x121df0861df0e,0xb63e93df30bf3df,0x209b3319b250b610,0x2202003e53df0225,0x28cf3761df313137,0x2413135e2871df20,0x15209b3319b12102,0x115961df331393df,0xb71df33115259b33,0xb209b00420330202,0xa61df1693df11209,0x33e0cf3df0300320,0x33e03b03063893df,0x84f51e0c61df2e0,0xf303b13130df3df0,0x4f525d61df63893d,8]) (by decide +kernel)
def n31_d6_2 := decStates n31_I wBank 10 192 [0x7c0c000be288005f,0x9e258005f0e8002,0x5c0d0b4003ba4400,0x2001dc170b4003,0xb60b802001dc0d,0x5b2fc002d9040,0x5c00398300016c19,0x1ec050dc00398081,0x2814001ec1602800,0xf602014001ec2,0x30140a000d602814,0x2d8980016c16000b,0x303425000f614800,0x60007b01038000e,0x4000b6110005b010,0x1ec0d010003d80,0x616808001cc17010,0x46000e600808001c,0x40016c73000b6028,0x3000b6028005b50,0x2001cc0503400359,0x3a02802001cc050b,0x79040002e8a4001,0x801800790100b00,0x143000bc600005e0,0x213000760c4002f,0x4003b00210000760,0x580100c003b00205,0x20500076194002,0x4003b01a0080076,0x1c817004003b0900,0x808001c80109400,0x7507e02802001c80,0x700c1a97c020d4be,0x17c080d4ae0306a5,0x54bc0a86a5e05435,0x6a5f024352f0561,0x10352f8401a97dd5,0x1d41a95c030d4be4,0x7c050d4b60506a5f,0x418284b6508fce61,0x532e93c3f0089e2f,0x299740a14cbe070,0x1a14cba058a65d04,0x72e9ee3f040f72f8,0x1a885f7587e081e,0x51ba5f3707ea20fc,0x17c2a0d0b66e8fc1,0x3806010687d00834,0x17c0b0d0be040685,0x780a018687b07c34,0x685f0d07e4e8685,0x4342b82e1a17cc7,0xa1a16c040d0b60,0xc902f8080186879,0x4fa4b0265f2407e0,0x40204cee0300409,0x267700c0204cfa0,0x5802030267702006,0x20133b80a030267,0x197c01054133b806,0x3e80210026770c41,0x775c132f80610026,0x2f8160997c3604cb,0x197c5004cbe4a026,0x4cee018265f0681,0x70140304cf600806,0x278140993c6904c9,0x196c0c04c9e28826,0x4cb60c0265b0641,0x10265b0a4132d82c,0x3e0ae02802099cc2,0x19985f010f82d802,0x10cc2d8026615c0,0x1cbc0fbb05f28c76,0x10e5f114872f8224,0x15d92f80a4397c19,0xbe121d65d3ac7e0,0x5c06008303e806ed,0xc1817401008303,0x5c080c0ae358605d,0xbe088605e1d4302,0x60570f4302b88a18,0x4301fbb61815c8c0,0x2e4986057770302b,0x57170302b85e181,0x303e82018174010c,0x5d068302e8060f8,0x5d1f86218178030c,0x2854091edde1fb,0x6048fa1180c091f,0x47700406048e80e8,0x3c428245f0740804,0x45e1a0122f022091,0x122f078091781404,0x1f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_2 : LevelN true n31_T 6 n31_d6_2 := n31_g6 (decHints n31_P 3400 [0x3df234b6104b2323,0x51bb604b3df0dbef,0x623dfff3df20bb1,0xf61df336ba3df101,0x3df1010723df9520,0x320071df093df1b,0xe0313131e03b035e,0x9b331113e0371df2,0xdf313393df102051,0x33ecf9b331251693,0x13493df112040202,0x3332403030793df3,0x3122333113337122,0x55e011e01533e8f1,0x2200571df2e01110,0xe50500555951e100,0xf545005443c3df62,0x52200c3f155671d,0x5ac3df51e03b055e,0x22009cf2e059c3df,0x220050221105000,0x22e050022200112e,0x25f53df221151e02,0x1112220100115112,0x2210010911df1100,0xf2a71df556fc3df1,0x68f20b71df15c20d,0xf0df0c71df9c3df1,0x61513d3df5c20df9,0x1c20df001dfd71df,0xdf541e511423df51,0x55ff0dfd3f2e5e71,0x61151e08b055e015,0x322054e0e5f2e01,0xbd3df03702200030,0x81df000223003,0x233063df33110022,0x1df53122362e3712,0xcf312200fcf53318,0x115e05005022201e,0xacf5000781df1e0,0x3df511941df2e22e,0x41df1581df5db07e,0x59e0004df050019,0xf2e050061151e03b,0x1e2050002200681d,0x200050011024e050,0x4df11220201e201e,0xe3dfac3df823df10,0x1001011881df1519,0x22110981df7d3df5,0x3df203b550005502,0x1e201e250054459e,0x4e0402266f522020,0x4be3dfdc3df24,0x4d21df000291df,0xf241e20404200050,0x3df1e2a8f422a41d,0x101015151115526,0xb31df1411c81df14,0xf114e27cf0101010,0xf1100111e200841d,0x104e2012c3f1801d,0xf3e2002224e02414,0xe2010011511125a3,0x1e2012c3f1100111,0x89f1401001511511,0xe100101c3f100111,0xf141115155463df2,0xf1e21149f2e1e81d,0x53d3df555215563d,0xdf5500511e28b550,0x3df3e2b41df52e11,0x44d3df444121466,0x1421ac4861df4040,0x11df44010104d5f1,0x3331e2c41df4222f,0xe3df13313523df39,0xe3df13311331133f,0x1533f81df131333e,0x3000a23df393332e,0xdf133113310332c1,0xf131003c21df33f3,0xa51100141333ab,0x5455005104df5550,0x40a551e255191df,0x4924df0400604df,0xe20400291df00040,0x20021108b2e01401,0x2e05110011e02220,0x8b2e0f41df1e205,0x2cf2e02220200266,0xdf0007f03000ac2f,0x200034df05f0451,0xf010022022009cf5,0x1df2e0e3f50621d,0x61df0002bbcf009,0x51df004f03234df0,0x681df50200010009,0x10000b002202200,0xf2e030300bb79f1e,0xdf33fd334dfa261d,0x1dfaaa5191df5361,0xa22a50002111df95,0xfaa1cf11f51df122,0x2b0300aaa461d,0x1d934df0761df,0x2211df2e0291dfa,0x10561df022020500,0x61df300a861df000,0x1e2871df2451df32,0xe1222971df221313,0x8f1e122212212e25,0x1e19bb71df034dfc,0x71df09bc71df1313,0x2c01df961df1cf00,0x9b029b2e5fa71df5,0x59be71dfd71df59b,0x334df9b9b339b221,0x1325f13111ecfd8f,0xd01df11881df19b,0x1df11d0f1311df01,0x1d0f1212010211e8,0xb11011e033212d0f,0x1020002116e09,0x3961df1110003202,0x34df1a61df310cf1,0xc110b10101981dfb,0x1dc121289f11211d,0x871df1e23e0212dc,0xe23e0b71df3ecf32,0xe20f1f1e03e21e01,0x3f05191df361df03,0x2971df29cf55000e,0x6e2c71df5881df5,0x81df2f01df0981df,0x5581df2e2481df23,0xdf53e250bf63f89f,0x81df15212bcf5461,0x1015e71dfd71df1e,0xcf9c1179f1e2e5f5,0xe2221df5cf189f1c,0x6e2a81dfb81df5,0x1113770888573e02,0xf600b096003115e0,0xa0b99f12243791d,0xa491df2b332402b3,0x233591df2b9393ed,0xfed2b2b661e22bed,0x2df02e22b691df99,0xf322210031e203c7,0x4009b1211322491d,0x2ed60019b11319b2,0x932323211331e216,0x461e32223222b2e3,0xed3330333237025b,0x30a2e13322232332,0x43df0242b32b202b,0xed630bb0b33df03e,0xb23763dfa03324bb,0xdf022a2b0a2b30a2,0xdf3100383e203763,0x3319b021134e2591,0x24863df222439b12,0x23e11e2691df42e1,0x86b720021e02001e,0x31112e0111377088,0x7588857550110300,0x54c040056554657,0x54db500553b55055,0x12322f196f3bf3e,0x208be91df56100b,0x315770888573e020,0x11155411b6f55e06,0x60fa3df010b1e200,0x1012e01012e05061,0x50023df0001e21e0,0xf0001e21e0bf3df0,0x101e21e06040404d,0x3111230031514203,0x1444011078871521,0x110141130031e151,0xe01e141144411100,0x7887211220010121,0x3903003132e018e0,0x261e54657887550,0x1e0631578873e020,0x4230c6f53e00a1df,0x7887552392300395,0xe20086f595546005,0xa2a1df000500111,0x44430aa540961130,0x1500200220027227,0x5005230a4f57e061,0x24d6fa56673df21a,0x220025a055100090,0x5e06115788700200,0xd83df315a05615a5,0x20022000225a5,0x52e0c83df114088,0x20522200a41e041e,0xe053e05001172002,0x61e5a3f224af5052,0x505955005405005,0x4a24df000a005a50,0xed23041e04000400,0x7887200223a22002,0xdf5a1dfaeded6005,0x3a7a1df4a1df6a1,0x24012020b4010410,0x510411004ba1df2,0x2440001f04102540,0x540aa1df104514,0x5069b241023201,0x4da1df0120b20121,0x1050e2f41040bb24,0x550d53df00155503,0xdf10050310a3f100,0x540100540b4fda1,0x541004403d2df010,0x20702110111e01,0x1513113125210b44,0x1125219b237121,0x214b002070211001,0x2571211151115125,0x515111512521bb44,0x521251444117122,0x500015510054c040,0x1511511e542b505,0x702512005101110,0x1132125511411011,0x2125141171223513,0x2512001511101005,0x2551144411011070,0xf11e2173e2411421,0xe020002211e2ca1d,0x100012e023120884,0x114e0102200112e0,0x54011052e014e0,0xb12300100cf3141,0x41e12002188dc112,0x22112151dc11dc11,0xe1553e1444007211,0xdf1b1df0b1df5e29,0xe22e12e2fa1dfea1,0xeb62eb051e21e11,0xdf40001d2df0c2df,0x3df406b0962e07c2,0xbc63df15eb122e1,0xf258b0a83df12251,0x11621130038b0493,0xf9167718880b7221,0x21130032e10b4b1d,0x220b02211d04df19,0x910b4b1df9191012,0xe1df1601005902e1,0x5b1df06b30003b2,0xdf03007f1dfc02df,0x3ca2df035b1df7b1,0x6b1df00034e03340,0x33403fa2df033000,0x203030b2df0335e0,0x5303033b033e0235,0xe30033349375e013,0x8b06061262c63df1,0xf0303035e0155106,0x303033e013539b3d,0x35203033e0135380,0x93333e0770888372,0x3030033007002342,0x966b65e010323420,0x6b92e026e83df2,0x332e023426b33366,0x323420303063600,0x306b1df3e0963df,0x30134300331e0300,0x900300010332cd1f,0x3334700330cbf033,0x4e033410303331e0,0x66d24df061d2df06,0x8372002a333064e0,0x35294e3031077388,0x3330220773888372,0x32e0ab4001252339,0x31e030030003000,0x42f40038b1df003b,0xf4e042f3030da2df,0xf06fe06b1df2e083,0x23025b3e0442f442,0x1e037007b0120303,0x2720030031e03003,0x3030022202002000,0x32e037007b40300,0x2094f40300300300,0x30313222322a3022,0x300037007b433003,0x30030031e0fc000]) (by decide +kernel)
def n31_d6_3 := decStates n31_I wBank 10 192 [0x748c048ee668245f,0x3a091eddf048be0,0x30122f8140917c05,0x1940917c3a048be0,0x7de0048be068245f,0xba278245f1cc122,0x245d02c122e82009,0x4123e83409174240,0x585f024ac2f03a01,0x5e11f802561581d2,0x512f0049197de21f,0x25f018022b4fa049,0x2d2d8625697c112b,0x2151ec110a8be0c9,0x2a2f8421516c2902,0x45b014030a8f60f8,0x2a2d82c1516c190a,0x27c96c083e4a6148,0x3f0589f2f9443f02,0x778c7e0b13e5b27c,0x1f8522b97c0915cb,0x212c5d014962f8ae,0x26c022f8b0011740,0x400c011d443008be,0x8fa0880c011f40,0x502406008fa1180c,0x30047511406008f,0x23e83a030047d0f4,0x5018023e8320300,0x4011d42f018023a8,0x6e08810011dc0101,0x8008ee0c810011,0x45700c08008ea02,0x4022f8de01174b70,0x457044ec008eea2,0x4023b8e001174590,0x477044022f87a08,0x13408804770bc110,0x44023e8020880477,0x1f403044023e8200,0x2822011f81704402,0x8be01822011f02,0x20045e290022f8d0,0x8f60c846011eca,0x300c23008fa02046,0x2f8ce0117c88008b,0x11dc7d008be0a004,0x1812011f4010240,0x70f8022f8780117c,0x2f9800117421008b,0x505c31008fa52804,0x230045f00c45008f,0x5008ea0c87a011dd,0x117c1c008ae0187,0x50089e4e0045f51c,0x2b00457790022d99,0x71f8022f83e0113c,0x3b8320117cc8008b,0x1064023b85e0c804,0xb0045f028022780,0x70a4022f9400117c,0x808011dc0c0089,0x71cc022781a0113c,0x804770142f008e,0x22d80a008047705c,0x11ec16008b63f00,0x22e8200117405010,0x11f494008ba0580,0x2368480117403218,0x307c023e8060f80,0x2018047d068022e8,0x22e832018047d07,0x47501403008fa018,0x201804750bc0300,0x42f008ea1d8045d0,0x45e05c01008ea0b,0xec01862011f1e50,0x4c3f2047e0084a01,0x47d0180e2ea4e3f7,0x3e0401c570140603,0x45f1d00e2f82a071,0xe2f8460716d4803,0x20717c21038be048,0x25038be0c81c5f3c,0x62b81c3f1180e2b8,0x7b01401038ee0081,0x20181c5d01404038,0x4038ba02806071f,0x62c0f4050100e3c8,0x1fbce5f10c7e4d8f,0x5020063b87ef415c,0x31d405020063b83,0x6028e8031f804020,0x7e044062e90a0317,0x21180c7b02423018,0x62f8081180c7901,0x2031d814018ba558,0x780317c0102]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_3 : LevelN true n31_T 6 n31_d6_3 := n31_g6 (decHints n31_P 2684 [0x3030327b0120303,0xf6112427b0331203,0x3f03319b0302ea1d,0x424df0141bb0302b,0xdf40336ca3df0302,0x331d0f0203331ab3,0x3331239b1df0203,0x3127b0ab03031203,0x3003008b1df030,0x310002c1e03037,0x300700034e030003,0x200f9f42e0303000,0x2002030002720300,0x7b42e03030310022,0x3000300307000300,0x34e037003022e0,0x230213e03b030003,0x8fe004f7e05ddb12,0x2112017e045d45d0,0x2e033e07708880b7,0xf2e0770888372312,0xdb1df0100b090322,0x31e0232020b123,0x3e1df44e02223220,0xf03df4c03b1d1df0,0xf4fc2df012106b30,0xd2df41e1208b913d,0xe1323df223df1910,0x3032013df22210b1,0x14b23319f0295f21,0x5c5c2214b001143e,0xbeb625b3df21114b,0x24ec2dfeb21c1dfe,0xf1514110c1df0a3f,0xb95ffb1df11123d,0x221e14e011e01e21,0x33df15133229b2e0,0xe003fe20014b1e10,0x2224b3e01121202f,0x96226006200016e0,0x6776888672600062,0x5052e06663c1df6,0x8722e020520026b0,0xf4cf0052e0622678,0x2e061164e051e037,0x220037f4cf6b0005,0x7088867235206062,0x1df6c1df90216e07,0x2235550318c1dfac,0x9022078872352553,0x1dffcf9c1df5c1df,0x5030952557c1dfbc,0x22720022002227b0,0x600507b55e0500,0x822df1601e1722df,0x111ec1df1e01011,0x10b61121fc1df0,0xb01f22df332df3,0xdf00d1df0cd1df01,0x300013e0441e0042,0xdf942df03b9106b0,0x30003ba02df434b1,0xf403d1df03bb02df,0x2df03b0006e1df76,0xd1df00013e0e7fb4,0xf02df252df40008,0xfb42df352df499f0,0xb004d1dfcb402d1d,0xb6bdb2df3b7e1df3,0xb93b1e003f352df6,0x1df08e1df00113b3,0xdf0044006b1df05b,0xf0013e0c42df05d1,0xb2df2e03d1df00b5,0xd1df017f1df03001,0x4b2df25112b2dfd,0xdf16ee1df0211225,0xd1df1e05b2df05e1,0x6016e044101000d,0xf82df062e070007c,0x64e026092df206,0x14e06bfd1df001b,0xb210000e1df0001,0xdf010b03001b2df0,0xe11b2df0067004e1,0x5e1df1e0162b2df1,0xe1df1e010100d1df,0x6e1df3bdb2df3b7,0x60cd1df8e1df011e,0x9ae1df0100c06b0,0xdf660900b0106b03,0x6b3069603b904c2,0x1df03b202df2c2df,0x302df2c2df0030be,0xf3c2df930ce1df60,0xb30391202df01c2d,0xfce1df06b2e1df06,0x1f20df04c2dfdd1d,0xb06b060fd1df1b0,0xdf91e1df00999300,0x613df3994e1dfbe1,0xb900b0902243036,0x122436fc2df30603,0xf310b1d1df900b09,0xd2df1621136fc2d,0x9161112220b12211,0xb263e1610b1d1df,0xf10002212d03df91,0x206bbd1df439e03d,0xe02220b0011e0211,0xdf38d2df20100017,0x1df00b096d2df7d2,0xb5b40331813df22d,0xdf463010200b0105,0xb016e2df7e2df5e2,0x2df1f2df032e0900,0x1df33003d1df10c0,0x2df30513df006b9d,0xfe1df100b091238f,0xdf00b060fc32e00b,0xef2df30713df00f1,0xf04d1df00b0914b3,0x13e06bde1df09e1d,0xb0110b1210001000,0x914001f20df00600,0x909001510b006b0,0xf16e09133df10100,0xdf8002c2df007b1d,0xf333df0b633df4f1,0xd1df3f1df2e00b67,0xf00c0a01df012df5,0x106b1062f04f1d,0x201100b001bb6121,0xb4c910b22162027,0x2112011e01110101,0x1df4e017e02220b0,0xc081e016c2df0ae,0x19e0df373df10c0,0xb01df0008d1df3e,0xeb007000666e0101,0xf556400065e060eb,0xd24df08b2316e13d,0x2515e83df2010564,0xf0b240b1260b110b,0x6113663e01df333d,0xf6603060653c3df5,0x6069f1df29fd02d,0x9bcb356155140666,0x2f13df560b047f0,0x514e24df5d93df01,0x6556114414bcb050,0x6cf1dfdb96605710,0xdf220b1224661060,0xdf0af1dff01df533,0xef1df1e1336bfcf1,0xd1dfe02df15f1df1,0x101102df1002df7,0x1df11cb10b22111,0xb6bb162110010b8,0x21e00f1df0633df0,0xff1df9cbb733df24,0xf556067c2df063e0,0x4e068e08b060e13d,0x23df556018c2df06,0x66b00018e08b060b,0x300306cb121247f,0x1e010112c1901e10,0x13399311001302df,0x2df1e0999559191,0xd7f902df191939f8,0x6e08b067001061e0,0x3304df19b14df001,0x4df192221e12300,0xe01012220b02211d,0x99000902e1910b1,0x31f01cbf00031f2e,0x1e06644700133663,0x4df40100166c02df,0xf41f24df4a1df091,0x1000900133dfc14d,0xaf3df4117e094410,0xdf2c99196b9996b0,0x919003b3b1e09c14,0x302df000ce1df001,0x3df03f1df00442c0,0x4d000211df2e083,0x21626913df1e0100,0xb001612220b72012,0xe14c2df601161110,0x6b16f20df810b161,0x71e04f1dff20df11,0x20df10e1df1002e1,0x2112013e01f20dff,0x90017e02220b0,0x2552016e099f24df,0x34df0012df2223e0,0x30034e00b0010001,0x1077188897200211,0x111412df112df903,0x22078872112011e0,0x11211300301014e0,0xf902207718880b72,0x43939441110b512d,0xb5522df5ab9ab004,0xb12df59f812df11a,0xf912df11504612df,0x711718fa12df712d,0xb102202112113003,0xdf1612dfc12df110,0x5fab909ab01e1511,0xb11c5f444003401c,0xbab19306cf712df0,0x3f12200110011910,0xb812dfd12df1e1c,0xb310bab909ab0111,0xb1ab913ff2df00a,0xb19309469f912df1,0x9115251d91df1a,0x4004c3f550be23df,0xdf02207227211211,0x22df7cf1a12df322,0x8721121130036e10,0x10bc3f1ab9022078,0xb20b0b21130032e,0x2df422df02200b88,0x1df0bf11df0b0bb1,0x421e0b110b0b1122,0x120bf12df1145cf0,0x4191133993ab1ab0,0x21dfd12dfabab004,0x15959c12df422df1,0x53f322df1150411,0x4551227211221520,0x244111551115110b,0xe15155114141ab1e,0x1e1622df00ab1df2,0x10011101922df10,0x101100a22df0001,0x2300310101e10110,0x2078872161221211,0x10bdbf1abb22df02,0x2011020022e1ab,0x7e22df888432df72,0xfd22df532df03107,0x12625eb1df632d,0xdf21e015519e0860,0x91df02182df20282,0x972df010250a9f4,0x2df040932df842df,0x4e04022002002261,0x2dfa6f43e0242df4,0x712df045c01514b3,0x6129a2df60108b0,0x31e01302b04b1df,0x3f2df030031e0334,0xe63df38b442df5c4,0x2df04052df2d2df1,0x5b000604df2b0081,0xbc52df02b0002b22,0x2df14f63df2b0002,0x31e0230302b015,0x4030030f32df3030,0x434df4f2df044f,0x300011e06f2df40,0x2df01fe52df6b1df,0xe03d1df1e04000e3,0x42b02b3024aa1]) (by decide +kernel)
def n31_d6_4 := decStates n31_I wBank 10 192 [0x7821018bc1080c5f,0x3a031ec05084063,0x28062f9040317c05,0x8c031dc29018be0,0x3c062f81a0317c05,0xc5d01401018ee2,0x10062e8640317410,0x70031d419018ba1,0x18ba02018031f404,0xc750ec062e8180,0x780a0200c7900404,0x17c32474be10bd25,0x2cbe540d65f0f1ea,0x11e5f0a46b2f99c3,0x745522c7e478fc09,0x5eb2e8127d174083,0x3e0d1505f2287e04,0x5f024442f076f61,0x7e02006221f00c11,0x6041dc33020aef68,0x82b8220415c1d0a,0x5301023020e6340,0x83b8280415c8802,0x570f0082b834048,0x8298420415c3e02,0x4041543f020ae570,0x32020ae080105713,0x6120105702c082b8,0x77068082b83e0415,0x2018107707403020,0x19020ae348105701,0x60501057060082b8,0x57130082b82c0415,0x3b8520415c51020,0x57030082b8080601,0x298440415c3b020,0x414c16020a60c01,0x2a80a0201073088,0x41d424020aa0801,0x62b8427695c0400c,0x1e1de577bc6e1f3d,0x21d4ae0d0123a9dc,0x4984570a4752b83,0x297c47054bc610dc,0x54fc0882a5e5241,0x297c14054bc02028,0x54be1082a5f0f01,0x482a5f0c8152f8f8,0xec152f8520a97c1,0x302a7b01401054ee,0x2e80a0202a7b0141,0x795824054ba0802a,0x2f02e008de760046,0x488e4f5287c02294,0x24472f0122397c0,0x7c471f08e3f11c5e,0x492f8288c15d491,0x76248fc04124be0a,0x24293c2b214be630,0x5b3787a0190a5f02,0x7c4aea28fc097c0,0x1fa963f1a14b2f8d,0x3be637044ec2bbe4,0x665f7d0332f8b23,0x2433278461997c11,0x2981997c1d0cc9e0,0x74010ccae028665f,0x14d2ebea3f00c332,0x565e004090acec0d,0x4be0283a159ec210,0x565f0342b2f81415,0x42b2e820159744f0,0x3415974240acba05,0x5481f83a018567d0,0x112f0f23f0c8792f,0x20895c45044be048,0x1d044be080225f0f,0x12b82e0897c111f8,0x895c9a044ae1782,0x3044ba080225d004,0x128225e00c112f00,0x7a583f7d87e5f0fc,0x178051a0b6058d05,0x38b60d19c5f00c68,0x465f0fc232f8526,0xc233d8341197c1f,0x465b064232d80a0,0x30232d82c1196c18,0x2908cb62]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_4 : LevelN true n31_T 6 n31_d6_4 := n31_g6 (decHints n31_P 3450 [0xdf3302b3014583df,0x103df5c4932df742,0x3115c5403df55c33,0x45cd32df642df939,0xc401154d1df5c5c4,0xdfb8f542df912df5,0xf691dfa13df128c3,0x4105215fa1dfa52d,0xf2b61601019c3df0,0x15029f0852dfd52d,0x1df04e52df5c1052,0x42dfb13df010255c,0xac3df2ba12df0405,0xf513df010113df11,0xf112df07d1dfb52d,0xdf010213df12bc3d,0xc52df5c8b1df713,0x4c13df01024512df,0xfb12df040742dfac,0x6f3df40031e0d42d,0x313df012e01100,0x440bbf00c21df090,0xe22bcb25bcbacb00,0xdf2b921df2b33111,0x32e02ba42df00a32,0x2202200e04df2b02,0x2b09000413df0100,0xff42df000442df00,0xb44ab2b052df4b1d,0xe43142df4344ab4a,0x1e20021e04252df2,0xaf43e0062df1e040,0x2b04014452df2b00,0xbb3fdb42bf452df4,0xfad0df3f52df33ed,0x44b32df652dfbd0d,0x4f952df4034f0db0,0xdb222bdb2adb4443,0xa9f2b939366225b,0x2004db2ba52df0,0x21df2b000225b022,0xb42e040083f4000d,0x4652df00552df042,0xf4ab44224ab4ab00,0x4044952df8e4d13d,0x145c392b2b44400,0x9212cb322b4303b3,0xb30242aa2b0dcf90,0xf40424204242b302,0x503b0462dfedd63d,0x3306c1df0410521,0x10962df4e08b3,0xe0f8f4e078872552,0x2002009d1df0041,0x32df22b000cb2022,0xbcb01107882b8777,0xba62df2b031df2bc,0x225e09a1df2b2bc,0x1e21e04e21e0222,0x302312033e01e21e,0x2312034e036e0222,0x200200036e022230,0x887221e022030220,0x172dfa4e061167,0x4a072df00bd1df0,0x932db22b4240252,0x2e04551e012e0409,0x2df41bb13010dbdb,0xf45e042e04044067,0x2030034672df4081,0x1078848774200202,0x2552ae07071e401,0x20382df27b1af65e,0x300963df303061,0x336e02352000103,0x20013131e21e05e2,0xe022dc3df2021302,0x1e02102002220243,0xae09e25e04e21122,0x2223003009a3df3,0x40332e0631320020,0xf05e2030083df2af,0x2df03101e203e72d,0xeb3df30243122387,0x33e023122e03fc00,0xf033311c3df31300,0xf30220231203082d,0x5e04e2143131932d,0xc6073e07e25e01e2,0x17fe02552ae0707c,0x1037e07073e01e1,0x11221e0211210101,0xcc2dfbc2df171717,0x303a32df782df21,0x1101e2111e212f2,0x53002020027272e,0x72df6116200239f0,0x26e07071e02257fb,0x70022e11e210103e,0xf2f6002552ce070,0x552600435e07071e,0xa1df020982df1e02,0x12df04b03df01625,0x70700010f72df52c,0x1112120002028e0,0x351441717110b10,0x220115112121503,0x2021e0252727076e,0xaf5182df002023e0,0x21127279b1511655,0x26160482df033020,0x73e0331e1012060,0x18e02021e0252727,0x23e07071e03222e,0x116e4f5002020002,0x25e02021e0707005,0x1717114b10011321,0x7c1df05015232333,0x20ee2df102201133,0x2df111717bb15115,0x20140303b32df88,0x2151e10120602612,0x3a9f982df1717112,0x1211e2111e2030,0xce2df50707073e01,0xe01222e100202ce0,0x582df06fe04d2dfb,0xfe05d2df9e0565f5,0xe0de2df9e0511606,0x2df52e122511608f,0x145444c03df1e1fe,0x2100101115101022,0x10101010102c102,0x1e10303030303031,0x1e210102223e100,0xe203031e20303101,0xe022002221221e11,0x200042e00f2df42,0x82df13f400202202,0x3a82df01e383148,0x31d32df303100310,0xe0300fc008301431,0x80030033e013132,0x4e28221e10ffe08,0xdf03101e203c82df,0xe0306b2431223b82,0x1551600435e07072,0x33317171114b1e0,0x11338c1df0501503,0x331001037000110,0xf3000131303e82df,0x370703031031e32d,0x1e01110001e10110,0x1010100030030303,0xc92df13e0102e10,0x14121e012e0110,0xdf40005c2df0409b,0x6b0292df30008c2,0xe2df06b0005500,0x92df30004e2df500,0x117f392df1106b04,0x9b141239b009b241,0xcb9001803df21300,0x192df2843dfcb040,0x69d2df050159b00,0x28d3df660102215,0x10d5f4b248e2df09,0x58b0803df20592df,0x6392df903dfae2df,0x3df1009c2df091e0,0x292df32e011007f,0xf09000110012e010,0x2200f04df1029e2d,0xe0100492df300220,0x44dfd34df4e01112,0xe1dfee0700072e04,0x544df14e01e13e00,0xe1df101000fc12e0,0xe010103fe01e1000,0xe01e108b051e0111,0xe032e033e01e112f,0x34e08b03013432,0x2e031692df008b10,0x1601e106992df033,0x14417e01011a92df,0x1122e012e010cfe0,0xdf1e01019e078872,0x3e01000101000b92,0x2b1df892df2e01e1,0x1010110001101e10,0x101e101101012e0,0x2100042094020021,0xb4102207889b8771,0x30083011141119,0x332e063134e0103,0x2a2df04031d70df4,0xdf33360a2dff32df,0x7af687f011025e70,0x556201103003c4f6,0xdf3a2df337887226,0x1c61c3361a2dff32,0x2df1e21e01e2baf6,0xe22e02e21e04115a,0x5b12006101e21e01,0x2330011300120702,0x1601006901e32233,0x4a7f4da2df10fe0a,0x22233e0332121e0,0x87211220024e036e,0xe28220013e022078,0x220013131e21e04,0x39b3319b20201213,0x6206902210012,0x1131319b33788721,0x77022e021e020021,0x12e032217889b8,0x1030030083011,0x707000336e01353,0xf8080645b45b11fe,0x163b2df106101b2d,0x42df005b2df1e016,0xdf001060331df010,0x251e1610110104b2,0xb07b2df0301c1c06,0xf2426a93df230003,0x7001c3303b09b2d,0x31c30030030032e,0xb2df1c5560501c3e,0x1c0061c1c31c3dba,0xcb521c03b062561c,0x88024425e01c3b0,0xe01c1c5e0431df3e,0x3c7fab2df7e0443,0x8487742552011030,0x1c1c3e4022078,0x14df40fa2dfea2df,0x41e0fc32e062e06,0x34e033400030011e,0x93311e3535c33313,0xf4122ad3df5c41e3,0x119b100b3df20b1d,0xf1bd3df0eb2df36,0xbb2df2106b2df11d,0xcb2df010122cd3df,0x2c0001040ec0003,0x30007b2df010100,0x1e05d62dfc62df2e,0xb000a1f41e08b2df,0x1010022200205b22,0x5b4031e09b2df0,0x61e04ca2dfba2df0,0xdf0e14dfda2df1e0,0x2352033113033ab2,0xe393031077388837,0xf531df3991202b21,0x20322230335bfb2d,0x3031077388837200,0x700192df1e35b339,0x3334339333003e3,0x122f13df123021e,0xc02c2df706631df3,0x101c2df077000,0xf4e06c2df3e01551,0x3902c0031e06731d,0x1c1220c93df2130,0x3723520001030033,0xc1030036e0770888,0x2c3c2df066032e0d,0x273fd93df206b12c,0x1007c61b2df88800,0x6831df6b6b996b6,0x6b4c2df66f82df60,0x23420332c2c3033,0x34336b33b30070,0x2c030036b06b3,0x36e00b2df032342,0xf30134300332e030,0x7b2df30010332cd1,0x303292df1e340390,0x90034e0334ca2df0,0x4091e06b0aa2df00,0x3000222404220406,0x7200202203223060,0xecbac2df0110788,0x33772df5b931df5b,0x8883722331320390,0x3903311313313773,0x37738883723120,0x3133dc2df1313391,0xa3f22a2030a03011,0xe11e24ec2df2e125,0xe291e0a02b002223,0x272df09aec2df101,0x904df073df33306b,0x23313337a2df4333,0xb0413df62713df22,0x4df02246213df03,0x3df08b62d73df20a,0x62df29209eb24677,0x2dfb04df244306bf,0xdf9151000d12df07,0xb00441e14111d04,0x4df02b0052200111,0xf2b1e03b02b4e0e0,0x51e09a2df2bbc3d,0x11102b000220400,0x8b014e0f04df010,0x2e011e011e01e11e,0xdf032e030032209b,0x1100220022003cd3,0x333014df173df333,0x9c1df4332213334,0x220]) (by decide +kernel)
def n31_d6_5 := decStates n31_I wBank 10 192 [0x30233d8081c04673,0x4679088232d8080,0x2cae019565f01003,0x1105b024882d8025,0x703f19c7efb8fc16,0x63f5387e1da9c5f7,0x9050bc111be5b37,0x61c02857090142f8,0xa17c141f8180a17,0x50ae0b8285f380,0x28285b004142b9e,0x600c142e8480a174,0x2f04a0a17803050b,0x701003050f84a828,0x2ec7e021765f1f47,0x24be2e8dc04174ae,0x125b1f0092fa9e0,0x38092e9d20497cae,0x640497c10024be2,0x7c0b024be1b0125f,0x4be538125f540092,0x125f198092f84804,0x4ee2e034049dc1a0,0x3c0a0249e0083404,0x49e1d8125f030092,0x124f3ec092781a04,0x93b8d40495c4f0,0x6c17004093b82e2e,0x4b60b0125b060092,0x125d088092da7204,0x92e94e04974100,0x220497831024bc12,0x1a024fc280125e5,0x4a049d952024bc24,0x4ec240b8049d8010,0x5c3f7e47e2400204,0x4aa0f0be100785f4,0x3c020785b00c3c2f,0x6fd8fdfa1f8061e1,0x1f15c3e1f8341f17,0x62b82ea987c7754c,0x5e05c010f8ee0087,0x63b0021f158030f8,0x5f080212f82e0087,0x12f8be1097c62084,0x108fc46084ae0184,0x3004212b9721095c,0x1f84a1097804084b,0x78fe3e0107f2f0fe,0x85e15c7c1fa9e3,0x7efe8fdfc1f98637,0x6023fe5d2947eff0,0x7987e5f3a47f000f,0x70043f2b80a1f97c,0x2f88a1897d370fca,0x97c190c4be0e862,0x14422f8843f0143,0x78141317c053c4be,0xfc29804be0684c5,0x643d2b8644b95d46,0xee148405f0706e0,0x7410080ba0280210,0xba120405d02c202,0x741d00c203e83410,0x76101740500c203,0x404e2e82e0084075,0x1a027154cf138aa0,0x447751c7e0089c55,0xa018c47d014011,0x5c521f80a020c479,0x102b8203f33c102,0x7e4e0fc01040ae68,0x6318fc0b18cbf010,0x1b816570d87e360f,0x597c0b1f8140597c,0x2cae028165f0340,0x28165b0040b2b85a,0x15c03334be420fc0,0x14f62fc063700554,0xa4a17c1d250be0,0x6c1f218be0d4085f,0x70297c0500c863,0x3ea80fe061f8f63f,0x7038fc921f848491,0xa61f80a1216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_5 : LevelN true n31_T 6 n31_d6_5 := n31_g6 (decHints n31_P 3650 [0x5e02102220022202,0x15e3df20db1e13e2,0x14e0114df010011,0x223e01e11e03b,0x172df0a0a220bb,0xe2000400ab24df0a,0xd2df0ae62df09a01,0x3214df273df30333,0x28a2df2d32312003,0x113133133d2df200,0x3e01e121212d112d,0xe101fe016e02224b,0x229b24e013e02021,0x5222000320312210,0x2337e07708883723,0x3888372352223393,0x142df5c333022077,0x223033fb1df43335,0x3888372300032032,0x91202b2641e36377,0x7200203222303339,0x1e39360037738883,0x2e020022230035b4,0x1e06223770888372,0x4df0400597f44e03,0x61141e03b044e011,0x13397f4045e051e0,0x1e35333933314e3,0x3902002000b1f40,0x2200022240053,0x4e06114770222472,0xe04001e2df00acf5,0x11bb0303db1b7f42,0x22230035b04306,0x6313770888372002,0xb3df15b4030032e0,0x30dc1f6f0336331b,0x2223033034a2df21,0xbb3df3700205b203,0x35b336b30a2df3,0x22230035b405b6b3,0x313e92df03200200,0x400030032e01a2df,0x4461e4222455005b,0xe4392df2e4cd2df4,0x30205b200335b5b1,0x902a2df313103222,0x35b4492df1e35b03,0x2df30300d62df030,0x9023f40030003a,0xf50040006b0b62df,0x5b91fcd2df0bd2d,0xdf030002225b0422,0x4d92df04040ed2,0x2e2df3e2df1e050,0x4003949440004940,0x520331130334415f,0x9360037738883723,0xb1e02eaf461e3533,0x8720002200222e06,0x7fae2df9e0611378,0x45444700051522f,0xdfcaf50011101005,0x150580804511ee2,0xdf00511be2df0051,0x40501242df000f2,0x11ee1df010105001,0xb06b011d4f1fe2df,0x12010014b6121004,0x1016e02224b2e021,0x13132e0314b21000,0xf2df00035e03b030,0x2c2e0393e031e02,0x312cb090cb93bbf,0xfc53df02033314b0,0x30d82df953df372d,0xaa063df562df2a3,0x3462df3933004b2,0x930390122073df03,0xf3022173df762df3,0x2df3008b0303442d,0xf0033ad06b03004f,0xf33033e82df03020,0x330371033533e73d,0x4494110064330310,0xe40506045dd3df54,0xdfdb900644404601,0x3df3341203032ed3,0x35f2df1311e313f7,0xe031300030014003,0x140033133322336,0x134303083df0330,0xfb031003fb1e070,0x4552b2e04030100,0x6f2df00045e03b04,0x12e01004440041e0,0x440017e08b040451,0x1e0614df03003004,0x39e03b0304353,0x5541e0714df04001,0x4440019e03b0404,0x1313962df300330,0x31bbf30010332c13,0x2df3933300031033,0x332233904df13246,0xe133133313113222,0xdf132862df393331,0x103222302233014,0x103103331442df30,0xe066e24df0006001,0x2224b22010033,0x2e03b06061e01001,0x4b012200992df6b3,0x125521e031e0222,0x1166b0013e032e01,0x110033a92df161e0,0xb92df0692df0001,0x3a033031e010111e,0x3107738883720020,0x83723122e0331330,0xf2df00036e077088,0xf03a73df3e031e07,0xdf3af2df0bb0c33d,0xc82dfa03324bb9f2,0xdfa330a2b304a2a3,0x1142440440224872,0xe21e4cf2dfbf2df4,0xf2b0303241e21141,0xf2df33b82dfa662d,0xdf9f2dfaacf2dfab,0x12039033111e2fe1,0xc302207738883723,0x723122e033133315,0x31e02207708883,0x3df2df30306b030,0xe07708883723122e,0x6b0333000fc00033,0x36b0013700234203,0xfc3103fc82f013,0x10323422e033110,0x12e03030003035e,0x6b0262df00030,0x303df2df011e0104,0x131e10cf3f34df4,0x10f1df012e010400,0xfcfc1e1fc82f00fc,0xdf1011e01e10fc10,0xfc1fc1e1fc110f1,0xd33df03d73df1e01,0xf0145c3003df0bb0,0x3df0bb0143df0393,0xf783df033145c320,0x162df3045c33a82d,0x104683df01145c0a,0x2077122247214122,0x31df1411542df402,0x32e141e1303df14b,0x7388837231203903,0x143133315c302207,0x234b23b3783df333,0x4b642df39b223713,0x3df0332e4b431333,0x220113234b20388,0x4b4311334b742df3,0x4422441e0440112e,0x1e44b4b1e11e45c4,0x13355c12224b1122,0x8883723120390331,0x13135c3930310773,0x13131133703df133,0x3e15111443535144,0xdf1515c0df153e15,0x313135c3932e1503,0x7fe1313113603df1,0x86b721121e014e00,0x123231112e077088,0x2109901114bc31df,0x3df0220788723612,0x2df5002002211190,0x271e06c50024e0ad,0xdf5a03df2501e202,0xb03df48118115ab0,0xc03df04fe1842df4,0x8884725529e08e1,0xb0078872552de077,0x87255220027e0ebe,0xdfe03df03035e078,0x12221e1210b11942,0xf02207718880b721,0x5b0045b22111d03d,0x5b400220020225b4,0xe011e021020205b4,0xe07708884b723122,0x1114bd31df123233,0x220788723120950,0xb12525f93df25611,0x25e0051df2e03b0c,0x10832df88800244,0x200bdc3e02d04b5e,0x61e070026f93df,0x222f02151dfdb1df,0x2791df012e91df2,0xff24df0913df1224,0x30151408d2df251d,0x2520ef2df2cf10b2,0x3038b0030713df1,0xfc13dfe31df2d2df,0x1df522ab0110972d,0xf4ab0220788725c9,0xa1dfa13dfab4d13d,0xfb13dfaa1df4052a,0x30ab520ff2dffc0d,0x9c3df034df8b040,0x1f1df0723df61601,0x2df11ac3df423df0,0x1df823df22f010c2,0x20055915212df02f,0x3e0788723527e020,0xb2dfa42df91743df,0xe281e2141df2090f,0x1373df01101e2111,0xd2df51b42df133df,0x1010151717110506,0xf702c2df01101151,0xf00833df00707b1d,0x41df134df00bc42d,0xcd01f2df0751df2,0xdf433df0b0e0f0c0,0x3df00e0c0000bf91,0xc00633df000b053,0x15ba1df0b733df0b,0x4534df06cc1df050,0x19e0933df0b2479f,0x12e011008f3df100,0x4df50c9f6e0111e0,0x8fa33df11900000,0x2200114df10216e0,0xbb1df4e02e100220,0xb3f006000714df40,0xdf416a1df0a14df0,0xbb006514df3b0b22,0xe011162211221621,0xa22df1014e010012,0x9f3df10031e01be0,0xcfe02e1012e01100,0x300303035e01e11,0x101103b101030130,0xe01110006e101010,0xe02f2df2e0a51df7,0x101001be01e106f,0x1011e07887211200,0x140b24ccf4634df1,0x43b0105940f33df0,0x15511ab2211144,0xf0303e42df3931e1,0x8721129e1331443d,0x2e0101039e011078,0x103ce070072e101,0x788721121012e01,0x330003036b36b31e,0x1100088121129e1,0x403000e51df6e01,0x2442302df012e01,0x303cbaf3df6e088,0x111cb20201bb09f1,0x88bb877121000cb2,0x1018e01102207,0x788987702112001,0xfaf690163df1935e,0x6930906b43df0303,0x6eb6678872265562,0x34df2e020252f6eb,0x167887221e027e02,0x33335fc43df0063,0x5533a72dfa53df03,0xdf60067887255266,0x533e02020038fd53,0x72272002402df1e0,0xdf0948ff53df6116,0x20200a0166010502,0x78872002900531e0,0x4df334dfaa3f6116,0x1943df190602df10,0xf25905a463df6010,0x20233a0a010f43d,0x2702df6b1e53300,0x1df11a43df088525,0x2a21e0a563dfa02c,0xa3000f000a00020,0xf08802002802df1e,0x3df003c1df11b43d,0xdf663df224400a66,0xf902dfa33df55b72,0x53df66222df043d,0x3aa0d0df263df4cf,0xc72dfa90202a2939,0x8720029b33dfaa33,0x6940a863df600678,0x1030dc2df13a0100,0x8dc21122e10b1e10,0xe01dc11dc1200218,0x47b47b0afe070075,0x20926b06cb1df25,0x2959098b09010259,0x873df5293f2a04df,0x59b04dfeb2a63df6,0xdf2e020200509000,0xf2b020022b2003f2,0x2e02a02df000604d,0xe63df00611678872,0x88723125e020202b,0x3120014e02022e07,0x1912020022078872,0x3f42df804df6120,0x611121021201bb03,0x111678872100062,0x2e0201002002128e,0xdf41100122178872,0x3e21254052df4b04,0x3152df393222ae1,0x1129e1331273df03,0x11100178872]) (by decide +kernel)
def n31_d6_6 := decStates n31_I wBank 10 192 [0x740307cde0d03e5f,0x80f97c1d07c9e0,0x3e5f07c7e4883e5f,0x41f2780a0f97c170,0x65497c0107cae0b,0x22817c661f9523f0,0x1d068be028a05f07,0x22f8343f0a41a2f8,0xd15c5c068ae0283,0x700c5e2f9543f004,0x2e8be028bc5f1787,0x580a2f97c5f1f80a,0x208032f80a0e8067,0x793a0197e0800cbe,0x17c0a00cbe0c8065,0xcbe060065f0a403,0x17c05118033b9220,0xcbe638065f03403,0x65f13c032f8e60,0x4033b80a0197cf2,0x16c05010033d80a0,0x74b60c03a5b0641d,0x3a5b0a41d2d82c0,0x4bf2b8024115c22,0x6091f8fc3f2747e0,0x69278323497cc81f,0x60c8fc011a4ae028,0x57004192b85e0c95,0x21f8302d17c18234,0x2b8020c15cc11f8b,0x28dc0a0dcae0b2aa,0x940a2f82c0517c6,0x78960517c04028be,0x144f05c0a278143,0x40a2b85a0515c05,0x4161f8c23f5047e0,0x4c1f8c03f004162b,0x41f9923f130c92fa,0x2f9403f0044c2b98,0x97c04144be148a2,0x1451278a23f5585,0x687f050fc01144ae,0x4ae2e052570a47e9,0x181297d3b1f80214,0x77089572b9e63f0,0x2e06070570100c0e,0x60617c281b808141,0x4030be110185f0e,0x40617c010100c3b8,0x4f0307e4a8185f3b,0x42780a0613c17030,0x58fc01030ae4181,0x115d581f808ac17e,0x10ae1d0085f0042,0x10085f1c80427894,0x5647e0b802021dc7,0x7ce11f8963f0e87e,0x43f1c87e390bce21,0x1695e0c1f9223f55,0x58dc6a1ba4037034,0x14402b80a0d95c1,0x3ab40095c0d004ae,0x15cfb004aead8025,0x10192d8fc3b20c01,0x302d16c18234a60,0x4d38060b6028305b,0xb60b2aa53004182,0x2c5b0140a2d82c05,0x4161d9c40b16c040,0x260282c5b05c162d,0x63016c601d8020b1,0x40a4b6028985b05,0x2020707308957298,0xc2d808110187b01,0x6b01404030f6110,0x36028185b0140403,0x45b0143b2d808629,0x4398021114c0508,0x5b034042d80a230,0x43980a0216c4f01,0x2290f4e11d80a008,0x5d094102e8060817,0x4040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_6 : LevelN true n31_T 6 n31_d6_6 := n31_g6 (decHints n31_P 3947 [0xb96eb2e019000630,0xeeb556050eb00ee,0xf13512540bd2df00,0x6256bb0df68b061,0x78872552be0eb08b,0x1df5206000ebeb00,0xbeb0064e0eb8b03b,0x1e0561df008d6e0e,0xb2e088024424e08d,0x22414df300a00ebe,0x3df32a2d72dfa020,0xe011078872002ab7,0x2df00437e0434df6,0xf3d3e078872552b0,0x534dfeb24020514d,0x30d73df520003df,0x4eb23a1df02093b0,0x600436e020505190,0x529041e078872552,0xb000303336b09010,0xfb24421e64433ad6,0xf2df3e06b0016088,0xf000661df2e0fcd,0x2442c02df1e04302,0x2dfa0202336e0880,0x20029c33dfaa33e7,0x14df305c01107887,0xf383df03035c5c18,0xf44483df3090f72d,0x220788725520c1d,0xdf183df0524ebeb,0x40203df634dfeb1d,0x393933b003093f52,0x82df883df903019,0x8725529d33df4433,0x529143df41011078,0x2d0df683df00193f,0x1b1df7a1df2824df,0x10425015104734df,0x26f60a0209025015,0x10b63df51904ab0,0x40160106d02df09,0xaf019a0db2501519,0x3f5a63df9040162a,0xdf04834df0a02109,0xdfa010183df52322,0x90e02df924dfa934,0xa010a73df1573df,0x20a1673df90a24df,0x10c73df2a1df2900,0x1773df90b24dfa00,0xf90c24df010d73df,0x5290401093f1873d,0x1d0861dfa001093f,0x10383df42422df04,0x20cd2dfab0983df0,0x2df914df01483df5,0xe0df1196110b4125,0xb0402b11221185fc,0xcb2b2b0db0182df2,0x12bb83df5502b2b0,0x108d3df019b04011,0x3229b1110110f4f1,0x1df1161ed3df14b3,0xa14df2211b91dfa9,0xb110db01bb0401db,0x34df22bb1110110c,0x2132123e8f131347,0x81112d13310401e1,0xdf100012d20022d8,0x80111e02026e0571,0x83df020200211208,0x665062060262926c,0x4e02021e05578875,0x7887578f564e0202,0x2021e02020005226,0x1e07887553252000,0x9252955423233344,0x2551022078875633,0xcb11221e010b4401,0x25e00b000100101,0xb0b000b20b20002,0xb030351442e0880,0x788711511212151,0xf0b352dfc14df022,0xb073f07d2df741d,0xb110b2120b9092df,0x220b0880b60e0b60,0x303671df5450b440,0xb40b0b2120b4110,0xb0b02200b880b40e,0xdf04fe0a34df3e00,0xb511685051bf5b83,0x25506f615502b02,0xdb2020446f83df02,0x7887566506206026,0x20282df2b020255,0x2b20db02f02dfdb2,0x500678872b8c3df0,0x25200209cf54e0,0x2b42b3e02023e040,0x11f83df088081044,0xe104fe0c34df5e04,0x2021119b1e18501,0x6026160093df033,0xe0331127271e1012,0x30371e274e20221,0x101010222dc3df22,0x3e122212202e210,0x6200209b319b1255,0x620472dfdd2df1,0xf9d3df666519b1cb,0x903319b020231071,0x871e101206026160,0x1600331493df3378,0x511891df111ec3df,0x252e12df1513319b,0xb0202111991df111,0x2c1df01b3df03319,0xc3df528f1df393df,0xd3df59b9b09b28bf,0xb2df5533588059b3,0x9b21029b9bd52dfe,0xf02b3df013131102,0x29f1df493df3c1d,0xdf0e9b09b200d3df,0x9b339b8819b9b4d3,0x200028e02021e09b,0x21132217887111e0,0x11b34df1793df020,0xdf0211609017d3df,0x178871101206d3,0x7701e1ee02021e03,0xe5f54e0322178858,0x9bbe011e02520020,0x229b0880810149b4,0x2e020121e0110003,0x587701e1de0d34df,0x4030354443111788,0x755565551010ab55,0x5b00252005788587,0xf2323dbd14df5515,0x62060220206b93d,0xbe14df5578875665,0x2020382df5b2323d,0x678875bad3df0202,0x2020081df54e0500,0x41e02021e0400250,0x411b93df08805b,0x3310105423233344,0x25315006788728f5,0xcb356250ed2df01,0x27e02022e060164b,0x14b1e0788711321,0x1013f0df11221e,0x2e021020204b0001,0x4b4b00324b24e01,0x732125e02027e088,0x202001000220788,0x88732125e0e34df0,0x1514b2323331e07,0x3022078871133905,0x404b41114b23233,0x884b40e4b33ac1df,0xe52df44b4b0224b0,0x2132523181df5353,0x33bc1df0404b41e1,0x4b02201884b40e4b,0xf14123211313134b,0x788733905011f34d,0x160b9f0650bb0110,0x51010ab554030354,0x4df6e02207887565,0x1e18501e104fe014,0x2dff14df511bb520,0x417a3df941df145,0x602612020111404,0x272711fd3df11012,0x381df2422441511,0x400203e202204040,0x4cb0df42a3df8222,0xe2552df00024df00,0x7042481df2a41df2,0xf04e201e20404704,0x2202e2af1df03a3d,0x3df0a3df2223e3df,0x2db6212f0df46f4a,0x2051bb1255011510,0x2040581df51bb115,0xf52df44bb2a3df14,0xaf5016306044df06,0xb0303dbb3f16bb19,0x120602612020141b,0x18a3df1578871e10,0x4177f111db160014,0x12529115141bb154,0xdf1414111be0df2e,0xf0df11151911503,0x652df224df11d9f1,0x8bf30044df03bbbb,0xa3df20204411027f,0xb204e3df02cf1df8,0x80ebb6e3df0ebb0b,0x34144bbbb0b4bb8,0x21112020102e1403,0x7884877111012040,0x16e06b00021001,0x1178871102022020,0xf53e0681df54e013,0xbb4bb3e02025e004,0x2bb088081a3df044,0x572dffd2df000b2,0xf1e05524f6010152,0xf40781df5000062d,0xe010100015e01e2d,0x3df0802020258f43,0xe02e2df54e04117a,0xf3f5650f51e05057,0x503e2df08b051e05,0x3f568b0315150f52,0x3a3df4204981df5f,0x51440b21218a3df0,0x587711155e140303,0xf424df1001015788,0x336da3df0303752d,0xf650620602696090,0x2df933788756ce3d,0x482df2b3df030385,0xdf020266a30df966,0xe03006788771fde3,0x88587705f0f5608f,0x1e057e052e032267,0x31167885877070f5,0x8fe05eb5eb0cfe0,0xe078875eb5eb5252,0xe07887525260006a,0x1c1df5540303544,0x8858775556555905,0x301535402520057,0x578858771e59545,0x3df0202331101510,0x12df010df1df119e,0x8515120211d0f13,0x7000171df5e0338,0x3037e01e104fe070,0x400030037037030,0x141601060db3df01,0x3df40001fbfb1e14,0xc41df2e2d42df498,0x117fb3df42a81df2,0xae3df22592df1147,0xe9f0c3df233df222,0xf1df11933dfdc1df,0xa1df4e28a1df2e2f,0x11411b81df245e2c,0x2f12df11f33df244,0x81e2ca1df1212224,0x1df14114834df222,0x1010303df141e1c8,0x3e141022df010140,0x1022fb3df1cb3df,0xe19b1df934df1182,0x20212135f2df131,0x10002df11be3df1,0xf020211d0f1412df,0x2e01033818d0f1d0,0x10002026e07f2df1,0x12e080800012121,0x13e015e011e010,0x12e08080001212,0x212119e0fc100010,0x89f1411008080001,0xb01030703df1311,0xc3df1dc1dc11dc11,0xf5610fe011818182,0x12545454441e0578,0x5552225721551152,0xcfe0244df5e0556,0xb555f54c3df1e03b,0x44582df6c3df0402,0xcbe1fdbdb2b0db0,0x57bf4c3df5502b2b,0xf5454225e1f7c3df,0xb05502205050403d,0x50556555522df5a,0x52b3b55050505505,0x5050403df545411,0x5522df5ab0505011,0x5050501e57c3df55,0xf2e09cf7e05cb3b5,0xdf05c3dfee06f2d,0x498f46c3df2e0d2,0xe08b0cfe0344dfbe,0x460d3df040151161,0x16ec3df609d3df04,0x1154bf65509b9b01,0xde3df1414d3df225,0x1e1b91df1615166,0x1057e04e2df50220,0x1608b051e02257e0,0x57e04e2df52e051,0x8b051e070f552e05,0x11608b10fe051160,0x1ec3df6b0101ae05,0x414223e05115d3df,0x551c5f0104cf5010,0x118b110101015111,0xdfbe09d5e0e5f7e0,0xd3df2e0d20df0cc3,0x44df5e018e049b40,0x111d3df08b06fe04,0x6e0544df00011e05,0xd3df12d3df6b0101,0x3535454443e05116,0x5550050556500225,0x50545353144455b,0x6555220300555115,0x644df7e055dd3df,0x44451161e03b0cfe,0x1221010222114541,0x21001011fd3df151,0xb524df556af65122,0xdb04464e3df0404d,0x6550bbbb0116db10,0x30f1ee0df51155bf,0x1e51154544544651,0x5fd3df155de0df11,0x44952df624df1e51,0x161561226116e3df,0x244db724df3e185f,0x20e3df005e2682df,0x1244a52df824df11,0x41454442226e11e2,0x111551ab01022010,0x7e0113b110101015,0x1e3df03fe08d0df,0xbb44e3df2e02e3df,0x1122141454443e04,0x2100101115511010,0xe3dfb52df924df1e,0x102df2e122141b,0xb24df111db51e6f1,0x1e2141412c52df,0x5444220015e3df21,0x1152110101e21412,0x4211e42221100101,0x23e3df2440401e24,0x2240040446e3df42,0xb12fe01e2ae3df42,0xdf3931e05f0f5606,0x130f3df131313e42,0x33e09007fe13131,0x10cbf2e04010044,0x100744df3e01004,0x1012e03900f23df,0x2124211403034100,0x4110111002221312,0x2e14f3df1402c1]) (by decide +kernel)
def n31_d6_7 := decStates n31_I wBank 10 29 [0x74cf040aaac8205d,0x4102a9a008154101,0x805974030c8ba00,0x922e8080190c790,0xa1216403090ba12,0x40400c1f3e94c3d0,0x3a348065d0101a2e,0x675130032e832019,0x8060067d0103800,0x43b00cba060065d0,0x6a020065d088032e,0x42200cb200808019,0x22815805010033c,0x4253b002128a2760,0x2e00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_7 : LevelN true n31_T 6 n31_d6_7 := n31_g6 (decHints n31_P 643 [0x3e14111403034144,0xdf1402c141101114,0x30303031e104f3,0x1101e103031002c0,0x10101e1011011000,0x31002c0003030303,0x10110001101e1030,0x36b36b310101e101,0xfe13131132c13131,0xbf3744df03030309,0x2c144103031100a,0x2c1302df1002c0,0x2c102c2c1e12cd1f,0x2dfabcacb2b93930,0x92a00a900322a278,0xa53535a001919222,0xa500222372025205,0xa00091e05ef3df55,0x3a01e2ac24df000,0x11bbf42df804df03,0x210114df1704df21,0xe0901191e1902202,0x2a029804df00033,0xb04df010a04df022,0x2e2052df4b04df4a,0x4e212e25e11e26e1,0xdf131313152df393,0xa409fe1313113214,0xdf92fa04df3804df,0x4294443434400314,0x44a2f40022232292,0xab41e01e49e04464,0x4df4304df443344,0x2f4de04914df4445,0x200044e04d14dfb,0xa0d2f40020220002,0xf4a01672df4f14df,0xdf33dbdb445ff14d,0xf804df44882df224,0x4df036f314df0e0d,0x33f624df4033f052,0x82dfa9393db2b444,0x6969222322a229,0xf04fe04b3fa824df,0x4b3f40475f4a14d,0x22202202022e042e,0xdfa2e04b3fa0a400,0x220202042e040291,0x24df04a41e02220,0x6b11fe04224df00,0xab41e0475f4524df,0xdf222422b04df5e4,0x4044624df3e4814,0xa1df02fe0aa4440,0x34df3d7e07000700,0xb5252be0da1df3d5,0x15e022001550004,0x121200011013e,0x2025e0e34df1]) (by decide +kernel)
def n31_d6 : List (List Nat) := (((n31_d6_0 ++ n31_d6_1) ++ (n31_d6_2 ++ n31_d6_3)) ++ ((n31_d6_4 ++ n31_d6_5) ++ (n31_d6_6 ++ n31_d6_7)))
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := (LevelN_append (LevelN_append (LevelN_append n31_l6_0 n31_l6_1) (LevelN_append n31_l6_2 n31_l6_3)) (LevelN_append (LevelN_append n31_l6_4 n31_l6_5) (LevelN_append n31_l6_6 n31_l6_7)))
def n31_x6 := toC16 n31_d6
set_option maxHeartbeats 0 in
theorem n31_len6 : 1373 = n31_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n31_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1373) (nx := n31_x6) hs n31_cfg n31_l6 n31_len6 rfl
def n31_d7_0 := decStates n31_I wBank 10 192 [0x165f16c7e000b65f,0x40003cbe658fc123,0x3e0901e5f14c0f2f,0x6570180f2f804079,0xf2f82a0793c0803,0x60797c1503cbc0a8,0x903cbc0481e5f0a,0x22701e5f0800f2f8,0x5f0400f2f89c0797,0x72f84a0797c0303c,0x78fccf03cae0201,0x73400f2b8900793c,0x2f820079740103ca,0x215c02190ba000c8,0x190ae048c85f0206,0x58823f00c412f802,0x17c1301cb60000e5,0x1cbe0100e5f04807,0xe5f020072b80c0,0x24072f8560397c15,0x60397c2001cbe0,0x7c251b8be0200e5b,0x4271f8081397c6e1,0x3e0289a57010392b,0x45f0481e2f8000f1,0x130b0be0f0fc0407,0x6020585f0082c2f8,0x2e0fc13570be160f,0x70002e2f8004017d,0x1f8121717c130b8b,0x18005f14c002f85c,0xa8002d8240017c1,0x580c0017c02000be,0x17c08000ae3b0005,0xbe158005f05400,0x5f098002f8120,0xc002f8160017c20,0x140017c37000ae0,0x7c04000be128005f,0x2f81a0017c001,0xa0017c17000be24,0x401000ae16800570,0x36020005b094002d,0x23f004002b00a001,0x1314cbe09c1a5f0d,0x6048a65f020532b8,0x5d004532b80a2997,0x41f8061a17c0314c,0x10265f048132f86,0x7020132b80c0997c,0x2f8560997c1504cb,0x197c2004cbe04826,0x4cbe128265f00c1,0x58020995c131f808,0x1983f3e07e028265,0x1c5f21c7e0110e5f,0x302f8241817c128,0x3e180fc090c0be01,0x45d008122f854091,0x122f8100915c0604,0x915c09048be118,0x4048be0e8245f23,0x22f82e0917c121f8,0x915c93048ae0282,0x72b07e018245d004,0xa8be0115a5f3447,0x28545f0202a2b804,0xc2a2f8121517c1,0x587e7c8ec050a8b6,0xec0117c06008ba4,0x7c15008be0400457,0xbe118045f044022,0x45f0c4022f81201,0x4022f87a0115c450,0x320117c1d008be01,0x404008be128045f0,0x22f8900117c021f,0x60115c05008be0b8,0x3008ba00804570b,0x61fc1e3f05c022e8,0x2bc203f0140e2f81,0x317c23018be0400c,0x18be0e80c5f0240,0x200c5d004062b80a,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7_0 : LevelN true n31_T 7 n31_d7_0 := n31_g7 (decHints n31_P 10181 [0x1df30691df33bc33,0x3f91df0333e1df0a,0x3138c03222304cf1,0x38d13313e0f34d33,0x133300f131133113,0x54df132e1533fd13,0x3775df594df1103e,0x38811731111b0111,0x131d3cd311177118,0x11131311310f1313,0x2df03ec0305fe1ad,0x307b343782df03a7,0xf5f1e03037e06b0,0x11154df139e03100,0x131123d75df794df,0xe077108388117021,0x3031009d0003034,0xe101101012e01010,0x3322322313310101,0x4e1df1a1df3033bc,0x334cf132d91df033,0x33008c032223022,0x31033cc131e0384f,0x1003bd386f133113,0x1001410033362f13,0x103312df012e01,0x121e0d02df010010,0x12e019e02221021,0x1031e013e011e01,0x782df03003ec033e,0x7e06b0307b3431e0,0x31000cc1e0303,0x30090f0021f4e03,0xb011df2df910615e,0x7c0110c1101e11,0x11cc131f03e13003,0x1126fa0f36f0010,0x53df011f00101010,0xe0643df041f00dd7,0x8b02b1df33df2b1,0x2e01100e2f49e03b,0xbd021f1e054f01,0x11100a0f004000dd,0x3df1100fb13493df,0x73df01013983df17,0xcc11e0211311230,0x31e01001001012e,0x1010101011e01303,0xd0da3df0750df02e,0x131300051f0006,0x1ea3df011efe08b,0x101e11e04a3df010,0xe01100b4f1be08b0,0x9bf1e01011e032,0x11e01e14e06d1010,0x1110fa3df593df1,0x56f15e01011102e1,0xe0101016d11e0110,0x10101e101101012,0x30001031e3df0300,0xb3431e04d3df0300,0xc0001048e03b0305,0x2f80f0011001000c,0x24df33e030032e07,0x13324df033c34df4,0xf1e0fb0333c13013,0x33cc130131303c6,0x31313dd3c1f30001,0x6d10110113360f13,0x3131131137fb1300,0x40f3b0f32e131131,0x16d1113c0f131313,0xf010194df0100afe,0x3b0101e11e0584d,0xe0110094f14e01be,0xdf01010011001012,0x103d84df01000794,0xf14e01de03b0102e,0x10101012e01100f9,0x1324df13001012e0,0x31113d75dfd84df1,0x13f84df11100111,0x3034e0e84df01,0xaf1011e01310064f,0xe101101012e01103,0x103424df11001001,0x1e1000d84df01113,0x694df011894df110,0x4f030341f337f300,0x110de133100117,0xdf037f00c1f00110,0xa7c4df0b6f1e0875,0xe08b08b0acd8d4df,0xf0042e0c1f00d7fb,0x10c2f2e040136,0x1121e0975df01001,0x5e022210c15df012,0xe034e0100a6f3e01,0x75df910410001012,0x32ad1112211b011a,0xdf41113d35df5111,0x44006c0122210435,0x1010100114030341,0x40cc14110111002e,0x100fb13002e1a4f1,0x1013c75df694df1,0xe083e131113e84df,0xe013100cc0003034,0x1101012e0101011,0x100fb131001001e1,0x1013d75df794df1,0x881170211311231b,0xc0003034e0771083,0xe0101011e013100c,0x1001e101101012,0x13130001000101,0x3c1319fe07011e01,0x13e75df894df1113,0x1131123f84df3b11,0x138b38b311171112,0x18b1e13113cc1313,0xf74f003c60f309fe,0x9d3f75df994df47,0xe4df123094df064f,0xdfccd6fcc2110f3e,0x3090f0d7f2e0945,0x60f3110062f3a6f,0x6f012e010409bf1e,0xccc1e1cc2d00cc12,0xf11c34df130cc10c,0x13111311131bd84d,0xc75df1e13e75df1e,0x3131341f337f3111,0xe151f1e1311347f1,0x602df951df1e009f,0xe1df000751df31e0,0xdf10200591df0007,0x8c002220022005c1,0xe11e03b06b5e0110,0x1e10014e044f2e02,0xd2df00923dfba2df,0x1e1001001010010c,0x134f101e10af006,0x10081f0001010001,0x10101e101100101,0xe0771e0e83df0007,0x15fe010020001029,0xe0664dff14df02e1,0x10fb0003c0001014,0x7e03b06b01e12e01,0xe4df02be01111e01,0xf00080881e02000f,0xe044f5e00d00845d,0xf8e01e13e081f04f,0x13f1e0875df0e70d,0xa20f9d4dfa0c4df0,0xe087f00fe08b08b0,0xf2e057f015afe4f1,0x11002af17f3e013,0xdf794df1100fb11e,0x7022e12101011d75,0x1014e07710818811,0x1001100d70df000,0xf2f101112e010100,0x221001003e101101,0x2a1df2e2022a51df,0xf35fb7f22239f8e2,0x8f2e2fafa1fbafe9,0xf30f61f1123ff6f4,0x7f5e2eaf91f38fd4,0x152f1e2caf1108ff,0xbe2e42df13e215f1,0xf4e21b1f5e123f11,0xe12e258f28f70f71,0xe21e1f0f11e250f3,0x2df37b202007b234,0x972df37b0007b3e6,0xb07b7b07b7b07b90,0x7b227ba32f5bcb47,0xf2227b12a1f7ba7f,0x2fcb06f11a2f1133,0xd2f7b91f7bcbb2f3,0xca2df128f1e7b75f,0x1909d2df001a23df,0xb0dfa2f110110110,0xf161221110bf92fc,0xf1cb1112220b12b1,0x3bf110b15f196f55,0xcb2b2026e1cb165f,0x2b002b22b2853df,0x743dfcb2b0a33df0,0x2b2b02b2b002b2b,0x2bcb25bcbacbab2b,0x1cb1221222b2b6af,0xbcbb2fcbcbbb0df1,0x98f2bcbe1f2beaf2,0x58f0e2b96fcb2b2b,0xf222022272221272,0x222273df222b63d,0x2221221e122212e2,0x2e1fd2f46ff1f1e1,0x2243f221e12f7f1e,0xdf693df113e21e12,0x93df0a93df0010b3,0xbfcb1e101101101d,0x11e6f188f2cb92f7,0x9bcaf1102f122122,0x13bf1114f11102f1,0xe3dfcb5b20250f1e,0xcb03003005b25b2a,0x45b05b5b05b5b05b,0x45f5bcb22bcb7bcb,0x11cb2225b1225b5b,0xf66fa8fcb111cbcb,0xf1f5bd4f5b0ecb63,0xf024df171f1e5bcb,0x1524df03003764d,0x5c0dfcb1e1011011,0x1223f161221cba2f,0x8f1102f1112224b,0x4f1ab0df02f1e14b,0xdfcb1944df005e1c,0x1101101101cb0a94,0x1cbf3fcb16f7afcb,0x1cb2111c4f1bb52f,0xcb1cb12212211b8f,0xaaf0f1e1cb1e1,0xdf9a0d44dfb44dfa,0x20200a2a200aa085,0xaa0aa6c4df5c4dfa,0xb32fcb63f6e4dfa0,0xf7b46fa38facb2bc,0xf3faa0d0dfa24f32,0x121bfa78fa22a55f,0x2af15bf2bf4bf122,0xdf2e270faaa92f11,0xe2d65df2202e2c44,0xd0df24fcb475df3,0xdf6bf4af98fcb75f,0xf2e268fa1fc7ffc0,0xb6e214f11ab0df43,0x18f1e28af265f11c,0x201e2b1f97f1153f,0x915df0121122e02,0x17e0d8f3e011e022,0x115e011e01183f0,0x11b94df100fb1202,0x7081817022e12100,0x7f00083f10114e0,0x3e01010001001100,0x1003e101101001,0x11221022040011,0x220f25dfb25df12,0xdfbd0df1aaf67f11,0xe0df9d0df76f1e0,0xb193e1cb111419af,0xdf104f3e103f11c,0x111ad0df152e18d,0x1212101744df101,0x7181817121011121,0x1e1cb27fb9fcb111,0xe0df1e1e7f1118bf,0x64df22be1c9fee12,0x401f941e276cce28,0xf423f0df1e2f4f3b,0x46b48b4d9f58b5c8,0x93b93b2e23b1e26b,0x5f2229f0df223b22,0x8d0df04fdaf573f9,0xf471ee21222f0df5,0x1205f1e20cf4ff0d,0xdf228b2e1ef0df2e,0x5f2e13b2e1222001,0x3300022212213e22,0x231e07a1df3191df,0x33db1df3138c0322,0x801df033cf930,0xdf3a01df03359f53,0x3500333b01df3211,0x201df533301df5,0x3872df03203baf5,0x31e06b03000882df,0x3f1e0182df3282df,0x1df000511df6e03d,0x9545a7f44e030390,0x6c0522254e0185df,0x5f535444835df115,0x57b5050541cf500b,0x5c01df05c7f50055,0xd0df5d01df0d9f55,0xf3cf9e04dfb5f359,0x88311df571e02a4d,0xdfa5f377e01df083,0xe35dff01df131111,0x30319f00d3f00,0xb0500303fcf006cf,0x9f57b05509092e07,0x157b07b05a1f7b6,0x22251bbf15114545,0x151515242df15111,0x624e14443e112f5e,0xce2df61116d2df00,0xdf667c060b0c0b60,0x5611146521df43f2,0xdf0b61621df16f8f,0xf966721df160bd21,0x6619166121df021d,0x11355df551114005,0xb25df56c05222501,0x1115195445545444,0x555821df1597f2e5,0xdf1518cf6512f0df,0x14df40504a5f5ad0,0x5717f4dff8f5111a,0x7921df18588c21df,0x4d5f94f25df8cf67,0xbdcf0b115515cf4c,0xb115516114dbf10,0x1f112f3e1611610b,0x632df511bc152e1b,0x151221542df154c5,0x5101110015142df,0xfae02e1411011011,0x808070e55dfd05d,0x1e110fe0915df007,0xf5000abf009c32e0,0x1008c00222000d1d,0xb1dfab1df00fb1df,0xb034e0831df03039,0x631df3731df31e03,0xf53e0531df2e0300,0x35a1df0133133b7,0x8c03222301d1df53,0xf3841df3333b1df3,0x33151df53353541d,0x633f41df13b41df1,0xf31df531333d41df,0x15f6f555e31df533,0xdf154c5732df5110,0x2df1511122251642,0xf111515131511104,0x1332332e143e1e3,0x33c4b304303624df,0xdf333f24df63fb03,0x3bcf533141df3941,0x3251df4b33241df1,0x433133363441df13,0x4df741df03113666,0xbcf50641dfa5f3f9,0x388051df573e15df,0xfd41df677c41df18,0x53ebf3a41df3605d,0x31309f132cf4b313,0x1611614b4b115516,0x50002e123f1e3f3e,0x50220009c03c5f0,0x150203e22e0e02df,0x8e1df000c02df1,0x101e229f2022abf0,0x203e202000b1df0,0x113111bc13253e2,0xe254c5832df52201,0x13042df153e1213,0xe239f21051013101,0xc032211e2513e254,0xf030032020002029,0xf31e06b034e0882d,0x21e0f72df3382d,0x38c002220022030,0xe0300ccf2e032e03,0x51df001e20291f42,0x61df2e200201dff,0x22161df1e1e31df,0x22cd1df5e229f2e2,0x51dfd51df5e21e02,0x2c51df0101e2010e,0xa2dfc71dfa5f631e,0xfacf931df3b23dfd,0x1df0111a2df6261d,0xb0761df9ef2df937,0xf0b0c0bd61df0001,0xdf1c61df67c0961d,0x3fe2df6a61df15f2,0x61df09e1df0571df,0x5071df211f81df35,0xdf022661df56c1df,0x8c0861df222e61,0x61df1001361dfe8f,0xf461df0b671df0bf,0xf001010c51df171d,0x3df0081df15f271d,0xb1e019f032e02bc5,0xd343dfebf1e03b08,0xc1df5021e0043df1,0x91df010022022007,0xd000e5f2e02b1e08,0x361df000e71df40b,0xc81df2eafd71df00,0x2e21e02225b3df2,0xe2022022181df313,0x2e21e0222dd1df8,0x1df008e21e01e22e,0xf32e0fcf3373df48,0xc73df581df131109,0x10102001021e01e2,0x52030320200221e0,0xf010d51df20681df,0x1f7f2781df12461d,0x61e08b08b5e01101,0xfc1df5023e0611,0xdf2e010030022022,0xf881df1e012e0981,0x32029c03202000ca,0x3b034e05d3df0300,0x1d3df32d3df31e0,0x22000d1df5021e,0x1e089f0108c00222,0x1e03000e81df2e03,0x32133232bc33d4f4,0x4b31e03724df0332,0x3234df133fb0333c,0x3ea1df033f24df63,0x23022331d1df5320,0x1003399f008c0322,0xf4031033491df4b3,0xf02b0008f400e51d,0xf031e02a4df07a1d,0xf1e03b06b000801d,0x74dfe0fd74df541d,0xe1df2e02b000202c,0x22007c1df5021e0a,0xdf50b71df0100220,0x1df00761df000a91,0xf04a1df1e01faf99,0x91df1e07cf03e94d,0x3b06b4e0684df0c,0x1df2e013e061161e,0x2005d1df5021e0be,0x1e01000fbf002202,0x31df03aa52fb91df,0xfa8a1df4e03cf938,0xa4df06a1dfa5a4d,0xa4df4d3a4df841df,0x9a1dfa00a0202331,0xdf33481dface1dfa,0xff51df55e1df5aa1,0xdf50002371dfc91d,0x113a1df022022f51,0xa35fba1df00261df,0xf0ca1df0d3f032e0,0xf1e08b08b0003b4d,0xcd4dfcd1e4dfa41d,0x9f00de1df2e0a3e0,0xe8f0006e1df41e09,0xa1df022022050002,0x2238ffa1df00010d,0xdf30a4df6a1df002,0xb41df382222e0a01,0xe0005df1b1df1311,0x8c08c03e20200221,0x1df208c1df520303,0x2102961df012e006,0x10148f29c1df1200,0xdf1a4df631df1110,0x5dfbc1dfc74dfb01,0x5df9b5b1df1e130,0x63005df11b1df9b9,0xc1df100f131d41df,0x6b1df02021181dfb,0x33581df9bfe1df9b,0xeb1df0161dfcc1df,0xa61df4b1df261df0,0x61f2fc1dfac1df52,0x1df5c20dfc20df02,0x30220561fec1dfdc,0x1150202e21e02223,0x1e020020ae2305df,0x10bb1df1e25252e2,0x1b055185df950220,0x2e21b559c533e020,0x2244405df1156c25,0xf5030191df532202,0x2e205e202251e2ec,0x1cb1df2e28c25525,0xa4df7a1df0022251,0x2882272202009c32,0x1df1311bc3778c28,0xe202221e0605df3b,0x4e229f2203038c8,0x114e239f5e2fbf01,0xf211df3a4df731df,0xc1df112d1dfd74d,0xf41df131e1745df1,0x1605df13b1df1113,0x1df12c1df112d1df,0x17d1df020233110f,0xf1e19cf010c61df1,0x2012120102110e1d,0x1e08b08b5e013320,0xb05df07b1df1e1,0x9e010001f1df2e01,0x320201202000211,0xd11c1df1e099011,0x5df14b1df3e1011,0xb1df11311179f137,0x3c1df1001c05df18,0xd1df0303112f1df1,0x1211001fbf101018,0x20201212fd1df1,0x13e25ab54a4df522,0xbc13805df153e12,0x5222d05df1511301,0xf1030691df1313e2,0x871df0102552a81d,0x3b37e28c121216e2,0x6b59f35a4df8a1df,0x51df3728c228b23b,0xdf8d3745df0c1df1,0x228b38b3905df5b1,0x228b38b38c8e28b2,0xb1c1df6b4e29d1df,0xe21e1df5e2d61df6,0xcf36a4df9a1df007,0x5df22b1df2202006,0xd45df2c1df2cf310,0xf0a05df6b1df10f3,0xf0ccf0de1df0e81d,0xc1e23f1df20222e5,0xf31f1df0491df328,0x2ad1df22981df062,0xe2f61df03c1df04e,0x72221e09e22e1df5,0xdf32d1df30028b20,0x1df20202221e0bc1,0xe0224e022ae0223f,0x1df001e2020083f3,0xe0a91df055e1dfaa,0xdf201b1b7c1df552,0x7d1df58c1df029d1,0xf00cc1dfad5275df,0x91df4e71df006e1d,0x1df20381df005002,0x681df0224f1df2ad,0x1df001e202220404,0xc03d1df0171df08d,0x54d1df003f0df228,0x2058bfbd0dffd1df,0x57a4dfba1df51e20,0x21e1df21991df69f,0xe1df1e3f59c1df1,0xb55dfec1dfdc1df1,0x5dffc1df5101e3f5,0xdf4fa1df4e55df06,0x5f1df22e1df21d71,0x881df114781df122,0xb81df04101791df4,0x271df11b91df1221,0x71df1fd1df1e91df,0xd1df012121971dfa,0x1df22205f20128cb,0xe1df301dfce1df53,0xf2ee1df223f1df2a,0xfe1dffd0f1dff31d,0xfbe1df4e24f1df22,0xf5e2671df44f2f1d,0xdf102df039e25f1d,0x6e20ff1df49f38a4,0x377302df28288227,0x605df402df1301bc,0xf1df3202dfdf1df3,0xf3af1dfbe29f1df8,0xcf1dfbf1df31ef1d,0x27f1df11002df5e2,0x45ac154e2502df3e,0x51221742df151145,0x151e1005f32df1,0x102e144411011011,0x24545ac150101110,0x5f32df152e12e252,0x44e2100151110100,0xe07022212e252124,0x10006c002225e072,0x23e0222973df000,0x221e020027e020,0xdf41e012121e0202,0x44e0304df31e0c64,0xf02df040016012e0,0x18e02224025521e0,0xf252245451e011e0,0xf4df152e11e2475d,0xf4df150101110105,0x1e25201041252447,0x222b02df1ab01010,0x1e25e04e2012121,0xe45df000228281e2,0x204e23e06f4df000,0xde21e06e202221e0,0x985df6e0195df8e0,0x202002000200fe0,0xa0d3f049e04a4a6e,0xf2e4df412df3e020,0x722df4ae0ad4df20,0x12df7e0ab12df000,0x78ff12df00057f0e,0xdfd12df202a1e025,0x858571e0209c52a4,0x151222df512df570,0xa1e00f4df022df,0xc12df00422df1e05,0x2dfa0522df500404,0xa12df0322df2e091,0xbfa622df5a005500,0x5001a5f35a0a051,0xb044049030031310,0x52a9f4447b7b07b7,0x4461141142224125,0xc6128f7b47b444c4,0x101006212001212a,0xf411011011101611,0x11bbf1621146332d,0x22df161112226122,0x4e161c22dfb22dfd,0x1702df4c514c1005,0xc004733df00ebf00,0xab032df05cf4c44,0x44a9f4c2b2b02b2b,0x21224c5442df54c2,0x22df4c44c4611612,0xbb22df4c44e22dff,0x2e17158f2b032df2,0x1110111010109f17,0x121e13e211101dbf,0x2e22df422f41e121,0x1221e121121e1211,0x2bc612120011221,0x110610111000162,0x24c6932df61e1011,0x412212211542df16,0x550f4e141232df1,0x3001431df451410,0xb05b5b044044c030,0x224125524c4445b5,0x5b1e44c461141142,0x1212bc3171f5b4,0x1041013101013232,0xc4b32df41e101101,0x2412211642df1424,0x63e141e141411122,0x202ac61212001100,0x1101101100161110,0xf4c532df64a32df4,0x1742df162111432d,0xf1e161e161221221,0x4ff3df00a41dff0,0xdf412df50d5f9490,0x12b4df1005001512,0xaa0aa06e4dfe32df,0x22fd32df0e4c44c4,0x552d22df532df1e4,0xae32dfa611612212,0x105101110001570f,0xe2111001001bc512,0x2a22df554c14e255,0x2e1142df154e2125,0xdf21101511101005,0x2111ac51e1001475,0x252212455452443e,0xf152e2121221253e,0x1110101bc3e1242d,0x2827221201ac1110,0x6e24c4a9f4222728,0x4e214e21e15e22e1,0x4004df104012cf4,0x2df201dcf4aa4df1,0x32df42e28281e284,0xf114214e2f22df4d,0xdf11432df5e2232d,0xf16e2842df6e2c22,0x3e21221112f5e1e3,0xf21032df4e32df47,0x2127e1228e12842d,0x211e021222121211,0x8173e0331df11100,0x11e022e1217081,0x101100942df1e01,0x1012e0110a42df10,0x9f110103e1001100,0x21ac111211101017,0x1112171818171e1,0xdf3e14c4b42df421,0x7fe1d42df6e1c42,0xdf00ff2df1e0ec60,0x7e2df100af2dfae2,0xe2df607c0000c000,0xdf606052df061e09,0xe08b060152df6252,0x5df1f4df0026e068,0x80880070221e025,0x610fe00c4df00770,0x9c031e0692f352df,0x982df03772df03,0xf3482df31e06b030,0x2220022034e0d72d,0x31037b44e0303100,0x343a82df03672df0,0x3c62df7e06b0307b,0x2df000562df1e030,0x64c2df69e0300016,0x6016be2df1403df9,0xf060007c060b0c0b,0x4696e52df360d62d,0x66662df660f52df4,0xdf852df900062df0,0x3df3300060606952,0x4b301343c24df3cd,0xf93033000fb0333c,0x4343b52df03b62d,0xd52df033762df63,0xe52df30003601e30,0xcc4dfb62df91e3df,0x7024a5f33f4df423,0x262df08388462df6,0x52df00c62df2e077,0xdf00862df000303a,0x92e090400303c52,0x60604a2f4606b406,0x1e02209c7b1e0220,0x222002207b0002,0xb772df07b3e01091,0x2df7b582df7b4e07,0xdf007b2e01b1e0b7,0xe0111e0ec607b072,0xc1e0901703df4,0x2df095e0100067c0,0x6b0907b447b0967,0x9f4e09b3df2e09ae,0xdf04fe0a52df5e01,0x1f5e0372df5e0172,0xe04b2f4272df2e02,0xfcf00024e01c3df4,0x6fe01000c52df020,0xe02204d2f4472df1,0x300021e02209c31,0x303031002220022,0x6b034e0982df030,0xe0572df3682df31e,0x7b44e0300172df1,0xe03034e0131e0ec3,0x30003fb0003c1,0x3431e0a82df03003,0x31e038e06b0307b,0x901df0001089e,0xdf19fe01000162df,0x82df5bdb433f4c72,0x49f7b307b0223ab,0xdf2227b127b7b222,0xb82dfdb611611c72,0x2df7b0303db272df,0xb07b7b00e7b09047,0x1e07b7be72df7b47,0x22022050002195df,0x222002209c51e0,0xe0872df45e01046c,0x1e075f41e07b07b7,0x427f4082df06b04,0x880070209c00024e,0xfe01000ec0770080,0xe09015e047b47b15,0x91e01000910000d1,0x90001b4e0111e0ec,0x7b47b9097e0a72df,0x52246e4df4443e04,0x1411422241269f54,0x10f62df43ca4df1,0x31e4ab444040113,0xdf7b9040072df403,0x7b07b0404447be72,0xdf00024e07b7b6b4,0x562df0700020511,0x47b47b15fe0f5f00,0xf000206cf00028e0,0x9d000862df0ba4d,0x5e0ccf1e0372df6e,0xe047b47b01fe090f,0xc62df5e0d3f1e079,0x432f4b82df13fe0,0x70207cf000201bee,0xec07700808800,0xe0e82df5e01b7e01,0xd82df02fe0c82df2,0xe25e02221e0416f4,0x2df0770282882276,0xdf00be25e0100009,0x21e04e20221e0292,0x10e03df011ac619e,0x3df91fc2dfec2df,0xf117c0110c11011b,0x492df6592df66e2d,0xb12211692df1611,0xb392df916111222,0x2123df912122e161,0xb1dc2df001ac6121,0x16f2df1110110001,0x1792df0096e2df11,0xb02211c92df1921,0x51df11b900101222,0x72111010101010bc,0x3df2220222722212,0x22122213e26c2266,0xe010102221221e02,0xe201012d51df1e21,0x1201e21221010202,0x4e014e0202fb3df0,0xd92df1023e01e1,0x1014e010022022,0x74df224df123211,0x413003be3df31212,0xdf209903e1011000,0x4b02211e92df1892,0x4be51df100101222,0xa4e011101001101,0x202195df0afe3df,0xa3e02a4df0a20200,0xaae09a4dfa3e4df,0x2912dfa00220900,0xb92df010a92df022,0x475df22ee3df2e2a,0xdfb92dfab12216e2,0x992df3e12e2ab072,0xe2101102e11e21e1,0x2df2e21e005fe212,0x101e20100a2dff9,0x23e02020001e21b,0xf070808070209c00,0x2df08fe010005a2d,0xdf7b9a2df7bce0aa,0xf1b2c2df1b1e0a22,0xfa2df00a52df852d,0xf5b2df392df333df,0xb2df5cf021df943d,0xb2df03b7b2df3b02,0x1b1b0703df1b1e03,0xf1b1011b2e01b1b0,0x2df000361df00b2d,0xf01b2dfea2df008b,0xdf4b2df03b3b00a0,0xb03b0b22df96f6b2,0x6bb3df0fb2df2203,0x12011e0220f82df0,0x12e019e02220b021,0xf67000100012e010,0xc07c62c3df7c1c2d,0xb2df1e0c52df6777,0xfab2df21e1563df9,0xc0c1e021dbf6a73d,0x2df0010101012e00,0x461df01ea2df00cb,0x10010bb2df001060,0xc061b060002e1001,0xdf101793df065e0e,0x2df8e08b06016e93,0xdf0f2df001b000ff,0x62e03d2df100bf2,0x360003bf6001014e,0x2df052df060e52df,0xdf44492df2e3dfac,0x3e3df6b5c2df0dd3,0x600ed3df03c2df6b,0xdf1df2df98c2df06,0x31df1f2df11b0fa2,0xdf0b0c0b6c2df019,0x99c2df61007c00c2,0xbc2dffa2df9cc2df,0x69b2df7c2df561df,0xdf2210af0ac2df06,0x552df16d64df1dd2,0x10d2df2113003221,0x12220b022116f3df,0x103df910fbf10010,0xc0110c110001b011,0x100b2df2d2df1e17,0x101011d2df10b01,0x633e01b66ec36110,0x11cd3df360f34df0,0xfb064b3c4b601441,0xb066403df9601100,0xb0c0b60162f2df11,0xb2df8d2df007c060,0x1010011067d2df1,0x4c2df1e0d62df060,0x92df0ed2df1e3df0,0x574df521df774df5,0xf03df7e08b06b0,0x11e0600571df0,0xc1e0902df011b,0xf00ed2df001067c0,0xdf152df574dff52d,0x117f4df1ce2dfdd3,0x220b1621df161221,0xf0192df011cb1112,0xb661df12b2dffd2d,0x1110011011019010,0x1e0062df62e1cb19,0x80c0c6ed3df3c2df,0xdf6184df1e2df2e1,0xc008e2df2e011721,0x13b2df002e2df007,0x1013e01060861df0,0xe100110010901010,0xc06098e3df092e02,0xd4dfa794df093e0e,0x4e01b8e08b090a9b,0xa12df010094e0909,0xf2f1009e2df63e0,0x21110e3df6674df6,0xf162220ac161b162,0x112220b122119e4d,0xf014b2df503df161,0x3df1906110b07f1d,0x101102e1611b10b0,0x114252df774df45e,0x2111f8f56692df16,0xf0b8f4df0bde2df1,0xdfabab184df11e2d,0x1df0d2df5b2df603,0xdf0931df04d2df07,0xab901099ab2dfee2,0x11600b0b01e61ab1,0x19e3df0bc2df3e0,0xdf3e05a2df062552,0x2226b0f74df00e2,0x14e0013df3e015e,0x1400401062e0fbf0,0x2212295355df5921,0x922290229ac56111,0x1df1d2df1b9006c0,0xf4f2df0905d2df17,0x100b0b111010bb2d,0x7c0965fcf2df0010,0x13f2df6900c0b90b,0xc2df1e0ec66c9f19,0xfce2df21e11e3df4,0x80c0b7021ac67f4d,0x3df2e0777c080b8,0xc000fbf011b007,0x13e0101b001067c0,0x10101e101101001,0x3e08b06b01e1011e,0x12e0194df04e2df,0x111010012e012e,0xe12e3df009011e01,0x91b00010110d1901,0x10ad2df18f2df1b9,0x10103e101b105e10,0x14352df874df4000,0xf2df1212f1612211,0x15e2df1ab1112227,0x16b2df803dfa94df,0xbd2df19f2df271df,0x10111ab1cf2df010,0x10c11017c103e190,0xdf8b68b6b662df61,0xdc03df93e3df5c2,0xdf68f4dfde2df20b,0xe3b670c7c620bd21,0xb7b2df3b9903df90,0xb0c0b60be61df6b0,0xb631f6b6db2df60,0xf93b660b0b60b3b9,0xf2e0b34f3b3bc03d,0x2df0b60b660b7f2d,0xf7c2df1e0862df95,0xdd03df8f2df5e3d,0x1df9f4dfee2df20b,0x80c00c0c20bdcf12,0x84df0c3e2df0c808,0x8b2df00a03df2e02,0x1dff61df013df00b,0x6f07d2df0c7c0067,0xdf3e00b04f2df002,0xc0b81f00d03df8f2,0xb9f2df0b0c0b000,0x900c0c00c0cc22df,0xc2df0f03df0c62df,0x62df97e3dfcc2df9,0xf875dfdf2df9010c,0x9a85df603df9d75d,0x903df6b0fd2dfd5f,0xdf1b1b1e02e2df09,0xa03df000e8f02d2,0x36f08d2dfcb2df0,0xdf2e0b12df0003df,0x5afe4f10203df303,0x3df503df06b6b001,0x6b06b0d22df55f80,0xf3e1ac2df6ed2df6,0x1710c111b1e1c03d,0x1eb2df9e1d03df3e,0x331df00029e005fe,0xc077008088007020,0xe14e010efe010000,0xd13dff62df91e01,0x21e19d3df913df09,0x121ac97f4dfe13df,0x21210c97180b80b7,0xdfab9523df9ab0ab,0xdff13dfa13df1413,0x23df0b11971df871,0x11b13df613df10b2,0xdfab723df91713df,0x91e1ab10b0b11b02,0x14452dfb74df49e1,0x1212f1221df12211,0x623df01ab1221122,0x323dfa71df1513df,0x3df813df11c13df1,0xbe1ab1e1823df142,0xdf11125f1e1023df,0xc11100111e0092,0xe022272828276e20,0x1005e2010116e21,0x4e070808070be210,0x1e0583dfb73df002,0x3df0001000e63df2,0xf5e0033df10fe0f6,0x1ff23dfe23dfea2d,0xe03b4df2b0e22dfe,0x2022007f3df2b021,0x2b002b2f3df01002,0xe03b02b4e0843df0,0x233df2b443df2b1,0xdf0002b00172df1e,0xf000633df2b00433,0xdf02b533df000b2d,0x34df43e07c4dfb24,0xdd6012e0b3f1008,0x43df2b0a52df032e,0xf7e03b08b02bebf1,0xd1e0933df000433d,0xbadb001b2df0040d,0xdf4df2bdb2205bd,0xe4df2bdb2222b02b,0xb61161221222b2ba,0x2b02bdb272dfdbd,0xf2b09f1df2b8f1df,0xb0d43df2bdb0e23d,0xb2b4b2dfdb0e2b02,0x3df2b4c2b02b2b02,0x2446e4dfab2b2be3,0x22122ab5655df5ab,0xab0ab0274df11ab1,0x74dfa74dfab01011,0x71df533dfab4ab49,0xb33dff23df543dfd,0xdf01d0c33dfd33df,0xbab4f43df4ab0133,0xfab0ab0ab06b2dfa,0xe33df2b413df513d,0xf0032df4c032df2b,0xb3b0cf2b02b0243d,0xdfef4df0024e02b2,0x70808070221e0855,0x374df000f45df000,0xe0e5f1e0372df4e0,0xe0e43df3e0933df2,0x543df2b3e08b2dfb,0x95df1b4e0f22df2b,0xb1b221b2b01b4201,0x1b0020200e64df1,0xe71df40633df2b1b,0xf00019f40833df40,0xe0404033df00e43d,0x2bf43df42b02b2b2,0x4f2b2ba43df0498f,0xaaf4c43dfb43df0f,0x2b02b05cf4]) (by decide +kernel)
def n31_d7_1 := decStates n31_I wBank 10 180 [0x6c573e87a048d65f,0x4a82f8123b17c081,0x2e220fc04110be04,0x570ac082b82a041,0x82b8120415c2302,0x60415c20020ae590,0x25020ae0e8105700,0x62401057010082b8,0x57014082b82e0415,0x52f8460a97c091d4,0xa93c88054b64402,0x5054be0482a5f024,0x202a5f058152f83,0x297c17054be0a8fc,0x54b60082a570141,0x78de3f120152f02c,0xe85f1d07e0b8de5,0x1a5f0cc7e428fc05,0x42b2f8461597c095,0xa1597c1d0acbe04,0x4030acba00856570,0x9338be340fc111f,0x6100465f024232f8,0x5b094232d8061197,0x31f80a1196c0408c,0x50be9f8fc881d95,0x79640497c141f808,0x17c1a024be100125,0x24be0e8125f00c09,0x125f094092f8520,0x7c48024be048fc04,0x49e028125f05c092,0x1257170092b89004,0x43c1f89004978010,0x170f8be1f0fd401f,0x1f80a1097c211f8,0x487ea18fe111f98,0x7e141f95c3b84c7f,0x41d080be188fc3f1,0x3a0084057014202f,0x43d05c202e806101,0x3f0407e028c45f13,0x20fccd1f8163f0c8,0x1283f3d87f0a8fd5,0x483f5447e0190c5f,0x3f07c7e0183e5f0,0x5f074032f8343f14,0x700cbe018fc0400c,0x80657014032f82,0x78fc821f80a0e96c,0x323f1a47e7e0fcb,0x7e0b0fc0a1f8303f,0x6288fc25144be260,0x204a5f0a47ea90f,0x297c17094be128fc,0xe0ae0084a570142,0x78183f0100c2f808,0x12a0217c221f8763,0x85f120042f8083f,0x4042f80a0217c170,0x2e4a8fc01010ae41,0x6ad0fc0d1f80a231,0x1fab63f1cc7f0b0f,0x207e278fcfb1fa84,0x6181f82e3f85c7e2,0x5720c7f0c8fc051f,0x12b82e0095c48004,0x1d82c3b060760280,0x68203d014042d844,0x4a56010032e8483,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7_1 : LevelN true n31_T 7 n31_d7_1 := n31_g7 (decHints n31_P 9101 [0x44e0cc4dfc24df0,0xf032e040f6012e01,0xdf553df453dfb52d,0xe03b06b0353df141,0x1b223e06004040f9,0x953df6e21b0104e2,0x82827ae2010a53df,0x3e20222022202272,0x220221e022212221,0x1e21e0202e25e02,0x34e0c15df401e21e,0xb021122e011012e0,0x100011e017e02224,0x3301403003e15df4,0xf4d53df42e100110,0x1241df131223353d,0xe14b33141112224b,0x22021b1e02e1441,0xe04df4022001b502,0xf004010022026c00,0x2e0381df52e0163d,0x2b02b1e04001cf5,0xdf08b041e068f41e,0x2023e040e0df4063,0x21e01b1b002000,0x10007088008077,0xf5e0ecf9e0a64df0,0x42b42b02fe0f53d,0x20bfe080708072e,0xf21e0683dfd73df0,0x15e01be0fb00863d,0x204fe0ba4df0001e,0x10002000e73df0,0xf4463df05fe0a3f0,0xe0222105df2124f1,0xe28c221010201e21,0xf01e2a83df473df1,0x21e0122213e2953d,0x2763df2203032e20,0xfbfb222122101022,0x3cfb0945df534df,0x1131001001012e,0xc52df3673dfa63df,0x2109f3083df42300,0x40001310003034e0,0x20271e21e1601010,0x2221e01e21e0227,0x221e01e21e02202,0x1e02e202122213e2,0x16fe0700071e01e2,0x1e0783df483df002,0xe013e07c00f92df2,0xe080708077e01e11,0xcb2df5e0b83df0df,0x3df020c12df00020,0x3df773df00100057,0x721e122222f46f87,0xf463df1e13e27212,0x22e23df472df773d,0x221e13e2af1df202,0xe21e13e202383df2,0x200021e05e212212,0x2025e0807082720,0x8cae020021e02e20,0x1000f73df012120,0x6c126c006c002220,0xc5706c576c706c20,0x1010e14dfd14df6,0xdf2033df00b83df0,0x63df42681df50763,0x202010400fcf5009,0xbb2df0102e200,0x83df143f2883df12,0xfe0dbf51e193f1,0x5fe017e08070807,0x10010102000201e1,0x101010101001000d,0x101011e011701170,0x1100c63df1010,0x3e17c11100100101,0x1e12220001121112,0x171117173e121112,0xdf4873df4964df11,0x2e12781df1112f23,0x3df12011101d63df,0x3df1011103e12188,0xbfb2222e12212261,0x13e0fb03c0083cf,0x93df001131001001,0x1300d52df3193df0,0xe011441df3293df4,0x1040001310003034,0xe0b05df101e16010,0x22022008f3df1023,0x4e05a3df01001300,0xe011e01e11e08b01,0xe0d05df10111e013,0x221e0204df10224,0x15e016e01e1be010,0xe0e55df204df001e,0x19e0104df1e0202b,0x2fe07fbbe01de01e,0xe08b0043432e06d0,0x100934df43e010df,0xf11e01011e0104df,0xd17e08b06016f93d,0x6111e0402f461e06,0x5df16220db6da4df,0xbe4df16222101060,0xdf01011612212211,0x11619b0cf1df1bf1,0x1101161100a3df01,0x210204df1ae03e10,0xa3df6be01ae042e0,0x1608b08b1e0688f2,0x200c55df5023e061,0x4df1e0145df51e02,0x2e0400220c14dfb1,0x17e0993df893df,0x14f3a3df1e01010,0x29e0611608b06b1e,0x21e0e55dfd05df00,0xfe0fb00708080702,0x5df19e01e1de0102,0x64df1012e01100f5,0x3e04e1014e012e06,0xab352dfea4dfab11,0x2211065df12a3df2,0x64df1c93df141221,0x11411a3df881df17,0x13a3df010b93df1,0x1010103e1713df01,0xe05df0029e0118b1,0x808070221e0165df,0xe0981df7e03c0070,0x1a3df9b00fe09bf7,0x4df01fe0232df9b,0xf02fe0934df7e022,0x8f2a3df608bde056,0x2fe07000102fe068,0xdf002ae01ae01e10,0x70221e0265dff05,0xe0fb000100070808,0xe015e06a3df5e014,0x19e01e11e0eb2dfb,0x1012e01100365df,0xa3df000100154df1,0x101000112e010007,0x200fe01e1eb2df,0x21e0e55dfd05df,0x2020007088008077,0x18e0a81df9e0fb0,0x2df4ab111e01e1ee,0x12211065df142445,0x4df1412211224211,0x81df1411133df4e5,0x101411101041114b,0x11010103e1813df0,0x101110101bc1118b,0x5e2122201552df11,0xf6b3df2227282827,0xe2233df572df8b3d,0xe15e21e17b3df116,0xdf1e0ec66e214e21,0xc611b001e3df4c3,0xf6015df8c3df2600,0x86867023c3df431d,0xdf1b00bc3df2e070,0xac3df00089f05c3,0x2f80f06c3df6a3f0,0x6001b3e01b01b007,0xc3df7c3df603b3b0,0xec306060666fa8f9,0xa34df41e0c82df00,0x3c000ab3df100,0x3df03036c3df60fb,0xe03b03043431e0dc,0xe0e04df30221e039,0x9f3df5b021e0221,0xdf01010022200220,0x4e06d3df030035c3,0xdf33d3df31e03b03,0xb42e0300033e06b3,0xec31e0154df31e05,0xfb0003c0001042e0,0x6c3df600334df100,0x3431e07d3df03003,0xdf00037e03b0305b,0xdb7bdb00031e0ec3,0xb0315df5bdb2202b,0x25b125b5b2225b05,0xf6db111db611db22,0xb030edb8d3df7c3d,0x3df5b0df1df5b305,0x5b5b00e5b0db046,0x445b5b0d3df5b45b,0x12245465df542ab4,0x9c3df1141142224,0x4cc3df4401011404,0x4030fc3df433e4ab,0xd3df5bab040ab40,0x3b45b05b0404445b,0x415df024e05b5b,0x5df0001c3df00020,0x1df8e0ac3df00005,0xb04fe0ec3df2e0e8,0xf009b3df9e045b45,0xffe0bc3dfbe0b85d,0xf31e0463f48d3df0,0x3dffd3df00ece52d,0xf013d75df794df6e,0xcf3515df4230333d,0x83884e3df6b7024a,0x3df131e0770c3df0,0x8e3df7e3df001b4c,0xdf03333df0672df0,0xe3df000f81df39e3,0x30cd3df3563df005,0xe0792df040793df0,0x6b404c2df02e3df2,0xb06b040bf40e3df0,0x2a4dfde3df002226,0x282882276e2009c3,0x311be3df377cb3df,0x3df00eb3dfdb3df1,0x63dfbe20772df0fe,0x2df0105e20131036,0xc334e2ee3df3e2dc,0xf924df30ef1df33b,0x3013b53df033d34d,0x37b3df13fb0333c1,0xf13453df30f3df33,0x13113222332233cb,0xdf332321e1331333,0xdf3033bc33232e54,0xa53df033e34dfa24,0xf133fb0333c13000,0xf0337b3df133434d,0x33af3df132034f3d,0x3df3001032223022,0x14031033031043,0x8b4df01202010011,0x4e0784df011e0202,0xe015e01e11e03b01,0x2202200df3df1022,0xa00a111e01000100,0xc53df0a1e0485df0,0x4e4dfa1e08b0a000,0xdfa3e0a5e08b3dfa,0xa00022d2df000ef3,0x103f3df0220220,0xdf05e2022a5f3df0,0x28e05e21e07e25b3,0x3e2011e03e21e01e,0xf5e20221b04e229f,0xef3df00222375d,0xdf2e2004004633df,0x2df0106e20104763,0xe2d20df2bf3df21d,0x39f3e241e1cf3df2,0xce2585df9b4df222,0x533df45f3df41221,0x6e11e201104e12e2,0xe2d20df13e2a13df,0xdfab4df1103bc135,0x1311231b01113685,0x2377118388117321,0x3df3ff3df3211301,0x3004df1311311373,0xe0de20afe1311311,0x10104df863df2e21,0x1e23d2df0101e20,0x9c00020224e021e,0xdf07700808800702,0xf1e01b7e01000304,0x1e047b47b0bfe0ab,0x52241b042224055,0x146c0422241e0200,0x444914df943b3df1,0x3814df50291df545,0x5b0893df4440b5f5,0x4df044af4002e5b0,0xd04df0c8f5b45bc0,0xf009cb5f341e0df4,0xdf02322414dfb04d,0xb7020001b4230833,0x1b3df08388114df5,0x131f04df504df377,0x14df004b3df2b3df,0x3df0872df0614df5,0x191df3714df0383,0xf3963df00214df00,0xb040993df030a04d,0x5d2df0014df2e05,0xf5b314df45b05b5b,0xdf220015b05b046b,0x92df035b4df0824,0x2224b021121e0220,0x292df00044df5e0,0x101012e011e012e,0xc030c4df061e011e,0xf11e0884df061e0e,0xdf6e03b06016384d,0xe014e0c82df00144,0xa2df100b34df42,0xb0f00c4f6001062e,0x62df93dc3df03c6f,0xdfbc4df0f3df1e0b,0x6bd24df0d53df941,0x3df0093df6bec4df,0xfe24df0303330019,0x330b0f244df0a63d,0x1604b4b014416644,0xc62df032e0c1f1e0,0x4dfa753df0653df0,0xe08b08b0aa41dfdd,0x4000c1f1e099fa,0x1062e04018d2df,0x6223db6ac4df6110,0x162220bc13915df1,0x12224b12211ce4df,0xdf13344df1031611,0x134df061e14b0ef1,0xdf47e10110111610,0x53cbf13553df4bc4,0xf15df4b412111bcf,0x3f93df4293df144b,0x92df441144403033,0x4b046336a2df0408,0x30df930df011604b,0x224010125522e019,0x1e0444df3e015e02,0x110001062e032e01,0x5421b044885df940,0x504df432245565df,0xdf44a5f53645df54,0xe4006c0422240263,0x53df4030a04df431,0xb4b111010011044f,0x44bfb04ab0df4004,0xf141034df6403c4b,0x24df001130042e0d,0xdf42300ec3cc4dfc,0x883c4b7021bc3e15,0x3034e077fb083,0x400013100fb003c,0x1e101106012e01,0xb08b01e12e011001,0xea3df0ba3df3e08,0x644df1e01011e,0x5e01002e1ae01101,0x34df01e109901103,0x734df2e010110d16,0xe161010030301101,0xc4df411001010002,0x412e3f141221ab4d,0x10b3df1414111222,0xf01014030341e144,0xc1101fb105e1b13d,0x8b0013432e010113,0xe0da3df0aa3df1e0,0x24df3b3ccc0f319f,0x3b6b762df3ec4dfd,0x4b251df3f15df423,0xb38b38b8b670efb2,0xfbfb33c4b34b3438,0x8b6c0f3544df8b8b,0xf63c4b4b3c4b444b,0xc44b42e4b66b634d,0xc60f34bfbfb4b3c3,0xdf3fc4dfe24df00c,0xcf3025df42300862,0x3df3c393df3c24b2,0x3df000ec3df1e049,0x491df3444df0393,0x60f3644df00fbfb0,0x734df2e04b04000,0xb3c4b003c4b7d2df,0x3c3c03c3c44b44,0x44df101e106244df,0xdf1ca3df10001015,0x2e01012e01010fa3,0x1e010101002e1011,0x4dfa44df03222111,0xe20253dfe62df30d,0x77f83df282882276,0xdf30a93df1311fb3,0xdf972df3d44dfb44,0x13113b63dfbe2a33,0xf4e2c44df22a93df,0xe09e29d2df11944d,0x7020751df00029,0x1000fb077008088,0xe1ee018e0591df9e,0xdf054df001131e01,0x125df42300ec3cc4,0x8254dffc702179f3,0x11fb377d83df0838,0x30a72df0654df3e0,0xdffc454df0010301,0x3103c63df0fc0754,0xad2df012e0104001,0x9901110101e10110,0x110d1354df01e10,0x1554df11992e0111,0x1131101e1854df,0x10102e1ad2df101,0x5d4dfb54df031130,0xf4230053dff62df3,0x4df4b7321bc3e15d,0xb377c83df18388f5,0xc3df30b93df2321f,0x33dfb33df3c54dff,0x31691df3264df43c,0x13d63df13064df4b,0x4164df41b93df131,0x54df14b4b1992df1,0xd4df4be1bd2df119,0x412e3f141221ab46,0x3df40141221e1222,0x33e14791df1411d3,0x13df11a54df14411,0xf0df1e1d54df5e1c,0x18e07e1dfae011e,0x70206f1df00027e,0x1000fb0770080880,0xe01e11e0cd2dfce0,0xe07e202e23e02221,0x28271e204e26e012,0x5e2001000fb0728,0x9e08e1dfae09e21e,0x20c5f0002022e02,0xb64df07080807,0xfb11e04a4a00fe01,0x100116e23e01100,0x76e200f82df1111e,0xde210108e2728282,0x10002ae015e018e0,0x1000207080807020,0xe01e21e01e1de020,0x2010b3fe63df2e21,0x23e04e21b01000fe,0x4e26e012e07e202e,0x64df072828271e20,0x9e21e07e2001000f,0xf3df3e0154f00fb6,0x374df000891df02,0xb1e054f006f63df0,0xdf174df26000c611,0x2c23df702df6325,0x23df08688474df67,0x1b3e01b01b1e077d,0xf274df603b3b0600,0xdfae06006006bb0d,0x2ae0f34df5e09e1,0x88007020a02df00,0xfe010001b077008,0xcb0df874df674df0,0xdf8c4df61e0332df,0x2df01db984df6d82,0xf1622011161bb000,0x4df162221010f25d,0x1db01612212211de,0x101161e1010b84df,0xdfab49c4df43e101,0x484dfb91df1aba84,0xf1ab211010954df1,0xb1ab12212211f65d,0x10ab1e1aba23df1a,0x13b11010103e1ab0,0x82df000595df2e01,0xf0029e0be1df9e0e,0x221e0075df735d,0x84df7e00c1e08080,0x2dfbb484dfbb7e0c,0x95df095df11fe043,0x2e019e0703df7e03,0x2dff3fa84df984df,0xc84df0001015e053,0xb100010010101100,0xf11b111b11e01101,0x10105e10110923d,0xd91df014e0101,0x24df073df00094df,0x2e01b101b1b00103,0x410101e101101b01,0x1ab394dfab44d4df,0xa54df1294dfe91df,0x11f65df1ab211010,0x3df1ab1221122122,0x104e1494df1ab12,0x113b11010103e1ab,0x2df0875df04d3df0,0x3dffd3df643df078,0x1a1df0100ec9001e,0xf173df00994df000,0x5df910111010424d,0x2c01011d02df0a7,0xf91011584df0102c,0x12dfd35df921df2d,0x82c82c7021112df0,0xe101100c9111e070,0xcb9085df9cb10101,0x9bd3dfad3df743df,0x1e20153dfe62df90,0x4df273df3e22a1df,0xe1cbce2d93df1152,0x228277084df6e291,0x9e20c91e10cb7288,0xdf0882df005d3df0,0xa1df0a002a002de3,0x373df006a4df0007,0x3cf9c9084f0724df,0xe0ae02df0185df90,0x20ef2df909684df2,0x8a702ac5fd12df00,0x19d94dfc94df708a,0xfa0aa01a2df911af,0x2dfe9fa7a4df4a4d,0x2df9a4df4ca0a083,0x11101be3df14cb7,0xe2ac1011103e16e2,0x5e212226e2df2e15,0x4c6e217e27282827,0x11101ce3df14c99,0xfe1ac5e1aa4df3e1,0x17181817122e1200,0x1e2be0be12101112,0x6e21e0ce22e03e20,0x100072882282770,0x223fe09e2f82df00,0x21e0675df045df00,0x1e0ec00708080702,0xf20fe0606fca4df6,0x2000145df020ff2d,0xc000100070808070,0xbfea4dfda4df1e0e,0x85dfa02fe0932df7,0x3df000285dfa4e04,0x5e4dfa3e0c5f0a00,0x220220a000752dfa,0x1b4df000100b4df0,0xe0044df00ee23e0a,0x2828276e21e07e29,0x9e20010004b4df07,0x2df0485df06d3df0,0x4dfb04df843df098,0x73df6e2009c900e0,0xf001fe2010a24df4,0xe2103df91011784d,0x4df6b4df72828276,0xdf3e2552df91e17b,0xa62df02fe04e29b4,0xf1e0785df00c62df,0xfa1013f203df303d,0x4df3e0a412dffd4d,0x13f5e0e12df00b,0xfb63e04bfcb4df0,0x1df03f3df001c2f0,0x73df004c4df000da,0xfbb4df1e0c2f0065,0xeb4df0ec600cc4d,0x4df1c4df2e0a92df,0xfb4df269e2df603c,0xf42df512df6545df,0x8b8b1e0708686702,0xf2bf2c4dfdb4df60,0x95dfee060060065b,0x207fe0144df2e05,0x80807020612df00,0xdf3e010000c4df07,0xa32df7af9c4df8c4,0xa82df007d3df2e0,0x1900154df054df,0xdf000ea1df04f3df,0xc24df673df00fc4,0xdf90b62dfec90c6f,0x4df2e09f02df0885,0x2fa4df403df90988,0x812df712df645df9,0xbb4df7086b897029,0xf06b6b2e0190c4df,0xdf5c0dfdc4dfac4d,0xdb8d3df6b06b0b32,0x2df0adb2bdbb82df,0xb82df7b773dfa020,0xdfaaa0a0f85dfa90,0xdf0a022a503df984,0x2aa2220922dfa822,0x1db4df6cb4df1221,0xa9fa0aa0aa61117f,0x2e01b2e0aa7d4dfa,0x92e0a0abe0614df9,0x202522df50022090,0xdf02202209c51e02,0x24f8e4df00010eb4,0x9f9ed4df08b091e0,0xf9e0195df0bfe09b,0x7020c5f00020703d,0x10000c4df0708080,0xae0a9fa6e4dfa3e0,0x9091e094e0654df9,0xf3e0322df01703df,0x90011003c4df1c4d,0xa9a000111e0cc4df,0xeab4ab43e0b42df,0xf7e4dffa1df5f3df,0xf440cd0c54df873d,0xb92df4495df48e4d,0x394df0803dfa84df,0xdf523df623df9090,0x22df5f12df5221b4,0x2df112c4df122126,0xd4df3d4df1d4df35,0x452df01120f0102,0xfa9fe32dfa7d4dfa,0xdfa0a00e4df0e32d,0xde1dfbe0aa8bff0,0xbe0295df3e0d7f5e,0x422df00020a03df,0x4c4df0708080702,0x7e4dfa5e0d70df00,0xdf0d3df3e0d32dfa,0x1e2e33dfe72df7d4,0x5df226e13e2502df,0xf12213e25e14e2e6,0xd4df44e212e2e42d,0x1e14cf1e1f33df48,0x9e1ee4df1121bc12,0x1706fe101d35df10,0x1e12111012171818,0x1105c1df10111e0,0xfe4df1e0751df10,0x2100100100010110,0x111e01012e02100,0x2e121708181703e1,0xee020002ce010102,0x57b2e09c8e020002,0xf4df07080807057b,0xb00985df5e010002,0x304df600b1df011,0xdf1e0c31dfb31df0,0x1006973df006f4,0xe00c6201120101b0,0xf4df4f4df2160013,0xf4df110110ac6217,0x80b80b70f32df115,0xfbd4df410012e070,0x3df1943dfab4a85d,0x404df416c1df556f,0x9f4df0b104acf505,0xe93df114a73df10b,0x21c92df15355df51,0xb1123dfe13df2511,0xac5ce2df11ab10b0,0xbf1119e4df2e1f8f,0x1b4f4df71858571b,0xdf2b1e01e1052121,0x22b007c1df5007f3,0xdf00ef4df1e02500,0x2b001b5000404b73,0x1b2e022b0025001b,0x2b003b53b52e01b0,0x6af2b655df5ae4df,0x8577af4df0442df5,0xfbf4df7088be0df5,0x2df511d0df15cf4d,0x4df1d3df2b02b070,0x5df1043dff72dfcd,0x2df012113b1df30,0xf19ba05df9b10624,0x686f11f24df6c73d,0xdf061c02df405df1,0xf60d31dff35df505,0x5df1619b9b11a2d,0xf205df21fe2df617,0x21e55dfa55dfd05d,0x5df805df3e10630f,0x9b71042df130f1b5,0xe1bcd41df67189b8,0x1df5008f3df11e01,0x5df1e025002100fc,0x5000104d73df00e0,0x500d92df100c55df,0xa2df2a2df00145df,0xb12e00f2df012e03,0x5df1be4df1008b18,0x4df0542df1e6f106,0x7088de0df58577ff,0xc52121605df205df,0x1b00b85df001010b,0x400d1df509f3df5b,0xdf00209c520e04df,0x404e73df00415,0xe025b0025005b005,0xf55b0551e01b01b2,0x858570545f5b465d,0xdf15215df115df70,0x5b05b0431df513d0,0x695df1e020200010,0x1550bb1df5252be0,0xdf016e017e022010,0xf00201120fb60bb1,0x1006f73df00b15d,0x815df0010715df00,0x3e05a2df600445df,0xe15df615df216001,0xa15df110110bc621,0x84b84b70142df11,0xee23e010012e07,0xe25e01e21e0344df,0xf07282827ee21e01,0xdf41e2001000915d,0x5af3df1143df4dd4,0x125e54df411d1df5,0xdf14b025df4b1211,0x5df51f93df114083,0x50e74dfe92df1556,0xa2df7a2df05645df,0xdf11384df14b4b18,0xe4df2e1bcfbc52f2,0x1858571642df111c,0x52121915df615df7,0xdf50222022001e10,0x202201e22e0714,0x9f02e2aa2df1e01b,0x9c51e01b5025022,0x20010715df1e200,0xe21e0511225df2e2,0xe25e01e22e0ae201,0x2828276e20221e01,0x1e2001000915df07,0x101ae0795df3e010,0xf1001011e0121201,0x2021e0111e0d15d,0x264df1414e25220,0x9a2df55ab250101,0x122239f52f13df01,0x52e1a15df151e212,0x2010111010e15df1,0x1df201e25e04e201,0x444df0203e23f,0xe01e25e01e200a6f,0xf072828278e20221,0x3e20007f000b15d,0xdf2a43df00c85df0,0x5df0023d1df50bf3,0xf500c04df46c0093,0x200202010400c01d,0x21290103e26c002,0x2218af2765df121e,0x625df525df101082,0xdfd85df821df51e1,0x4044d1dfcf3dfb43,0xd01dfe25dfd04df0,0x4183dfc25df063df,0xbbb1120201db1db4,0x18f21b865df5299b,0x65dfa65df5dbdb02,0xdf550220111518fb,0xbb95fbb625df1525,0xcf651235df15173f,0x2dfe85dfed4dfdb8,0xf225df1c43dfdb08,0xd25df504df61cb1d,0xbb106f11dfe11df0,0x34df693f1bb335df,0x1dbb25df16a4f110,0xbbb121012925df06,0x3f2df61035df161b,0x1b965df1ba25df21,0xf135df3e10653f21,0x71242df153f1c65d,0xe1ac8cf6718bb8bb,0x43dfdb9f85df9db1,0x9704df604df1e2d,0x3df2e20e53df49f9,0xe20a3df11134df38,0xb03df911b84dfdbc,0x828271e2e65dfbe2,0x111f25df925df72,0xb00095df001e2ac9,0x5d1df500df3df11,0x1e07cf500804df40,0x104483df00735df,0x25001b1001b500,0x13b12e01b012e021,0xf65df1de4df1003b,0x425df0742df1b8f1,0x25df708885f58577,0x10ac52121f25dfa,0x5058e0814df52e01,0x22df051e0aa2df00,0x51e09c05fc0df55,0xc00576f5e25df08b,0x35dfb35df0022026,0x95df0009e0df100a,0x4df4229f1e21b001,0x46c2e2009c500e0,0x221b0108e201e201,0x776c1e2475df3e20,0x5dfb25df72882282,0x18e01e2ac51e1f2,0x120202115e01014e,0x108b06b1e0a42df0,0x3e0635df0535df1e,0x1b9012020331df05,0xdf090014df8d1df1,0x102e101001041c35,0x1121212110011b10,0x1900d191101d42df,0x121112122e1035df,0x55244002020ac152,0xe252201041245542,0x52723df19011b104,0xdf152e21211216e2,0x101111b152e1135,0x451444e26c12ac15,0x1010464df1414455,0x3df192e15118a3df,0x51e1d42df1e15172,0x51e1235df151daf1,0x11212026c10ac1,0xf2e2e43df00295df,0x14df424f1df2ad1d,0x40426c2006cf4002,0xf0c35df08e201e20,0x2575df5e20224f2d,0x282825df2725df1e,0x4335dfc25df22882,0x2dcf4e7f9af155df,0xa5a2e0c5f15fe03e,0xf007088008077005,0x77f11e0245df345d,0x2243df40e4df43e0,0xc45df112bd1df111,0x12011101d54df5e1,0x1011107e121175df,0xe1221221212023df,0x4df2d3df22282e24,0xf3e1343df382df1e,0x22e1234df1e1d45d,0x9e1275df11012101,0x13df10111015f2df,0x18174e1210128e11,0xf0001011e0111817,0xdf1001001100e45d,0x1101b10001100844,0xc120112010013e0,0x11211124e10110,0x7fe0817081701001,0x72e0102000201e12,0x3e4dfab010807080,0x2cd1df1e2ab582df,0x11101e44df3e13e,0x111016f2df2e15e2,0x271705fe2123df10,0x1011e02228282728,0x1001100f45df000,0xe01010001100fb10,0x111b1001100113,0x211122e1011010c1,0x8170817010010011,0x113e2dd1df1e24e0,0xe2001100fb100100,0x13df100110010105,0x282728271707fe22,0x5df0001011e02228,0x10110334df110005,0x1010001100154df,0xc100110010013e,0x1011211124e1011,0xd3df000817081701,0x443df682df4e4df3,0x4df2e1434df116e2,0x2375df22011101e5,0x313df1011102e14e,0x222827282705fe2,0x201e10dfe01de,0x1080708072e0102,0xf44df1010116e22e,0x1004e21b22001100,0x5fe20c1001100100,0x11e022282728270,0xdf101011000d0001,0x3e01010001100154,0x2e1011010c111001,0x817010101121112,0x1e14e0113fe0817,0x708072e01020002,0x1e2ab46e4df40108,0x1e54df3e13e239f,0xe14e2475df220111,0x17e2123df1011102,0x28272827172e2122,0xe0101e11dfe02228,0x4010808070807073,0xf111fd1df1e1ab49,0x4df1364df5e1155d,0xe19a3df101110156,0x7181717ee1123dfa,0x1f1df7e01118181,0x1e10ffe0644df3e,0x74e0942df020002,0x5df012e0cc080708,0x11002f1df3c1df79,0x4df554df010734df,0xd100754df854df45,0xdf06a3df7a3df009,0xf00c84df3e010c35,0xc8f2dfd03df8f2d,0xe10ddc000d1d03df,0xc42df121155df122,0x1800d0d00d100d0d,0xdf47e4df4000800d,0xf1df22e1df2e2543,0xdf41a3df11421225,0x5df220410f101064,0xf2df11484df4e257,0xf01155df10294df9,0x42df9e2223df323d,0xb45df5e2842df228,0x22282822282a45df,0x7c1df07f3df1e0,0x4df583df00855df0,0x2e01b01b00e2f083,0xf3b3b455df01b01b,0xf755df555df0ce0d,0x3b03b0802df2d0d,0xfc1df08f3df1e,0x34df683df00165df,0x2df0d55df00b4f09,0xbf2df0f55df2e04a,0xee0df8b8b955df0,0x1dfe6f065dfa55df,0x395df008b08b045,0xf000c3f0904df1b0,0xb34df783df00075d,0x1b2e01b01b0094f0,0xdf3b3b665df01b0,0xb8ff65df965df00f,0xe4df43b03b0031df,0xf4f43dfab4495df8,0x75df21469f55314d,0x3a3df114883df125,0x212224ad11164df4,0xf0abcf2df11ab11e,0x23df423df011494d,0xf19f0df22765df18,0x11c65dfb65dfa65d,0xbf65df1b512f503f,0x5df1212112f50111,0x3df222001df21217,0x43df962df875df6e,0x2c114e1df975df16,0x4df983df12cf75df,0xfb75df14a3df11c3,0x584df12c2c11212d,0xf414df9e1df2df11,0xe2843df911df485d,0x3df11e34dfa83df6,0x52df11385df5e25a,0xb1b04e2585df3e26,0x406e1df40ef3dfa1,0xd3f40914df514df,0xdf00295df00163df,0x402285dfa0404b83,0x22485df920722df,0x85df02020020d3f4,0x5df4a0aa2e087f07,0xac85df040d0dfa49,0x4e85dfd85df001fa,0xe01e2a0a0d5f467f,0x13df0795df01e21,0xf722278e23f1df22,0x3e20d8f0695d]) (by decide +kernel)
def n31_d7 : List (List Nat) := (n31_d7_0 ++ n31_d7_1)
theorem n31_l7 : LevelN true n31_T 7 n31_d7 := (LevelN_append n31_l7_0 n31_l7_1)
def n31_x7 := toC16 n31_d7
set_option maxHeartbeats 0 in
theorem n31_len7 : 372 = n31_d7.length := by decide +kernel
def n31_d8_0 := decStates n31_I wBank 10 26 [0x7e038fc641f81e3f,0x21f8263f14c7e000,0x187e010fc2a1f82,0x7c151f810371d87e,0x43f0247e118fc2b1,0xe8fc031f8403f2c,0x78903f0107e128fc,0x8dc051f82e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l8_0 : LevelN true n31_T 8 n31_d8_0 := levelStep_fast (nl := 372) (nx := n31_x7) (decHints n31_P 1732 [0x6f1b1141df90f21f,0xba1dff51df750df3,0xd51df1b26f31f4d1,0x171211d1571df121,0x1f17711f181889bf,0x1ad8ddd62fd91df5,0xf1cc56fcc11cd41f,0x5f9d51f190f21f20,0xcccc1100f40f1bdf,0x30df6e110f11a0f1,0x1df01b01630df116,0x1b1b0a41df01b0f4,0x70211b0671df120,0xdf1b1771b080881b,0xf00072f011e0f91,0x1b0010c1fb0f00c,0x1080f0e1b11b2e01,0x51df22210101e101,0x61df222941df2220,0x72828271e21b2220,0x74fe2f86f1a1df22,0xfb6f3e264f1e2c2f,0xf4e2b4f22c6f11a4,0x4e23af7e284f11d6,0x44f161dfcaf1b13f,0xdf50f52f1beaf81f,0x8c828828f278c381,0xdf48f87f17f7708f,0xfb71dffaf1dfd591,0x52f22b1fc7fd4f91,0xf258f28c2b7f250f,0xd61f15ff6f8c2270,0xf2baf71f35f223fc,0x2f78ff7f8c228ca1,0x1bf28c2228c297f7,0x28c28ca7f64f2f0f,0x1df01b0151df01b0,0x827089f1b1b22263,0xb0691df1b1b07082,0xb0016f00871df1b1,0x2f0232f202baf021,0x21b1b22000f033fd,0xe21b01b001e2021b,0x70df2020b2f275f2,0xf1e4f5af2cf187fd,0xf361df11ba2f431d,0xa1df63f11b1f2f1a,0xff1f222718282711,0x2a7f88f2e1f65f02,0xf1146f98f12a8f21,0x3f12212b2f14f268,0xf2263f13e255f114,0xf53f01b1b021213a,0xaf9cf02ab0df071d,0x80888af0702081f0,0xe9fbb0df775c0df0,0x61df04de0f791df0,0xbf1b4bf053f01b05,0x5bf0018f000c7f02,0x6f06af008d07af,0xf06b6b07bf0e6f2e,0xb06b065f74f45f24,0x2c21df222bcf2226,0x2272828271e289f2,0x1b261df222891df2,0xe2a1f1e21b06f07f,0x3d0df1183f2d0df3,0xd0df111b2e21b2e2,0xfcb0df4e2d8f3e21,0xf6bf751df0e0dfe9,0x1df85f77fac27fc4,0x971df76f20d0dff9,0xc77c21e0dff2f2af,0xdf7c80c88ce0df0,0xee0dfb9f1e1b772e,0xe7fc9f9d0df1b7bf,0xe0df0c7cad0df97f,0xdfaafbd0df7c0cd,0xf1b03f1b8bf10f9e,0x1b1b7c0c0c7c1d0d,0xc7c80f1b1b85f77f,0x84fbe0df9af7c0c0,0xdf1b00c7c0c7c55f,0xdf1b1b201b1b0071,0xdf20e1b07a1dfa71,0x1b1b070808070451,0x1b0e3f1b1b0991df,0xb1f0c8f1b4bf01b0,0x95ff4f009f0df000,0x1b1b001f1b00ad0,0xb09d0df1b01b1b2e,0xe1fc2fdaf73f03b3,0x222381df223b03b0,0x8271e21b222461df,0xf222a91df2227282,0x3e2b7f2e21e0251d,0x105e2010ef0df0cf,0xf9e78779e2ad0df0,0xff4f5bf801df301d,0x1cf0cff6fa01df19,0xfcf201df20fc01df,0xb5f2d0dfd2fb01df,0x1dfbd0dfb0fd01df,0x9f098fb6fe01df90,0x661df01b0d91df4,0xdfc3f6cf201b0c4f,0x11dfe4f08a1dfc71,0x8070531df2211df1,0x41df311df59f7080,0x7cf00023f09c1e01,0x311df59f201df00,0xf069f0bdf5f9d49f,0x8bf0911df2e03d0d,0x6fd3f511df08b8b0,0x30f1b08b08b068fc,0xb0d71df1b201b1b0,0x1b080881b07021b1,0xb1b0b91df1b1b077,0x1b01b01b8cf05cf1,0x21df00091f0521df,0x2f0621df301df009,0x1b01b2e01b01b006,0x821df721df03b3b0,0x8f223b03b0f1f86f,0xe2ca1df961df1e23,0x82882271e225f1b1,0xf222c91df2227722,0xbf031df521df221d,0xcf19f7e212f2c8f2,0xf8f4e2d5f229c11d,0x4e2331df5e2c9f11,0x1df1bdbf6d90f21f,0x5fe9ff3fd61dfb3,0x1dfe31df2d21df1b,0x2ff0df87fe70df18,0xb83c88641df3c7fb,0x311df59f77f01dff,0x7afc31df621df3cf,0xdf15ff31dfdcf95f,0xfb3c741df3cfbef0,0x1df541df241df1cf,0x311df59f90f21f84,0xfb83f33febf931df,0xfc1f09facffb3c3c,0xfd31dffb3c3cfbaa,0x3cfbfb46fa4f441d,0xf2861df2223cfbfb,0xffcf6e21e022fc0d,0x271e21b22010931d,0x222e91df22272828,0x1b0106e21b23f0df,0xb8f0c61df01b09e2,0xf8f1b00ccf001b0,0xb5f00a51df000f7f,0xb201b1b00a0f0acf,0x1b09a1dfb81df1b1,0x1b7080807004f20e,0x1b1e01b01b067f1b,0xb3b00e1b0c51df1b,0x43fd6f951df79f03,0x53f01b8cf03b03b0,0x4f0031df1b1b01b0,0x801df00371df000d,0x53f30f00dd0c31df,0xf16f0da1dff61df0,0x9f0171dfccf2e007,0x99f02761dfee0dfb,0x70808070203bf96f,0xf0a1df0fbfa61df,0xdf08b8b0c4f054f6,0xb002fe2f271dfe61,0x4fe61df721df8b08,0x92f2081df22273f2,0xf11d31df901df8e2,0x21b2a81df222511d,0x8271e29af1179f7e,0x2e8f3e266f227282,0x50f52f212f21e05e,0xea1df2681df202e2,0x1f0f31dfa01df022,0x99f01b020ecf204,0x1df002208d0df01b,0x250f38f52fe7f048,0x2827088f2581df2e,0xa1df0e5fe71df708,0xb2020e4f0f9f94f2,0x1b6afda1dff61df1,0x71f35fecfd5f201f,0xc81df831df731df2,0x5f001df81f34f99f,0x1df6c2291df26ca,0x269f40fe81dfebfb,0xc1e26c2e21b1b21b,0xe1b03f1bf81df1b6,0xb4f2aa1dfabf2e20,0xf28277781df6c14f,0x81df881df76c88d7,0x7f37f3a1df191df9,0x1e026c26cf2f57f4,0xf004a1df00061f01,0xdf541df241dfc01d,0xf3cf049f051f1841,0xf012e010e81df049,0x1b00a1df01b09e0d,0xf022e101100f0df0,0x7010100bf1202a1d,0xdf1b51f6d1807080,0x8f481df11be6f171,0x1df10d5a1df0d117,0x41df911df1109fd0,0xf4d10a1df1b41dfc,0xbf81df1e11dff11d,0x51df1b1b10d0d111,0x67f77f85f77f1b1c,0x1213a1df126e185f,0x1b181718172e14af,0xf45f271df821df1b,0x1bf581df331df2da,0x1df126a1df212f0f,0xdfbcd3f11441dfe0,0x21df1d12a1df1d41,0xfaa1dfabf2021df1,0x1951df1221d8f275,0xdf11be51dfbe0df1,0xe2d9f2f0df1b13a1,0x3f66f163f122e8f3,0x1827491df7121216,0xf921df2228a6f827,0x1df29f0df18f371d,0x77270f58fea1df68,0xcf56f4a1df741df7,0xdf1e8232f291df27,0xde0dfc0f5a1dfa51,0x3e8a8f26a1df23e8]) n31_cfg n31_l7 n31_len7 rfl (by decide +kernel)
def n31_d8 : List (List Nat) := n31_d8_0
theorem n31_l8 : LevelN true n31_T 8 n31_d8 := n31_l8_0
def n31_x8 := toC16 n31_d8
set_option maxHeartbeats 0 in
theorem n31_len8 : 26 = n31_d8.length := by decide +kernel
def n31_d9_0 := decStates n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l9_0 : LevelN true n31_T 9 n31_d9_0 := levelStep_fast (nl := 26) (nx := n31_x8) (decHints n31_P 42 [0xdd21f20f8d26f62f,0xf9d7851f87f5f4d,0xcd41fa0fbdfd40f9,0xd1d11f31f788710f,0xfe0f6d36f7887a,0x8787]) n31_cfg n31_l8 n31_len8 rfl (by decide +kernel)
def n31_d9 : List (List Nat) := n31_d9_0
theorem n31_l9 : LevelN true n31_T 9 n31_d9 := n31_l9_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 10 := lowSearch n31_B n31_l9 (by decide +kernel)

def n34_T : Nat := 0x50775a4050770000
def n34_R : List Nat := [0,1,2,3,4,5]
def n34_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,24,28),(3,16,24),(4,0,16),(5,6,38)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xffffffff00000000,10,[3,4,2,1,0],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 32) n34_B n31_B n31_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[16,17,18,20,21,22,28,30,38,41,43,44,46,48,49,50,52,53,54,60,62],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,23,24,25,26,27,29,31,32,33,34,35,36,37,39,40,42,45,47,51,55,56,57,58,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x10000000,0x40000000,0x4000000000,0x20000000000,0x80000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x1000000000000000,0x4000000000000000]
def n34_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x40000000000,0x200000000000,0x800000000000,0x8000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 8796093022207 21 43 8796093022208 0x100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[0]]
def n34_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l10_0 : LevelN true n34_T 10 n34_d10_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 2 [0x2efe0]) n34_cfg (LevelN_nil true n34_T 9) rfl rfl (by decide +kernel)
def n34_d10 : List (List Nat) := n34_d10_0
theorem n34_l10 : LevelN true n34_T 10 n34_d10 := n34_l10_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 11 := lowSearch n34_B n34_l10 (by decide +kernel)

def raw : Nat := 5798202277537185792
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [14, 4]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n34_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 28) (p3 := 29)
    (by decide +kernel) (by decide +kernel) n34_B n34_L h hlt

end PEqualNP.Outside.V_meta_129273__k13

theorem PEqualNP.Outside.V_meta_129273__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5798202277537185792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5798202277537185792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129273__k13.upper, PEqualNP.Outside.V_meta_129273__k13.lower⟩
