import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127825__k13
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


def w0 : Nat := 0xf0f0c0c

def w1 : Nat := 0xcccccccc

def w2 : Nat := 0xeaeac0c0

def w3 : Nat := 0xfcfcfcfc

def w4 : Nat := 0xff00ff00

def w5 : Nat := 0xffff0000

def w6 : Nat := 0xffffc0c0

def w7 : Nat := 0xffffcccc

def w8 : Nat := 0x3f3f00003f00

def w9 : Nat := 0xaaaa0000aaaa

def w10 : Nat := 0xcccc0000cccc

def w11 : Nat := 0xfcfc0000fcfc

def w12 : Nat := 0xff000000ff00

def w13 : Nat := 0xffcc0000ffcc

def w14 : Nat := 0xffff00000f00

def w15 : Nat := 0xffff0000cccc

def w16 : Nat := 0xffff0000ff00

def w17 : Nat := 0xaa00aa00aa00aa

def w18 : Nat := 0xcc00cc00cc00cc

def w19 : Nat := 0xea00c000ea00c0

def w20 : Nat := 0xf000f000f000f0

def w21 : Nat := 0xfc00fc00fc00fc

def w22 : Nat := 0xff000000ff0000

def w23 : Nat := 0xff00c000ff00c0

def w24 : Nat := 0x300030003000300

def w25 : Nat := 0xa0a0a0a0a0a0a0a

def w26 : Nat := 0xc0c0c0c0c0c0c0c

def w27 : Nat := 0xf000f000f000f00

def w28 : Nat := 0xf0c0f0c0f0c0f0c

def w29 : Nat := 0xf0f00000f0f0000

def w30 : Nat := 0xf0f0f0f0f000f00

def w31 : Nat := 0x14143c3c14143c3c

def w32 : Nat := 0x15153f3f15003f00

def w33 : Nat := 0x2222222222222222

def w34 : Nat := 0x2a2a2a2a2a2a2a2a

def w35 : Nat := 0x3030303030303030

def w36 : Nat := 0x3232323232323232

def w37 : Nat := 0x3333333333003300

def w38 : Nat := 0x3f3f00003f3f0000

def w39 : Nat := 0x3f3f3f3f3f003f00

def w40 : Nat := 0x4444444444444444

def w41 : Nat := 0x4444cccc4444cccc

def w42 : Nat := 0x5050505050505050

def w43 : Nat := 0x5500550055005500

def w44 : Nat := 0x5500ff005500ff00

def w45 : Nat := 0x5544554455445544

def w46 : Nat := 0x5555000055550000

def w47 : Nat := 0x5555404055ff40c0

def w48 : Nat := 0x5555555555005500

def w49 : Nat := 0x55557f7f55007f00

def w50 : Nat := 0x5555ff005555ff00

def w51 : Nat := 0x5555ffff5500ff00

def w52 : Nat := 0x8888888888888888

def w53 : Nat := 0xa0a0a0a0a0a0a0a0

def w54 : Nat := 0xa2a2a2a2a2a2a2a2

def w55 : Nat := 0xa8a8a8a8a8a8a8a8

def w56 : Nat := 0xaa00aa00aa00aa00

def w57 : Nat := 0xaaaa0000aaaa0000

def w58 : Nat := 0xaaaa00aaaaaa00aa

def w59 : Nat := 0xaaaa0a0aaaaa0a0a

def w60 : Nat := 0xaaaa8080aaaa8080

def w61 : Nat := 0xaaaa8888aaaa8888

def w62 : Nat := 0xaaaaaa00aaaaaa00

def w63 : Nat := 0xaaaaaa80aaaaaa80

def w64 : Nat := 0xaaaaaaaaaa00aa00

def w65 : Nat := 0xaaaaaaaaaaaa0000

def w66 : Nat := 0xaaaaaaaaaaaa8080

def w67 : Nat := 0xaaaaaaaaaaaaaaaa

def w68 : Nat := 0xaaaaccccaaaacccc

def w69 : Nat := 0xaaaaff00aaaaff00

def w70 : Nat := 0xb0b0b0b0b0b0b0b0

def w71 : Nat := 0xc0c0c0c0c0c0c0c0

def w72 : Nat := 0xc0c0c0c0ffffc0c0

def w73 : Nat := 0xc0c0ccccc0c0cccc

def w74 : Nat := 0xc0ffc0c0c0ffc0c0

def w75 : Nat := 0xc8c8c0c0c8c8c0c0

def w76 : Nat := 0xcc00cc00cc00cc00

def w77 : Nat := 0xccc0ccc0ccc0ccc0

def w78 : Nat := 0xcccc0000cccc0000

def w79 : Nat := 0xcccccccccc00cc00

def w80 : Nat := 0xcccccccccccccccc

def w81 : Nat := 0xcfcccfcccfcccfcc

def w82 : Nat := 0xcfcfcfcfcf00cf00

def w83 : Nat := 0xeaeac0c0ea00c000

def w84 : Nat := 0xeaeac0c0eaeac0c0

def w85 : Nat := 0xeaeaeaeaeaeac0c0

def w86 : Nat := 0xeaeaeaeaeaeaeaea

def w87 : Nat := 0xebebc3c3eb00c300

def w88 : Nat := 0xecececececececec

def w89 : Nat := 0xeeeecccceeeecccc

def w90 : Nat := 0xeeeeeeeeeeeeeeee

def w91 : Nat := 0xf000f000f000f000

def w92 : Nat := 0xf0f0f0f0f000f000

def w93 : Nat := 0xf0f0f0f0f0f0f0f0

def w94 : Nat := 0xf0faf0faf0faf0fa

def w95 : Nat := 0xf2f2f2f2f2f2f2f2

def w96 : Nat := 0xf3f0f3f0f3f0f3f0

def w97 : Nat := 0xf3f3f0f0f3f3f0f0

def w98 : Nat := 0xfaeafaeafaeafaea

def w99 : Nat := 0xfafaf0f0fafaf0f0

def w100 : Nat := 0xfafafafafafafafa

def w101 : Nat := 0xfc00fc00fc00fc00

def w102 : Nat := 0xfcccfcccfcccfccc

def w103 : Nat := 0xfcfcfcfcfc00fc00

def w104 : Nat := 0xfcfcfcfcfcfcfcfc

def w105 : Nat := 0xfeaafeaafeaafeaa

def w106 : Nat := 0xff000000ff000000

def w107 : Nat := 0xff00ff00ff00ff00

def w108 : Nat := 0xffaaff00ffaaff00

def w109 : Nat := 0xffaaff80ffaaff80

def w110 : Nat := 0xffaaffaaffaaffaa

def w111 : Nat := 0xffccffccffccffcc

def w112 : Nat := 0xffeaffc0ffeaffc0

def w113 : Nat := 0xfff0fff0fff0fff0

def w114 : Nat := 0xfffcfffcfffcfffc

def w115 : Nat := 0xffff0000ffff0000

def w116 : Nat := 0xffff0000ffffcccc

def w117 : Nat := 0xffff0000fffff0f0

def w118 : Nat := 0xffff0000fffffcfc

def w119 : Nat := 0xffff0c0cffff0c0c

def w120 : Nat := 0xffff0f00ffff0f00

def w121 : Nat := 0xffff0f0fff000f00

def w122 : Nat := 0xffff0f0fffff0f00

def w123 : Nat := 0xffffc0c0ff00c000

def w124 : Nat := 0xffffc0c0ffffc0c0

def w125 : Nat := 0xffffcc00ffffcc00

def w126 : Nat := 0xffffccccff00cc00

def w127 : Nat := 0xffffccccffffcc00

def w128 : Nat := 0xffffccccffffcccc

def w129 : Nat := 0xfffff0f0ff00f000

def w130 : Nat := 0xfffff0f0fffff0f0

def w131 : Nat := 0xffffff00ffffff00

def w132 : Nat := 0xffffffc0ffffffc0

def w133 : Nat := 0xffffffff00000000

def w134 : Nat := 0xffffffff0000cccc

def w135 : Nat := 0xffffffff0000ff00

def w136 : Nat := 0xffffffff0c0c0c0c

def w137 : Nat := 0xffffffff0f000f00

def w138 : Nat := 0xffffffff14143c3c

def w139 : Nat := 0xffffffffc0c0c0c0

def w140 : Nat := 0xffffffffcc00cc00

def w141 : Nat := 0xffffffffcccccccc

def w142 : Nat := 0xffffffffeaeac0c0

def w143 : Nat := 0xfffffffff0f0f0f0

def w144 : Nat := 0xffffffffff000000

def w145 : Nat := 0xffffffffff00ff00

def w146 : Nat := 0xffffffffffff0000

def w147 : Nat := 0xffffffffffff0f00

def w148 : Nat := 0xffffffffffffc0c0

def w149 : Nat := 0xffffffffffffcc00

def n3_T : Nat := 0x1818181818181818
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,16]
def n3_QM : List Nat := [1,2,4,32,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 63 2 6 64 65 0xfff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d2_0 : List (List Nat) := [[w52,w90,w93],[w67,w80,w95],[w67,w70,w80],[w67,w88,w93],[w34,w80,w93],[w55,w80,w93],[w36,w67,w93],[w25,w42,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 8 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w52,w67,w80,w93],[w67,w80,w90,w93],[w33,w67,w80,w93],[w53,w67,w80,w93],[w67,w80,w93,w100],[w25,w67,w80,w93],[w35,w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 8) (nx := n3_x2) (hintWords 16 16 [0xf76dc3a100]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 7 = n3_d3.length := by decide +kernel
def n3_d4_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_0 : LevelN true n3_T 4 n3_d4_0 :=
  levelStep_fast (nl := 7) (nx := n3_x3) (hintWords 16 16 [0x6cbad5439210]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_d4 : List (List Nat) := n3_d4_0
theorem n3_l4 : LevelN true n3_T 4 n3_d4 := n3_l4_0
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)

def n5_T : Nat := 0x6a6a6a6a6a6a6a6a
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,8,32,64]
def n5_QM : List Nat := [1,4,16,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d1_0 : List (List Nat) := [[w67,w71]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1_0 : LevelN true n5_T 1 n5_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_d1 : List (List Nat) := n5_d1_0
theorem n5_l1 : LevelN true n5_T 1 n5_d1 := n5_l1_0
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2_0 : List (List Nat) := [[w67,w71,w80],[w67,w71],[w26,w67,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 64 [0]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 3 = n5_d2.length := by decide +kernel
def n5_d3_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 :=
  levelStep_fast (nl := 3) (nx := n5_x2) (hintWords 8 21 [0x5458]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x8e8e8e8e8e8e8e8e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x80]
def n6_QM : List Nat := [1,16,32,64]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d3_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n8_T : Nat := 0x1a1a1a1a1a1a1a1a
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,16]
def n8_QM : List Nat := [1,4,32,64,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w67,w70],[w86,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w67,w90,w93],[w40,w67,w93],[w67,w71,w93],[w35,w67,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 64 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n13_T : Nat := 0x2e2e2e2e2e2e2e2e
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,32]
def n13_QM : List Nat := [1,16,64,0x80]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 15 4 4 16 0x1111 0xffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d2_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 3 :=
  lowSearch n13_B n13_l2 (by decide +kernel)

def n16_T : Nat := 0x3e3e3e3e3e3e3e3e
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,16,32]
def n16_QM : List Nat := [1,64,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 7 5 3 8 0x1249 0x7fff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d1_0 : List (List Nat) := [[w80,w95]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1_0 : LevelN true n16_T 1 n16_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_d1 : List (List Nat) := n16_d1_0
theorem n16_l1 : LevelN true n16_T 1 n16_d1 := n16_l1_0
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 1 = n16_d1.length := by decide +kernel
def n16_d2_0 : List (List Nat) := [[w80,w90,w93],[w25,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 1) (nx := n16_x1) (hintWords 2 64 [1]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 2 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 2) (nx := n16_x2) (hintWords 4 32 [0x6c]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0x3eee3eee3eee3eee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n17_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)

def n23_T : Nat := 0x3ee03ee03ee03ee
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n23_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n23_B n16_B n16_L (by decide +kernel)
def n23_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n23_s0
  · exact n23_s1
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n23_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xf090]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n25_T : Nat := 0x1e1e1e1e1e1e1e1e
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,16]
def n25_QM : List Nat := [1,32,64,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w90,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 1 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w67,w90,w93],[w90,w93],[w33,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 64 [0]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 3 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 3) (nx := n25_x2) (hintWords 8 21 [0x5458]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x3dc03dc03dc03dc
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n26_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n26_B n8_B n8_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,16,64,0x80,0x100,0x200]
def n26_QM : List Nat := [1,2,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w67,w93,w102,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
def n26_d4_0 : List (List Nat) := [[w67,w80,w91,w93,w107],[w67,w80,w93,w107,w113],[w20,w67,w80,w93,w107],[w27,w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 1) (nx := n26_x3) (hintWords 8 21 [0xa80411cd0]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 4 = n26_d4.length := by decide +kernel
def n26_d5_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 :=
  levelStep_fast (nl := 4) (nx := n26_x4) (hintWords 16 16 [0x20010000,0x9876111111111102]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)

def n27_T : Nat := 0x256025602560256
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n27_B n8_B n8_L (by decide +kernel)
def n27_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,16,64,0x200]
def n27_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)

def n28_T : Nat := 0x1ea01ea01ea01ea
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n28_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n28_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n28_B n8_B n8_L (by decide +kernel)
def n28_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,0,1)]),(1,[(0,1,2),(1,0,3)]),(1,[(0,1,2)]),(2,[(3,1,2)]),(1,[(3,1,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(3,1,3)]),(0,[(3,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,32,64,0x80,0x100]
def n28_QM : List Nat := [1,4,16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 11 11 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w80,w93,w105,w107],[w80,w98,w107,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [52]) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 2 = n28_d3.length := by decide +kernel
def n28_d4_0 : List (List Nat) := [[w67,w80,w104,w107,w113],[w67,w80,w93,w101,w107],[w67,w80,w93,w107,w114],[w21,w67,w80,w93,w107],[w24,w67,w80,w93,w107],[w27,w67,w80,w107,w113],[w67,w77,w93,w107,w113],[w28,w67,w80,w93,w107],[w28,w67,w80,w107,w111],[w28,w67,w80,w107],[w67,w80,w81,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 2) (nx := n28_x3) (hintWords 16 16 [0x576e707760251b00,0x77999]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 11 = n28_d4.length := by decide +kernel
def n28_d5_0 : List (List Nat) := [[w67,w80,w93,w104,w107],[w67,w80,w93,w107,w111],[w27,w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 :=
  levelStep_fast (nl := 11) (nx := n28_x4) (hintWords 32 12 [0x1846110c03,0x7358258000b0802,0x2c80a0284010f,0x9c84d1705b06c00,0x801f50054a08014,0x140473894a50842,2]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 3 = n28_d5.length := by decide +kernel
def n28_d6_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6_0 : LevelN true n28_T 6 n28_d6_0 :=
  levelStep_fast (nl := 3) (nx := n28_x5) (hintWords 32 12 [0x88210882008420,0x801801016008421,0x689e2]) n28_cfg n28_l5 n28_len5 rfl (by decide +kernel)
def n28_d6 : List (List Nat) := n28_d6_0
theorem n28_l6 : LevelN true n28_T 6 n28_d6 := n28_l6_0
def n28_x6 := toC16 n28_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len6 : 1 = n28_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 :=
  lowSearch n28_B n28_l6 (by decide +kernel)

def n29_T : Nat := 0x7f807f807f807f8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n25_B n25_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n29_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x24000]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)

def n30_T : Nat := 0xeafeeafeeafeeafe
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n30_B n6_B n6_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,4,5,6,7,9,11,13,14,15],[0,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n30_QM : List Nat := [1,0x100,0x400,0x1000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)

def n32_T : Nat := 0x6e6e6e6e6e6e6e6e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,32,64]
def n32_QM : List Nat := [1,16,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 7 5 3 8 0x1249 0x7fff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d1_0 : List (List Nat) := [[w54,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1_0 : LevelN true n32_T 1 n32_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_d1 : List (List Nat) := n32_d1_0
theorem n32_l1 : LevelN true n32_T 1 n32_d1 := n32_l1_0
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 1 = n32_d1.length := by decide +kernel
def n32_d2_0 : List (List Nat) := [[w53,w67,w80],[w25,w67,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 1) (nx := n32_x1) (hintWords 2 64 [1]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 2 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 2) (nx := n32_x2) (hintWords 4 32 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)

def n33_T : Nat := 0x1efe1efe1efe1efe
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n33_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n35_T : Nat := 0x1afa1afa1afa1afa
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n35_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n35_B n13_B n13_L (by decide +kernel)
def n35_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n35_s0
  · exact n35_s1
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n35_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)

def n36_T : Nat := 0xacacacacacacacac
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,32,0x80]
def n36_QM : List Nat := [1,2,16,64]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 15 4 4 16 0x1111 0xffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d2_0 : List (List Nat) := [[w67,w80,w93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 1) rfl rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 1 = n36_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 3 :=
  lowSearch n36_B n36_l2 (by decide +kernel)

def n37_T : Nat := 0x1aba1aba1aba1aba
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n37_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n37_B n36_B n36_L (by decide +kernel)
def n37_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n37_s0
  · exact n37_s1
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n37_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff90]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 :=
  lowSearch n37_B n37_l4 (by decide +kernel)

def n38_T : Nat := 0x88b888b888b888b8
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n38_B n13_B n13_L (by decide +kernel)
def n38_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n38_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n39_T : Nat := 0x3dcffdc03dcffdc
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n39_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n39_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0x33333333,5,[3,0,2,4],false) :=
  mkSlice (w := 0) n39_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n39_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xf0f0f0f0,4,[4,3,0,1],true) :=
  mkSlice (w := 4) n39_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s5 : SliceProp true n39_R n39_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n39_B n26_B n26_L (by decide +kernel)
def n39_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[3,0,2,4],false),(0x5050505,4,[1,3,4],false),(0xf0f0f0f0,4,[4,3,0,1],true),(0xffff0000,6,[0,1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
  · exact n39_s5
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(3,[]),(5,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[2,3,4,6,7,8,9,10,11,12,13,14,15,18,19,20,22,23,24,25],[0,1,5,16,17,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000]
def n39_QM : List Nat := [1,2,32,0x10000,0x20000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 6 6 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d6_0 : List (List Nat) := [[w67,w80,w93,w107,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x80409000080,0x18618db6db6d9658,0xb6db4c]) n39_cfg (LevelN_nil true n39_T 5) rfl rfl (by decide +kernel)
def n39_d6 : List (List Nat) := n39_d6_0
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := n39_l6_0
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)

def n41_T : Nat := 0x2ee02ee02ee02ee
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n41_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0x7fa07fa07fa07fa
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n42_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n42_B n32_B n32_L (by decide +kernel)
def n42_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n42_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w67,w80,w94,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w56,w67,w80,w93,w107],[w67,w80,w93,w107,w110],[w17,w67,w80,w93,w107],[w43,w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 1) (nx := n42_x3) (hintWords 8 21 [0x2a8c522d1]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 4 = n42_d4.length := by decide +kernel
def n42_d5_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 4) (nx := n42_x4) (hintWords 16 16 [0x9876000000121111,0x211111000000]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n43_T : Nat := 0x2e002e002e002e
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,32]
def n43_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d3_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 4 :=
  lowSearch n43_B n43_l3 (by decide +kernel)

def n44_T : Nat := 0xf727a000f727a
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n44_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xcccccccc,5,[2,0,4,3],false) :=
  mkSlice (w := 2) n44_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f0f0f,4,[0,4,1,3],false) :=
  mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00ff,6,[0,1,4,2],false) :=
  mkSlice (w := 0) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s4 : SliceProp true n44_R n44_T (0xff00ff00,4,[2,0,1,4],false) :=
  mkSlice (w := 8) n44_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s5 : SliceProp true n44_R n44_T (0xffff,5,[2,3,0,1],false) :=
  mkSlice (w := 0) n44_B n35_B n35_L (by decide +kernel)
def n44_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,0,4,3],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xff00ff,6,[0,1,4,2],false),(0xff00ff00,4,[2,0,1,4],false),(0xffff,5,[2,3,0,1],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
  · exact n44_s4
  · exact n44_s5
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[(1,0,3)]),(3,[(2,0,3)]),(3,[]),(4,[]),(5,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,4,5,6,9,12,13,14,16,17,18,19],[0,2,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,16,32,64,0x200,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def n44_QM : List Nat := [1,4,0x80,0x100,0x400,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 8 8 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d6_0 : List (List Nat) := [[w67,w80,w93,w107,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_0 : LevelN true n44_T 6 n44_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1ffffeed4c642000,0x7369b88010036040,0x37df9]) n44_cfg (LevelN_nil true n44_T 5) rfl rfl (by decide +kernel)
def n44_d6 : List (List Nat) := n44_d6_0
theorem n44_l6 : LevelN true n44_T 6 n44_d6 := n44_l6_0
def n44_x6 := toC16 n44_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len6 : 1 = n44_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 7 :=
  lowSearch n44_B n44_l6 (by decide +kernel)

def n47_T : Nat := 0x777f8f80777f8f8
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x11111111,4,[2,4,3],false) :=
  mkSlice (w := 0) n47_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaaaaaa,6,[2,3,1,4],false) :=
  mkSlice (w := 1) n47_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xff00ff,5,[2,4,0,1],false) :=
  mkSlice (w := 0) n47_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n47_B n29_B n29_L (by decide +kernel)
def n47_Z : List SliceD := [(0x11111111,4,[2,4,3],false),(0xaaaaaaaa,6,[2,3,1,4],false),(0xff00ff,5,[2,4,0,1],false),(0xff00ff00,5,[0,1,2,4],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[3,4,5,6,7,11,12,13,14,15,16,17,18,20,21,22,24,25,26],[0,1,2,8,9,10,19,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def n47_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 8 8 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d6_0 : List (List Nat) := [[w67,w80,w93,w107,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_0 : LevelN true n47_T 6 n47_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1248001249249449,0x6b03000249000249,0xc0007]) n47_cfg (LevelN_nil true n47_T 5) rfl rfl (by decide +kernel)
def n47_d6 : List (List Nat) := n47_d6_0
theorem n47_l6 : LevelN true n47_T 6 n47_d6 := n47_l6_0
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)

def n48_T : Nat := 0xeafceafceafceafc
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n48_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n48_B n36_B n36_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n48_QM : List Nat := [1,2,0x100,0x400,0x1000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d2_0 : List (List Nat) := [[w43,w80,w96]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 1) rfl rfl (by decide +kernel)
def n48_d2 : List (List Nat) := n48_d2_0
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := n48_l2_0
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 1 = n48_d2.length := by decide +kernel
def n48_d3_0 : List (List Nat) := [[w43,w80,w93,w111],[w27,w43,w80,w93],[w45,w80,w93,w107],[w67,w80,w96,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 1) (nx := n48_x2) (hintWords 8 21 [28]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 4 = n48_d3.length := by decide +kernel
def n48_d4_0 : List (List Nat) := [[w43,w80,w93,w107],[w67,w80,w93,w104,w107],[w67,w80,w93,w107,w111],[w27,w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 4) (nx := n48_x3) (hintWords 16 16 [0x41a5031478300]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 4 = n48_d4.length := by decide +kernel
def n48_d5_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 4) (nx := n48_x4) (hintWords 16 16 [0x4130000020021001,0x6292a15121]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)

def n49_T : Nat := 0xeac0eafceac0eafc
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xaaaaaaaa,5,[3,1,2,4],false) :=
  mkSlice (w := 1) n49_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x33333333,4,[0,3,2,4],false) :=
  mkSlice (w := 0) n49_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xcccccccc,4,[4,3,0,2],true) :=
  mkSlice (w := 2) n49_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xf0f0f0f,4,[0,3,1,4],false) :=
  mkSlice (w := 0) n49_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0xf0f0f0f0,4,[4,3,0,1],true) :=
  mkSlice (w := 4) n49_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0x550055,4,[1,2,4],false) :=
  mkSlice (w := 0) n49_B n6_B n6_L (by decide +kernel)
def n49_Z : List SliceD := [(0xaaaaaaaa,5,[3,1,2,4],false),(0x33333333,4,[0,3,2,4],false),(0xcccccccc,4,[4,3,0,2],true),(0xf0f0f0f,4,[0,3,1,4],false),(0xf0f0f0f0,4,[4,3,0,1],true),(0x550055,4,[1,2,4],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
  · exact n49_s5
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[2,3,4,5,6,7,9,11,13,14,15,22,23,25,27,29,30,31],[0,1,8,10,12,16,17,18,19,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n49_QM : List Nat := [1,2,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 6 6 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d6_0 : List (List Nat) := [[w67,w80,w93,w107,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_0 : LevelN true n49_T 6 n49_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1440000028723291,0x5b6c71c71a28a28a,45]) n49_cfg (LevelN_nil true n49_T 5) rfl rfl (by decide +kernel)
def n49_d6 : List (List Nat) := n49_d6_0
theorem n49_l6 : LevelN true n49_T 6 n49_d6 := n49_l6_0
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)

def n68_T : Nat := 0x3fe03fe03fe03fe
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s0 : SliceProp true n68_R n68_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n68_B n16_B n16_L (by decide +kernel)
def n68_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n68_s0
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n68_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n68_cfg (LevelN_nil true n68_T 3) rfl rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 5 :=
  lowSearch n68_B n68_l4 (by decide +kernel)

def n69_T : Nat := 0x356035603560356
def n69_R : List Nat := [0,1,2,3]
def n69_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n69_B n25_B n25_L (by decide +kernel)
def n69_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n69_s0
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [2,4,16,64,0x100,0x200]
def n69_QM : List Nat := [1,8,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d4_0 : List (List Nat) := [[w67,w80,w93,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_0 : LevelN true n69_T 4 n69_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe5400]) n69_cfg (LevelN_nil true n69_T 3) rfl rfl (by decide +kernel)
def n69_d4 : List (List Nat) := n69_d4_0
theorem n69_l4 : LevelN true n69_T 4 n69_d4 := n69_l4_0
def n69_x4 := toC16 n69_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len4 : 1 = n69_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 5 :=
  lowSearch n69_B n69_l4 (by decide +kernel)

def n70_T : Nat := 0xf777a000f777a
def n70_R : List Nat := [0,1,2,3,4]
def n70_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n70_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s1 : SliceProp true n70_R n70_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n70_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s2 : SliceProp true n70_R n70_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n70_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s3 : SliceProp true n70_R n70_T (0xffff,5,[2,3,0,1],false) :=
  mkSlice (w := 0) n70_B n33_B n33_L (by decide +kernel)
def n70_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xffff,5,[2,3,0,1],false)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n70_s0
  · exact n70_s1
  · exact n70_s2
  · exact n70_s3
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(3,0,3)]),(3,[])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[1,3,4,5,6,8,9,10,12,13,14,16,17,18,19],[0,2,7,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [2,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def n70_QM : List Nat := [1,4,0x80,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d6_0 : List (List Nat) := [[w67,w80,w93,w107,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l6_0 : LevelN true n70_T 6 n70_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfffff58d2481000,0x2492490008000000,0x7fffffa]) n70_cfg (LevelN_nil true n70_T 5) rfl rfl (by decide +kernel)
def n70_d6 : List (List Nat) := n70_d6_0
theorem n70_l6 : LevelN true n70_T 6 n70_d6 := n70_l6_0
def n70_x6 := toC16 n70_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len6 : 1 = n70_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 7 :=
  lowSearch n70_B n70_l6 (by decide +kernel)

def n94_T : Nat := 0x15153f3f15ff03c0
def n94_R : List Nat := [0,1,2,3,4,5]
def n94_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,0,8),(4,0,16),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s0 : SliceProp true n94_R n94_T (0x3333333333333333,7,[2,5,3,4,0],false) :=
  mkSlice (w := 0) n94_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s1 : SliceProp true n94_R n94_T (0xcccccccccccccccc,7,[4,0,5,3,2],false) :=
  mkSlice (w := 2) n94_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s2 : SliceProp true n94_R n94_T (0xf0f0f0f0f0f0f0f,7,[1,5,3,4,0],false) :=
  mkSlice (w := 0) n94_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s3 : SliceProp true n94_R n94_T (0xf0f0f0f0f0f0f0f0,7,[4,0,5,3,1],false) :=
  mkSlice (w := 4) n94_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s4 : SliceProp true n94_R n94_T (0xff00ff00ff00ff00,7,[0,1,2,4,5],true) :=
  mkSlice (w := 8) n94_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s5 : SliceProp true n94_R n94_T (0x2222222222222222,6,[2,5,3,4],false) :=
  mkSlice (w := 1) n94_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s6 : SliceProp true n94_R n94_T (0x4444444444444444,5,[4,5,3,2],false) :=
  mkSlice (w := 2) n94_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s7 : SliceProp true n94_R n94_T (0x8888888888888888,5,[5,2,4,3],false) :=
  mkSlice (w := 3) n94_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s8 : SliceProp true n94_R n94_T (0xa0a0a0a0a0a0a0a,6,[1,5,3,4],false) :=
  mkSlice (w := 1) n94_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s9 : SliceProp true n94_R n94_T (0x5050505050505050,5,[4,5,3,1],false) :=
  mkSlice (w := 4) n94_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s10 : SliceProp true n94_R n94_T (0xa0a0a0a0a0a0a0a0,5,[5,1,4,3],false) :=
  mkSlice (w := 5) n94_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s11 : SliceProp true n94_R n94_T (0x55005500550055,5,[4,5,1,2],false) :=
  mkSlice (w := 0) n94_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s12 : SliceProp true n94_R n94_T (0xaa00aa00aa00aa,5,[1,2,4,5],false) :=
  mkSlice (w := 1) n94_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s13 : SliceProp true n94_R n94_T (0xaa00aa00aa00aa00,5,[4,1,2,5],true) :=
  mkSlice (w := 9) n94_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s14 : SliceProp true n94_R n94_T (0xaaaaaaaa,7,[4,1,2,3],false) :=
  mkSlice (w := 1) n94_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s15 : SliceProp true n94_R n94_T (0xc3c3c3c3c3c3c3c3,7,[4,0,3,5,1],false) :=
  mkEqSlice (src := 1) (dst := 2) n94_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s16 : SliceProp true n94_R n94_T (0x303030303030303,5,[3,5,4,0],false) :=
  mkSlice (w := 0) n94_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s17 : SliceProp true n94_R n94_T (0xc0c0c0c0c0c0c0c,5,[5,3,4,0],false) :=
  mkSlice (w := 2) n94_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s18 : SliceProp true n94_R n94_T (0x3030303030303030,5,[5,3,4,0],false) :=
  mkSlice (w := 4) n94_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s19 : SliceProp true n94_R n94_T (0x3000300030003,4,[4,5,0],false) :=
  mkSlice (w := 0) n94_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s20 : SliceProp true n94_R n94_T (0xcc00cc00cc00cc,6,[4,0,2,5],false) :=
  mkSlice (w := 2) n94_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s21 : SliceProp true n94_R n94_T (0x3300330033003300,4,[0,4,2,5],true) :=
  mkSlice (w := 8) n94_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s22 : SliceProp true n94_R n94_T (0xcc00cc00cc00cc00,4,[5,4,0,2],false) :=
  mkSlice (w := 10) n94_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s23 : SliceProp true n94_R n94_T (0x444400004444,4,[5,3,2],false) :=
  mkSlice (w := 2) n94_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s24 : SliceProp true n94_R n94_T (0x33333333,5,[4,2,3,0],false) :=
  mkSlice (w := 0) n94_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s25 : SliceProp true n94_R n94_T (0xcccccccc,4,[4,2,0,3],false) :=
  mkSlice (w := 2) n94_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s26 : SliceProp true n94_R n94_T (0xf000f000f000f0,6,[4,0,1,5],false) :=
  mkSlice (w := 4) n94_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s27 : SliceProp true n94_R n94_T (0xf000f000f000f00,4,[0,4,1,5],true) :=
  mkSlice (w := 8) n94_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s28 : SliceProp true n94_R n94_T (0xf000f000f000f000,4,[5,4,0,1],false) :=
  mkSlice (w := 12) n94_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s29 : SliceProp true n94_R n94_T (0x505000005050,4,[5,3,1],false) :=
  mkSlice (w := 4) n94_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s30 : SliceProp true n94_R n94_T (0xf0f0f0f,5,[4,1,3,0],false) :=
  mkSlice (w := 0) n94_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s31 : SliceProp true n94_R n94_T (0xf0f0f0f0,4,[4,1,0,3],false) :=
  mkSlice (w := 4) n94_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s32 : SliceProp true n94_R n94_T (0x5500000055,4,[5,1,2],false) :=
  mkSlice (w := 0) n94_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s33 : SliceProp true n94_R n94_T (0x550000005500,4,[1,2,5],true) :=
  mkSlice (w := 8) n94_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s34 : SliceProp true n94_R n94_T (0xff00ff0000ff00ff,7,[1,2,4,0,3],false) :=
  mkEqSlice (src := 3) (dst := 5) n94_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s35 : SliceProp true n94_R n94_T (0xff00ff00,6,[0,1,2,4],true) :=
  mkSlice (w := 8) n94_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s36 : SliceProp true n94_R n94_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n94_B n3_B n3_L (by decide +kernel)
def n94_Z : List SliceD := [(0x3333333333333333,7,[2,5,3,4,0],false),(0xcccccccccccccccc,7,[4,0,5,3,2],false),(0xf0f0f0f0f0f0f0f,7,[1,5,3,4,0],false),(0xf0f0f0f0f0f0f0f0,7,[4,0,5,3,1],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],true),(0x2222222222222222,6,[2,5,3,4],false),(0x4444444444444444,5,[4,5,3,2],false),(0x8888888888888888,5,[5,2,4,3],false),(0xa0a0a0a0a0a0a0a,6,[1,5,3,4],false),(0x5050505050505050,5,[4,5,3,1],false),(0xa0a0a0a0a0a0a0a0,5,[5,1,4,3],false),(0x55005500550055,5,[4,5,1,2],false),(0xaa00aa00aa00aa,5,[1,2,4,5],false),(0xaa00aa00aa00aa00,5,[4,1,2,5],true),(0xaaaaaaaa,7,[4,1,2,3],false),(0xc3c3c3c3c3c3c3c3,7,[4,0,3,5,1],false),(0x303030303030303,5,[3,5,4,0],false),(0xc0c0c0c0c0c0c0c,5,[5,3,4,0],false),(0x3030303030303030,5,[5,3,4,0],false),(0x3000300030003,4,[4,5,0],false),(0xcc00cc00cc00cc,6,[4,0,2,5],false),(0x3300330033003300,4,[0,4,2,5],true),(0xcc00cc00cc00cc00,4,[5,4,0,2],false),(0x444400004444,4,[5,3,2],false),(0x33333333,5,[4,2,3,0],false),(0xcccccccc,4,[4,2,0,3],false),(0xf000f000f000f0,6,[4,0,1,5],false),(0xf000f000f000f00,4,[0,4,1,5],true),(0xf000f000f000f000,4,[5,4,0,1],false),(0x505000005050,4,[5,3,1],false),(0xf0f0f0f,5,[4,1,3,0],false),(0xf0f0f0f0,4,[4,1,0,3],false),(0x5500000055,4,[5,1,2],false),(0x550000005500,4,[1,2,5],true),(0xff00ff0000ff00ff,7,[1,2,4,0,3],false),(0xff00ff00,6,[0,1,2,4],true),(0x5555,5,[1,2,3],false)]
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n94_s0
  · exact n94_s1
  · exact n94_s2
  · exact n94_s3
  · exact n94_s4
  · exact n94_s5
  · exact n94_s6
  · exact n94_s7
  · exact n94_s8
  · exact n94_s9
  · exact n94_s10
  · exact n94_s11
  · exact n94_s12
  · exact n94_s13
  · exact n94_s14
  · exact n94_s15
  · exact n94_s16
  · exact n94_s17
  · exact n94_s18
  · exact n94_s19
  · exact n94_s20
  · exact n94_s21
  · exact n94_s22
  · exact n94_s23
  · exact n94_s24
  · exact n94_s25
  · exact n94_s26
  · exact n94_s27
  · exact n94_s28
  · exact n94_s29
  · exact n94_s30
  · exact n94_s31
  · exact n94_s32
  · exact n94_s33
  · exact n94_s34
  · exact n94_s35
  · exact n94_s36
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(21,[]),(25,[]),(22,[]),(27,[]),(28,[]),(7,[]),(11,[]),(13,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(36,[]),(16,[]),(9,[]),(4,[]),(20,[]),(33,[]),(24,[]),(1,[]),(0,[]),(3,[]),(2,[]),(0,[(0,3,4)]),(4,[(0,0,3)]),(23,[]),(29,[]),(14,[]),(8,[]),(10,[]),(18,[]),(26,[]),(19,[]),(5,[]),(14,[(1,0,2)]),(16,[(0,2,3)]),(20,[(0,0,1)]),(24,[(0,0,3)]),(17,[(0,2,3)]),(36,[(0,0,1)]),(20,[(0,0,1),(1,2,4)]),(18,[(0,2,3)]),(7,[(1,1,2)]),(11,[(0,2,3)]),(4,[(0,0,3),(1,2,5)]),(6,[(1,0,3)]),(9,[(1,0,3)]),(18,[(2,2,3)]),(26,[(0,0,1),(1,0,2)]),(26,[(0,0,1)]),(2,[(0,3,4)]),(6,[(2,0,3)]),(19,[(0,0,2)]),(15,[(0,0,1),(1,4,5)]),(16,[(0,2,3),(1,0,1)]),(6,[(2,0,3),(1,1,4)]),(36,[(1,0,1),(0,0,1)]),(16,[(1,0,1),(0,2,3)]),(23,[(1,0,1)]),(6,[(1,1,2)]),(7,[(1,0,3),(1,1,2)]),(6,[(0,2,3),(1,1,4)]),(6,[(1,1,2),(1,0,1)]),(6,[(1,0,1),(1,1,2)]),(36,[(0,0,1),(1,0,1)]),(6,[(3,1,2)]),(6,[(1,0,1)]),(11,[(0,2,3),(1,0,1)]),(6,[(2,0,1)]),(26,[(0,0,1),(1,2,4)]),(9,[(2,0,3)]),(10,[(1,1,2)]),(30,[(0,0,3)]),(19,[(2,0,2)]),(9,[(1,1,2)]),(7,[(1,0,3)]),(9,[(1,1,2),(1,0,1)]),(24,[(2,0,3)]),(9,[(3,1,2)]),(7,[(3,0,3)]),(9,[(1,0,1)]),(9,[(2,0,1)]),(0,[(2,3,4)]),(20,[(1,0,2),(0,0,1)]),(26,[(1,0,2),(0,0,1)]),(15,[(0,0,1)]),(20,[(0,0,1),(1,0,3)]),(2,[(2,3,4)]),(20,[(0,0,1),(1,0,2)]),(32,[]),(20,[(0,0,1),(2,3,4)]),(11,[(1,0,1)]),(13,[(1,0,3)]),(26,[(0,0,1),(1,0,3)]),(4,[(0,0,3),(1,3,4)]),(11,[(2,0,1)]),(4,[(2,3,4),(0,0,3)]),(26,[(2,0,3),(0,0,1)]),(20,[(2,0,3),(0,0,1)]),(36,[(1,0,1)]),(11,[(3,2,3)]),(29,[(1,0,1)]),(10,[(1,0,3)]),(9,[(1,0,1),(1,1,2)]),(36,[(2,0,1)]),(12,[]),(36,[(0,0,2)]),(4,[(1,3,4),(0,0,3)]),(35,[(0,0,3)]),(11,[(2,2,3)]),(36,[(3,1,2)]),(20,[(2,0,1)]),(26,[(2,0,1)]),(26,[(0,0,1),(2,3,4)]),(34,[(0,2,3)]),(14,[(1,1,2)]),(17,[(2,2,3)]),(35,[(3,0,3)]),(14,[(3,2,3)]),(5,[(1,0,3)]),(7,[(3,1,2)]),(20,[(2,0,1),(1,0,2)]),(5,[(1,2,3)]),(17,[]),(16,[(2,2,3)]),(35,[(0,1,2),(1,3,4)]),(5,[(3,2,3)]),(5,[(1,1,2)]),(17,[(1,0,1)]),(5,[(1,1,2),(3,0,4)]),(24,[(3,1,2)]),(18,[(1,0,1)]),(30,[]),(5,[(1,1,2),(1,1,3)]),(5,[(1,1,3),(1,1,2)]),(5,[(3,1,2)]),(16,[(2,0,1)]),(17,[(3,0,1)]),(31,[]),(18,[(3,0,1)]),(5,[(1,1,3)]),(5,[(3,1,3)]),(26,[(1,0,2),(0,1,4)]),(20,[(1,0,2),(0,1,4)]),(24,[(0,2,3)]),(16,[(1,0,1)]),(18,[(0,1,2),(1,0,4)]),(35,[(0,1,2)]),(15,[]),(24,[(3,0,1)]),(5,[(2,0,3),(1,1,2)]),(20,[(0,0,3)]),(5,[(2,0,1)]),(21,[(2,2,3)]),(1,[(1,2,3)]),(5,[(2,0,1),(1,1,2)]),(16,[(1,0,1),(0,3,4)]),(5,[(1,1,2),(0,0,4)]),(24,[(0,1,2)]),(1,[(1,2,3),(1,0,2)]),(1,[(1,0,2),(1,2,3)]),(1,[(3,2,3)]),(20,[(1,0,3)]),(14,[(1,0,1),(1,0,2)]),(20,[(1,0,2)]),(24,[(1,0,1)]),(7,[(1,1,2),(1,0,3)]),(5,[(1,0,3),(1,1,2)]),(30,[(1,0,1)]),(5,[(1,0,1)]),(20,[(3,2,3)]),(26,[(3,2,3)]),(26,[(1,0,3)]),(20,[(3,0,3)]),(3,[(1,2,3)]),(3,[(1,2,3),(1,0,2)]),(3,[(3,2,3)]),(4,[(1,3,4),(0,0,5)]),(3,[(1,0,2)]),(4,[(1,3,4)]),(26,[(2,0,3),(1,2,4)]),(20,[(2,0,3),(1,2,4)]),(3,[(2,0,2)]),(4,[(2,3,4)]),(20,[(2,0,3)]),(26,[(2,0,3)]),(14,[(1,1,2),(3,0,4)]),(14,[(1,0,2),(1,1,4)]),(27,[(2,2,3)]),(14,[(1,1,2),(0,3,4)]),(35,[(1,1,2)]),(13,[(3,0,1)]),(8,[(1,1,2)]),(18,[(1,0,1),(0,3,4)]),(30,[(0,2,3)]),(3,[(1,0,2),(1,2,3)]),(4,[(3,3,4)]),(35,[]),(14,[(1,0,1)]),(10,[(1,1,2),(1,0,3)]),(20,[(2,0,2)]),(20,[(1,2,3)]),(23,[(3,0,1)]),(35,[(1,1,3)]),(26,[(3,0,3)]),(34,[])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[],[[],[1]],[6,7,8,9,16,17,18,19,20,21,22,23,24,26,28,32,33,34,35,36,37,40,41,42,43,44,45,48,50,52,56,58,60],[0,1,2,3,4,5,10,11,12,13,14,15,25,27,29,30,31,38,39,46,47,49,51,53,54,55,57,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t :=
  mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [64,0x80,0x100,0x200,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def n94_QM : List Nat := [1,2,4,8,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000,0x4000000000,0x8000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 205 205 2147483647 33 31 2147483648 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_d2_0 : List (List Nat) := [[w84,w87,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l2_0 : LevelN true n94_T 2 n94_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n94_cfg (LevelN_nil true n94_T 1) rfl rfl (by decide +kernel)
def n94_d2 : List (List Nat) := n94_d2_0
theorem n94_l2 : LevelN true n94_T 2 n94_d2 := n94_l2_0
def n94_x2 := toC16 n94_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len2 : 1 = n94_d2.length := by decide +kernel
def n94_d3_0 : List (List Nat) := [[w84,w87,w115,w133],[w31,w84,w145,w146],[w84,w103,w145,w146],[w84,w107,w138,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l3_0 : LevelN true n94_T 3 n94_d3_0 :=
  levelStep_fast (nl := 1) (nx := n94_x2) (hintWords 256 8 [0xcdcd3c]) n94_cfg n94_l2 n94_len2 rfl (by decide +kernel)
def n94_d3 : List (List Nat) := n94_d3_0
theorem n94_l3 : LevelN true n94_T 3 n94_d3 := n94_l3_0
def n94_x3 := toC16 n94_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len3 : 4 = n94_d3.length := by decide +kernel
def n94_d4_0 : List (List Nat) := [[w84,w104,w115,w142,w145],[w2,w84,w104,w107,w146],[w3,w84,w115,w145],[w31,w84,w115,w133,w145],[w84,w103,w115,w133,w145],[w84,w104,w145,w146],[w31,w84,w107,w133,w146],[w84,w104,w107,w145,w146],[w80,w83,w93,w107,w146],[w27,w80,w84,w145,w146],[w30,w80,w84,w145,w146],[w80,w83,w93,w145,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_0 : LevelN true n94_T 4 n94_d4_0 :=
  levelStep_fast (nl := 4) (nx := n94_x3) (hintWords 256 8 [0x2a35393837362435,0xcf2acecd353b383a,0x3f3d3ecf3724ce3d,0x3d3d3d42ced042]) n94_cfg n94_l3 n94_len3 rfl (by decide +kernel)
def n94_d4_1 : List (List Nat) := [[w32,w80,w93,w145,w146],[w80,w84,w107,w137,w146],[w51,w80,w93,w145,w148],[w30,w57,w80,w145,w148],[w3,w51,w71,w115,w145],[w51,w71,w104,w145,w146],[w57,w71,w103,w145,w146],[w49,w80,w93,w145,w148],[w30,w60,w80,w145,w148],[w30,w67,w80,w123,w148],[w48,w71,w115,w118,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_1 : LevelN true n94_T 4 n94_d4_1 :=
  levelStep_fast (nl := 4) (nx := n94_x3) (hintWords 256 8 [0xcf]) n94_cfg n94_l3 n94_len3 rfl (by decide +kernel)
def n94_d4 : List (List Nat) := (n94_d4_0 ++ n94_d4_1)
theorem n94_l4 : LevelN true n94_T 4 n94_d4 := (LevelN_append n94_l4_0 n94_l4_1)
def n94_x4 := toC16 n94_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len4 : 23 = n94_d4.length := by decide +kernel
def n94_d5_0 : List (List Nat) := [[w89,w99,w107,w124,w133],[w84,w89,w99,w107,w124,w133],[w84,w104,w107,w115,w133,w142],[w2,w84,w104,w107,w115,w133],[w3,w84,w107,w115,w133],[w84,w104,w115,w133,w145],[w84,w104,w107,w133,w146],[w84,w107,w128,w130,w133],[w80,w84,w93,w115,w142,w145],[w2,w80,w84,w93,w107,w146],[w80,w83,w93,w107,w115,w133],[w32,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_0 : LevelN true n94_T 5 n94_d5_0 :=
  levelStep_fast (nl := 23) (nx := n94_x4) (hintWords 256 8 [0x22002c3226262626,0xce182222002924cd,0x22182a2a2234,0x242424cf24332922,0x3a24cd3b24d03a24,0x3ad1cf243a3a3a39,0x4133402424d22439,0x4141423724ce24d3,0x2424d224d43f4124,0x262629322c451843,0xce2924cd262d262c,0xd5]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5_1 : List (List Nat) := [[w80,w84,w93,w107,w145,w146],[w30,w80,w84,w115,w133,w145],[w80,w83,w93,w115,w133,w145],[w32,w80,w93,w115,w133,w145],[w80,w84,w93,w145,w146],[w27,w80,w84,w107,w133,w146],[w51,w80,w93,w107,w124,w133],[w57,w80,w93,w107,w145,w148],[w51,w80,w93,w124,w133,w145],[w30,w57,w80,w124,w133,w145],[w57,w80,w93,w124,w145,w148],[w57,w80,w93,w145,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_1 : LevelN true n94_T 5 n94_d5_1 :=
  levelStep_fast (nl := 23) (nx := n94_x4) (hintWords 256 8 [0xd73ad647d5ed24d4,0x4bd24b3d4b26d9d8,0xd83d262426ee243d,0x26d7474c262424d9,0x264cdcdbd6da4147,0x244c26db26472624,0xdc47f3]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5_2 : List (List Nat) := [[w6,w57,w80,w93,w107,w148],[w51,w80,w93,w115,w139,w145],[w30,w57,w80,w115,w139,w145],[w3,w57,w71,w115,w145],[w51,w71,w104,w115,w133,w145],[w57,w71,w103,w115,w133,w145],[w57,w71,w104,w145,w146],[w51,w71,w80,w93,w145,w146],[w39,w57,w80,w93,w145,w146],[w30,w57,w71,w80,w145,w146],[w3,w51,w80,w93,w115,w145],[w51,w80,w93,w104,w145,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_2 : LevelN true n94_T 5 n94_d5_2 :=
  levelStep_fast (nl := 23) (nx := n94_x4) (hintWords 256 8 [0x353935353a3adcdb,0x3a3a3acf383a3a2a,0xd1dedd3535dd3a4a,0x3d3d3dd2243ddf2a,0x243d244c3dde3e3d,0xdbd9103f3d3edf24,0xdddcd73dd93dde0b,0xde]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5_3 : List (List Nat) := [[w57,w80,w93,w103,w145,w146],[w57,w80,w82,w93,w145,w146],[w26,w51,w80,w93,w145,w146],[w26,w57,w80,w92,w145,w146],[w67,w80,w93,w107,w123,w146],[w30,w67,w80,w124,w145,w146],[w30,w67,w80,w115,w145,w148],[w67,w80,w93,w123,w145,w146],[w8,w67,w80,w93,w145,w146],[w16,w67,w80,w93,w145,w148],[w49,w80,w93,w107,w124,w133],[w60,w80,w93,w107,w145,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_3 : LevelN true n94_T 5 n94_d5_3 :=
  levelStep_fast (nl := 23) (nx := n94_x4) (hintWords 256 8 [0x263d3ddc3ddf]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5_4 : List (List Nat) := [[w49,w80,w93,w124,w133,w145],[w30,w60,w80,w124,w133,w145],[w60,w80,w93,w124,w145,w148],[w60,w80,w93,w145,w148],[w6,w60,w80,w93,w107,w148],[w47,w80,w93,w107,w124,w133],[w67,w80,w93,w107,w123,w148],[w47,w80,w93,w124,w133,w145],[w64,w80,w93,w124,w145,w148],[w30,w67,w80,w124,w145,w148],[w30,w67,w80,w123,w124,w133],[w66,w80,w93,w124,w145,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_4 : LevelN true n94_T 5 n94_d5_4 :=
  levelStep_fast (nl := 23) (nx := n94_x4) (hintWords 256 8 [0x26472624264ce1e0,0x26e147f8244c26e0,0x24e29191e2e1]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5_5 : List (List Nat) := [[w67,w80,w93,w123,w145,w148],[w8,w67,w80,w93,w145,w148],[w67,w71,w115,w118,w145],[w3,w64,w71,w115,w145],[w3,w16,w67,w71,w115,w145],[w67,w71,w103,w115,w145,w146],[w16,w67,w71,w104,w145,w146],[w39,w67,w128,w130,w133,w145],[w30,w67,w71,w115,w126,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_5 : LevelN true n94_T 5 n94_d5_5 :=
  levelStep_fast (nl := 23) (nx := n94_x4) (hintWords 256 8 [0x3939909026e2f926,0x90029090e3390202,0x9b39989802960290,0x983a393a98989898,0x2adf3a4a022a9898,0xa53d]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5 : List (List Nat) := ((n94_d5_0 ++ (n94_d5_1 ++ n94_d5_2)) ++ (n94_d5_3 ++ (n94_d5_4 ++ n94_d5_5)))
theorem n94_l5 : LevelN true n94_T 5 n94_d5 := (LevelN_append (LevelN_append n94_l5_0 (LevelN_append n94_l5_1 n94_l5_2)) (LevelN_append n94_l5_3 (LevelN_append n94_l5_4 n94_l5_5)))
def n94_x5 := toC16 n94_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len5 : 69 = n94_d5.length := by decide +kernel
def n94_d6_0 : List (List Nat) := [[w71,w89,w99,w107,w115,w133],[w75,w89,w99,w107,w115,w133],[w80,w84,w99,w107,w115,w133],[w57,w80,w99,w107,w124,w133],[w84,w89,w99,w107,w115,w133],[w80,w84,w93,w107,w108,w115,w133],[w57,w80,w93,w107,w108,w124,w133],[w84,w104,w107,w115,w133],[w80,w84,w107,w115,w130,w133],[w80,w84,w107,w115,w133,w143],[w80,w84,w93,w107,w112,w115,w133],[w19,w80,w84,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_0 : LevelN true n94_T 6 n94_d6_0 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 256 8 [0x72510070000000d,0x10102525cd182525,0x182627260b252625,0x72810070000000d,0x29292925cd182828,0x182627260b282628,0xd000000,0x28002800002a000d,0xd2a2929281c0000,0x18262726260d220d,0x2c2d2c2c2ccd2c2c,0xd26262f262e,0x18ce100710100700,0x26260b29292925cd,0x2a000d0000000b,0x250d0d2a26002800,0x2a0018262726260d,0xd2a0700,0x1818332727333400,0x24d0cf2429292216,0x2a00,0x180000,0x27242733273300d1,0x18d31824242733d2,0x182c44280d0d2418,0xd000d002c28d4,0x29292929281c2818,0x18260d2244260d2a,0x281944280d0d260d,0x28000d000d002824,0x240d2a2424470d46,0xd270d22470d24,0x1822220022000d00,0x274427]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_1 : List (List Nat) := [[w80,w84,w93,w107,w115,w133,w142],[w2,w80,w84,w93,w107,w115,w133],[w80,w84,w93,w107,w115,w131,w133],[w80,w84,w93,w107,w115,w133,w145],[w80,w84,w93,w115,w133,w145],[w4,w80,w84,w93,w115,w133],[w80,w84,w93,w107,w133,w146],[w5,w80,w84,w93,w107,w133],[w57,w80,w93,w107,w124,w131,w133],[w57,w80,w93,w107,w124,w132,w133],[w23,w57,w80,w93,w107,w124,w133],[w57,w80,w93,w107,w124,w133,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_1 : LevelN true n94_T 6 n94_d6_1 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0x91aa000683400cf,0x604422000880029,0x12044001109dacd0,0x44441209c1a22,0xcc1a221391db0d7,0x125a4491d1244cd9,0x47c4824120904c3a,0x3549426120207426,0x90484713371b624,0x9048dd12099b447,0xcc542a150a86624,0x1344e4d201344e24,0x1004e24120904e40,0x908e44270984810,0x13c824f130904824,0x904923121049ed3,0x91ac24208984826,0x9048de239304c24,0x9048dd123648e26,0x605224120603024,0x14086500c0903047,0x9048181210ca018,0x9048240c91c8618,0xb49007168b09024,0xb044df160b4582c,0x700cc5a22]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_2 : List (List Nat) := [[w57,w80,w93,w124,w133,w145],[w4,w57,w80,w93,w124,w133],[w57,w80,w93,w107,w124,w133,w148],[w57,w80,w93,w107,w133,w148],[w6,w57,w80,w93,w107,w124,w133],[w6,w57,w80,w93,w107,w133],[w57,w80,w93,w107,w115,w139,w145],[w57,w80,w93,w115,w139,w145],[w3,w57,w71,w107,w115,w133],[w57,w71,w104,w115,w133,w145],[w57,w71,w104,w107,w133,w146],[w57,w71,w107,w128,w130,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_2 : LevelN true n94_T 6 n94_d6_2 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0x989826238984826,0x3888f27123844c24,0xcc48241239048e3,0x988e53121484833,0x39448e326090484c,0x3809826238984826,0x395ca2412091c824,0x984826123944c24,0x3800e24120904c47,0x1304c47130904c07,0x11e5824730984826,0x1c4824720904ce7,0xa85422110000007,0x3444400000004418,0x884422030000000,0x904824740906622,0xe8743a690907424,0x3a4743a1d128743a,0xe84824120907424,0x3a9d0241d0e87439,0x100482475890723a,0x1048241698908233,0x904841121308241,0x1547e41121048242,0xb0304312091d624,0xb0582c160b1a825,0x15c4c2d190b08a2d,0x130b44c2c]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_3 : List (List Nat) := [[w51,w71,w80,w93,w107,w115,w133],[w39,w57,w80,w93,w107,w115,w133],[w57,w71,w80,w93,w107,w145,w146],[w51,w71,w80,w93,w115,w133,w145],[w39,w57,w80,w93,w115,w133,w145],[w30,w57,w71,w80,w115,w133,w145],[w57,w71,w80,w93,w145,w146],[w57,w72,w80,w93,w107,w133],[w3,w57,w80,w93,w115,w145],[w51,w80,w93,w104,w115,w133,w145],[w57,w80,w93,w103,w115,w133,w145],[w57,w80,w93,w104,w145,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_3 : LevelN true n94_T 6 n94_d6_3 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0x36000590837db010,0x168b65b2d169b208,0x1548e5c1215416e0,0x3a416e608385b810,0xe9da071237074ec,0x904c3d7739dc4da,0x904c24080907add,0x12c9826760988e26,0x3b4b65b120f47a4b,0x2c4824720984824,0x907a4b7592c7a0b,0x11c4cee238904d33,0x908e18120603024,0x648e24120604824,0xe4743a120904824,0xe8743a1d0e80e35,0x3a0923a778e8943a,0x3a9e0ef05ba4743a,0xf47a3d1ebc40e3a,0xf5e03e1e8f47a3d,0xf47a3d7592c7a62,0xf8b63e788f4963d,0x1e9887a0b]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_4 : List (List Nat) := [[w57,w80,w82,w93,w115,w133,w145],[w26,w51,w80,w93,w115,w133,w145],[w26,w57,w80,w92,w115,w133,w145],[w26,w57,w80,w93,w145,w146],[w57,w80,w93,w107,w140,w146],[w57,w76,w80,w93,w145,w146],[w57,w80,w93,w107,w137,w146],[w27,w57,w80,w93,w145,w146],[w51,w80,w93,w145,w146],[w57,w79,w80,w93,w145,w146],[w30,w57,w80,w93,w145,w146],[w60,w80,w93,w107,w124,w131,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_4 : LevelN true n94_T 6 n94_d6_4 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0x12c963d7a3cde43a,0x16ccc3d1e890963d,0x12c164b3392e6e66,0x13096f33312c964b,0x12cccf4258f47a4b,0x130b45a2d168b467,0x174485a1e8f4aa24,0xf4b43d08168b43e,0x1a8b45a2d168b45a,0x12c965a2d968985a,0x2cb4692d174b447,0x13c9e4f2793caa24,0x1b4b44f2793caa6d,0x12c7a1027968b45d,0x12c483d1e92c7a4b,0x2c966d25974cc4b,0x12cd4662592c964b,0x4020100812caa6d,0x1a8206a080402010,0x3b0ba5d3516c1610,0x174b65b2ece1e6f0,0x16cb65d0582c160b,0x2cba0b0582c165d,0xf4203d2e96cba5b,0x1a8d410080402010,0x12c96242d96c9810,0xe4b469120f87c47,0x1a47a5b2d8f67224,0xf4963d2592c7a24,0x12cba662592c483d,0x12c964b2582c966d,0x19896ee3692cd466,0x120586d2596ccc66,0x1c5a2c]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_5 : List (List Nat) := [[w62,w80,w93,w107,w124,w133],[w67,w80,w93,w107,w124,w145,w146],[w16,w67,w80,w93,w107,w124,w133],[w67,w80,w93,w107,w115,w145,w148],[w67,w80,w93,w107,w115,w123,w133],[w8,w67,w80,w93,w107,w115,w133],[w30,w67,w80,w115,w124,w133,w145],[w67,w80,w93,w124,w145,w146],[w16,w67,w80,w93,w124,w133,w145],[w67,w80,w93,w115,w124,w145,w148],[w67,w80,w93,w115,w145,w148],[w67,w80,w93,w115,w123,w133,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_5 : LevelN true n94_T 6 n94_d6_5 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0x3d43e5a19804f62c,0x1dc001008b0521f,0x1dea01008180007,0x205ec80710040006,0x2107a10130f402f7,0x20e7611130990a26,0x8221108be5f0f6,0x7c2201131f83e1f,0x8228413211c6fa,0x2144c26133904c26,0x99ee839e0450826,0x12874070384422fa,0x101df001]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_6 : List (List Nat) := [[w8,w67,w80,w93,w115,w133,w145],[w65,w80,w93,w107,w124,w133],[w6,w67,w80,w93,w107,w124,w146],[w6,w67,w80,w93,w107,w115,w148],[w60,w80,w99,w107,w124,w133],[w60,w80,w93,w107,w109,w124,w133],[w60,w80,w93,w107,w124,w132,w133],[w23,w60,w80,w93,w107,w124,w133],[w60,w80,w93,w107,w124,w133,w145],[w60,w80,w93,w124,w133,w145],[w4,w60,w80,w93,w124,w133],[w60,w80,w93,w107,w124,w133,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_6 : LevelN true n94_T 6 n94_d6_6 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0xb058f903808744a,0x448243d8b0582c,0xb19a2c163940226,0x2344c29160a4582c,0xb4582c169204c26,0xcc5a2216089f62c,0x1304c47130904cfc,0x11e86247e8984826,0x90482480091fefe,0x11d1a24470906633,0x91fe4c120909826,0x101]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_7 : List (List Nat) := [[w60,w80,w93,w107,w133,w148],[w6,w60,w80,w93,w107,w124,w133],[w6,w60,w80,w93,w107,w133],[w63,w80,w93,w107,w124,w133],[w64,w80,w93,w107,w124,w133],[w67,w80,w93,w107,w124,w145,w148],[w67,w80,w93,w107,w123,w124,w133],[w8,w67,w80,w93,w107,w124,w133],[w64,w80,w93,w124,w133,w145],[w30,w67,w80,w124,w133,w145],[w67,w80,w93,w124,w145,w148],[w67,w80,w93,w123,w124,w133,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_7 : LevelN true n94_T 6 n94_d6_7 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0x3f09826238984826,0x4060224120920024,0x984826124045224,0xa45824120904c47,0x6042c160046601,0xa4581f8187df88f,0x98022c14c0c3e01,0x40201008044d04,0x3f8020400a3d1f05,0x2060c01008040280,0x401fe2600a280307,0x45090842c150826,0x44230a84c19074b,0x7e0f4c3f0983e1f,0x21211]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_8 : List (List Nat) := [[w8,w67,w80,w93,w124,w133,w145],[w66,w80,w93,w107,w124,w133,w148],[w66,w80,w93,w107,w124,w133],[w6,w67,w80,w93,w107,w124,w148],[w64,w80,w93,w115,w139,w145],[w30,w67,w80,w115,w139,w145],[w16,w67,w80,w93,w115,w139,w145],[w11,w67,w71,w115,w133,w145],[w67,w71,w107,w115,w118,w133],[w3,w67,w71,w115,w145],[w64,w71,w104,w115,w133,w145],[w67,w71,w103,w115,w133,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_8 : LevelN true n94_T 6 n94_d6_8 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0xa4490a0f8444c7e,0xa4582c160b05908,0x984c26808044824,0x23c4c01008040201,0x500e7008100201,0x98fc817b8040201,0x2412090483e80e11,0x24120904a2400603,0xe47239482407290,0x2507290482412095,0x83018060303e87,0x8540c010301802,0x818020142c041f,0x128043a0100c0402,0x2612090480093002,0x24004904842c0490,0x129309901261302a,0x129d03a4c2407490,0x261310c1d268943a,0x241309048261344a,0x26072984c2613090,0xe8723a008061a98,0x402010080c0201,0x4311e030180c7203,0x40240478e40201,0x4020100a71d401,0xc0201008040201,0xc542a0180c0690,0x143a761c01]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_9 : List (List Nat) := [[w67,w71,w104,w115,w145,w146],[w16,w67,w71,w104,w115,w133,w145],[w67,w71,w128,w130,w133,w145],[w39,w67,w80,w115,w130,w133,w145],[w30,w67,w71,w115,w128,w133,w145],[w67,w71,w80,w115,w129,w133,w145],[w39,w67,w80,w93,w115,w145,w146],[w30,w67,w71,w80,w115,w145,w146],[w16,w67,w71,w80,w93,w145,w146],[w80,w85,w93,w107,w115,w133],[w67,w80,w93,w115,w118,w145],[w3,w64,w80,w93,w115,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_9 : LevelN true n94_T 6 n94_d6_9 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0xe47aeb1c8f42211,0x453c111f8e50a39,0x27e1c394f0442211,0x43c72901fa413c90,0x240744a0f87c0402,0x1fd4b0f8687c0403,0x209047f3fa94fea2,0x1fd047f3f9fd4c26,0x440ca1f44440fe7f,0x40b610ab00e2203,0x3d9dc9e7681c3ef9,0x3e8205b7c8404cf7,0x340c06120021e0b,0x804391c8904847,0x8050b448097439,0xd3639012580490,0x2ed30031d0e47403,0xd310c]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6_10 : List (List Nat) := [[w3,w16,w67,w80,w93,w115,w145],[w67,w80,w93,w103,w115,w145,w146],[w16,w67,w80,w93,w104,w145,w146],[w64,w80,w82,w93,w115,w133],[w67,w80,w82,w93,w115,w145,w146],[w26,w67,w80,w92,w115,w145,w146],[w16,w26,w67,w80,w93,w145,w146],[w30,w67,w80,w93,w115,w126,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_10 : LevelN true n94_T 6 n94_d6_10 :=
  levelStep_fast (nl := 69) (nx := n94_x5) (hintWords 512 7 [0x439e30d1d1280407,0xe87403878f40e90,0x30006c0018040239,0xe472f2608e48003,0x1110192de891]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6 : List (List Nat) := (((n94_d6_0 ++ n94_d6_1) ++ (n94_d6_2 ++ (n94_d6_3 ++ n94_d6_4))) ++ ((n94_d6_5 ++ (n94_d6_6 ++ n94_d6_7)) ++ (n94_d6_8 ++ (n94_d6_9 ++ n94_d6_10))))
theorem n94_l6 : LevelN true n94_T 6 n94_d6 := (LevelN_append (LevelN_append (LevelN_append n94_l6_0 n94_l6_1) (LevelN_append n94_l6_2 (LevelN_append n94_l6_3 n94_l6_4))) (LevelN_append (LevelN_append n94_l6_5 (LevelN_append n94_l6_6 n94_l6_7)) (LevelN_append n94_l6_8 (LevelN_append n94_l6_9 n94_l6_10))))
def n94_x6 := toC16 n94_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len6 : 128 = n94_d6.length := by decide +kernel
def n94_d7_0 : List (List Nat) := [[w41,w89,w93,w107,w115,w133],[w80,w89,w93,w99,w107,w115,w133],[w80,w89,w99,w107,w115,w133],[w57,w71,w80,w99,w107,w115,w133],[w89,w99,w107,w115,w133],[w57,w75,w80,w99,w107,w115,w133],[w57,w71,w80,w93,w107,w108,w115,w133],[w57,w80,w84,w93,w107,w115,w133],[w80,w84,w93,w107,w115,w133],[w57,w80,w93,w107,w115,w124,w133],[w57,w80,w93,w107,w124,w133],[w57,w80,w93,w107,w115,w133,w139]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_0 : LevelN true n94_T 7 n94_d7_0 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0,13,6,0,0x10000000000,0x1c0000000000000,0x34440d11034440d,0x1c2007068881a22,0x404607058400e10,0x48180802c3010,0x668340000,0x341a00,0x1c000d06800000d,0x5000140005000,0x1a00000a00028,0x581a00000000000,0x1c0000000700000,0x344a0d128344a0d,0x2c0c06068941a25,0x601627,0xd0000000ce,0x2000000000e00,0x600000000400000,0x58000000,0xcf00000000b,0,16,0x401a100681c0000,0x34160d058a44a0d,0x2c20070801c2007,0x401618080404e07,0x19e28000003018,0x19a00000000000,0x1a1c000340000,0xa00e281581c0000,0x402028143403028,0x58a04c28,0x5000000a8000d,0x981a22068345428,0x3400d10c0986026,0x2000080000e00,0x1c000b0002c0018,0x34320d08034200d,0x1c20070682c1a0b,0x401607058400e10,0x160b0802c1610,0x33c5000,0x340000003380000,0x1c0000000343800,0x34030281401c502b,0xa04c28080405028,0xa8000d00000000b,0x345428000a00000,0x98602613034440d,0x1c100803801a418,0x3454001500020d3,0xa78000000,0x33c1a00000880016,0x1a400188340000,0x4c00100600033,0x340000000000024,0xa8000d000000000,0x26000600000,0x200e00000000000,0x882c180b0400e08,0x904c26120180c18,0x984c0d0c0341a2a,0x369e00110604c26,0x3501a0000088000d,0x8822000001a0d,0x8aaa00111100022,0x584556000880016,0x678344400,0x58201819b61ae33,0x3644806100604416,0x34440d1388848da,0x3462226a8344427,0xcc1a31113581a22,0xcdbadc1206066db,0x38030df1309048de,0x6030180c0603024,0x885822289443051,0xb44400068001a2c,0xcc1a00068005a22,0x200e080386066e1,0x604c24110884c26,0xb05824130984824,0x3405a2c0b0b05950,0xcc58d3160c45a2c,0x905826161444020,0x885822160b45822,0xb0442c168b0442c,0x885a22168885822,0xb4442d110b4582d,0x395c824718cdc433,0x3a5d0e712091cc33,0x988e261209848ea,0x88442400098004c,0x442200034000d,0x91d82475834000d,0x904808038200e24,0x404810740904c10,0x884424]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_1 : List (List Nat) := [[w57,w71,w104,w107,w115,w133],[w57,w71,w80,w107,w115,w130,w133],[w57,w71,w80,w107,w115,w133,w143],[w57,w71,w80,w93,w107,w115,w131,w133],[w57,w71,w80,w93,w107,w115,w133,w145],[w57,w71,w80,w93,w115,w133,w145],[w4,w57,w71,w80,w93,w115,w133],[w57,w71,w80,w93,w107,w133,w146],[w5,w57,w71,w80,w93,w107,w133],[w3,w57,w80,w93,w107,w115,w133],[w57,w80,w93,w104,w115,w133,w145],[w57,w80,w93,w104,w107,w133,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_1 : LevelN true n94_T 7 n94_d7_1 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0xd40b0000000,0,0,0x1500000000000006,0x604433110cc4400,0x8848220c0604416,0xa80024,0x18000000000,0x8c6600768000000,0x8c66ee118904633,0x903018778604824,0x341a0d06b54500d,0x341a5606834380d,0x345010080a05028,0xb050f00c0b06028,0xa03000068001a00,0x981a22180981a2a,0x35ac28068981a18,0x341a1c068341a0d,0xa04828140a01a0d,0xa048280c8c0500d,0x904800068001a00,0x888e0d120901a2a,0x8820e12401db60d,0x880022119601008,0x200ef10001db80d,0x8816eb083900e08,0x88602411bc81008,0x3cc660d1108c8e00,0x40483a6e8904c3a,0x1304c47130904c24,0xe892497a0984826,0x9048e513090203a,0x91d824120902010,0x3d410081202c4824,0x904c3a24bb8923a,0x908e26bb0904824,0x91ee24133d88e24,0x900e33038cc4824,0x1004833150a8542a,0x900e24203784826,0x1349826238c04823,0x3984c2408100804d,0x904824058404824,0x8c804d119348024,0x904847180904824,0x105be24131044824,0x11c4c24130901624,0x16882412793c9826,0x90482412168ba5d,0x2c4824740984824,0x90824f7793c820b,0x1548e2413090485c,0x3dc48f3238984824,0x400c240c0904824,0x902024083e04818,0x10c4818238604818,0x90202421b804818,0x1404818238604818,0x178be5f2f10c8650,0x60a043120904824,0x11c4824300908650,0x24120904861,0x340000000000000,0x1c1008038341a0d,0x80883022,0x340006000000000,0x341a000000000ed,0x60c43319be4c433,0xe8743a1d0e8743a,0x3e8743a1d128743a,0xe8743a1d3b8923a,0xe874391d0407449,0xe9f2621d0e81624,0x3f0c4391d02074fb,0x1048241199007239,0x1888241209048241,0x104824120bbc9e41,0x90825d20968824f,0x104c44105904c441,0x6086552abf0c455]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_2 : List (List Nat) := [[w57,w80,w93,w107,w115,w133,w136],[w1,w35,w57,w93,w107,w115,w133],[w26,w57,w80,w93,w115,w133,w145],[w26,w57,w80,w93,w107,w133,w146],[w57,w80,w93,w107,w115,w133,w140],[w57,w76,w80,w93,w115,w133,w145],[w57,w76,w80,w93,w107,w133,w146],[w57,w77,w93,w107,w115,w133],[w28,w57,w80,w107,w115,w133],[w57,w80,w93,w107,w115,w133,w137],[w27,w57,w80,w93,w115,w133,w145],[w27,w57,w80,w93,w107,w133,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_2 : LevelN true n94_T 7 n94_d7_2 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0x380d068341a0d,0x88440d06834000d,0x341a0d000880022,0x200e24120001a00,0x944a10120901007,0x110341a24,0x44183198c1a0d,0xa00022000000000,0x11c8e47030000000,0x90923a249247447,0x124204932124743a,0x5f49208248909224,0x124ca49249249249,0x124743a24bf89249,0x19092ff12124c849,0x104664d120920024,0x1048224279049e4f,0x13c484f2d13cba4f,0x13c9e0b2799c9e24,0x104824f2613c9e4f,0x19c9e242793caa4f,0x60a02412400485c,0x1c98070381c0e07,0x8c48070001c0007,0x20002211088743a,0x34440d110a05000,0x1c00070381c4807,0x90d2071d0002e24,0x902069080904901,0x1c0e3a038e80e07,0x1c0e080381c0e07,0x12492070401c2e07,0x900e10038400e47,0x46240b81c4807,0x1c2010810902000,0x168b45a209688207,0x168ba5a26168b45a,0x168b4412091c9e4f,0x16816242d16a0224,0x16882551202cb469,0x168b50212168825a,0x341a0d06834205e,0x341a0d068341a0d,0x701a0d068341a0d,0x341a0d068341a0d,0x40442a04020540d,0x344822120882022,0x341a0d068341a2a,0xa81a0d068341a0d,0xa82e08150205408,0x40206b080401030,16,0x341a0d000000000,0x341a0d068341a0d,0x1a0d,0,6,0,0x20d808360000000,0x4010233605c106c,0x341a1008040d610,0x1a0d0e0341a0d,0xa0500d11834000d,0x341a0d000880022,0x1b40e0d068341a0d,0x5cda070381c0e07,0x66066d0c81c0e07,0x341a19080642019,0xe874491d124923a,0x409210249249224,0x1242e4912124da49,0x1249265249249249,0x4092492488c2e49,0x1040e4d08042086d,0x908241279049e4f,0x1b49e4f2d13c9e4f,0x1b49e0b1213c9f03,0x13c9e4f2793c164f,0x1689e4f2793caa6d,0x40a05a2d410da5a]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_3 : List (List Nat) := [[w57,w80,w93,w107,w128,w130,w133],[w68,w80,w93,w107,w115,w133],[w50,w80,w93,w107,w115,w133],[w69,w80,w93,w107,w115,w133],[w51,w80,w93,w107,w115,w133],[w4,w57,w80,w93,w115,w145],[w57,w80,w93,w107,w145,w146],[w51,w80,w93,w115,w133,w145],[w57,w79,w80,w93,w115,w133,w145],[w30,w57,w80,w93,w115,w133,w145],[w57,w80,w93,w145,w146],[w28,w46,w80,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_3 : LevelN true n94_T 7 n94_d7_3 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0xb0582c160b0582c,0xb0582c780b4582d,0xb05a2c160b4582c,0xb0ae0b168c8582c,0xb4162c160b02c2d,0x180c00030000c0b,0x180c06030180c06,0x180c06000000006,0x2c06030180c06,0xc00030180006,0x180c00030002006,0xa04428110000c00,0x885022140885022,0x404810080402028,0x403010081b8660b,0x402010080402024,0x200e080401c2010,0x4020000381c1006,0x1c9048241202010,0x4020100801c1008,0x20100737120dc48,0x1bc9010080402007,0x200e080801cde48,0x20d0070b8200e17,0x1c0e07080402010,0x1c0e070381c0e07,0x1c0e070001c0e07,0xcc66070381c0e06,0x400e070381c6633,0x8c6623198402010,0x4020100381c0e07,0x1c0e30198c06610,0x200e070401c0e07,0x4020100801c0e07,0x402010080402010,0x400e080b8200e10,0x402e170b8200c08,0x164e0597881c0e10,0x402010038201007,0x200e59059641610,0x2c2010080400e08,0x1c1010039c01670,0x2c0e170401c2e08,0x402010058402008,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0e07038400e07,0x1c0e070381c2e07,0x1c0e070381c0e07,0x1c0e07038200e07,0x406633198cc2e07,0x5c10080b8402010,0x201017080402010,0x40b417040202e17,0x40205a08040b410,0x1a8b4102d040205a,0x16cd45a08168d45a,0x3cc1610081a8d45a,0x174b7022d154b855,0x16cb65dc2168ba5b,0x608b45505954165d,0x176085a2e96cba5b,0x170165c05974b65b,0x174b60b2d174ba5b,0x16c165d2e96c165a,0x40201008174b65a,0x201008080402010,0x4020100805c2e17,0x3e9e8170805c2010,0x2c201008042fcfe,0x5c10080b82c160b,0x2c160b080402010,0x402017040202e0b,0x402010084141610,0x5c2e17040202017,0x40203a080e82e0b,0x402008040402010,0x1249224040202e17,0x904810080402047,0x42fe241d0e87407,0xe810081d0904810,0x5c4810084184810,0xe874491d124923a,0x409210249249224,0x1242e4912124da49,0x1249265249249249,0x124204924bd82e49,0x1b4200824924926d,0x2c2017268402107,0x2c16100582c200b,0x1a8d40b0802c1610,0x3f1ee0b0582e0a10,0x2f0e5d2ec1b0100,0x41cba5dc302c160b,0x2cba0b0582c160b,0xc06030180c5d,0x34380d0e0340c00,0x701a1c068701a1c,0x180c06030000006,0x180c06000000006,0xc00030000c06,0x200006000180006,0x201008040201008,0x201008040106e]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_4 : List (List Nat) := [[w46,w80,w93,w107,w128,w130,w133],[w60,w80,w93,w107,w115,w124,w133],[w67,w80,w93,w107,w115,w124,w131,w133],[w67,w80,w93,w107,w124,w131,w133],[w22,w67,w80,w93,w107,w124,w133],[w67,w80,w93,w107,w115,w124,w132,w133],[w23,w67,w80,w93,w107,w115,w124,w133],[w67,w80,w93,w107,w115,w124,w133,w145],[w67,w80,w93,w115,w124,w133,w145],[w4,w67,w80,w93,w115,w124,w133],[w67,w80,w93,w107,w124,w133,w146],[w5,w67,w80,w93,w107,w124,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_4 : LevelN true n94_T 7 n94_d7_4 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0xa45229148a45229,0xa452293b1185246,0xa48c29149185229,0xa4f00b231dc5229,0x603018148a4a246,0x6058180b0605818,0xb0440628860a218,0x88000d000345822,0x34000d000b4442d,0x1c20070c0ce1033,0x984822110984c10,0x3844826130904818,0x1e818200c0200e79,0x1c3e01038043a0c,0x458798401c0201,0x44001148040309,0x10f401008040201,0x43a01020040201,0x7c020100804021f,0x43e010081c020c,0x45201009f00211,0x10020100804022c,0x43e01008040801,0x4027d0c0440226,0x6010103cb883e01,0x43e1d061e81820,0x1c3e01060040e1f,0x43e0104040fae3,0x803008039f9c81f,0x7c021f0e830f40c,0x4283e01038040e01,0x46190b008043011,0x3944c2687004030d,0x98747e130984c26,0x98107e250e89410,0xc027f009fc027e,0x110404c78440601,0x43d0605018140882,0x462011130440201,0x4440201130442211,0x82211898462402,0x7c2315008062811,0x1c3e070f87c3e1f,0x99cc26130443e1f,0x1c4c40430984c26,0x2210e6843138804e,0x21c04890121d1087,0x224048943a290e8a,0x82211088450e87,0x1041626208082211,0xa458298b098588b,0x105801160044026,0x462011850b4082d,0x822010f8043e11,0x4220c088300517,0xa4522c0c0440411,0xb40801160b0022c,0x443e010087c082d,0x10c2018218443011,0x201044228c]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_5 : List (List Nat) := [[w67,w80,w93,w107,w115,w124,w133,w148],[w67,w80,w93,w107,w115,w133,w148],[w6,w67,w80,w93,w107,w115,w124,w133],[w6,w67,w80,w93,w107,w115,w133],[w60,w80,w93,w107,w124,w133],[w67,w80,w93,w107,w124,w132,w133],[w23,w67,w80,w93,w107,w124,w133],[w67,w80,w93,w107,w124,w133,w145],[w67,w80,w93,w124,w133,w145],[w4,w67,w80,w93,w124,w133],[w67,w80,w93,w107,w124,w133,w148],[w6,w67,w80,w93,w107,w124,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_5 : LevelN true n94_T 7 n94_d7_5 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0x44840184589916e7,0x3a04c26014602211,0xc00130004c26,0xc0203008191606,0x44c230c0280c0a04,0x4402070081c2211,0x302318088442211,0x2304c8c748082201,0x180c0008c602317,0x1408010180c0200,0x280e010081c0405,0x4600411008301811,0x444c26750984c11,0xb05811088982211,0x4645a2c0b0b05999,0xcc591a160c45a2c,0x905826161444020,0x885822160b45822,0xb0442c168b0442c,0x885a22168885822,0xb4442d110b4582d,0x47a3a248e0ce3633,0x48a4320120923e33,0x490022c3cc6c4923,0x40220008a40201,0x10f40100804020c,0x740204008041801,0x40201008043e01,0x4f801088043e1f,0x40201160045201,0x40204008100201,0x47022013e0043e01,0x4020400804027d,0x4021f0f8043e01,0x64a01161fa3a1f,0x40201100045201,0x40201060040201,0x10080100810f401,0x740204008041801,0x422010087c021f,0x464c01008043e11,0x40211940040327,0x11048202004fe7f,0x44fc7e131fa3c26,0x40329130442211,0x4080148004fc7e,0x1fc027f009fc027f,0x135401008042201,0x2080882022080882,0x465404008050604,0x65811088465611,0x7c3e1f088465a01,0x21d0e884421c3e1f,0x7c3e1f0fa1d148a,0x21d1088438443e11,0x21a3e2643a291487,0x44221108a190c26,0x21d108743a1d0e87,0x2290e8843a210e88,0x4514874521d1487,0x9a4320130442211,0xa4582997cb8588b,0x10580116004408b,0x465611930b4082d,0x4422010f8043e11,0xb26011088442330,0x4582c008b05229,0x4021f020b45a04,0x4884c1198044221f,0x4c0221108a304d23,0x2211]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_6 : List (List Nat) := [[w67,w80,w93,w107,w115,w139,w145],[w67,w80,w93,w115,w139,w145],[w11,w67,w71,w107,w115,w133],[w3,w67,w71,w107,w115,w133],[w67,w71,w104,w115,w133,w145],[w67,w71,w104,w107,w115,w133,w146],[w67,w71,w107,w115,w128,w130,w133],[w67,w71,w107,w128,w130,w133],[w67,w71,w107,w115,w128,w133,w143],[w67,w71,w80,w115,w130,w133,w145],[w7,w67,w71,w93,w107,w115,w133],[w62,w71,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_6 : LevelN true n94_T 7 n94_d7_6 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0x4fceb0f804021f,0x40201008040201,0x100801008100201,0x43e010f8040201,0x40e11008042201,0x1c020c08c300201,0x10027f3f8040201,0x984cec130110482,0x98221108844fc26,0x240027e3f0040331,0x4fe013f8040801,0x40211009fc027f,0x110404410136401,0x40283022080882,0x442313088466404,0x442333008044c11,0x300c00038440201,0x30180c060300006,0x30180c15030180c,0x60180c00000002a,0x180600030180c,0xc00030000c0c,0x180018030000c18,0x30180c060300c00,0x30180c06030180c,0x2503e1f0f87c180c,0x6128940f87e681f,0x300406010012818,0xa81802060301802,0x4d4040c150081802,0x1008180c,0x180006060001806,0x180006768000c00,0x301802000180497,0x30180c06030180c,0x30040c06030040c,0x7c22020f87c3e1f,0x82202088466c11,0xe8224a008082211,0xe87403018e80211,0x128047e250e894ee,0x12802019b8e8043a,0x4422014c845207e,0x42211008442201,0x2400201008042202,0x24004039a2413203,0xe6c11480093203,0x93203008067003,0x47211010467211,0x44221f500467401,0x60001820bbc3041,0x440c3f030000c00,0x440211008442209,0x3022090c02412a1,0xc183f060001203,0x43e1108ce422a1,0x8041801044021f,0x1e9447a148601402,0xa45829780605829,0x303a1d3d1e8ec18,0x1e820103d030f47a,0x28c3ea30f874f47a,0x3146260e87cf41f,0x290302652030180c,0x98f403028000a03,0x288f429148b04c1d,0xb0522c148a4f42c,0x1e8582c161e85829,0xb03a29160a43a2c,0x1e8187a060a45829,0x303a7a3d1e8f47a,0x1e8582c3d1e8187a,0x4ed46a40e8b45a1d,0xb05a2c3d291461f,0x745a1d161e8587a,0x1e8f4190c9e8f42d,0x7c04023d1e8f47a,0x30181d53844227a,0xa03089e94e1d,0x850465060300605,0x99048213098ca82,0x410482410140aa6,0x4f10482412090410,0x14067f414ec4c7f,0x6f504825200c0a99,0x4f94882520980804,0x14047a3d07d1482,0x4182a150080a0d,0x84c263d1e80000,0x3cf47a3d1e8f402,0x9822113d044f426,0x40008008000211,0x40201030000200,0x40201008040203,0x42010008061218,0x400040082c0226,0x40001000040201,0x4080d020340201,51]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_7 : List (List Nat) := [[w67,w74,w80,w93,w107,w115,w133],[w64,w71,w80,w93,w107,w115,w133],[w39,w67,w80,w93,w107,w115,w133],[w67,w71,w80,w93,w107,w115,w145,w146],[w16,w67,w71,w80,w93,w107,w115,w133],[w64,w71,w80,w93,w115,w133,w145],[w39,w67,w80,w93,w115,w133,w145],[w30,w67,w71,w80,w115,w133,w145],[w67,w71,w80,w93,w115,w145,w146],[w16,w67,w71,w80,w93,w115,w133,w145],[w65,w71,w80,w93,w107,w115,w133],[w67,w72,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_7 : LevelN true n94_T 7 n94_d7_7 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0x43018008000c01,0xc0204008040201,0x300201008040201,0x44c0103804020c,0x21f008040202,0x40200008001001,0xc0201008600000,0x600201008040201,0x23c0210080040325,0x40200020051e01,0x40200008000201,0x23c0204068101a01,0x180c01008000001,0x40601008040201,0x41001008040204,0x8030e008400201,0x4027e790040e01,0x2a802040084402a9,0x40b611008102204,0x4214a12d96c22f3,0x28506ab08a84170c,0x4382001000183e1f,0x20020d020000201,0x41001560421610,0x984c01080047408,0x40601008040226,0x40200100ca44c01,0x23c020198a3c0201,0x10020100804020b,0x51e01130040337,0x4088f020980201,0xe8020147a3c4c01,0x40208250040210,0x40801018040201,0x44040100c540210,0x402010381c0201,0x4403bc00804fcf5,0x1022049e0040201,0xc021108cfc0204,0x113201020040201,0x40201022080882,0x402010080500f6,0x4c9020100806550f,0x204033d008040201,0x51481a00040201,0x4022100d044b610,0x984c267b8984c5b,0x2793cae570984c85,0x402211880982210,0x44233f2d96c2210,0x278160b088462626,0x4422264f2ba72ae,0x5010683130444dc0,0x7c2211a08990626,0x62a1000898fc1f,0x203e1141010fe01,0x506740b998422210,0xa10900000,0x180000000000000,0x2c1600700000000d,0x9049160c0902007,0x4824120902010,0x2a000340000,0x11c1a0d150900024,0xc0012090480d,0x430187c0603006,0xc0a05020040603,0x302210038040207,0x44220101044020c,0x2d1061108acc2202,0x2211088442211]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_8 : List (List Nat) := [[w11,w67,w80,w93,w115,w133,w145],[w67,w80,w93,w107,w115,w118,w133],[w3,w67,w80,w93,w115,w145],[w64,w80,w93,w104,w115,w133,w145],[w67,w80,w93,w103,w115,w133,w145],[w67,w80,w93,w104,w115,w145,w146],[w16,w67,w80,w93,w104,w115,w133,w145],[w67,w80,w93,w115,w119,w133,w145],[w10,w35,w67,w93,w115,w133,w145],[w26,w67,w80,w107,w115,w117,w133],[w67,w80,w82,w93,w115,w133,w145],[w26,w64,w80,w93,w115,w133,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_8 : LevelN true n94_T 7 n94_d7_8 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0xe9204a04129203a,0x1408010180c0210,0x24004900180c0801,0x52002482412039,0x24172391c8e47201,0x140603482426890,0x60301f438e47205,0x80c02010000400,0x404029aa240406,0x1404020200c0203,0x50c041f008080207,0x80402010300402,0x894021d0080403,0x1404890100c0602,0x92090a18092002,0xe932020180c0e90,0x1280a051d0e80603,0xe8e44a1d129f23a,0x24120722500c0744,0x24006900280e6c90,0xc060301a400690,0xc0a05480152003,0xea8a03018e40a03,0xc74391d0e80603,0xc060300cdc0801,0xc0639018400201,0xe88620180c168f,0x1007239018040203,0x2f1f64a0180c7403,0xc0338020040603,0x100603018040601,0xd2005018040203,0xc06900100c0690,0x2f68c030180c0e07,0xf4b69e2d8400687,0xe4e4391c8f5f839,0x2793c9e9cab93c62,0x278729e082795c9e,0x24016904f96cb746,0x51c729e48189209e,0x240744a0f87c0402,0x2e741f012400603,0x40fe3a321928f45,0x1f8c8083f928744a,0x4060100804fe7f,0x140803020140a03,0x82264008055a7f,0x1fc020132008227f,0x152090482403e88,0xe520900880c0605,0x2410490008057cbe,0x44727e1c8e47282,0x91289062243e87,0x301889448643289,0x311289449b00603,0xc748902a251289,0x520063a5fbf49403,0x40601018040603,0xc068201a080601,0x2080682018100201,0xc06030380c0403,0x228063941d240604,0x4023a009240203,0x42001320040601,0x20020100a3c028f,0x124c849e40040201,0x1900a04008040201,0x1351e64008051e05,1]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_9 : List (List Nat) := [[w26,w67,w80,w92,w115,w133,w145],[w26,w67,w80,w93,w115,w145,w146],[w16,w26,w67,w80,w93,w115,w133,w145],[w67,w80,w93,w115,w125,w133,w145],[w67,w80,w93,w107,w115,w133,w149],[w67,w80,w93,w107,w115,w140,w146],[w67,w76,w80,w93,w115,w145,w146],[w67,w80,w93,w115,w120,w133,w145],[w67,w80,w93,w107,w115,w133,w147],[w67,w80,w93,w107,w115,w137,w146],[w14,w67,w80,w93,w107,w115,w133],[w27,w67,w80,w93,w115,w145,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_9 : LevelN true n94_T 7 n94_d7_9 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0x1fc027f018040201,0x4029c7f8040201,0x152005480140201,0x16d5c0143a769401,0x2b93c9e08ab8205b,0x724b65b610415c64,0x400c84b05ab8ceae,0x2b8ce6442990c84b,0x30a9464572b93c9e,0x7d1289a5990ceae,0x124ca013f9fc021f,0x40214b0fa240a90,0xc940301840063a,0x402030880c0608,0x110482018040601,0x402001008140603,0xc0611018080603,0x1a4d2030380c0201,0xc0c03018000600,0xc02030080c2206,0xc22030280c0604,0xc2203088040601,0x1a4d2692d404d25a,0x7402014f2794211,0x1cb69f59044b61d,0x442211080442007,0x16c20100081c2007,0x40b50208168b610,0x44b65b3484164b2,0x4020100820d5cae,0x441611348456411,0x1c0e1161ac964a1,0x100810020e82010,0x2b4080402020084a,0x100804018040601,0x402004028100801,0x100464020080804,0x643204038100201,0x100c04020000800,0xc020300ac40806,0x114204020100204,0x116a04448040801,0x1b4321927c0c324f,0x1562b14824162a1,0x1cb683591b4b605,0x2251289082242007,0x2251210028356289,0x4000044a240c06,0x100a05010040603,0x1d1201040051289,0x640405448080804,0x225128944a255819,0x2793cae0816cb6ae,0x415c105716cb611,0x12c16ae36ab964c2,0x4164b20812e0810,0x22512b2592b9426d,0xe07]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7_10 : List (List Nat) := [[w67,w80,w93,w128,w130,w133,w145],[w67,w79,w93,w115,w128,w133,w145],[w30,w67,w80,w93,w115,w128,w133,w145],[w67,w80,w93,w115,w126,w133,w145],[w0,w7,w67,w80,w93,w107,w115,w133],[w67,w80,w93,w115,w121,w133,w145],[w10,w37,w67,w93,w115,w133,w145],[w67,w80,w93,w115,w127,w133,w145],[w67,w79,w80,w93,w115,w145,w146],[w67,w80,w93,w115,w122,w133,w145],[w30,w67,w80,w93,w115,w145,w146],[w16,w67,w80,w93,w145,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_10 : LevelN true n94_T 7 n94_d7_10 :=
  levelStep_fast (nl := 128) (nx := n94_x6) (hintWords 512 7 [0x208fe7f52a958cc6,0x1fe767f3fa881682,0x1fc0282009fcfe7f,0x1fcfe043f810fe82,0x422823fa08fe82,0x40204a0187d1004,0x40067f0180c0603,0x20904030180c0603,0xc2010008040604,0x440603088040211,0x4f4ca490200c0605,0x402004a60140882,0xc940301840063a,0xc0203df00c0608,0xc06040180c0601,0x40203045300605,0x1c06020800c2010,0x808030780c0603,0xe8201001008f411,0x20084a020102004,0x40601320100804,0x100801020112003,0x400a01020200804,0x80e04010400810,0x402010220c0804,0x42203008100201,0x26402905f0040201,0x40210080040201,0xe8201000a802010,0x20064a0180c2003,0x40201018440603,0xc08824100c0203,0xc2010008040a03,0x406030880c0403,0x40b610018440601,0x2c8201083040205b,0x2b8225b2d9a420b2,0x27c20100804106ae,0x7282239089a4229f,0x1a53c5b2da782010,0x2c9641161ac96411,0x100810020e82010,0x2b4080402020084a,0x100804018040601,0x402004028100801,0x100464020080804,0x16d5c04578100201,0x16c229e4f2b8205b,0x2c98410570415c5b,0x41c204b05ab8daae,0x500da10592c8204b,0x16d845b610415cae,0x2c91289592c8daae,0x40b6102d84020b2,0x4020100802c2010,0x2c820b2080402010,0x4164b25916c2210,0x16c205b0816c205b,0x41645b2d96d645b,0x51e820b2d840b610,0x2d645b2dacb974b,0x2c8b65b5902c160b,0x16c16b20582c160b,0x2c8b6b2]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7 : List (List Nat) := (((n94_d7_0 ++ n94_d7_1) ++ (n94_d7_2 ++ (n94_d7_3 ++ n94_d7_4))) ++ ((n94_d7_5 ++ (n94_d7_6 ++ n94_d7_7)) ++ (n94_d7_8 ++ (n94_d7_9 ++ n94_d7_10))))
theorem n94_l7 : LevelN true n94_T 7 n94_d7 := (LevelN_append (LevelN_append (LevelN_append n94_l7_0 n94_l7_1) (LevelN_append n94_l7_2 (LevelN_append n94_l7_3 n94_l7_4))) (LevelN_append (LevelN_append n94_l7_5 (LevelN_append n94_l7_6 n94_l7_7)) (LevelN_append n94_l7_8 (LevelN_append n94_l7_9 n94_l7_10))))
def n94_x7 := toC16 n94_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len7 : 132 = n94_d7.length := by decide +kernel
def n94_d8_0 : List (List Nat) := [[w57,w80,w93,w107,w115,w133],[w67,w80,w99,w107,w115,w133],[w41,w67,w93,w107,w115,w133],[w57,w80,w89,w93,w107,w115,w133],[w57,w80,w99,w107,w115,w133],[w41,w57,w80,w93,w107,w115,w133],[w41,w57,w93,w107,w115,w133],[w57,w80,w93,w107,w108,w115,w133],[w44,w57,w80,w93,w107,w115,w133],[w57,w71,w80,w93,w107,w115,w133],[w57,w80,w93,w104,w107,w115,w133],[w26,w57,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_0 : LevelN true n94_T 8 n94_d8_0 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x16000002c0000,0x1c000b06800160d,0x2c000b058400e00,0x1c000d000581600,0x3000080002e00,0x5c1a070002c000b,0x34160d0c834200d,0x1c2e070b81c1a0b,0x2c20170581c1617,0x8400000582c200b,0x1a14000001600,0x38000e000280d,0x70000b0e000380b,0x1c000d000743800,0x3a000e8003a00,0x501a0700074001d,0x34280d0a034280d,0x1c20070801c1a14,0x2c20100f01c1610,0x13000001610,0xe0006800180b,0x30000c00030000c,0x34000d000001800,0x401600038000e00,0x44000b0002c2000,0x301a0c068301a07,0x400e0d06034180d,0x2c0e0b0801c2007,0x110802c2010,0x3340000000000000,0x3380000000000000,0xcf,0x6000000000,0x5500000000000000,0x68000000,0x10000000007,0x3000000002000,0x2c00000002c0000,0x188000000,0x700000000d,0x2000000002e00,0x2c0000000600000,0x1c0000058000000,0x344a0d128344a0d,0x1c2007068941a25,0x404607058400e10,0x30180802c3010,0x160068b3c1600,0xe00a882c1a0b,0x16000582c2007,0xe0006801a40b,0x2c0018000400010,0x34200d038001600,0x2c1a0b068641a10,0x400e10038400e0d,0x2c16100802c0e0b,0x2c1610,0xb0000000,0x700000000d,0x2000000002e00,0x2c0000000600000,0x58000000,0xcd000000000,0,0x600000000000000,0x2c00000000000,0x1c0000000340000,0x80000000,0x18000000010,0x1600000001600,0x34440d110340e00,0x1c1a22068881a22,0x1c1610038400e10,0x60200b0c040200b,0x34001605b340024,0x2000080000e00,0xb0002c0018,0x1c000b06800160d,0x2c000b058400e00,0x401a100681c1600,0x34160d05834320d,0x2c20070801c2007,0x40160b080401607,0x700000160b,0x1c1a00038340007,0x1c0e000001c0000,0x10070381c0e07,0x1a006981c0007,0xe070001c0007,0x20000005c0e00,0x1c000b0002c0010,0x341a07038340e0d,0x401a10068342e07,0xd05834160d,0x5c0e070381c0e00,0x1c0e070385c0e07,0x5c0e070385c0e07,0x1c0e070b81c0e07,0x402010058402017,0x70381c0e07,0x340e070801c0000,0x10038341a0d,0x1c0e170381c0e00,0x1c20070381c2007,0xe00000400e07,0x340007068000e00,0x7038000007,0x1c0e000801c0e07,0x1a001982c0e00,0x4000100001c0007,0x340e00198006600,0xcc1a10068401a07,0x1c0e0703834660d,0x1c0e100381c2007,0x402010058402007,0x1aa166a0580000,0x161102c2c00,0x3401a000b0000154,0xcc00d3000c41a00,0x900026001444018,0x880000000341a0d,0x1c66171105c6607,0x89aed60b0582022,0x2c440b080583016,0x16240b089b024,0xd06b641a00,0x886000110006022,0x44000b08abc00,0x34462200058455f,0x89b40d1108c1a22,0xc444db068881a31,0x374481819b70660d,0x3804c241237c66de,0x91c218,0,0,0,0xc00,0x3641a00,0,0,0x341a0d000340000,0x341a0d068341a0d,0x38001a0d,0x10000000017,0x1600000003000,0x8c6600003880000,0x8c66e3118cc4633,0x603018720603023,0x1a0d068340000,0xb0341a00,0x341a0d0b8341a0d,0x341a19068341a07,0x35ca0d06834200d,0x1a000002c1a0d,0x34000d068001a00,0x341a0d00034000d,0x341a0d00034001c,0x440d000000000,0x880022000880022,0x341a23068004400,0x641a0d068341a0d,0x36d40d068341a0d,0x39c6024180cc6033,0x61d019120906033,0x4819]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_1 : List (List Nat) := [[w57,w76,w80,w93,w107,w115,w133],[w57,w80,w93,w107,w111,w115,w133],[w18,w57,w80,w93,w107,w115,w133],[w27,w57,w80,w93,w107,w115,w133],[w57,w80,w93,w107,w115,w128,w133],[w10,w57,w80,w93,w107,w115,w133],[w57,w80,w93,w107,w115,w133,w141],[w1,w57,w80,w93,w107,w115,w133],[w57,w80,w93,w107,w115,w131,w133],[w12,w57,w80,w93,w107,w115,w133],[w57,w80,w93,w107,w115,w133,w145],[w57,w80,w93,w115,w133,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_1 : LevelN true n94_T 8 n94_d8_1 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x1c00000381c0000,0x1c0000038000007,0xe070001c0e00,0xd0070381c0007,0x1c2e070381c0007,0xc00e0d038340e07,0x1600e07038000000,0x1c0e070801c0e07,0xc0440b0381c0ee9,0x1c0000118004400,0x880022000000e07,0x1c0e00110004400,0x885022140880e07,0x1c0e07038a04428,0x400e0703ba80e07,0x242c041d669,0,0,0,0x30000000,0,7,0,0xe080401c0000,0x5c00031,0x942025768001a00,0x5c0030128c04a10,0x200e08038200e00,0x20000408c0e17,0x2c0000000400000,0x400000358000000,0x1008040d610,0x1c00000b8202017,0x201a220b8200e07,0x2000000008c440d,0x402e17040402e17,0x5c2e081185c2e08,0x400000080000023,0x2022000405000,0x10080401c0007,0x4400110400010,0x1c0000000000e07,0x880022000880022,0xa04407040200e00,0x1c5022140885022,0x1c2e08038200e08,0x40206b080401023,0x341a0d068001a10,0x34000d06834000d,0x341a0d0688c1a00,0x34320d068340e0d,0x3b81a0d068401a0d,0x341a0d058341a0d,0x341a0d068341a0d,0x341a0d068341a0d,0x341a0d06834380d,0x1c0e0d068341a23,0xa02028118a00e07,0x341a0d0688c5023,0x341a0d0681c1a0d,0x1c0e07068341a0d,0x1c0e077781c0e07,0x3219083c03210,0,0,0x30000000,0x5780000000000020,0,0x80000000,0,0x604a23128404a00,0x62000c0404af1,0x644a0d000000000,0x2010080403225,0x5c0000000000007,0x20231182c2023,0x60200b0c0400018,0x2c00000002c0018,0x89e4180c0600000,0x881a220b0882010,0x5c200711060440d,0x38cc2e22,0x9016220c0901622,0x6000000c0000018,0x3022000605000,0x3018080400010,0x880016110900018,0x880022000883000,0x882000000000010,0xa04428110004400,0x885022140885022,0x404810080402028,0x2c30100802c660b,0x903010,0,0,6,0,0x15f,0,0x1600,0x944625118940000,0x904a0b128604a18,0x6200,0x8c48231188c460d,0xe001208c460b,0x604817000000000,0x200012060300b,0x2c0018000000000,0x2c440b058000000,0x58440b058880000,0x886222068881a22,0x1c66171105c6607,0x6016220582c2022,0x2c0000000000010,0x16280002c0000,0x606600058001622,0x88480005800160b,0x44e6000880016,0x880022000880022,0x88160000000000b,0xa04428110a04428,0xcc1633140885022,0x9016330582c4818,0x1c480b0c02c1624,0x400e100801c2010,0x1c0e07080400e10,0x5c2017040201007,0x8db810038400ef3,0x400e080401c4630,0x10160b8402010,0x2c460b0005c2e08,0x402007040200e23,0x201a081885c2010,0xc01630058342e17,0x5c1007038400e07,0x1c2e080385c2e08,0x4020070381c100b,0x20161708040200b,0x1c0e170402c2e17,0x1c00070381de807,0x340e07038400e00,0x1c0e070801c1a07,0x400e070385c0e07,0x1c0e070801c0e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0xcc0e070381c2007,0x1c0e07038cc6633,0xcc4633080402010,0x4020070381c0e23,0x1c6033180cc2010,0x1c20070381c0e07,0x4020070381c2007,0x40200708040200b,0x1c2010038402007,0x1c2e070801c2010,0x1c1008040400e17,0xe100801c2010,0x5c00070b8201617,0x8c60236ebd42e10,0x1c2e080b821d407,0x8c1610080402173,0x2000080b05c460b,0x5c116e038002e17,0x4020107781c2e08,0xc42e30058c01610,0x1c1a170b8201a08,0x5c10100385c1010,0x3d816070382c0e07,0x4020170b8202e08,0x402010083dc1610,0x5c2e080b8202017,0x2c16100381c0e10,0x40160b0802c1610,0x2c200b05840160b,0x5c16100582c200b,0x5adcee36f3e02017,0x2c160b0802c1610,0x2c217e0b85df20b,0x5f4160b0582c200b,0x2c160b083e82e17,0x5c200b0582c20fb,0xf60582c2017]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_2 : List (List Nat) := [[w4,w57,w80,w93,w107,w115,w133],[w4,w57,w80,w93,w115,w133],[w57,w80,w93,w107,w133,w146],[w5,w57,w80,w93,w107,w133],[w46,w80,w93,w104,w107,w115,w133],[w46,w80,w93,w107,w111,w115,w133],[w27,w46,w80,w93,w107,w115,w133],[w46,w80,w93,w107,w115,w128,w133],[w46,w80,w93,w107,w115,w131,w133],[w12,w46,w80,w93,w107,w115,w133],[w34,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w124,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_2 : LevelN true n94_T 8 n94_d8_2 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x1c0e070381c0007,0xe000381c0e00,0x1c1a070381c4607,0x1c0e07038c00e0d,0x400e070382c0e07,0x1c0e070385c0e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0e680381c0e07,0x1c6633198cc0e07,0x1c0e230388c0e07,0xcc4633080cc4610,0xc00e300381c0e23,0xcc2033180400e07,0x2c0e07038c06630,0x1c0e070581c0e07,0x40e20703bd81607,0x1c0e0b05840160b,0x1c46071181c0e07,0x2c0e0b038c00e30,0x1c16230382dec0b,0x2c0e0b1801c160b,0x1c16070582c160b,0x8c16231808dbe0b,0x2c460b1182c460b,0xc01630058c01630,0x2c160b0582c160b,0x2c160b0582c160b,0x2c160b0582c160b,0x2c160b0582c160b,0x1add76c74391c00b,0x2c160b0582ee86b,0x3c0d66bb782c160b,0x2c160b0582c160b,0x2df60b7b82c160b,0x2c160b0582c160b,0x4016100802c160b,0x4030100c040200b,0x402010080642019,0x4016180802c160b,0x64200b0c8401618,0x2c201008040200b,0x6430e10582c200b,0x60161808040b018,0x2c321008160300b,0x2c1610058641619,0x180c0000018200b,0x180006030180c06,0x180c06030180c00,0x180c06000000006,0x180c200e0180c06,0xc06030000c00,0x180006000180006,0x700c1c030000c00,0x34380d0e034380d,0xd006068701a1c,0x400c06000200c06,0x180c000c0180c00,0x18007203018000b,0x1c8dc4837120dc48,0x6030180c1b8dc48,0x180c06030000006,0x180c06030180c06,0xc06030000c00,0x180c06030180000,0x181006030000c00,0x180c06000180006,0xc00030000c00,0x18ac06040201008,0x700c0600018001b,0x1cc2073081cdf806,0x200c08031bce66f,0x201008040201008,0x180c0008018106e,0x18000b030180010,0x40201003000e806,0x701a1c0e0181a10,0x340c1c0e0340c1c,0x70381c069b83806,0x34321c0e034d01c,0x1d4381c06840381c,0x70381c05870380d,0x70381c06834381c,0x70380d06834381c,0x701a0d37070381c,0x1b85c07040200e1c,0x70dc2e370b8202e,0x70101c0e0701a1c,0x34380d0e034380d,0x1d410070401c1007,0x64201908020d007,0x180c06000000c06,0x180c06030180c06,0x3c80c06030000000,0x4006030180c06,0xc00030180006,0x180006030400c06,0xc00030180c00,0x3f43073371cc2073,0x180056030602073,0x1cc32730e0180c00,0x1a00c10080402019,0x1b81006030000c00,0x600c10371b81610,0x2c0c18080602006,0x200c00058180c00,0x201008040201008,0x5c1008040201008,0x2010087a0201008,0x20106e379b8f208,0x202010080401008,0x181008040181051,0x2010083702cdc0b,0x1581010080402008,0x2c3808040203808,0x202008041bc166f,0x201008040201008,0x401008058201008,0x2c1010080402008,0x401008058201008,0x18206803bcc2010,0x40d007080400c07,0x400e10080700e1c,0x40d007040201010,0x401010081a00e10,0x1c2008080202008,0x200e070381c1008,0x1209048240401010,0x402010038201007,0x200e6e241b89010,0x1202010080400e08,0x201010039bc906f,0x1c2008038401008,0x2010080401068,0x34000d000000000,0x401600038000e00,0x44000b0002c2000,0x30000700034000c,0x1800060001800,0x301a0c0681c000c,0x34180d06034180d,0x2c20070801c2007,0x44200b080401607,0x743a0c061e8f40c,0x80301f0c0803e0c,0x60401810061aed6,0x2dfc000c0804020,0x800c20000600c20,0x3018110c0982220,0x30f40c3d030180c,0x1e8f40c061e8f40c,0x1e81a0c001e8180c,0x74187a061e81800,0x303a1d060303a0c,0x343a0c060743a0c,0x303a0c06874000c,0x7c3f007f87c3e1d,0x7c11020387e0218,0x7e0b04088220607,0x44220c060302306,0x442211840620e26,0x44230c85c2a1211]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_3 : List (List Nat) := [[w67,w80,w93,w107,w124,w133],[w38,w67,w80,w93,w107,w133],[w67,w80,w93,w107,w115,w133,w139],[w67,w71,w104,w107,w115,w133],[w67,w71,w80,w107,w115,w130,w133],[w67,w71,w80,w107,w115,w133,w143],[w67,w71,w80,w93,w107,w115,w131,w133],[w22,w67,w71,w80,w93,w107,w115,w133],[w67,w71,w80,w93,w107,w115,w133,w145],[w67,w71,w80,w93,w115,w133,w145],[w4,w67,w71,w80,w93,w115,w133],[w67,w71,w80,w93,w107,w115,w133,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_3 : LevelN true n94_T 8 n94_d8_3 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x743a0c061e8f40c,0x434401f100803e0c,0x804011100804020,0x1e8180c060301811,0x30f40c3d030f40c,0x74181d061e8187a,0x303a0c0e8303a0c,0x440230f0fc383e1d,0x452261108c483f11,0x4016100802c2011,0x30160c3d02cf40c,0x40200b06074161d,0x302210058402010,0x303a1d06030f47a,0x401610080402010,0x1e8180c060301811,0x30f40c3d030f40c,0x74181d06074181d,0x30200b0f82c2011,0x303a1d06030f47a,0x99b0260f898401f,0x442211088804c26,0x440011030440011,0x1e8180c060301806,0x30f40c3d030f40c,0x30187a06030f40c,0x30007a06830007a,0x74181d06074181d,0x303a0c06074180c,0x343a00060343a0c,0x45422111307d241f,0x442211088462c11,0x202207088202207,0x442011088442211,0x30181108840230a,0x18260009818000c,0xc00000000000,0x800c00033640006,0x49260c030000c00,0x4c260c0f8303e0c,0x4418110604c300c,0x302400060001e0c,0x18008b8302400,0x7c1e1f004601812,0x441e1f8c83c220f,0x70380d088623411,0x34381c0e834421d,0x701a1c068701a1c,0x34ec1c06871b40d,0x701a1d068341a1d,0x74180d06834380d,0x303a1d0e8303a0c,0x743a1d058403a1d,0x1e83a0c0e8303a0c,0x46cf47a06078f40c,0x34187a3d074191c,0xf40d068481a00,0x7cf41d06684f40c,0x341a1f0e8783e1e,0x783f1e0f2903a1d,0x604ca40603018a4,0x37461d0e8343aa4,0x34381d06874380d,0x701a1c068701a1c,0x35501c06871b60d,0x341a0d068701a1c,0x74181d060341a0d,0x303a1d060743a0c,0x743a110e8303a1d,0x78f40c3d074181d,0x30f41d06474f40c,0x34187a0e830227a,0xf40d068481a00,0x4422110f07c3c1f,0x341a830e8442211,0x742211088443a1d,0x3018830e8343a0d,0x40e0800820020c,0x48002003cb700210,0x40220008180201,0x40201008040601,0x40200100c01fe01,0x41001008300201,0x2480258008041001,0x4020f020041601,0x3002010083c0201,0x41e7a008040201,0x300204020780201,0x103c1d008100201,0x40201008043e01,0x52401088043e1f,0x200201000040c01,0x4100100c840201,0x4f401008041801,0x740801008300201,0x40201060100201,0x20021100898021f,0x6002100081c1001,0x40203008040218,0x60218008040201,0x2c0226008402001,0x402010083c0801,0x7802010083c020f,0x7c0201008103c04,0x1c1001040043e01,0x7c02010f8042001,0x4032200800fcdd,0xc0201008800206,0x41001008440201,0x4020f008041001,0x42010008062104,0x2c220100c542201,0x41001008300201,0x100323008041001,0x4220100804020f,0x44020f0f0040201,0x40201060040201,0x4028300810f401,0x1022040f03c0204,0x40801008300204,0x4402010f8043e1d,0x49002010087c2201,0x42325008043011,0x443411040442001,0x1fc02080082c2210,0x98088241010027f,0x44227e130984cde,0x1f80201930982211,0x265320456ab4027e,0x62305088442001,0x44020b080442211,0x4422018b0442211,0x2002110082c2211,0x2b53290938041001,0x1fc0299022b40319,0x44fe013f84403a2,0x40211009fc2201,0x20c091e410135801,0x208220408a080882,0x465004008050604,0x44c11088465211,0x7c3e1f088465401,0x443e1103a1c3e1f,0x2211011438450e07,0x7d148a41a1d0e1f,0x7c221f0f87c3e87,0x6822680881d0e11,0x21c2287058440e11,0x21d148a43a1d1088,0x450c2613099be26,0x21d5eaf438442211,0x418221108a1d40a0,0x2c1611088450f12,0x442287088442287,0x2bd0e0f57a810e11,0x450e0f4421d4087,0x220228708a210e88,0x21d1483438791487,0x44228a08a1c228a,0x403411130402211,0x99c026130441611,0x180006958980026,0x44120958ac44026,0x41c4c110828564b2,0x442211058402211,0x4284c11060440211,0x24160b088302201,0x99561104ac634b1,0x1e84c00008442211,0x994283000302201,0x744c0d020442283,0x4a42324068310604,0x44021f0087c2211,0x602211088443011]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_4 : List (List Nat) := [[w5,w67,w71,w80,w93,w107,w115,w133],[w11,w67,w80,w93,w107,w115,w133],[w3,w67,w80,w93,w107,w115,w133],[w67,w80,w93,w104,w115,w133,w145],[w67,w80,w93,w104,w107,w115,w133,w146],[w67,w80,w93,w107,w115,w119,w133],[w67,w80,w93,w107,w115,w133,w136],[w10,w35,w67,w93,w107,w115,w133],[w1,w35,w67,w93,w107,w115,w133],[w26,w67,w80,w93,w115,w133,w145],[w26,w67,w80,w93,w107,w115,w133,w146],[w67,w80,w93,w107,w115,w125,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_4 : LevelN true n94_T 8 n94_d8_4 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x300210000180c00,0x442011084b02218,0xf4000c0041801,0x741a18020300211,0x4021f06011060d,0x6020110c044221f,0x602210088403411,0x296ab50c061c218,0x4420b75b2d8220a,0x442010088461018,0x2d430b5050442211,0x4422110c2e0220a,0x442211418616e83,0x11088602211,0xc06100181806,0xc0602c000c,0x34180c060300000,0x1c180c060341a0d,0xe0c04030100c,0x30300c060300000,0x44180c,0xc00030000c00,0x600c00030600006,0x30180c030000c00,0x301800060340117,0x300000060001800,0x30000c000300000,0x301a0d06034180d,0x7c1a0c068301a0d,0x7e5a1f0f87c3e1f,0x30180c0603e1f,0x406030180400,0x80002000081802,0x35120d01031120c,0x301002038301802,0x4b8040c0601c0408,0x208008180c,0x2251200000080400,0x3880006000180006,0xc02390180006,0x2240518060301802,0x8180206030040c,0x40201030040c,0x2241889060000402,0x35120244831120c,0x7c3e1f0f8340489,0x7c3f2f3907c3e02,0xe80418310083e02,0x1280a051d0e80603,0xe932030400c203a,0x1c8943a2538c7408,0xe603a010e89402,0x4655a99481c89403,0x26532034c80d3205,0x8060201a400690,0x2b40a030180c0603,0x140405480152099,0x2400a03018140489,0x264072d482640610,0x93203058452002,0x4c4069901cbce490,0x932030400c1003,0xc7272010e66462,0x24201f5007e6603,0x6082e40c1043009,0x1880c00030003000,0x2412098d2c41206,0x2562030600c1809,0x2c812a1028300a0c,0x2422090c0242009,0x24060c058301262,0x1203061881800,0xc3ea150cc8c4a1,0x8041801060061f,0x701a1c068601402,0x34380d068341a0d,0x64380d0e0641a1c,0x340c1c059e8000d,0x701a203d0183800,0x301a0d3d030380d,0x30187a061e8187a,0x1e8180c3d030187a,0x1e818003d0301800,0x301a0c06830f40c,0x30180d068301a0d,0x301a0d06030000d,0x783e1e0f834180d,0x1e80e7a041e80e7a,0x443c1f9a0782208,0x443019088341a0d,0x1e8327a3d1e8227a,0x2241a1c068701a7a,0x34380d0e0341a89,0x7112200e03438e5,0x340c1c00225120d,0x225127a060191200,0x30f40c3d030f40c,0x30f40c449e8187a,0x30007a06225120c,0x224188906001120c,0x35128944831120c,0x1120c448351289,0x7c3c1f06a241889,0x224221108845121e,0x2240e7a041e80e89,0x411289088451208,0x22422893d1e8f47a,0x18000c060301a0d,0x34180c060000c0c,0x30180c060301a0c,0x301800000003e0c,0x740000060301818,0x180c060001800,0x180c00030000c,0x1800060003a0c,0x180006000180006,0x3006000183000,0x30180c060180006,0x30180c06030180c,0x7c221f0f87c3e0c,0x6030110887c3f35,0x180400060300411,0x81a0c068081802,0x303e0206008180c,0x402060337402,0x301800010000400,0x30040c01030040c,0x80402060081802,0x18000600018001d,0x180006730000c00,0x301802000180420,0x8180c06030180c,0x7c3e1f0f808180c,0x8048341a0d0602,0x2092ad008090683,0x455a01081241001,0x4d0fead00a653205,0x2255a01081fd5a01,0x2b4021144ab40211,0x77601040041001,0x1240a05248049265,0x224fc6524995ce49,0x4033824a249265,0x241320556804fc65,0x4fe013f8055a99,0x4020100a24027f,0x2240bb9482b40a90,0x4e40a0508a255a05,0x4e82289568140201,0x4ec0201320451211,0x4162195887d5e11,0x2c564b10482422b1,0x4562105886562a1,0x19cf40d5880422b1,0x1e8167a06ac4027a,0x64001927ba0324f,0x2c43867030000c0d,0x20000ac41209,0x3022b10cac562a1,0x141867060356205,0x43e1108ce822ab,0x225121844844021f,0x300603038616a89,0xc06070601c3a07,0x1602007081600e07,0xc0c03059600007,0x1a00e202c018d000,0xc18030f0302207,0x3018030180c060f,0xc1803018301803,0xc1800018200600,0x300e030181c060c,0x30181d0e8303a1d,0x301a1d0600c1a03,0x1c060703874181d,0xc10030380c0607,0x1e7803038200600,0x1a420070381c060f,0x1627a03088442210,0x440658]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_5 : List (List Nat) := [[w67,w80,w93,w107,w115,w133,w140],[w67,w76,w80,w93,w115,w133,w145],[w67,w76,w80,w93,w107,w115,w133,w146],[w67,w77,w93,w107,w115,w133],[w28,w67,w80,w107,w115,w133],[w13,w67,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w120,w133],[w67,w80,w93,w107,w115,w133,w137],[w27,w67,w80,w93,w115,w133,w145],[w27,w67,w80,w93,w107,w115,w133,w146],[w61,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w128,w130,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_5 : LevelN true n94_T 8 n94_d8_5 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x1c3a070600c0607,0x3a40e070180c0e0c,0x1c2207101a00e68,0x606018000e11,0xc1803088300c11,0x26406034c80c060f,0xc180c01830060c,0x60c0180c180c,0xc06070000c1003,0x74181d060741807,0xc180c0e874181d,0xc0e0d0e830060d,0x1c22030381c0607,0xc0e030183c2207,0xd3200018382208,0x4422119f0442208,0x4420039e80c2011,0xc20010381c0e11,0xc0208008400608,0x1c10070401c0203,0x200e7e0401c10ea,0x2002010701c1007,0xc220104020020e,0x40028301ab402ad,0x42003088067803,0x440611008440611,0x40611008382201,0x40601018041e03,0x400010080c0203,0x2410490412400001,0x2080201482092082,0x382211084fc2210,0x400e07038380201,0x169d6692d0442069,0x180006039a40069,0x2c56211592c8d069,0x402269080241283,0x4422119f0442211,0x4f4d20303844020b,0x44160b0181c2201,0xc0209592c812a1,0x2c83a0c0e8300601,0x1c0207590467e11,0x442211080442001,0x34380d0e0342010,0x701a1c068341a0d,0x34401c06871d80d,0x301a0d060701a1c,0x30260c07020100c,0x381811060441810,0x301a0c0a034100d,0x201c0d06034180d,0x781c0e04038100e,0x180011083102008,0x34f400000340006,0x1e81a7a069e81a08,0x3d034f40d,0x3b40006000180000,0xc007e0180006,0x3a00040003a06,0x38001d00074001d,0x381c08070201c08,0x1881062040100f,0x180c20030400c00,0x1812058002000,0x30f40c090000000,0x38187a068401a10,0x1c1c08040201007,0x402011080000000,0x80403e10,0x180006000180000,0x180006080000c00,0xf406000180010,0x48000800048007a,0x2400000480000,0x1e81c08041e80012,0x7cf41f3d040f410,0x38100807020100e,0x4020080f8381c08,0x10380d0e0342010,0x700804068101a0d,0x34321c06870320d,0x8060202c3200,0x34380d100640c1c,0x10280d0683c081c,0x741e1d038100807,0x300800020303a10,0x101e1d07874000f,0x101a0d020100804,0x101a04060101a0d,0x34080d02034080c,0x100807038100e07,0x200807020200807,0x34080f03d000807,0x6432100c8401a0d,0x4408190cd040811,0x22512040e034380d,0x3b81a1c020101a04,0x3438893a8701a1c,0x806020011289,0x511289078100c89,0x3c3a07020100e04,0x743a0f0ea241e1d,0x300800020311289,0x5008040a0100089,0x2240889022240804,0x10180406a24080d,0x100e0d02030080d,0x1d880403a240807,0x100e040203c1e07,0x110607020398808,0x3111219a11b51208,0x2242004a08102089,0x115a05068351343,0x2b40a10020200a08,0x1022044c8153204,0x168004568141008,0x31008ad0284008ad,0x395a04088115a05,0x140a0432924ca49,0x1d4ca4932bbc9204,0x101c4944924ca89,0x140a0f02038ca04,0x224208207a0808ad,0x38080441225040f,0x100a04028100a04,0x101804020300805,0x39888908510da89,0x2c40e07038380804,0x441209588416219,0x2c432b141ac562b1,0x2c5634236ac56210,0x1b4080d588141611,0x2c160406ac40b41,0x641a1927bc0324f,0x284386d0e034380d,0x2c5627a061e818b1,0x2c80a040281164b1,0x1c080759286886d,0x2251289082242004,0x120000020b5,0x18000600018000b,0x180006058000c00,0xf40600018000b,0x4800120001c000d,0x2400090002400,0x1e81a7a069e81a07,0x400e0d3d034f40d,0x3c0e0b0801c2007,0x1188c0b0802c2010,0xb052f10c0b05229,0x701a7a06bf43029,0x3a000e1e8380d,0x1e8f4060e8180006,0xb0181d061e8f51b,0x4c3a0c3d1e8f47a,0x1e818003d00c1803,0x54f40c0e8745a0c,0x74f40d3d0141805,0x1e80a1f5187d461f,0x28c16030e80c3e05,0x60161806030180c,0xa0309874f40b,0x224000c018340a0c,0x8161d01224167a]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_6 : List (List Nat) := [[w67,w80,w93,w107,w128,w130,w133],[w29,w67,w80,w93,w107,w128,w133],[w67,w80,w93,w107,w115,w128,w133,w143],[w67,w80,w93,w115,w128,w133,w145],[w7,w67,w80,w93,w107,w115,w133],[w59,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w133,w134],[w10,w67,w80,w93,w107,w115,w131,w133],[w10,w67,w80,w93,w107,w115,w133,w145],[w10,w67,w80,w93,w115,w133,w145],[w4,w10,w67,w80,w93,w115,w133],[w67,w80,w97,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_6 : LevelN true n94_T 8 n94_d8_6 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0xb08c2c16118582c,0xa45829148b05229,0xb0582c3d0b0522c,0x74522c14874587a,0x1e8f40c148b0522c,0x30f42c3d0b4591c,0x30f47a160b0182c,0x1e8580c168b03a0c,0x305a0c16030580c,0x30582c3d030182d,0xb4181d3d0b4f42d,0x74f42c161e85a0c,0x7e8aa30f8745a2d,0xb0261d3d1e946a3,0x1e8587a060b0182d,0x1dc642d0e8b43a2c,0xc8f432060b46477,0x1e83a2d098303a0c,0x30180c0e8b43a2d,0x11864320e8b43a2d,0x1dc6477191186432,0xc8f4323b8c8ee32,0x1dc6477191e86432,0x30f432168c8f40c,0x30f47a190c81832,0xb4182d060c81832,0x305a0c190c8180c,0x1e864323d0b4182d,0x1e820c70f82c201f,0x643246230c8f432,0x1e8380d0e034f40d,0x1e8f40600018001c,0x1e8181d061e8f51d,0x3006130e830f47a,0x1e8182d16800f403,0x301a7a028300a83,0x143e02010081802,0x74061f6402c0a7a,0x643a1d080301803,0x20c3a7a4482cf489,0xc1a053d0000a03,0x264063a06030007a,0x128744a1d02c7403,0xe8164a1d128163a,0x26406080182d3210,0xe894020d264103a,0x31494030182c7402,0x26532033f80f447f,0xd32034ca642099,0xc0602018093299,0x2cfe990180c0746,0xd067f05840ff45,0x2c04ad3fa640699,0x2668e03019fc047f,0x8200b058093211,0x4404100180c200b,0xd3203058093203,0x2640608018200748,0x1804000003d400f,0x81802000080c06,0x30f40c010000400,0x3c180206d241a02,0x1c0408078200407,0x81811058082018,0x80400000000410,0x180006000180000,0x180006058000c00,0x47cf40200018040b,0x48041209008f402,0x80402090082402,0x1e81e7a000080400,0x2c04183d02cf40f,0x81e0f0783c047a,0x2c04020783c160f,0x5808300b,0x2c1a00058340000,0x401600038000e00,0x20c000b0002c2000,0x30000700034000c,0x1800060001800,0x301a0c0681c000c,0x34180d06034180d,0x2c20070801c2007,0x20c200b080401607,0x743a0c06028140c,0x60301f0c0603e0c,0x4422110c0603018,0x2206088002211,0x30180c088300c11,0x28180a060281818,0x30180a06030140c,0x30180005030180a,0x303a0c0e830000a,0x74181d06074181d,0x74180c06874180c,0x4422180f8603e0d,0x440e11088442211,0x4422080881c2208,0x282011088442218,0x301812088402200,0x4020804004020c,0x40a01008042007,0x40208008040204,0x1c0201018041e01,0x41001008000201,0x2f830010c0042401,0x43001000402001,0x43e01100040c01,0x41801008400201,0x4020c090040201,0x4020100840021d,0x2c0211008403e01,0x40208040040201,0x40a01008042007,0x200201088040204,0x41e01008200201,0x40211008440203,0x20020104004020c,0x420015f0600201,0x600200080402001,0x7c0220008180201,0x40201008040201,0x40201060040210,0x31040100a402401,0x42001080740201,0x4021f088042201,0x400201080402001,0x202211080040211,0x2c201108020021a,0x2b52011008402001,0x265329941a415a01,0x442201088442201,0x200208008440211,0x5320b4c8079c01,0x2c2090412092011,0x402210058402010,0x1f820010082c2011,0x66a9000a402201,0x420994ca653210,0x4021100a640299,0x2410490412429601,0x2080201482092082,0x4022110802c2210,0x21c3e11088400201,0x450e070887c2207,0x28140870f87c3e1f,0x7c3e87452290e87,0x1d0e110f8443e1f,0x4422870d1a02211,0x21c22114382c0e11,0x20d0eaf43abd0e11,0x44221143a8140a0,0x3d4087088442287,0x21d148a438450ea0,0x4416c964b2416c9,0x21d0e11438442211,0x28140a008a1c3e87,0x21d40875021c1ea0,0x2290e8a43a290e8a,0x88442211,0x180006000180000,0x180006058000c00,0xf40600018000b,0x74001d00074000d,0x3a000e8003a00,0x1e81a7a069e81a7a,0x40200d3d034f40d,0x3c1e0b0803c2010,0xb0802c2010]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_7 : List (List Nat) := [[w67,w73,w93,w107,w115,w133],[w15,w67,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w116,w133],[w67,w80,w93,w107,w115,w144],[w62,w80,w93,w107,w115,w133],[w58,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w133,w135],[w12,w67,w80,w93,w115,w133,w145],[w64,w80,w93,w107,w115,w133],[w4,w67,w80,w93,w115,w145],[w67,w80,w93,w107,w115,w145,w146],[w16,w67,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_7 : LevelN true n94_T 8 n94_d8_7 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x34380b0684c380d,0x701a1c068341a0d,0x34161c06870160d,0x301a0d060701a1c,0x4c300c0f830200c,0x4418110602c200c,0x501a0c068301a0c,0x34180d06034160c,0x2c2011080402010,0x44200b080403c1f,0x184006088180000,0x30240b000440006,0x1e81812000000000,0x30f40d08834220c,0x441011040440e11,0x442211000000007,0x10088302211,0xc00030000000,0xc18000180006,0x1e80c00030003006,0x2412001e80011,0x2400000480012,0x3cf400090002400,0x1e8307a0c1e81e7a,0x3c1e0f07844f411,0x442211088442211,0x81811088442211,0x7c181d0e8301802,0x60300b0c07c300b,0x8160b000601618,0x804006058000406,0x8260c010601602,0x81802066e8040c,0x8040c06008180c,0x40c01000040c,0x303a0c010080402,0x743a0c0e874181d,0x74180206808180c,0x2c3e0206074040d,0x810020387c301f,0x7c160b010219407,0x2c040c06030040b,0x820020102c300b,0x1a00e11010480400,0x1c3e073401c3e07,0x1c200b0381c0e07,0x1a00e680581c1610,0x2c80e1f0f87c3e0b,0x7c201f078400eb2,0x1d64b20383c3e0f,0x7c3c1f0807c3c10,0x2c81e0705ac80e1e,0x41640f0382d6407,0x2d640b,0xe00068001a00,0x2c10000402c0007,0x340120040001000,0x2000040000e00,0x1c000b0002c0018,0x34320d08034100d,0x1c10070682c1a0b,0x201607070200e08,0x58401610,0x1c000d000340000,0x400010058000e00,0x3e68001a0000b,0x4000170001c000d,0x3e000f8003e00,0x7c1a100685c1a07,0x5c0e0d0f8343e0d,0x3c0e0b0b81c2e07,0x400e0b0802c2017,0x1c20070801c2007,0x1c20100381c0e07,0x1c20070801c2010,0x182000038182000,0x2d96c070f87c3e1f,0x3c3e10080402007,0x400010060401e1f,0x1d6cb603800200c,0x7c3c1f080402010,0x30200d08030201e,0x2d80eb60801c1a10,0x1c0e105b01c0e10,0x216c0703ad81e0f,0x216c100381c1c10,0x402010080402010,0x382010080216c10,0x400e100381c0e07,0x4020070401c3408,0x2640e99080440e0b,0x1d5a104181c2010,0x1c10080404020ad,0x3c0e07080402207,0x1c1c1007040200f,0x200e08038200e08,0x1c2008038202007,0x1c100e038200e08,0x403e1f0f87c1c08,0x3c3e0f0f8402010,0x40201007020100e,0x201c1e0f8783e10,0x402010080401c08,0x381c08040401c10,0x1c0e07,0x380e00068001a00,0x100b0002c0e00,0x4881000040001608,0x1000038001a00,0x2c000b000600010,0x34200d040340e00,0x1c1a0b0682c1a19,0x1c1c08038200e08,0x1c161005840100b,0x7c0e1f0381c0e07,0x3101e070f81c3e07,0x1c1c0f070401e07,0x200e08038200e08,0x1c340803821ec07,0x7c3e0e0401c100e,0x38201f078403e1f,0x403e1e080381008,0x20100e07020100e,0x16c205b0816c200e,0x16d645b0816cb610,0x3dc201008040b6b2,0x2c8b6102d840205b,0x16c20105916cb65b,0x28556a19202cb610,0x2c9645b5916e7eb2,0x16d64100804021c8,0x2c9420b5082d645b,0x51164b22dac8b7c3,0x16cb6b2080402010,0x4164ab05aac16b2,0x16d645b082c9645b,0x2c8b60b03ac964b2,0x2c9645b0782c0eb2,0x2c964b22d96d6410,0x3c16b25902d8610,0x20b22d81d645b,0x400c08100182008,0x200c0802c0010,0x401810060400010,0x1c1c0c08034200d,0x381008070201c08,0x442008040200e10,0x402010038402010,0x202008080202008,0x202010040201008,0x202008080401010,0x20100e5632d5925,0x2b0161008040200e,0x401c0804039580b,0x32c16cb058402010,0x20100e04020200e,0x20160e070201c0e,0x20100802c2010]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8_8 : List (List Nat) := [[w64,w80,w93,w115,w133,w145],[w67,w79,w80,w93,w115,w133,w145],[w30,w67,w80,w93,w115,w133,w145],[w67,w80,w93,w115,w145,w146],[w16,w67,w80,w93,w115,w133,w145],[w65,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_8 : LevelN true n94_T 8 n94_d8_8 :=
  levelStep_fast (nl := 132) (nx := n94_x7) (hintWords 512 7 [0x401010040401010,0x2c10100402c2008,0x381608040401010,0x2c1610de4e26126,0x201c0b0582c1610,0x2c200b058401c08,0x3810080702c160b,0x38160b0802c1610,0x41c0b070381008,0x200210018200610,0x20810900080c0601,0x1f81010043e42008,0x41c08040401010,0x41008008381001,0x20c06ad00ab40611,0xc2201a600c2001,0x440211018440210,0x4402994c8053203,0x5180601de80c0203,0x422030080c2201,0x2002084c8040611,0x2410490412413201,0x2080201482092082,0x382211085342210,0x141c11070380201,0x4008080282008ad,0x1132054c8115a05,0x115a05040200811,0x2b40a10022b40b4e,0x102204568158804,0x10ca49329241cad,0x124cafa248100a05,0x125124932a24ea65,0x4a0080e32810080e,0x20a8e82022b40a05,0x110489413111210,0x73c08ad028101c04,0x158804568140805,0x215a04040115a04,0x3988890853cda89,0x401caf070380804,0x2c200b0802c200b,0x2c20107d82c1610,0x4164b2058401610,0x2c16100582c201a,0x2c1610df4ea6529,0x2c17d3592ca9a10,0x744200b05840160b,0x2c160b05d3d64b2,0x2ea010592c81610,0x3c16b20582c160b,0x6810100404020b2,0x401610080401008,0x402099082642011,0x415a10568410610,0x442010040201010,0x3c1e1008040200b,0x20200e080382010,0x401010040401010,0x202010040401010,0x201008070201010,0x4021bf9dcce540e,0x38160b0582c2010,0x402010080381008,0x20100e0582c160b,0x42a00b08040200e,0x201010070402010,0x1c0b070201c08,0x34000d000000000,0x401600038000e00,0x2c000b0002c2000,0x40000700034012b,0x16000c0002000,0x401a100681c000b,0x34160d05834320d,0x2c20070801c2007,0x2c200b080401607]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8 : List (List Nat) := (((n94_d8_0 ++ n94_d8_1) ++ (n94_d8_2 ++ n94_d8_3)) ++ ((n94_d8_4 ++ n94_d8_5) ++ (n94_d8_6 ++ (n94_d8_7 ++ n94_d8_8))))
theorem n94_l8 : LevelN true n94_T 8 n94_d8 := (LevelN_append (LevelN_append (LevelN_append n94_l8_0 n94_l8_1) (LevelN_append n94_l8_2 n94_l8_3)) (LevelN_append (LevelN_append n94_l8_4 n94_l8_5) (LevelN_append n94_l8_6 (LevelN_append n94_l8_7 n94_l8_8))))
def n94_x8 := toC16 n94_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len8 : 102 = n94_d8.length := by decide +kernel
def n94_d9_0 : List (List Nat) := [[w52,w67,w80,w93,w107,w115,w133],[w25,w67,w80,w93,w107,w115,w133],[w56,w67,w80,w93,w107,w115,w133],[w17,w67,w80,w93,w107,w115,w133],[w57,w67,w80,w93,w107,w115,w133],[w57,w80,w93,w107,w115,w133],[w9,w67,w80,w93,w107,w115,w133],[w46,w80,w93,w107,w115,w133],[w67,w71,w80,w93,w107,w115,w133],[w67,w80,w93,w104,w107,w115,w133],[w26,w67,w80,w93,w107,w115,w133],[w67,w76,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l9_0 : LevelN true n94_T 9 n94_d9_0 :=
  levelStep_fast (nl := 102) (nx := n94_x8) (hintWords 512 7 [0x260b000482400,0x540c14000500c0b,0x181c00070181e00,0x2c000b0302c000f,0x1606058001606,0x240b0002c0c0b,0x1800060002c0012,0x181600030000c00,0x1800060002c0c00,0x30000700034000c,0x1800060001800,0x301a0c0681c000c,0x34180d06034180d,0x2c20070801c2007,0x44200b080401607,0x4800140002c2800,0x50280d098002400,0x1c28000701c2800,0x50000b0a050000f,0x16140a0001614,0x36000002c2814,0x34280d0a000000b,0x38000e000280b,0x70000b0e000380b,0x1c000d000743800,0x3a000e8003a00,0x501a0700074001d,0x34280d0a034280d,0x1c20070801c1a14,0x2c20100f01c1610,0x3c000e070001610,0x1e00090002400,0x781a14000501a0f,0x2c100f0003c1e07,0x201e00058201e00,0xb0403c000b,0x1c1a00068000000,0x1e07070001c0b,0x2c000b04000100b,0x34001f058200008,0x2000040000e00,0x1c001f0007c001f,0x343e0d08034100d,0x1c10070687c1a1f,0x201e07058200e08,0x3c1c00058401610,0x2400090001c00,0x500014068380013,0x38000e0701c2a0d,0x160e07000160e,0x2c1c0e0002c1c0e,0x1a00000000000,0x2c0e0e03838000d,0x2c10000402c000e,0x340020040001000,0x2000040000e00,0x1c000b0002c0018,0x34320d08034100d,0x1c10070682c1a0b,0x201607070200e08,0x2c1600058401610,0x26812058001600,0x2c00cf0982c0012,0x34280067050160d,0x380e0f004d42a0b,0x2c16100781c1c00,0x2c16000582c1600,0x2c001a0002c000b,0x340d058003400,0x680e0b000681a0b,0x2c16100d01c1600,0x340b058401600,0x2c160b0002c160b,0x400007000340020,0x16000c0002000,0x401a100681c000b,0x34160d05834320d,0x2c20070801c2007,0x40160b080401607,0x34817376802c160b,0x4e6700b68cd816d3,0x68340b6a82da80b,0x361aed60582c160b,0x37417426db69b33e,0x4fc16e06f82c16de,0x2e894305b728340,0x389c20b05d1a8a0b,0x2dcce57238c160b,0x16e805b9c160b,0x48000b00334160b,0x341600098002400,0x3c0015068500014,0x401e07070001c07,0x160b05800160b,0x2c160b,0xe00068001a00,0x2c200b0802c0007,0x400b0002c000b,0x4000100001c000d,0x1600058003000,0x641a10068401a07,0x400e0d05834160d,0x2c0e0b0801c2007,0x2c16100582c2010,0x2c360b1002c400b,0x68161a05868161b,0x3a4400b0582c16cd,0x2ea220750803620,0x2c401a0582c40ec,0x6ea40b7586ea01b,0x3b4160b0d868160b,0x68341a0d02c16ee,0x2c180b0582c160b,0x4c16130d04c4013,0x30f47a0604c18ef,0x80401f060743a0c,0x80402010358401f,0x50280c088804011,0x383e0f06048240c,0x4c160c0787c1c0c,0x4c2613063c5e013,0x31e61105831e40b,0x3d028120602c2213,0x1e83c0c09030280c,0x32b67a06078f40c,0x4c195c3d030f413,0x3c3a0c0e83c187a,0x303a15063d43a0c,0x3dc3e1d0a831ec1d,0x3ec3efa7c845f01f,0x117ebf02211,0xc00030000000,0x80001200048000b,0x19ae00030000c00,0x180006003a40c00,0x240d7a050240c,0x30000c090480012,0x1800060001800,0x3418120a034000c,0x301a0c068301a0c,0x48000f06034180d,0x160c090001c0c,0x2c1812003f81812,0x7c24007f8302400,0x7e000f0f83c3e0f,0x34e418808601e0f,0x2c1a14068801a14,0x3424120684c280c,0x3cf41406838f414,0x1e8280d811e8280d,0x501b033d0501a0b,0x34380d0e034167a,0x701a1c068341a0d,0x34401c06871b00d,0x481a14060701a1c,0x1e8187a06050240c,0x30f40c3d030f40c,0x501a0c0683c187a,0x301b6a060501a0c,0x783e0db5830280d,0x783f060f0443c1f,0x3c0e110cc1c2211,0x1c1e070581c4007,0x300e1d038300e12,0x1a1b2070381c0e07,0x440e6803880d007,0x50180f038381c0c,0x4824070f0302807,0x3c1e078403c1e07,0x3c0f090883c0e0b,0x30180c0f0301611,0x1c1c0c07048240f,0x481812060481812,0x300e0c0e81c240c,0x74181d06074181d,0x4281c070701c1c07,0x44b10b088381e07]) n94_cfg n94_l8 n94_len8 rfl (by decide +kernel)
def n94_d9_1 : List (List Nat) := [[w67,w80,w93,w107,w111,w115,w133],[w18,w67,w80,w93,w107,w115,w133],[w27,w67,w80,w93,w107,w115,w133],[w67,w78,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w128,w133],[w10,w67,w80,w93,w107,w115,w133],[w29,w67,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w133,w141],[w1,w67,w80,w93,w107,w115,w133],[w67,w80,w93,w106,w107,w115,w133],[w67,w80,w93,w107,w115,w131,w133],[w12,w67,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l9_1 : LevelN true n94_T 9 n94_d9_1 :=
  levelStep_fast (nl := 102) (nx := n94_x8) (hintWords 512 7 [0xc00000000000,0x2c0006000180006,0x4000090002400,0x1800ea030000cda,0x48007a001e80c00,0x2400090201c12,0x480012000482412,0x3810083d0002400,0x2400b90482a7a,0x78f50d09050f412,0x203c7a0f1e8207a,0x38100e04038240e,0x2c2408078381c08,0x482400870482400,0x4800c409048000b,0x201c08620418810,0x38180f04038100f,0x50101406038100f,0x381012090201e0c,0x201e0e070201e0e,0x3c1c0e0403c1c0e,0x74100c04048100c,0x36c2008040201008,0x401010100202008,0x38180c060301808,0x48180e090482408,0x30240c09030240c,0x74181d060741008,0x38100e0e8303a0c,0x201e0e070201c08,0x34280d088418810,0x501a0b068501a20,0x341e1d09034241d,0x501a0f0a01c2814,0x3416140a0361e14,0x2c281406c402814,0x341a0d0e034380d,0x3701a1c068701a0d,0x34380d758701a1c,0x74280d0683c3a1c,0x741e1d038741c07,0x500e0f0e83c3a0f,0x34280e0a050280d,0x1c1a14068501a14,0x1e220e038380e0e,0x318819890641c0f,0x2c180b0802c200b,0x743a0c06048240c,0x2c201008040200c,0x401610058402010,0x30160c0982c1811,0x3c1815060501814,0x481e10070301c10,0x301611058302412,0x30180c0602c220b,0x2c241209030240c,0x30240c09048160c,0x74181d060741812,0x403a0c0e8303a0c,0x7c1610088402010,0x221005840200b,0x1800c5000002400,0xc00030000c00,0x2c00ec030000cdd,0x2400090022612,0x180006000682420,0x4824003d002b67a,0x481612090002400,0x482412000480012,0x3cf40f3d0002400,0x1ea2c183d456287a,0x50f412000480015,0x3c1e0f059ea2e7a,0x4800120003c240f,0x3c1f180783c1c12,0x6016180904c240f,0x46424120002c240b,0x802618058302400,0x60016130c04c181a,0x5018130602c160c,0x7c1e0c0a830280c,0x48240f0f838180e,0x4c191b0882c1812,0x302420090301611,0x803e0c0e8741813,0x6030186f0603e18,0x4c18110c02c2220,0x30240c82030180c,0x4824120902c1812,0x74181206048180b,0x303a0c0e8303a0c,0x603f1c0f874181d,0x44231f0fc7a3a11,0x2c1a1406844300b,0x74280d05834280d,0x503a1206e182414,0x501a140a0364213,0x501e140a0341c14,0x3416140a0341614,0x701a1c0682c2814,0x34380d068341a0d,0x2c380d0e02c1a1c,0x341a1d0e034380d,0x603a1e0e8403a1d,0x74301d058403b16,0x50280d0a0342818,0x34280b0a050280d,0x782010080401a14,0x2c20100f0781610,0x1610,0x180006000180006,0x340600019be00,0x48000b000180006,0x2b87a100002400,0x240009048007a,0x2c2412000480012,0x482400090002412,0x1eafa7a079e81e7a,0x54f4113d068f418,0x3c287a090002400,0x3c340f0883c1e0f,0x240007848220f,0x44300b088382412,0x482400090001612,0x4c160c0904c2522,0x2c180b0584c1820,0x5018140604c180b,0x301c1f078302a0c,0x48c260b0603c3e0e,0x4824120582c260c,0x743a0c06048240c,0x380161f058803e0c,0x2c16111002c160b,0x414180c0604c1811,0x30240c09030240c,0x4824120902c1812,0x74181d06074180b,0x7c3a0c0e8303a0c,0x7c34c40882c3ec4,0x1c220b05844221a,0x7c0e680387c0e68,0x1c16070581c1e07,0x2c0e070381c0e0f,0x1cd007058400e10,0x3c0e1f0f87c3e68,0x1c24070787c241f,0x403e0f0801c1c0e,0x7c1e070787c1e1f,0x380e14038783e14,0x7c201f0f0400e0e,0x381e0f038783e1e,0x2c1e0f0781c1c0e,0x68160f0783c0f24,0x381c0f0382c1c0e,0x401c0f0382c1c07,0x2020080802c200b,0x201008040401010,0x3b41010043842008,0x201c08928381608,0x20201a07080100e,0x381e1e07bdc1010,0x42380f080381008,0x381c0809020260e,0x201c0f6203c1612,0x3821820f0401c08,0x501c0e040501015,0x2c1c0e0f3103c0b,0x381c08070201c0e,0x3810c407038100e,0x381610058401c0f,0x3810c407038100b,0x1c34200781c1e07,0x3c0f260583c0e0f,0x1c1e100901c2410,0x78201403850200f,0x1c1c0e0703c1e07,0x2c200f03c9c200f,0x1cd0070f81cd007,0x3880e070381c0e1f,0x1cd007770400e10,0x380e1f0f87c3e68,0x7c201f078400e0e,0x1c1c0e0383c3e0f,0x7c3c1f0807c3c10,0x381c0e0703c0e1e,0x381e07940380e0b,0x58401610]) n94_cfg n94_l8 n94_len8 rfl (by decide +kernel)
def n94_d9_2 : List (List Nat) := [[w22,w67,w80,w93,w107,w115,w133],[w67,w80,w93,w107,w115,w133,w145],[w67,w80,w93,w115,w133,w145],[w4,w67,w80,w93,w107,w115,w133],[w4,w67,w80,w93,w115,w133],[w67,w80,w93,w107,w115,w133,w146],[w5,w67,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l9_2 : LevelN true n94_T 9 n94_d9_2 :=
  levelStep_fast (nl := 102) (nx := n94_x8) (hintWords 512 7 [0x201c08058201c08,0x48101207038100b,0x20280e07020260e,0x381c0e040541c14,0x20160e070201e0e,0x2020080802c1c0e,0x201008040401010,0x2c10100402c2008,0x781ef8040401010,0x3c200e040201c0f,0x381e0b0782c2018,0x40321e080381008,0x201c0e0f02c3c0b,0x38100e058381c0e,0x2c200b08020160e,0x401010040401010,0x38100e0402c1008,0x202008718403408,0x2c100808020201a,0x201c0807022520e,0x3c3c0f7c8681c20,0x381c0807022140e,0x3c16108e83c2177,0x202408098381ec4,0x381170070481c0e,0x60c3c10888381c08,0x541c1e620781610,0x38280e070202808,0x38112807038100b,0x4a9880e0702c1c0e,0x2c200e070201c08,0x20160e6202c212b,0x3c1d2c07038100e,0x68161a05868160e,0x2c160b7202c340b,0x4b4160b0582c161a,0x41a00fa0d0681c0e,0x68160b8f460176c,0x2f2a0e074b8161a,0x2c341a0582f097e,0x4c0160b978381d94,0x4c41c0e05868160b,0x800e0f03ca834c4,0x7c1e070581c1e07,0x3c0e0f0f8480e12,0x1c3c1f0a01c281f,0x1d880f0781c1e0f,0x1c1c0e0702c1e0f,0x7c0e680387c0e68,0x1c16076201c1e07,0x68d007343940e0f,0x7c3e1f3401cd007,0x3c1c0f0703c0e1f,0x7c1e1f0787c1e07,0x781c0f0383c3e0f,0x7c3c1f0781c3c0e,0x3c0e1e0f8783e1e,0x1c160e0781d880e,0x381d2a620381c0f,0x3101e0b0582c16cc,0x3c1e0f0783c160f,0x2c1ec4078781e1e,0x681e0f0586a54c4,0x2dcc0b0d0783c0b,0x2c160b05868160b,0x47c1e0b078781efb,0x78160f0d03c160f,0x2c3c1a0f02c3d85,0x2c160b0582c160b,0x2c160b0582c160b,0x2c16e70582c160b,0x2c160b0582c160b,0x2c160b9902c160b,0x405f81a0582c160b,0x2ef0c46242edb07,0x2c160b0582c160b,0x2c260b0902c160b,0x2c171262312e212,0x2c160b0582c160b,0x50161505850160b,0x4ac160b0582c160b,0x2c160b0582e600b,0x38160f05838160f,0x2c160b0582c160b,0x40160b0582c160b,0x2c200b0802c200b,0x602410090601610,0x5020140c82c2013,0x401c10078402a19,0x2c160b0803c200e,0x4030100c040160b,0x402010080642019,0x2c20107402c1610,0x3f41610058401610,0x6020102c0603218,0x2c300b080603010,0x64201908040b018,0x40320b0c82c2019,0x2c1610058402010,0x2c160b05840200b,0x160b]) n94_cfg n94_l8 n94_len8 rfl (by decide +kernel)
def n94_d9 : List (List Nat) := (n94_d9_0 ++ (n94_d9_1 ++ n94_d9_2))
theorem n94_l9 : LevelN true n94_T 9 n94_d9 := (LevelN_append n94_l9_0 (LevelN_append n94_l9_1 n94_l9_2))
def n94_x9 := toC16 n94_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len9 : 31 = n94_d9.length := by decide +kernel
def n94_d10_0 : List (List Nat) := [[w67,w80,w93,w107,w115,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l10_0 : LevelN true n94_T 10 n94_d10_0 :=
  levelStep_fast (nl := 31) (nx := n94_x9) (hintWords 512 7 [0x33834ec0d3b434cd,0x349a21a680699e1a,0x68341a6a069a61a,0x365b0f66bb59aa1a,0x69fcde6eb71f4da,0x36df2f87b869c2e0,0x401fe1a6fbf5f8fb,0x39834e57238dc41a,0x3add41a0d3a5d0e7,26]) n94_cfg n94_l9 n94_len9 rfl (by decide +kernel)
def n94_d10 : List (List Nat) := n94_d10_0
theorem n94_l10 : LevelN true n94_T 10 n94_d10 := n94_l10_0
def n94_x10 := toC16 n94_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len10 : 1 = n94_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 11 :=
  lowSearch n94_B n94_l10 (by decide +kernel)


def raw : Nat := 1519189989491934144
def wit : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [15, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n94_T) (V := 13) (p0 := 8) (p1 := 10) (p2 := 26) (p3 := 27)
    (by decide +kernel) (by decide +kernel) n94_B n94_L h hlt

end PEqualNP.Outside.V_meta_127825__k13

theorem PEqualNP.Outside.V_meta_127825__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519189989491934144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519189989491934144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127825__k13.upper, PEqualNP.Outside.V_meta_127825__k13.lower⟩
