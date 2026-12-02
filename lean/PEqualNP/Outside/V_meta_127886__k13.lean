import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127886__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xf2f2f2f2f2f2f2f2
def w2 : Nat := 0xa8a8a8a8a8a8a8a8
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0x8888888888888888
def w5 : Nat := 0x2222222222222222
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xc0c0c0c0c0c0c0c
def w8 : Nat := 0xcccccccccccccccc
def w9 : Nat := 0x8c8c8c8c8c8c8c8c
def w10 : Nat := 0xeaeaeaeaeaeaeaea
def w11 : Nat := 0xfafafafafafafafa
def w12 : Nat := 0x5050505050505050
def w13 : Nat := 0xc0c0c0c0c0c0c0c0
def w14 : Nat := 0xd0d0d0d0d0d0d0d0
def w15 : Nat := 0xecececececececec
def w16 : Nat := 0xeeeeeeeeeeeeeeee
def w17 : Nat := 0xa0a0a0a0a0a0a0a0
def w18 : Nat := 0xa0a0a0a0a0a0a0a
def w19 : Nat := 0x3030303030303030
def w20 : Nat := 0xdcdcdcdcdcdcdcdc
def w21 : Nat := 0xbabababababababa
def w22 : Nat := 0xcececececececece
def w23 : Nat := 0xc4c4c4c4c4c4c4c4
def w24 : Nat := 0xa2a2a2a2a2a2a2a2
def w25 : Nat := 0x4444444444444444
def w26 : Nat := 0xc8c8c8c8c8c8c8c8
def w27 : Nat := 0xaeaeaeaeaeaeaeae
def w28 : Nat := 0xff00ff00ff00ff00
def w29 : Nat := 0xfcf8fcf8fcf8fcf8
def w30 : Nat := 0xffaaffaaffaaffaa
def w31 : Nat := 0xffccffccffccffcc
def w32 : Nat := 0xee00ee00ee00ee
def w33 : Nat := 0xf0e0f0e0f0e0f0e
def w34 : Nat := 0xff44ff44ff44ff44
def w35 : Nat := 0xf040f040f040f04
def w36 : Nat := 0x3322332233223322
def w37 : Nat := 0xfa00fa00fa00fa
def w38 : Nat := 0xfc00fc00fc00fc
def w39 : Nat := 0xff0cff0cff0cff0c
def w40 : Nat := 0xcc88cc88cc88cc88
def w41 : Nat := 0xf0c0f0c0f0c0f0c0
def w42 : Nat := 0xf0c0f0c0f0c0f0c
def w43 : Nat := 0x44004400440044
def w44 : Nat := 0xaa00aa00aa00aa
def w45 : Nat := 0xfff0fff0fff0fff0
def w46 : Nat := 0xfefefefefefefefe
def w47 : Nat := 0xe0e0e0e0e0e0e0e
def w48 : Nat := 0xffeeffeeffeeffee
def w49 : Nat := 0xf4f4f4f4f4f4f4f4
def w50 : Nat := 0x3232323232323232
def w51 : Nat := 0xfffafffafffafffa
def w52 : Nat := 0xf0a0f0a0f0a0f0a
def w53 : Nat := 0x5454545454545454
def w54 : Nat := 0xcc00cc00cc00cc
def w55 : Nat := 0xfffcfffcfffcfffc
def w56 : Nat := 0x5544554455445544
def w57 : Nat := 0xaaeeaaeeaaeeaaee
def w58 : Nat := 0xf0fcf0fcf0fcf0fc
def w59 : Nat := 0x5550555055505550
def w60 : Nat := 0x3330333033303330
def w61 : Nat := 0xff30ff30ff30ff30
def w62 : Nat := 0xcc0ccc0ccc0ccc0c
def w63 : Nat := 0xf000f000f000f000
def w64 : Nat := 0xf000f000f000f0
def w65 : Nat := 0xf000f000f000f00
def w66 : Nat := 0xf0fef0fef0fef0fe
def w67 : Nat := 0x30ba30ba30ba30ba
def w68 : Nat := 0xbbbabbbabbbabbba
def w69 : Nat := 0xaafaaafaaafaaafa
def w70 : Nat := 0xfaaafaaafaaafaaa
def w71 : Nat := 0xdc8cdc8cdc8cdc8c
def w72 : Nat := 0x50005000500050
def w73 : Nat := 0x5000500050005000
def w74 : Nat := 0x5500550055005500
def w75 : Nat := 0xdc00d800dc00d8
def w76 : Nat := 0xcccc8888cccc8888
def w77 : Nat := 0xffff0000ffff0000
def w78 : Nat := 0xc0c08080c0c0808
def w79 : Nat := 0x1010505010105050
def w80 : Nat := 0xcccc0000cccc0000
def w81 : Nat := 0xccc8ccc8ccc8ccc8
def w82 : Nat := 0xcccc0000cccc
def w83 : Nat := 0xff50ff50ff50ff50
def w84 : Nat := 0xafaf0000afaf0000
def w85 : Nat := 0xdcdcd8d8dcdcd8d8
def w86 : Nat := 0xc0c08080c0c08080
def w87 : Nat := 0xf0f00000f0f0000
def w88 : Nat := 0xc0c0c4c4c0c0c4c4
def w89 : Nat := 0xf0f0a0a0f0f0a0a
def w90 : Nat := 0xffc0ff80ffc0ff80
def w91 : Nat := 0xeeeeaaaaeeeeaaaa
def w92 : Nat := 0xfcfcf8f8fcfcf8f8
def w93 : Nat := 0x5454505054545050
def w94 : Nat := 0xfc00f800fc00f8
def w95 : Nat := 0x3030707030307070
def w96 : Nat := 0xc0c08888c0c08888
def w97 : Nat := 0x888c888c888c888c
def w98 : Nat := 0x88c888c888c888c8
def w99 : Nat := 0xff00f000ff00f0
def w100 : Nat := 0xffa0ffa0ffa0ffa0
def w101 : Nat := 0x5a5a5a5a5a5a5a5a
def w102 : Nat := 0xff000000ff0000
def w103 : Nat := 0xfa50fa50fa50fa50
def w104 : Nat := 0xafafaaaaafafaaaa
def w105 : Nat := 0x4000400040004
def w106 : Nat := 0xc800c800c800c8
def w107 : Nat := 0xcc04cc04cc04cc04
def w108 : Nat := 0xcc40cc40cc40cc40
def w109 : Nat := 0x8c008c008c008c
def w110 : Nat := 0xffffaaaaffffaaaa
def w111 : Nat := 0x5050fafa5050fafa
def w112 : Nat := 0xf0f0fafaf0f0fafa
def w113 : Nat := 0x4440444044404440
def w114 : Nat := 0x4404440444044404
def w115 : Nat := 0xf0ff0f00f0ff0f0
def w116 : Nat := 0xcccc0c0ccccc0c0c
def w117 : Nat := 0x4c4c4c4c4c4c4c4c
def w118 : Nat := 0xffffa0a0ffffa0a0
def w119 : Nat := 0x5f5f00005f5f0000
def w120 : Nat := 0xf0f00000f0f00000
def w121 : Nat := 0xfafa0000fafa0000
def w122 : Nat := 0x505000005050000
def w123 : Nat := 0xaaaa0000aaaa
def w124 : Nat := 0xf0faf0faf0faf0fa
def w125 : Nat := 0xf050f050f050f050
def w126 : Nat := 0xffff00aaffff00aa
def w127 : Nat := 0xff550000ff550000
def w128 : Nat := 0xfafaf0f0fafaf0f0
def w129 : Nat := 0x5050f0f05050f0f0
def w130 : Nat := 0xf0f0a0a0f0f0a0a0
def w131 : Nat := 0xf0f05050f0f05050
def w132 : Nat := 0xff00ffaaff00ffaa
def w133 : Nat := 0xfafaaaaafafaaaaa
def w134 : Nat := 0xfffff0f0fffff0f0
def w135 : Nat := 0xf0f00000f0f0
def w136 : Nat := 0xa0a0aaaaa0a0aaaa
def w137 : Nat := 0xaaaa0000aaaa0000
def w138 : Nat := 0x5555000055550000
def w139 : Nat := 0xffffff00ffffff00
def w140 : Nat := 0xfff00000fff00000
def w141 : Nat := 0xf0000000f0000
def w142 : Nat := 0xff000000ff000000
def w143 : Nat := 0xffccccccffcccccc
def w144 : Nat := 0x3333000033330000
def w145 : Nat := 0xf0f0f0a0f0f0f0a0
def w146 : Nat := 0xf0a0f0f0f0a0f0f0
def w147 : Nat := 0xa0a0f0f0a0a0f0f0
def w148 : Nat := 0xaaaafafaaaaafafa
def w149 : Nat := 0xffaafffaffaafffa
def w150 : Nat := 0xfcfcfca8fcfcfca8
def w151 : Nat := 0xfca8fcfcfca8fcfc
def w152 : Nat := 0xc5d0c0c0c5d0c0c
def w153 : Nat := 0xfcf8cc88fcf8cc88
def w154 : Nat := 0xf3f23322f3f23322
def w155 : Nat := 0x3322f3f23322f3f2
def w156 : Nat := 0x55000000550000
def w157 : Nat := 0x32003200320032
def w158 : Nat := 0xfac8fac8fac8fac8
def w159 : Nat := 0xffffffaaffffffaa
def w160 : Nat := 0xf000f0f0f000f0f0
def w161 : Nat := 0x3300330033003300
def w162 : Nat := 0xffdcffdcffdcffdc
def w163 : Nat := 0xbbaabbaabbaabbaa
def w164 : Nat := 0x2300230023002300
def w165 : Nat := 0xfeaafeaafeaafeaa
def w166 : Nat := 0xabaaabaaabaaabaa
def w167 : Nat := 0x3310331033103310
def w168 : Nat := 0xaf8caf8caf8caf8c
def w169 : Nat := 0xff54ff54ff54ff54
def w170 : Nat := 0xba00ba00ba00ba
def w171 : Nat := 0xff00aa00ff00aa
def w172 : Nat := 0xff55ff00ff55ff00
def w173 : Nat := 0xccfcccfcccfcccfc
def w174 : Nat := 0xccdcccdcccdcccdc
def w175 : Nat := 0x54005400540054
def w176 : Nat := 0xfcecfcecfcecfcec
def w177 : Nat := 0x3332333233323332
def w178 : Nat := 0xf0c4f0c4f0c4f0c4
def w179 : Nat := 0xfffaffaafffaffaa
def w180 : Nat := 0xcfcecfcecfcecfce
def w181 : Nat := 0xfefeaaaafefeaaaa
def w182 : Nat := 0xaaaafefeaaaafefe
def w183 : Nat := 0xf3c0f3c0f3c0f3c
def w184 : Nat := 0xfffaaaaafffaaaaa
def w185 : Nat := 0xaaaafffaaaaafffa
def w186 : Nat := 0xff00ff50ff00ff50
def w187 : Nat := 0xff88ff88ff88ff88
def w188 : Nat := 0x1110111011101110
def w189 : Nat := 0xbbb0bbb0bbb0bbb0
def w190 : Nat := 0xfafa0000fafa
def w191 : Nat := 0xff32ff32ff32ff32
def w192 : Nat := 0xdc00dc00dc00dc
def w193 : Nat := 0xdc00dc00dc00dc00
def w194 : Nat := 0xffbaffbaffbaffba
def w195 : Nat := 0xffc0ffc0ffc0ffc0
def w196 : Nat := 0xffeaffeaffeaffea
def w197 : Nat := 0xffaeffaeffaeffae
def w198 : Nat := 0xf0a0f0a0f0a0f0a0
def w199 : Nat := 0x30003000300030
def w200 : Nat := 0x3070307030703070
def w201 : Nat := 0xcc8ccc8ccc8ccc8c
def w202 : Nat := 0xfcfc0000fcfc0000
def w203 : Nat := 0xfcfc0000fcfc
def w204 : Nat := 0x5454000054540000
def w205 : Nat := 0x545400005454
def w206 : Nat := 0x5554555455545554
def w207 : Nat := 0x5510551055105510
def w208 : Nat := 0xafaeafaeafaeafae
def w209 : Nat := 0xfff00000fff0
def w210 : Nat := 0xdddcdddcdddcdddc
def w211 : Nat := 0x5550000055500000
def w212 : Nat := 0x555000005550
def w213 : Nat := 0x2232223222322232
def w214 : Nat := 0x4454445444544454
def w215 : Nat := 0xccc0ccc0ccc0ccc0
def w216 : Nat := 0xfff0fff000000000
def w217 : Nat := 0xffffffff00000000
def w218 : Nat := 0xfff0fff000f000f0
def w219 : Nat := 0x5f505f505f505f50
def w220 : Nat := 0xff505050ff505050
def w221 : Nat := 0xff00ff00
def w222 : Nat := 0xaf00aa00af00aa
def w223 : Nat := 0x5f005f005f005f00
def w224 : Nat := 0xff0aff0aff0aff0a
def w225 : Nat := 0xfaf0faf0faf0faf0
def w226 : Nat := 0xf5f0f5f0f5f0f5f0
def w227 : Nat := 0xa0f0a0f0a0f0a0f0
def w228 : Nat := 0xffaaff00ffaaff00
def w229 : Nat := 0xaaa0aaa0aaa0aaa0
def w230 : Nat := 0xafaaafaaafaaafaa
def w231 : Nat := 0xfff0ff00fff0ff00
def w232 : Nat := 0xff0fff00ff0fff00
def w233 : Nat := 0xffaaaaaaffaaaaaa
def w234 : Nat := 0xfff0f0f0fff0f0f0
def w235 : Nat := 0xaaffaaaaaaffaaaa
def w236 : Nat := 0xf0fff0f0f0fff0f0
def w237 : Nat := 0xaa00aa00aa00aa00

def s0_T : Nat := 0x5858585858585858
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x8,0x10,0x40]
def s0_QM : List Nat := [0x1,0x2,0x4,0x20,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [0x10]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x3210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x2626262626262626
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x20]
def s1_QM : List Nat := [0x1,0x8,0x10,0x40,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w9,w0],[w8,w10]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w8,w11],[w12,w0,w8],[w0,w13,w8],[w7,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x1c1c1c1c1c1c1c1c
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4],[0,1,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x4,0x8,0x10]
def s2_QM : List Nat := [0x1,0x2,0x20,0x40,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w8,w14],[w15,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w16,w3],[w5,w8,w3],[w17,w8,w3],[w12,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x606060606060606
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x4]
def s3_QM : List Nat := [0x1,0x8,0x10,0x20,0x40,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w11,w6],[w18,w7]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w8,w3,w11],[w18,w8,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 4 [0x1010]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x3636363636363636
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x10,0x20]
def s4_QM : List Nat := [0x1,0x8,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[w8,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w8,w11],[w8,w3,w11],[w8,w11],[w18,w8,w3],[w12,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0x0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [0x43210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x6c6c6c6c6c6c6c6c
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x4,0x8,0x20,0x40]
def s5_QM : List Nat := [0x1,0x2,0x10,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[w17,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w17,w0,w8],[w17,w8,w3],[w17,w8],[w18,w0,w8],[w12,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0x0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x3a3a3a3a3a3a3a3a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x8,0x10,0x20]
def s6_QM : List Nat := [0x1,0x4,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 0x1212121212121212
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x10]
def s7_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w16,w6],[w5,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w8,w16,w3],[w5,w8,w3],[w0,w8,w6],[w19,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x1010]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x7474747474747474
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x4,0x10,0x20,0x40]
def s8_QM : List Nat := [0x1,0x2,0x8,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x7676767676767676
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s9_QM : List Nat := [0x1,0x8,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w0,w20],[w21,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w8,w11],[w12,w0,w8],[w0,w8,w6],[w19,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x5656565656565656
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x4,0x10,0x40]
def s10_QM : List Nat := [0x1,0x8,0x20,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w0,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w8,w6],[w0,w3,w6],[w0,w6],[w7,w0,w3],[w19,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0x0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [0x43210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x3e3e3e3e3e3e3e3e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x4,0x8,0x10,0x20]
def s11_QM : List Nat := [0x1,0x40,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w8,w1],[w22,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w8,w16,w3],[w5,w8,w3],[w8,w3,w11],[w18,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [0x10]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x6e6e6e6e6e6e6e6e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s12_QM : List Nat := [0x1,0x10,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w0,w23],[w24,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w17,w0,w8],[w18,w0,w8],[w0,w13,w8],[w7,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [0x10]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x1e1e1e1e1e1e1e1e
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x4,0x8,0x10]
def s13_QM : List Nat := [0x1,0x20,0x40,0x80]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4]]
def s13_d_1 : List (List Nat) := [[w16,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w16,w3],[w8,w16,w3],[w16,w3],[w5,w8,w3],[w25,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 2 [0x0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 5 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 5) (nx := s13_x_2) (decHints s13_P 5 [0x43210]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x7272727272727272
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x10,0x20,0x40]
def s14_QM : List Nat := [0x1,0x4,0x8,0x80]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 0xe2e2e2e2e2e2e2e2
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x20,0x40,0x80]
def s15_QM : List Nat := [0x1,0x4,0x8,0x10]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 3 := lowSearch s15_B s15_l_2 (by decide +kernel)

def s16_T : Nat := 0x6262626262626262
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x20,0x40]
def s16_QM : List Nat := [0x1,0x4,0x8,0x10,0x80]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1 : List (List Nat) := [[w0,w26],[w27,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w0,w8,w11],[w12,w0,w8],[w0,w13,w8],[w7,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [0x10]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [0x3210]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0x6464646464646464
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x4,0x20,0x40]
def s17_QM : List Nat := [0x1,0x2,0x8,0x10,0x80]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[w0,w22],[w2,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w17,w0,w8],[w18,w0,w8],[w0,w8,w6],[w19,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [0x10]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [0x3210]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0x858085808580858
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,6,11],[0,1,2,5,7,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x8,0x10,0x40,0x800]
def s18_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 0x1c001c001c001c
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4],[0,1,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x4,0x8,0x10]
def s19_QM : List Nat := [0x1,0x2,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 8191 3 13 8192 67117057 549755813887 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x7e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0x1c581c581c581c58
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,6,10,11,12],[0,1,2,5,7,8,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x8,0x10,0x40,0x400,0x800,0x1000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x200,0x2000,0x4000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,3,1]]
def s20_d_5 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 16 [0x1e10e03001e21e1,0x2e031e]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 0xc880c880c880c88
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,7,10,11],[0,1,2,4,5,6,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x8,0x80,0x400,0x800]
def s21_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x326032603260326
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(2,[(1,0,1)]),(0,[(1,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(1,[(2,0,2)]),(0,[(2,1,2)]),(2,[(2,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,5,8,9],[0,3,4,6,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x2,0x4,0x20,0x100,0x200]
def s22_QM : List Nat := [0x1,0x8,0x10,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,2,1,3,4,12,10,14,7,16,21,17,18,20,22,24],[29,30,13,19,15,5,23,25,26,28,9,45,8,27,31,38],[39,40,42,43,44,49,51,6,32,33,34,35,36,37,41,46],[47,48,11,50,52,53,54,55,56,57,58,59]]
def s22_d_2 : List (List Nat) := [[w29,w30,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w32,w8,w3,w30],[w33,w0,w8,w28],[w8,w3,w34,w30],[w35,w0,w8,w28],[w36,w25,w3,w28],[w37,w8,w3,w30],[w3,w6,w30,w31],[w38,w8,w3,w30],[w8,w3,w39,w30],[w7,w3,w30,w31],[w40,w3,w30,w31],[w36,w3,w30,w31],[w8,w41,w30,w31],[w42,w8,w30,w31],[w8,w29,w28,w30],[w33,w8,w28,w30],[w43,w36,w3,w28],[w44,w8,w6,w45],[w0,w6,w31,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 6 [0x545404]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 19 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w8,w16,w3,w11,w28],[w8,w16,w3,w28,w30],[w0,w8,w3,w46,w28],[w47,w0,w8,w3,w28],[w0,w8,w3,w28,w48],[w32,w0,w8,w3,w28],[w0,w8,w3,w49,w28],[w0,w8,w3,w28,w34],[w25,w8,w3,w28,w30],[w8,w3,w11,w28,w30],[w0,w8,w11,w6,w28],[w50,w0,w8,w3,w28],[w0,w8,w3,w28,w51],[w37,w0,w8,w3,w28],[w0,w8,w3,w30,w31],[w36,w0,w8,w3,w28],[w52,w0,w8,w3,w28],[w8,w3,w6,w28,w30],[w7,w8,w3,w28,w30],[w8,w3,w30,w31],[w40,w8,w3,w28,w30],[w8,w3,w28,w30,w48],[w43,w8,w3,w28,w30],[w36,w8,w3,w28,w30],[w8,w3,w28,w30,w51],[w52,w8,w3,w28,w30],[w44,w8,w3,w6,w28],[w44,w7,w8,w3,w28],[w44,w8,w3,w45],[w53,w0,w8,w3,w28],[w0,w3,w6,w28,w31],[w54,w0,w3,w6,w28],[w0,w8,w6,w28,w45],[w0,w8,w3,w28,w55],[w38,w0,w8,w3,w28],[w0,w27,w8,w3,w28],[w0,w8,w3,w28,w39],[w7,w0,w3,w28,w31],[w56,w0,w8,w3,w28],[w0,w8,w3,w31,w45],[w0,w8,w41,w28,w31],[w42,w0,w8,w3,w28],[w42,w0,w8,w28,w31],[w42,w0,w8,w28],[w0,w57,w8,w3,w28],[w0,w8,w3,w58,w28],[w59,w0,w8,w3,w28],[w60,w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 19) (nx := s22_x_3) (decHints s22_P 108 [0x79b207507b2052,0x310b1081ab00b049,0x2b8b041b1c109014,0x44b400bb3ba1b4a0,0x52c43b014db11cb4,0x4010b84ebbb10eb7,0xb200fb5b1e865b1c,0x62b28b606b5b06b1,0x266cb264b26b26a]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 48 = s22_d_4.length := by decide +kernel
def s22_d_5 : List (List Nat) := [[w0,w8,w16,w3,w28],[w25,w0,w8,w3,w28],[w0,w8,w3,w11,w28],[w0,w8,w3,w28,w30],[w8,w3,w28,w30],[w44,w8,w3,w28],[w0,w8,w3,w6,w28],[w7,w0,w8,w3,w28],[w0,w8,w3,w28,w31],[w54,w0,w8,w3,w28],[w0,w8,w3,w28,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 48) (nx := s22_x_4) (decHints s22_P 241 [0xb720e17b153130e1,0x231b20e1300b9029,0x221512b1131038b0,0x12bb37323b1a0e21,0x12b17b10cb4b0cc2,0x930db0e01010041a,0x5b410eb24b2402c3,0xfcecdc0e03c0046b,0x1002d41d4041e00d,0x3e0fb5c4cfb0108e,0xd17123babab0e06c,0x28c7c0e23224c5b3,0x2135d104d0c029c3,0x25c6b7d3036d0232,0x1003c0db623ac223,0xbc0e0300ac7c8d19,0x30cdbdad20c29d20,0xe0323ed20013dd1,0x14b16c081e03038c,0xf30c30bc29cfd,0x21e020]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 11 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 11) (nx := s22_x_5) (decHints s22_P 26 [0xb199b021727b151,0x23b00a2b028b1b20,0x0]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 0x60c060c060c060c
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,9,10],[0,1,4,5,6,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x4,0x8,0x200,0x400]
def s23_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x8e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x5f585f585f585f58
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,6,8,9,10,11,12,14],[0,1,2,5,7,13,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s24_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x2000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x5e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0x131c131c131c131c
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(1,[(1,1,2)]),(2,[(1,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,8,9,12],[0,1,5,6,7,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x4,0x8,0x10,0x100,0x200,0x1000]
def s25_QM : List Nat := [0x1,0x2,0x20,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,5,7,2,9,6,8,3,4]]
def s25_d_2 : List (List Nat) := [[w16,w6,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0x2]) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 1 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w0,w8,w6,w45],[w0,w8,w3,w61],[w19,w0,w8,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 1) (nx := s25_x_2) (decHints s25_P 3 [0x223]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 3 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w0,w8,w3,w6,w28],[w19,w0,w8,w3,w28],[w0,w8,w3,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 3) (nx := s25_x_3) (decHints s25_P 19 [0x6262e26507413419,0x53]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 17 [0xe078381e045e1411,0xe053]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 0x3cf83cf83cf83cf8
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s26_B s12_B s12_L (by decide +kernel)
def s26_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(2,[(2,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,7,10,11,12,13],[0,1,2,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x100,0x200,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s26_d_2 : List (List Nat) := [[w62,w3,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x4]) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w0,w62,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 1) (nx := s26_x_2) (decHints s26_P 1 [0x3]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w0,w8,w63,w3,w28],[w0,w8,w3,w28,w45],[w64,w0,w8,w3,w28],[w65,w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 12 [0x126301212512]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 4 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 4) (nx := s26_x_4) (decHints s26_P 16 [0x7e00e122e12113e0,0x9873]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 0x376037603760376
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(2,[(1,0,1)]),(0,[(1,0,2)]),(2,[(1,0,2)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(0,[(1,1,2)]),(1,[(2,0,2)]),(2,[(2,0,2)]),(0,[(3,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,4,5,6,8,9],[0,3,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x4,0x10,0x20,0x40,0x100,0x200]
def s27_QM : List Nat := [0x1,0x8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3,4,8,7,10,9,17,22,14,20,11,15,16],[18,19,21,23,24,25,27,5,26,28,29,43,30,31,32,37],[38,39,41,42,47,6,33,34,35,36,12,40,44,45,46,48],[49,13,50,51,52,53]]
def s27_d_3 : List (List Nat) := [[w32,w8,w3,w30],[w0,w8,w66,w28],[w37,w8,w3,w30],[w50,w0,w6,w28],[w0,w6,w30,w31],[w36,w0,w6,w28],[w3,w6,w30,w31],[w38,w8,w3,w30],[w6,w30,w31],[w36,w6,w28,w30],[w38,w8,w6,w30],[w36,w3,w30,w31],[w67,w8,w28],[w60,w0,w6,w28],[w38,w0,w6,w31],[w68,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 12 [0x545564404254]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 16 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w8,w16,w3,w28,w30],[w0,w8,w3,w46,w28],[w47,w0,w8,w3,w28],[w0,w8,w3,w28,w48],[w32,w0,w8,w3,w28],[w8,w3,w11,w28,w30],[w0,w8,w11,w6,w28],[w50,w0,w8,w3,w28],[w0,w8,w3,w28,w51],[w37,w0,w8,w3,w28],[w0,w8,w6,w28,w30],[w19,w0,w8,w28,w30],[w0,w8,w3,w30,w31],[w36,w0,w8,w3,w28],[w52,w0,w8,w3,w28],[w8,w3,w6,w28,w30],[w8,w6,w28,w30],[w19,w8,w28,w30],[w8,w3,w30,w31],[w8,w3,w28,w30,w48],[w36,w8,w3,w28,w30],[w8,w3,w28,w30,w51],[w52,w8,w3,w28,w30],[w44,w8,w3,w6,w28],[w44,w8,w6,w28],[w44,w19,w8,w28],[w53,w0,w8,w3,w28],[w0,w3,w6,w28,w31],[w0,w8,w6,w28,w45],[w0,w8,w3,w28,w55],[w38,w0,w8,w3,w28],[w0,w8,w6,w46,w28],[w53,w0,w8,w6,w28],[w0,w6,w28,w31],[w0,w8,w6,w28,w55],[w38,w0,w8,w6,w28],[w56,w0,w8,w3,w28],[w42,w0,w8,w3,w28],[w59,w0,w8,w3,w28],[w60,w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 16) (nx := s27_x_3) (decHints s27_P 138 [0xb04b040b13b000b2,0x5b5564b30911292c,0x1b4306b025b386b2,0x78b0e6a76447b044,0x1b688661e464559b,0xb6334400ab0e6a,0x2e52b4034b4ab8b3,0xb40e8db2b8772b86,0xb7b200bb011b2152,0xeb75577a75b5219c,0x3fbeb9b127bb2211,0xbb1]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 40 = s27_d_4.length := by decide +kernel
def s27_d_5 : List (List Nat) := [[w0,w8,w16,w3,w28],[w0,w8,w3,w11,w28],[w0,w8,w3,w28,w30],[w8,w3,w28,w30],[w44,w8,w3,w28],[w0,w8,w3,w6,w28],[w0,w8,w6,w28],[w19,w0,w8,w28],[w0,w8,w3,w28,w31],[w0,w8,w3,w28,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 40) (nx := s27_x_4) (decHints s27_P 223 [0x3b1223230b0e2322,0xe1311cb305b9014b,0x1317b23b211b36b0,0x36b3630b308ba0ac,0xdbab9b0e0303004,0xb430eb1a140bb292,0xc60e03c002c461cf,0xec4dc4041e0cc6b,0xbfc5c4c2b0308e30,0x3b3151b1525e06c2,0x27c2e12114cfb0d3,0x1e201d0c0718c121,0x5c51c9b53d52d525,0x5d4d70e29c220e17,0x2cab81e21e125e17,0x3003c0db1e26d6c8,0xe0200229c7c27d39,0x9d3a300208d10c10,0x11e0100ad20c218c]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 10 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 10) (nx := s27_x_5) (decHints s27_P 28 [0xb394b0133b1230b2,0x2a07b121b6b105,0x18b]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 0x56fc56fc56fc56fc
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,4,5,6,7,9,10,12,14],[0,1,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x4000]
def s28_QM : List Nat := [0x1,0x2,0x100,0x800,0x2000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x7e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0x1232123212321232
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,4,5,9,12],[0,2,3,6,7,8,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x10,0x20,0x200,0x1000]
def s29_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x100,0x400,0x800,0x2000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x7e0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 0x5f085f085f085f08
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,8,9,10,11,12,14],[0,1,2,4,5,6,7,13,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x8,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x2000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x7404740474047404
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s31_B s15_B s15_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,10,12,13,14],[0,1,3,4,5,6,7,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x4,0x400,0x1000,0x2000,0x4000]
def s31_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[1,2,3,0]]
def s31_d_3 : List (List Nat) := [[w25,w8,w3,w28],[w0,w8,w63,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 2 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 2) (nx := s31_x_3) (decHints s31_P 4 [0x3210]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0x7626762676267626
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
def s32_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0x5555555555555555,3,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,2)]),(1,[(3,0,2)]),(0,[(0,1,2)]),(1,[(3,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,5,9,10,12,13,14],[0,3,4,6,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x2,0x4,0x20,0x200,0x400,0x1000,0x2000,0x4000]
def s32_QM : List Nat := [0x1,0x8,0x10,0x40,0x80,0x100,0x800,0x8000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,2,3,8,9,10,11,1,4,5,6,7,12,13,14]]
def s32_d_1 : List (List Nat) := [[w69,w20],[w9,w70],[w0,w71]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_1 : LevelN true s32_T 1 s32_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 0) rfl rfl (by decide +kernel)
def s32_x_1 := toC16 s32_d_1
theorem s32_n_1 : 3 = s32_d_1.length := rfl
def s32_d_2 : List (List Nat) := [[w64,w0,w20],[w9,w0,w63],[w72,w0,w20],[w73,w9,w0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_2 : LevelN true s32_T 2 s32_d_2 := levelStep_fast (nl := 3) (nx := s32_x_1) (decHints s32_P 6 [0x455343]) s32_cfg s32_l_1 s32_n_1 rfl (by decide +kernel)
def s32_x_2 := toC16 s32_d_2
theorem s32_n_2 : 4 = s32_d_2.length := rfl
def s32_d_3 : List (List Nat) := [[w0,w20,w3,w28],[w9,w0,w3,w28],[w12,w0,w20,w28],[w12,w9,w0,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 4) (nx := s32_x_2) (decHints s32_P 4 [0x6543]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 4 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w0,w8,w16,w3,w28],[w25,w0,w8,w3,w28],[w0,w8,w11,w28],[w12,w0,w8,w3,w28],[w12,w0,w8,w28],[w0,w13,w8,w3,w28],[w19,w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 4) (nx := s32_x_3) (decHints s32_P 23 [0x5119817043112212,0xba22986]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 7 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 7) (nx := s32_x_4) (decHints s32_P 23 [0xe07001b615124232,0x75e03b112b0]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 0x5606560656065606
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s33_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s33_B s15_B s15_L (by decide +kernel)
def s33_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)]),(1,[(1,1,2)]),(0,[(1,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,9,10,12,14],[0,3,4,5,6,7,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x4,0x200,0x400,0x1000,0x4000]
def s33_QM : List Nat := [0x1,0x8,0x10,0x20,0x40,0x80,0x100,0x800,0x2000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,2,5,7,1,9,6,8,3,4]]
def s33_d_2 : List (List Nat) := [[w74,w11,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_2 : LevelN true s33_T 2 s33_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0x2]) s33_cfg (LevelN_nil true s33_T 1) rfl rfl (by decide +kernel)
def s33_x_2 := toC16 s33_d_2
theorem s33_n_2 : 1 = s33_d_2.length := rfl
def s33_d_3 : List (List Nat) := [[w0,w11,w6,w28],[w0,w20,w3,w28],[w12,w0,w6,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 1) (nx := s33_x_2) (decHints s33_P 3 [0x223]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 3 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w0,w8,w3,w11,w28],[w12,w0,w8,w3,w28],[w0,w3,w6,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 3) (nx := s33_x_3) (decHints s33_P 20 [0x6116253540174039,0x261e2]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 3 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 3) (nx := s33_x_4) (decHints s33_P 20 [0x5110e040078381e1,0x45e00e1]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 0x1202120212021202
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s34_B s7_B s7_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,9,12],[0,2,3,4,5,6,7,8,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2,0x200,0x1000]
def s34_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x800,0x2000,0x4000,0x8000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 8191 3 13 8192 67117057 549755813887 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x7e0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 0x3f083f083f083f08
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,8,9,10,11,12,13],[0,1,2,4,5,6,7,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x8,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x4000,0x8000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 0x702070207020702
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,8,9,10],[0,2,3,4,5,6,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x2,0x100,0x200,0x400]
def s36_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 4095 4 12 4096 68736258049 281474976710655 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 0x1302130213021302
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,8,9,12],[0,2,3,4,5,6,7,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x100,0x200,0x1000]
def s37_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 4095 4 12 4096 68736258049 281474976710655 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_3 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T : Nat := 0x3e3a3e3a3e3a3e3a
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s38_B s11_B s11_L (by decide +kernel)
def s38_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,3,4,5,9,10,11,12,13],[0,2,6,7,8,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x2,0x8,0x10,0x20,0x200,0x400,0x800,0x1000,0x2000]
def s38_QM : List Nat := [0x1,0x4,0x40,0x80,0x100,0x4000,0x8000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x5e0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 0x6c206c206c206c20
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s39_B s5_B s5_L (by decide +kernel)
def s39_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[5,10,11,13,14],[0,1,2,3,4,6,7,8,9,12,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x20,0x400,0x800,0x2000,0x4000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x80,0x100,0x200,0x1000,0x8000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x4e0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 0x6e2a6e2a6e2a6e2a
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s40_B s12_B s12_L (by decide +kernel)
def s40_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,3,5,9,10,11,13,14],[0,2,4,6,7,8,12,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x2,0x8,0x20,0x200,0x400,0x800,0x2000,0x4000]
def s40_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x1000,0x8000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x5e0]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 0x1e121e121e121e12
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s41_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s41_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s41_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s41_B s15_B s15_L (by decide +kernel)
def s41_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(0,[(1,1,2)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,4,9,10,11,12],[0,2,3,5,6,7,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x2,0x10,0x200,0x400,0x800,0x1000]
def s41_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80,0x100,0x2000,0x4000,0x8000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0,2,4,7,1,8,5,9,3,6]]
def s41_d_2 : List (List Nat) := [[w65,w16,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_2 : LevelN true s41_T 2 s41_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 1 [0x2]) s41_cfg (LevelN_nil true s41_T 1) rfl rfl (by decide +kernel)
def s41_x_2 := toC16 s41_d_2
theorem s41_n_2 : 1 = s41_d_2.length := rfl
def s41_d_3 : List (List Nat) := [[w16,w3,w6,w28],[w7,w16,w3,w28],[w27,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 1) (nx := s41_x_2) (decHints s41_P 3 [0x223]) s41_cfg s41_l_2 s41_n_2 rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 3 = s41_d_3.length := rfl
def s41_d_4 : List (List Nat) := [[w8,w16,w3,w28],[w0,w8,w3,w6,w28],[w7,w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 3) (nx := s41_x_3) (decHints s41_P 20 [0x409362261e265311,0x54017]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 3 = s41_d_4.length := rfl
def s41_d_5 : List (List Nat) := [[w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 3) (nx := s41_x_4) (decHints s41_P 19 [0x1e087581e04e1311,0xe040e04]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 0x1c0858001c0858
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xcccccccccccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) s42_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s42_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s42_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s42_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s42_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s42_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s42_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s42_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (0x4444444444444444,4,[2,3,4],false) := mkSlice (w := 2) s42_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SliceProp true s42_R s42_T (0xcccc0000cccc,4,[0,2,3],false) := mkSlice (w := 2) s42_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_13 : SliceProp true s42_R s42_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false) := mkSlice (w := 2) s42_B s6_B s6_L (by decide +kernel)
def s42_Z : List SliceD := [(0xcccccccccccccccc,7,[0,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0x55005500550055,4,[1,2,4],false),(0xff000000ff,4,[0,1,2],false),(0xff000000ff0000,4,[0,1,2],false),(0x4444444444444444,4,[2,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0xcccc0000cccc,4,[0,2,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_13
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(3,0,1)]),(0,[(1,0,1),(1,0,2)]),(0,[(1,0,1)]),(9,[(3,0,2)]),(7,[(0,0,2)]),(0,[(3,0,1),(1,0,3)]),(0,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(3,2,3),(1,0,2)]),(0,[(1,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(2,1,2),(3,2,3)]),(0,[(1,1,3)]),(12,[(2,1,2)]),(0,[(2,1,3)]),(0,[(1,2,3)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[3,4,6,11,18,19,20],[0,1,2,5,7,8,9,10,12,13,14,15,16,17,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x8,0x10,0x40,0x800,0x40000,0x80000,0x100000]
def s42_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 31 31 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[2,4,3,7,1,10,11,5,9,8,0,12,6,13,16,14],[17,24,33,37,43,32,36,42,35,40,41,25,31,34,39,45],[54,15,21,20,38,57,66,23,79,19,44,46,56,58,59,60],[61,62,65,47,48,50,51,53,28,63,69,70,73,27,49,52],[55,67,68,71,74,80,82,84,87,91,29,18,64,72,75,76],[77,78,81,83,85,86,88,89,90,99,26,100,104,30,22,92],[93,94,95,96,97,98,101,102,103]]
def s42_d_3 : List (List Nat) := [[w75,w76,w3,w77],[w78,w79,w28,w77],[w78,w12,w80,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 0 []) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
def s42_x_3 := toC16 s42_d_3
theorem s42_n_3 : 3 = s42_d_3.length := rfl
def s42_d_4 : List (List Nat) := [[w7,w0,w80,w28,w51],[w0,w81,w80,w3,w28],[w54,w37,w7,w0,w77],[w37,w7,w0,w80,w28],[w82,w54,w37,w0,w3],[w7,w25,w28,w83,w77],[w7,w0,w80,w28,w83],[w12,w84,w76,w3,w28],[w76,w85,w3,w28,w77],[w79,w76,w3,w28,w77],[w12,w86,w76,w28,w77],[w78,w12,w76,w28,w77],[w87,w12,w76,w3,w28],[w78,w12,w8,w28,w77],[w12,w88,w8,w28,w77],[w89,w12,w80,w8,w28],[w0,w76,w3,w90,w77],[w91,w3,w92,w28,w77],[w93,w76,w3,w28,w77],[w0,w80,w3,w92,w28],[w94,w0,w76,w3,w77],[w78,w91,w3,w28,w77],[w78,w95,w0,w28,w77],[w78,w0,w80,w3,w28],[w0,w96,w76,w3,w28],[w97,w0,w80,w3,w28],[w7,w25,w59,w28,w77],[w7,w59,w0,w80,w28],[w98,w0,w80,w3,w28],[w54,w7,w0,w69,w77],[w7,w0,w69,w80,w28],[w82,w54,w0,w69,w3],[w99,w7,w0,w80,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 3) (nx := s42_x_3) (decHints s42_P 18 [0x7b7b67bab5ab1c5a,0xe1b87bababa5]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 33 = s42_d_4.length := by decide +kernel
def s42_d_5 : List (List Nat) := [[w8,w3,w11,w100,w77],[w101,w8,w3,w11,w28,w77],[w101,w8,w3,w28,w77],[w8,w3,w11,w28,w83,w77],[w8,w3,w11,w30,w45,w77],[w37,w8,w3,w11,w30,w77],[w102,w8,w3,w11,w30,w77],[w8,w3,w103,w11,w28,w77],[w59,w8,w3,w11,w28,w77],[w37,w0,w8,w3,w45,w77],[w104,w8,w3,w11,w28,w77],[w37,w0,w8,w3,w51,w77],[w59,w8,w3,w28,w51,w77],[w0,w13,w8,w28,w51,w77],[w7,w0,w8,w28,w51,w77],[w0,w81,w8,w3,w28,w77],[w105,w0,w8,w3,w28,w77],[w0,w80,w8,w3,w28,w51],[w82,w0,w8,w3,w28,w51],[w106,w0,w8,w3,w28,w77],[w0,w107,w8,w3,w28,w77],[w37,w0,w13,w8,w28,w77],[w37,w7,w0,w8,w28,w77],[w54,w37,w0,w8,w3,w77],[w37,w0,w80,w8,w3,w28],[w82,w37,w0,w8,w3,w28],[w37,w102,w0,w8,w3,w77],[w25,w8,w3,w28,w83,w77],[w0,w13,w8,w28,w83,w77],[w7,w0,w8,w28,w83,w77],[w0,w108,w8,w3,w28,w77],[w109,w0,w8,w3,w28,w77],[w0,w80,w8,w3,w28,w83],[w82,w0,w8,w3,w28,w83],[w72,w102,w0,w8,w3,w77],[w12,w104,w8,w3,w28,w77],[w12,w84,w8,w3,w28,w110],[w12,w76,w3,w28,w77],[w87,w12,w8,w3,w28,w110],[w89,w12,w8,w3,w28,w77],[w89,w12,w8,w28,w77],[w12,w111,w8,w3,w28,w77],[w12,w8,w3,w112,w28,w77],[w59,w8,w3,w30,w45,w77],[w0,w86,w76,w3,w28,w77],[w0,w76,w3,w92,w28,w77],[w78,w0,w76,w3,w28,w77],[w95,w0,w76,w3,w28,w77],[w87,w0,w76,w3,w28],[w89,w104,w8,w3,w28,w77],[w78,w0,w8,w3,w28,w77],[w0,w88,w8,w3,w28,w77],[w89,w0,w80,w8,w3,w28],[w113,w0,w8,w3,w28,w77],[w97,w0,w8,w3,w28,w77],[w25,w59,w8,w3,w28,w77],[w59,w0,w13,w8,w28,w77],[w7,w59,w0,w8,w28,w77],[w59,w0,w80,w8,w3,w28],[w82,w59,w0,w8,w3,w28],[w0,w69,w8,w3,w45,w77],[w98,w0,w8,w3,w28,w77],[w114,w0,w8,w3,w28,w77],[w0,w69,w13,w8,w28,w77],[w7,w0,w69,w8,w28,w77],[w54,w0,w69,w8,w3,w77],[w0,w69,w80,w8,w3,w28],[w82,w0,w69,w8,w3,w28],[w102,w0,w69,w8,w3,w77],[w115,w0,w8,w3,w28],[w99,w0,w13,w8,w3,w77],[w99,w7,w0,w8,w3,w77],[w99,w0,w80,w8,w3],[w87,w0,w116,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 33) (nx := s42_x_4) (decHints s42_P 174 [0xa8431435566111e5,0xbaab1cab1c0ea60e,0xbbb2db2cdb7ba2c7,0xb3c9c6328b01f8bb,0xeccbfb9c65b5b55e,0xcfc0e69b665b9b65,0xdfb50b4060d5b5b4,0xbd8ad30f59d0b288,0xccdcb40f20b50b25,0xb5560b5cd52eb55,0x6889b660b882250f,0x1d40da5c04c5cfc0,0x1f1b1da2dac1baca,0xa5d4d1b43d41b2d0,0x6d1b5d1ba3d6d4d4,0x669988eddd0b0b24,0x222b0b60beddd22]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 74 = s42_d_5.length := by decide +kernel
def s42_d_6 : List (List Nat) := [[w117,w0,w3,w28,w77],[w0,w8,w3,w100,w77],[w0,w8,w3,w28,w118],[w119,w0,w8,w3,w28],[w17,w8,w3,w11,w28,w77],[w12,w0,w8,w3,w11,w28,w77],[w12,w8,w3,w11,w28,w77],[w8,w3,w11,w28,w30,w77],[w44,w8,w3,w11,w28,w77],[w0,w8,w3,w11,w28,w45,w77],[w64,w0,w8,w3,w11,w28,w77],[w0,w8,w120,w3,w11,w28,w77],[w87,w0,w8,w3,w11,w28,w77],[w0,w8,w3,w11,w28,w51,w77],[w0,w8,w3,w28,w51,w77],[w37,w0,w8,w3,w11,w28,w77],[w37,w0,w8,w3,w28,w77],[w0,w8,w3,w121,w11,w28,w77],[w122,w0,w8,w3,w11,w28,w77],[w102,w0,w8,w3,w11,w28,w77],[w18,w12,w8,w3,w28,w77],[w12,w0,w8,w3,w28,w83,w77],[w0,w8,w3,w28,w83,w77],[w72,w0,w8,w3,w28,w77],[w12,w0,w84,w8,w3,w28,w77],[w12,w8,w3,w28,w77,w110],[w123,w12,w8,w3,w28,w77],[w12,w0,w8,w3,w28,w45,w77],[w87,w12,w0,w8,w3,w28,w77],[w102,w12,w0,w8,w3,w28,w77],[w0,w8,w3,w30,w45,w77],[w102,w0,w8,w3,w30,w77],[w0,w8,w3,w124,w28,w77],[w0,w8,w125,w3,w28,w77],[w0,w8,w3,w28,w126],[w0,w8,w3,w28,w127],[w0,w8,w3,w128,w28,w77],[w129,w0,w8,w3,w28,w77],[w0,w76,w3,w28,w77],[w87,w0,w8,w3,w28,w110],[w0,w8,w130,w3,w28,w77],[w89,w0,w8,w3,w28,w77],[w0,w8,w3,w112,w28,w77],[w0,w8,w131,w3,w28,w77],[w0,w8,w3,w132,w77],[w0,w8,w3,w28,w45,w51,w77],[w59,w0,w8,w3,w28,w45,w77],[w59,w0,w8,w3,w28,w77],[w64,w0,w8,w3,w45,w77],[w64,w0,w69,w8,w3,w28,w77],[w0,w69,w8,w3,w28,w77],[w64,w102,w0,w8,w3,w77],[w0,w8,w3,w133,w28,w77],[w0,w8,w120,w3,w28,w134],[w99,w0,w8,w3,w77],[w0,w116,w3,w28,w77],[w135,w87,w0,w8,w3,w28],[w0,w104,w8,w3,w28,w77],[w104,w8,w3,w28,w77],[w136,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 74) (nx := s42_x_5) (decHints s42_P 1165 [0xbe13e51e375571e1,0x2e11e36767337337,0x75570e166e11c115,0xe3676737373e51e3,0x521e375571e29e11,0x58e05e23373371e2,0x7371e375579e15e0,0xe11c317bab170e13,0x772ca5e166111e51,0xe6c31e6c66112e2b,0x34bb4337373db110,0x9c1718b311884744,0x1db8844113e51131,0xb633714134eb433c,0x4cb0e33c2020201f,0xda8da0d4cfc9b0e3,0x4710220cb0e330f9,0xbdaaad47343cb3bb,0xf1e302203cb4114,0xc33eb1d50f5c3cd4,0x8b80806026fb062a,0xe1671517b7120ac4,0x7732c67730e57730,0x5b34341e32c32d34,0x11feda6da5d4d3d3,0xa737022077414177,0x772b3022030e72ba,0x3770e2b32b735b73,0xb115560f1bc7027d,0xc00bc60060f605b5,0x6fd0e670f6ec60ee,0x21f0e13380f600f6,0x33115561e110f51,0x1bc633740e31e50,0x27d415b7080fd62,0xf131440e3db37c33,0x884437373e7c3890,0x1988913919971131,0x34438b32f3442122,0x12323987d3890e39,0x155a5a0e50e14141,0x7145102204334331,0x57a5a71611711414,0xe17302204734110e,0x31e2521e31e51e29,0xe31e53e0be15e21e,0x12115e01e3051e01,0x330050a5a0e50112,0x72112031e0433400,0x111e04734005aa,0x5665cc6500735057,0xf1e2523e870f6566,0xc21e861f51f41f31,0xe282dc2e21e81e2c,0xb2030200b0110e01,0x22dc20b0099fd660,0xba2ba77601019227,0x78071e2047840e22,0x71f160e0a0f170e2,0x60220488422b0faa,0x88281f8880f00f0e,0xf10101010f0e122,0x42e25a5a0e512131,0x70e1010320220433,0x22047340e2557a5a,0x21e31e51e29e1220,0xeb39b35e21e31e25,0x39b39b90f3174341,0x4130e43191faac0f,0xe33c3a1f30220473,0xd1fc1fb1fd0f35b1,0x42e2b737a1e47e0f,0x77347e0f17799784,0x4352faa42f337373,0x62f0220433441314,0xe0fa2f92f82f372f,0x47de1f90e28e1f33,0x1e34499898992284,0x60b9989889f1ff1f,0x60a0ba0b00990077,0x61e04994061212,0x7902f20092020b0b,0x25e61e2997e82200,0xd2f2ddc2fddb2f1e,0x1e21e876671e65e2,0x1e2f0f21e872b0b7,0x2e212f2e2887887,0x290012f0b1e2602f,0x60b60b600200b0e0,0xbaa0b1e01e9bc6fb,0xe0b62e0499412210,0xb1e01e9bca0f661,0xe01e900b1e01e91e,0x1e31e50e0100be15,0xe033e01e3051e0]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
theorem s42_n_6 : 60 = s42_d_6.length := by decide +kernel
def s42_d_7 : List (List Nat) := [[w17,w0,w8,w3,w28,w77],[w0,w8,w3,w11,w28,w77],[w18,w0,w8,w3,w28,w77],[w12,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w30,w77],[w44,w0,w8,w3,w28,w77],[w137,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w77,w110],[w123,w0,w8,w3,w28,w77],[w138,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w45,w77],[w64,w0,w8,w3,w28,w77],[w0,w8,w120,w3,w28,w77],[w0,w8,w3,w28,w77,w134],[w135,w0,w8,w3,w28,w77],[w87,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w77,w139],[w102,w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 60) (nx := s42_x_6) (decHints s42_P 1176 [0x4b111c511a1aa4e1,0x1101441e1ab31141,0x1152e12c011217b2,0x1e375570e167e1db,0x1e367673373373e5,0xbb8bbb11db115151,0x616133c19c318b4b,0xa53b3b53b3b53b3b,0x53b3b33b53a53b3b,0x6cb3fbeb30e153b6,0xd438d0d4cfc439b6,0x1ad363030f262609,0x131413b1151a1a3e,0xbd7e10121210140e,0x33e51e31e54e1311,0xb73b8bbb1e31e63e,0xf470e14b2ba7a54,0xf272607435c7cd4,0x8bbb114b5154b105,0x6ac11d613131bd11,0x4b34b5374b2b54b7,0xd767372d754b654b,0x318c311b314d3633,0x18312e411e43319c,0x48c1e41b8c1b8c33,0x1b8c9a1b8c3a1b33,0xc0e30e45d441b8c8,0x2e41449889335c34,0xe10e4032323036d,0x11f0e1ed0e151a1a,0xc011217d21101414,0x10e40e13c1152e1b,0x41b51b50e18110e4,0x8891e41b581b591e,0x50a0a0e02001e49,0x304070f0e060f0e,0xe52e0109e10e040e,0x33e01e3051e01e31,0xd616615610b510e0,0xc2e0220103818311,0xe2cc038835cc5c,0x83a2a0e2a2fd2cc2,0xe280f200f00e2038,0x40e24200e23021f2,0x52a2a0e20e00e282,0x224290f0e210f0e2,0x15110e2441e231f3,0x1022000e1311ac5e,0x1e300e2501e31e50,0xe0200300e200220,0x4060e060e060a0a,0x616151510e040e09,0x350b50b012e03131,0x6003993061e0399,0x3eb336b1b1b3034e,0xc41f130e45d442d3,0xb6b938361f51f134,0x6b6b1e41b6b6b1b6,0x81b6b9a1b6b6ba1b,0x1e892e4dc1e41b6b,0x92828091e4dc449,0xc7135c771fa0f17,0x74dc1e40c2ba7a1b,0x370c1b1b30927280,0xb0c793831e4733fb,0xb0c940c1e470c2b1,0x870e4dc0e41b0c81,0xb60b6b0f2e49878,0x976cb7001081f0e0,0xb0b7a00b0a4e01e,0x4020e00b1e01e97,0xc0f097970e040e09,0x600e2098895e66e0,0xb20f0b20f62e212,0x20f200e220f09889,0xc0f091e89a0e2a2,0xe24242800e23e022,0x10e263e291f28240,0xa1ff0f22a2aa1e2,0x1e60e240e282420e,0xb0b7022098897667,0x8700e2f0f0988972,0x2200d0f022009878,0xd1f11e0c1fb1f2e0,0x90402000b0a0a0e0,0x9b60b60b60e040e0,0xb0e000f001e93d6,0xe01e900b1e01e91e,0x1b1b30e090e0d0f2,0x1200e2301e463636,0xe41b22f1b22f92e2,0x4a0e2a29200e2901,0xe492e292900e201e,0x10e080e00e404403,0x80e080e080a0a0e0,0x3ad30b1b1b31e404,0xb031e00e46d444d,0xe4081e01e41b0b1b,0x400e40e08004b0f1,0xe]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_x_7 := toC16 s42_d_7
theorem s42_n_7 : 18 = s42_d_7.length := rfl
def s42_d_8 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelN true s42_T 8 s42_d_8 := levelStep_fast (nl := 18) (nx := s42_x_7) (decHints s42_P 28 [0xbbdb42c7bab1c1ea,0xbfb4beaeb3c9c8b4,0x9d48d40d4cfc9b4c]) s42_cfg s42_l_7 s42_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 9 := lowSearch s42_B s42_l_8 (by decide +kernel)

def s43_T : Nat := 0x131c5f58131c5f58
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xcccccccccccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) s43_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s43_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s43_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s43_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_4 : SliceProp true s43_R s43_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s43_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_5 : SliceProp true s43_R s43_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s43_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_6 : SliceProp true s43_R s43_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s43_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_7 : SliceProp true s43_R s43_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s43_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_8 : SliceProp true s43_R s43_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s43_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_9 : SliceProp true s43_R s43_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s43_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_10 : SliceProp true s43_R s43_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s43_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_11 : SliceProp true s43_R s43_T (0x505050505050505,4,[1,3,4],false) := mkSlice (w := 0) s43_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_12 : SliceProp true s43_R s43_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s43_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_13 : SliceProp true s43_R s43_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s43_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_14 : SliceProp true s43_R s43_T (0x4444444444444444,4,[2,3,4],false) := mkSlice (w := 2) s43_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_15 : SliceProp true s43_R s43_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s43_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_16 : SliceProp true s43_R s43_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s43_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_17 : SliceProp true s43_R s43_T (0xcccc0000cccc,4,[0,2,3],false) := mkSlice (w := 2) s43_B s9_B s9_L (by decide +kernel)
def s43_Z : List SliceD := [(0xcccccccccccccccc,7,[0,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xffff0000ffff,5,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0x55005500550055,4,[1,2,4],false),(0xff000000ff,4,[0,1,2],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x505050505050505,4,[1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xff000000ff0000,4,[0,1,2],false),(0x4444444444444444,4,[2,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xcccc0000cccc,4,[0,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_17
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(1,0,1)]),(0,[(2,0,1),(1,1,2)]),(15,[(1,1,2)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(3,[(1,2,3)]),(17,[(1,1,2)]),(0,[(3,1,2)])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[3,4,6,8,9,10,11,12,14,18,19,20,24,25,28],[0,1,2,5,7,13,15,16,17,21,22,23,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x40000,0x80000,0x100000,0x1000000,0x2000000,0x10000000]
def s43_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x2000,0x8000,0x10000,0x20000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 26 26 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[1,2,4,5,3,8,9,6,11,0,12,7,10,13,22,14],[23,20,16,19,15,26,28,17,24,18,27,29,30,25,31,32],[21,33,34,35,36]]
def s43_d_6 : List (List Nat) := [[w18,w0,w8,w45,w77],[w0,w8,w3,w28,w127],[w102,w0,w8,w3,w45,w77],[w0,w8,w3,w140,w45,w77],[w141,w0,w8,w3,w45,w77],[w104,w8,w3,w28,w77],[w136,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 177 [0x5aae500e502e50e1,0x1b8b8b1b8b1b8b1e,0x1e29e31e6b1b8b8b,0x585524b1e21e51e8,0x2b0b0b656a55e20e,0x1462b411662b2b61,0xb42b46002b655001,0xbdb0b665b65a56b6,0x2b665b6601015b60,0x68566aa650e65b66,0x662b62b2b6db0b0b,0x9e765b1e65b66b6b,0x27b1e21e68aa81e2,0x23229e35e20e6a66,0x5524b1e21e51e80e,0x5e20e58]) s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
def s43_x_6 := toC16 s43_d_6
theorem s43_n_6 : 7 = s43_d_6.length := rfl
def s43_d_7 : List (List Nat) := [[w0,w8,w3,w11,w28,w77],[w18,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w30,w77],[w44,w0,w8,w3,w28,w77],[w137,w0,w8,w3,w28,w77],[w138,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w45,w77],[w0,w8,w3,w45,w77],[w65,w0,w8,w3,w77],[w87,w0,w8,w3,w28,w77],[w102,w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 7) (nx := s43_x_6) (decHints s43_P 602 [0x373732e131e17373,0xb590e797871e1737,0x1b7b9b1beb7b5eb1,0x270780e7077e1311,0x30e17b59b5274747,0xe35303131a39390e,0xe11e32343432300,0xb4b1e51e15e30e13,0x1ab50e11b4b4b1b4,0x77375373731e55e,0xba0b873732e031e,0xb5c690e797571e0,0xe7170e0a000b7b2b,0x271e030068a65710,0x39390e30e0274747,0x32303010e383134b,0xe086e3fb23343443,0xe00b80b81e30e030,0x8000b4b2b0b4b61,0x90e20e41e068860e,0x20210e282124b292,0x823e49e342400e25,0xe58551e4241e51e,0xa2129b29290e28e4,0x342400e2620210e2,0x2e42473737373737,0xa651e42456658aa8,0xb0b51e42422e4656,0x50080a0e0151e1a0,0xe01e165a57a357a3,0xb90b3b3b003b01b0,0xb3b2b0b3b690b3b3,0xe01001e14e011e00,0x42b42b26bb0e05b0,0xa81ab1e1a1b1b826,0xb3b1b3b1e1a8a8a8,0xe01b3b3b1b3b3b1,0x19e01c5b5b0c1e1,0x165a51e1a0b0b51e,0x1e10b2c2b0b2c61e,0x90e24c31e23c71e2,0xe26202141cb292,0x41e61e1a1b1b80e1,0xe11e4241e61e122e,0x30e270e21e40e146,0xe22b2122b29290e2,0xb57b0b0b51e04010,0xcb0bcb1e41e07b57,0xe0bb001e4241e00b,0xe040e01e40]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_x_7 := toC16 s43_d_7
theorem s43_n_7 : 11 = s43_d_7.length := rfl
def s43_d_8 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_8 : LevelN true s43_T 8 s43_d_8 := levelStep_fast (nl := 11) (nx := s43_x_7) (decHints s43_P 30 [0xc00cbb01fbab11e9,0xc016c4c0be93c441,0x9c0408c1417]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 9 := lowSearch s43_B s43_l_8 (by decide +kernel)

def s44_T : Nat := 0x5f5808585f580858
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s44_B s32_B s32_L (by decide +kernel)
def s44_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[3,4,6,11,19,20,22,24,25,26,27,28,30],[0,1,2,5,7,8,9,10,12,13,14,15,16,17,18,21,23,29,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x8,0x10,0x40,0x800,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000]
def s44_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x200000,0x800000,0x20000000,0x80000000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_6 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0x1cfe0]) s44_cfg (LevelN_nil true s44_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 7 := lowSearch s44_B s44_l_6 (by decide +kernel)

def s45_T : Nat := 0x131c001c131c001c
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s45_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_1 : SliceProp true s45_R s45_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s45_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_2 : SliceProp true s45_R s45_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s45_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_3 : SliceProp true s45_R s45_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s45_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_4 : SliceProp true s45_R s45_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s45_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_5 : SliceProp true s45_R s45_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s45_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_6 : SliceProp true s45_R s45_T (0x555500005555,4,[1,2,3],false) := mkSlice (w := 0) s45_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_7 : SliceProp true s45_R s45_T (0x505050505050505,4,[1,3,4],false) := mkSlice (w := 0) s45_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_8 : SliceProp true s45_R s45_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s45_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_9 : SliceProp true s45_R s45_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s45_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_10 : SliceProp true s45_R s45_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s45_B s2_B s2_L (by decide +kernel)
def s45_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0x555500005555,4,[1,2,3],false),(0x505050505050505,4,[1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xff000000ff,4,[0,1,2],false),(0xff000000ff0000,4,[0,1,2],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_10
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(8,[(0,1,2)]),(2,[(0,2,3)]),(2,[(3,0,1)]),(9,[(3,0,2)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2)]),(1,[(1,0,2)]),(1,[(1,0,2),(1,1,2)]),(1,[(1,1,2)]),(0,[(1,2,3)])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[2,3,4,18,19,20,24,25,28],[0,1,5,6,7,8,9,10,11,12,13,14,15,16,17,21,22,23,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x4,0x8,0x10,0x40000,0x80000,0x100000,0x1000000,0x2000000,0x10000000]
def s45_QM : List Nat := [0x1,0x2,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 21 21 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[2,5,7,9,4,3,0,1,6,8,11,13,21,23,24,14],[22,10,27,12,25,26,29,30,15,18,28,16,17,31,19,32],[20,33]]
def s45_d_4 : List (List Nat) := [[w8,w20,w3,w142,w28],[w42,w12,w8,w28,w77],[w12,w8,w3,w28,w143],[w38,w0,w8,w3,w142]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 0 []) s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide +kernel)
def s45_x_4 := toC16 s45_d_4
theorem s45_n_4 : 4 = s45_d_4.length := rfl
def s45_d_5 : List (List Nat) := [[w8,w16,w3,w142,w28],[w8,w20,w3,w28,w77],[w12,w8,w3,w28,w31,w77],[w144,w12,w8,w3,w28],[w12,w8,w3,w142,w28],[w0,w8,w6,w28,w45,w77],[w0,w8,w3,w28,w55,w77],[w38,w0,w8,w3,w28,w77],[w0,w8,w3,w6,w142,w28],[w0,w8,w3,w31,w45,w77],[w42,w0,w8,w3,w28,w77],[w60,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w143]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := levelStep_fast (nl := 4) (nx := s45_x_4) (decHints s45_P 78 [0x122440e1a88baa18,0xe185b24b11b770b,0x111b0b4b8110b4b8,0x66547db0291182b8,0x46b03eb3b318a3b5,0x5332b888b65475b7,0x665]) s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_x_5 := toC16 s45_d_5
theorem s45_n_5 : 13 = s45_d_5.length := rfl
def s45_d_6 : List (List Nat) := [[w8,w16,w3,w28,w77],[w12,w8,w3,w28,w77],[w0,w8,w3,w6,w28,w77],[w0,w8,w3,w28,w31,w77],[w144,w0,w8,w3,w28],[w0,w8,w3,w28,w45,w77],[w0,w8,w3,w142,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_6 : LevelN true s45_T 6 s45_d_6 := levelStep_fast (nl := 13) (nx := s45_x_5) (decHints s45_P 217 [0x929e424ae09000e7,0xe45b441e11b2e192,0xb2b0b1e25e40e70,0x19b2e11e23b2e14b,0x947472722009021e,0x7b32ab1e02020e04,0xb1c000cbb56653fb,0x330e03030e047472,0x550e3002c27b23cb,0x36e50e62e5666b6,0x3e018183b181883e,0x1e23c0e291e30e03,0xb03cb2ab49474727,0x2323230e236b4c07,0x85666b65535c1e32,0x1e59b181881881b1,0xe56c55a8bbba1818,0xe61e31e51e30]) s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
def s45_x_6 := toC16 s45_d_6
theorem s45_n_6 : 7 = s45_d_6.length := rfl
def s45_d_7 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_7 : LevelN true s45_T 7 s45_d_7 := levelStep_fast (nl := 7) (nx := s45_x_6) (decHints s45_P 30 [0x1e61e75b5e71b77,0xb29b2e6303b0202b,0x1e67b2e632a]) s45_cfg s45_l_6 s45_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 8 := lowSearch s45_B s45_l_7 (by decide +kernel)

def s46_T : Nat := 0x135f0008135f0008
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s46_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s46_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s46_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_3 : SliceProp true s46_R s46_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s46_B s37_B s37_L (by decide +kernel)
def s46_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_3
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[3,16,17,18,19,20,22,24,25,28],[0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,21,23,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x8,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x10000000]
def s46_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x200000,0x800000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 4 4 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[1,3,0,2]]
def s46_d_5 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 4 [0x3210]) s46_cfg (LevelN_nil true s46_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 6 := lowSearch s46_B s46_l_5 (by decide +kernel)

def s47_T : Nat := 0x3cf80c883cf80c88
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s47_B s26_B s26_L (by decide +kernel)
def s47_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[3,7,10,11,19,20,21,22,23,26,27,28,29],[0,1,2,4,5,6,8,9,12,13,14,15,16,17,18,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [0x8,0x80,0x400,0x800,0x80000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def s47_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x40000000,0x80000000]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_6 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [0x1efe0]) s47_cfg (LevelN_nil true s47_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def s48_T : Nat := 0x376032603760326
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s48_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_1 : SliceProp true s48_R s48_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s48_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_2 : SliceProp true s48_R s48_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s48_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_3 : SliceProp true s48_R s48_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s48_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_4 : SliceProp true s48_R s48_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s48_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_5 : SliceProp true s48_R s48_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s48_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_6 : SliceProp true s48_R s48_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s48_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_7 : SliceProp true s48_R s48_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s48_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_8 : SliceProp true s48_R s48_T (0xf0f00000f0f,4,[0,1,3],false) := mkSlice (w := 0) s48_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_9 : SliceProp true s48_R s48_T (0x555500005555,4,[1,2,3],false) := mkSlice (w := 0) s48_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_10 : SliceProp true s48_R s48_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s48_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_11 : SliceProp true s48_R s48_T (0x1111111111111111,4,[2,3,4],false) := mkSlice (w := 0) s48_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_12 : SliceProp true s48_R s48_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s48_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_13 : SliceProp true s48_R s48_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s48_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_14 : SliceProp true s48_R s48_T (0x55005500550055,3,[1,2,4],false) := mkSlice (w := 0) s48_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_15 : SliceProp true s48_R s48_T (0x333300003333,3,[0,2,3],false) := mkSlice (w := 0) s48_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_16 : SliceProp true s48_R s48_T (0xf000f000f000f0,3,[0,1,4],false) := mkSlice (w := 4) s48_B s14_B s14_L (by decide +kernel)
def s48_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x3333000033330000,4,[0,2,3],false),(0x5555000055550000,4,[1,2,3],false),(0xf0f00000f0f,4,[0,1,3],false),(0x555500005555,4,[1,2,3],false),(0xff000000ff,4,[0,1,2],false),(0x1111111111111111,4,[2,3,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x55005500550055,3,[1,2,4],false),(0x333300003333,3,[0,2,3],false),(0xf000f000f000f0,3,[0,1,4],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  unfold s48_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_16
  exact absurd hs (by simp)
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(8,[(1,0,2)]),(2,[(1,0,1)]),(0,[(1,0,1),(1,0,3)]),(1,[(1,0,1),(1,0,3)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[(3,0,1)]),(6,[(1,0,2)]),(0,[(3,0,1),(1,0,3)]),(0,[(3,0,1)]),(2,[(1,0,2)]),(1,[(1,0,2),(1,0,3)]),(0,[(1,0,2),(1,0,3)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(2,[(3,0,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(3,[(1,0,1)]),(13,[(1,0,2)]),(10,[(2,1,2)]),(1,[(1,0,3)]),(0,[(1,0,3)]),(1,[(1,1,2),(1,0,3)]),(0,[(1,1,2),(1,0,3)]),(7,[(1,0,1)]),(3,[(2,1,2),(1,0,1)]),(1,[(3,1,2),(1,0,3)]),(1,[(1,0,3),(1,1,3)]),(0,[(1,0,3),(1,1,3)]),(3,[(1,1,2),(3,2,3)]),(2,[(0,1,2)]),(0,[(2,1,2),(1,0,3)]),(2,[(3,1,2)]),(11,[(0,0,2)]),(11,[(2,0,2)]),(11,[(1,1,2)]),(11,[(3,1,2)]),(8,[(2,0,2)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(3,1,2)]),(0,[(2,0,3)]),(1,[(2,0,3)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(1,[(1,1,2),(1,1,3)]),(0,[(1,1,2),(1,1,3)]),(3,[(1,0,1),(1,1,2)]),(1,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(1,2,3)]),(0,[(2,1,2)]),(13,[(2,0,2)]),(1,[(3,1,2)]),(1,[(1,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(8,[(3,0,2)]),(1,[(1,2,3)]),(0,[(1,2,3)])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[1,2,5,8,9,17,18,20,21,22,24,25],[0,3,4,6,7,10,11,12,13,14,15,16,19,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [0x2,0x4,0x20,0x100,0x200,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000]
def s48_QM : List Nat := [0x1,0x8,0x10,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x80000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 76 76 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[11,8,2,4,16,3,5,14,17,6,0,1,7,9,10,12],[13,24,50,36,32,23,18,77,81,88,34,35,80,86,33,89],[42,76,84,90,129,78,87,91,92,95,83,125,60,79,82,85],[97,99,105,113,114,116,120,121,124,126,127,128,130,137,144,146],[147,156,98,37,100,102,103,106,107,108,110,112,117,118,119,122],[133,134,48,140,141,150,152,27,159,55,45,46,38,39,93,96],[101,104,43,109,111,115,123,131,132,136,138,139,142,145,148,149],[151,154,157,162,163,168,171,40,61,94,47,135,143,153,155,160],[15,161,164,165,166,167,169,170,172,175,176,177,208,218,30,31],[74,75,53,158,173,174,19,20,25,41,44,182,185,188,189,62],[209,64,210,219,220,223,225,73,21,22,26,67,70,71,51,52],[54,68,28,29,49,178,179,180,181,183,184,186,187,190,191,192],[193,194,195,196,197,56,57,198,199,200,201,202,203,204,205,206],[207,63,65,66,211,212,213,214,215,216,217,221,222,224,226,227],[228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243],[244,245,246,247,248,58,59,69,72]]
def s48_d_3 : List (List Nat) := [[w37,w8,w145,w30],[w37,w8,w146,w30],[w147,w6,w30,w31],[w148,w6,w30,w31],[w0,w6,w149,w31],[w36,w148,w6,w28],[w6,w30,w149,w31],[w3,w150,w30,w31],[w146,w6,w30,w31],[w3,w151,w30,w31],[w36,w6,w28,w149],[w38,w8,w146,w30],[w152,w3,w30,w31],[w3,w153,w30,w31],[w3,w154,w30,w31],[w155,w3,w30,w31],[w36,w3,w149,w31],[w32,w8,w3,w149]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_3 : LevelN true s48_T 3 s48_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 3 [0x80e5c]) s48_cfg (LevelN_nil true s48_T 2) rfl rfl (by decide +kernel)
def s48_x_3 := toC16 s48_d_3
theorem s48_n_3 : 18 = s48_d_3.length := rfl
def s48_d_4_0 : List (List Nat) := [[w148,w8,w3,w28,w48],[w8,w120,w3,w34,w30],[w156,w8,w3,w34,w30],[w8,w3,w133,w28,w34],[w37,w19,w8,w30,w77],[w157,w8,w3,w30,w77],[w8,w3,w158,w30,w77],[w37,w8,w3,w30,w159],[w156,w37,w8,w3,w30],[w50,w0,w8,w160,w28],[w20,w3,w30,w31,w77],[w161,w20,w3,w30,w77],[w8,w3,w30,w162,w77],[w42,w0,w20,w28,w77],[w163,w20,w3,w28,w77],[w20,w3,w30,w162,w77],[w164,w20,w3,w30,w77],[w20,w3,w165,w28,w77],[w166,w20,w3,w28,w77],[w8,w6,w83,w30,w77],[w167,w8,w3,w30,w77],[w12,w6,w30,w31,w77],[w0,w168,w6,w28,w77],[w8,w3,w169,w30,w77],[w36,w53,w3,w28,w77],[w3,w6,w30,w31,w110],[w138,w3,w6,w30,w31],[w135,w0,w6,w30,w31],[w135,w36,w0,w6,w28],[w38,w36,w0,w3,w77],[w38,w8,w3,w30,w110],[w38,w138,w8,w3,w30],[w170,w8,w3,w30,w77],[w171,w8,w3,w30,w48],[w8,w3,w172,w30,w48],[w0,w8,w3,w154,w28],[w155,w0,w8,w3,w28],[w36,w148,w8,w3,w28],[w5,w173,w3,w30,w77],[w171,w8,w3,w30,w51],[w8,w3,w172,w30,w51],[w0,w8,w145,w28,w51],[w0,w8,w146,w28,w51],[w44,w174,w3,w30,w77],[w72,w6,w30,w31,w77],[w41,w6,w30,w31,w77],[w135,w6,w30,w31],[w3,w6,w30,w31,w159],[w156,w3,w6,w30,w31],[w64,w40,w6,w30,w77],[w38,w40,w3,w30,w77],[w64,w36,w6,w30,w77],[w135,w36,w6,w28,w30],[w38,w36,w3,w30,w77],[w175,w36,w3,w28,w77],[w38,w8,w3,w30,w159],[w156,w38,w8,w3,w30],[w36,w3,w39,w30,w77],[w156,w8,w3,w39,w30],[w156,w7,w3,w30,w31],[w29,w30,w31,w77],[w40,w120,w3,w30,w31],[w36,w120,w3,w30,w31],[w135,w36,w3,w30,w31],[w3,w176,w30,w31,w77],[w177,w3,w30,w31,w77],[w174,w3,w30,w31,w77],[w8,w178,w3,w30,w77],[w8,w41,w30,w55,w77],[w8,w41,w120,w30,w31],[w42,w8,w120,w30,w31],[w40,w173,w3,w30,w77],[w8,w3,w153,w28,w30],[w40,w8,w3,w28,w179],[w8,w3,w28,w149,w48],[w43,w8,w3,w28,w179],[w36,w173,w3,w30,w77],[w8,w3,w154,w28,w30],[w155,w8,w3,w28,w30],[w36,w8,w3,w28,w149]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_4_0 : LevelN true s48_T 4 s48_d_4_0 := levelStep_fast (nl := 18) (nx := s48_x_3) (decHints s48_P 82 [0x76b005cb1b6c2b18,0xc1c6b2d3bac3b6b5,0x1b2b8db71b2bdb95,0xb3d46b76b081b2b8,0xd7cfc3b6b5c6b446,0x1bbc1b2b5c2c83b4,0x2dccc8c44c7744eb,0x2b8c32f2b84c0e82,0xdc2c1bcc1b]) s48_cfg s48_l_3 s48_n_3 rfl (by decide +kernel)
def s48_d_4_1 : List (List Nat) := [[w64,w8,w180,w30,w77],[w8,w145,w28,w30,w51],[w8,w146,w28,w30,w51],[w161,w174,w3,w30,w77],[w174,w3,w30,w162,w77],[w53,w148,w8,w6,w28],[w53,w8,w3,w181,w28],[w53,w182,w8,w3,w28],[w53,w8,w3,w133,w28],[w53,w148,w8,w3,w28],[w53,w0,w8,w160,w28],[w56,w8,w3,w133,w28],[w183,w0,w8,w28,w77],[w42,w0,w8,w130,w28],[w42,w0,w8,w133,w28],[w59,w8,w3,w28,w184],[w59,w185,w8,w3,w28],[w59,w0,w8,w3,w186],[w59,w8,w3,w133,w28],[w59,w148,w8,w3,w28],[w68,w8,w3,w28,w110],[w0,w173,w3,w187,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_4_1 : LevelN true s48_T 4 s48_d_4_1 := levelStep_fast (nl := 18) (nx := s48_x_3) (decHints s48_P 5 [0xe18cb6c]) s48_cfg s48_l_3 s48_n_3 rfl (by decide +kernel)
def s48_d_4 : List (List Nat) := (s48_d_4_0 ++ s48_d_4_1)
theorem s48_l_4 : LevelN true s48_T 4 s48_d_4 := (LevelN_append s48_l_4_0 s48_l_4_1)
def s48_x_4 := toC16 s48_d_4
theorem s48_n_4 : 102 = s48_d_4.length := by decide +kernel
def s48_d_5_0 : List (List Nat) := [[w64,w8,w16,w3,w30,w77],[w56,w8,w3,w28,w48,w77],[w0,w8,w120,w3,w28,w48],[w135,w0,w8,w3,w28,w48],[w188,w0,w8,w3,w28,w77],[w8,w3,w34,w30,w77],[w8,w3,w28,w34,w48,w77],[w0,w8,w120,w3,w28,w34],[w64,w25,w8,w3,w30,w77],[w0,w189,w8,w3,w28,w77],[w19,w8,w11,w28,w30,w77],[w50,w8,w3,w28,w30,w77],[w8,w3,w11,w30,w31,w77],[w37,w8,w3,w30,w77],[w19,w0,w8,w28,w51,w77],[w37,w19,w0,w8,w28,w77],[w50,w0,w8,w3,w121,w28],[w190,w50,w0,w8,w3,w28],[w0,w8,w3,w28,w191,w77],[w157,w0,w8,w3,w28,w77],[w50,w0,w8,w120,w3,w28],[w135,w50,w0,w8,w3,w28],[w50,w0,w8,w3,w28,w139],[w102,w50,w0,w8,w3,w28],[w0,w8,w3,w158,w28,w77],[w177,w0,w8,w3,w28,w77],[w8,w20,w3,w28,w30,w77],[w0,w20,w3,w28,w31,w77],[w161,w0,w20,w3,w28,w77],[w0,w8,w3,w28,w162,w77],[w192,w0,w8,w3,w28,w77],[w20,w3,w28,w30,w77],[w0,w193,w20,w3,w28,w77],[w0,w20,w3,w28,w162,w77],[w192,w0,w20,w3,w28,w77],[w164,w0,w20,w3,w28,w77],[w9,w3,w28,w30,w77],[w8,w3,w83,w30,w77],[w0,w8,w6,w28,w83,w77],[w167,w0,w8,w3,w28,w77],[w12,w8,w6,w28,w30,w77],[w12,w8,w3,w30,w31,w77],[w12,w0,w6,w28,w31,w77],[w0,w168,w8,w3,w28,w77],[w42,w12,w0,w8,w28,w77],[w53,w8,w3,w28,w30,w77],[w0,w3,w6,w30,w31,w77],[w36,w0,w3,w6,w28,w77],[w64,w0,w8,w6,w30,w77],[w38,w0,w8,w3,w30,w77],[w175,w0,w8,w3,w28,w77],[w21,w8,w3,w28,w30,w77],[w0,w8,w3,w28,w194,w77],[w8,w3,w30,w31,w48,w77],[w56,w8,w3,w30,w31,w77],[w8,w3,w28,w30,w48,w110],[w138,w8,w3,w28,w30,w48],[w0,w8,w3,w28,w48,w159],[w156,w0,w8,w3,w28,w48],[w36,w0,w8,w120,w3,w28],[w135,w36,w0,w8,w3,w28],[w0,w8,w173,w3,w30,w77],[w8,w3,w28,w30,w51,w110],[w138,w8,w3,w28,w30,w51],[w0,w8,w3,w28,w51,w159],[w156,w0,w8,w3,w28,w51],[w0,w174,w3,w28,w30,w77],[w0,w8,w180,w3,w28,w77],[w8,w3,w30,w195,w77],[w8,w3,w28,w30,w196,w77],[w8,w3,w6,w30,w31,w77],[w3,w6,w30,w31,w77],[w40,w3,w6,w28,w30,w77],[w36,w3,w6,w28,w30,w77],[w64,w8,w6,w30,w77],[w72,w8,w6,w28,w30,w77],[w38,w8,w3,w30,w77],[w175,w8,w3,w28,w30,w77],[w8,w3,w39,w30,w77],[w8,w3,w28,w30,w197,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_5_0 : LevelN true s48_T 5 s48_d_5_0 := levelStep_fast (nl := 102) (nx := s48_x_4) (decHints s48_P 367 [0x6bcb8870226c61a0,0x611bcb2d20ac6b22,0x3d84db26b1c78484,0x40e2742db44b3bdb,0x79097cfc44771c0e,0xc2c3d4d69db5691c,0x108c4c22c1b2bebb,0xc0ba10ba5ebbc15b,0x8b88b001e88b8dcc,0x14c1cc15b10032f8,0xe0dc15b0e3f5b15b,0xb8ec86b86b001e83,0x822880e7558542fe,0x42f29103ec88b8b,0x4b3beb02c75d6bec,0xfa0b315d970f85d,0xf1b2b26d880f4c7,0x27b0fa0f52f05d49,0x72f72f7d62f90f13,0xba17dd0fc0f5588b,0xf005078b5b2e0f20,0xb01fa92f3b0f0f82,0xb788b59d62f3b8d0,0xb71b2bad1b2ba2ff,0xba21f0b2bf3f11ff,0x4015b88b31ff3f1,0x8008086b551e8220,0xcd4bd4004b3b826b,0x4242247741f6b2e4,0x6b0d0c8ddb2f00c4,0xe410f9c00ffd08ed,0xc088b4477fd0d483,0xed445522847bd6be,0xb2b6d8d2fc2f449c,0x442251f0220010f1,0x2b1b0e061f6b4455]) s48_cfg s48_l_4 s48_n_4 rfl (by decide +kernel)
def s48_d_5_1 : List (List Nat) := [[w7,w3,w30,w31,w77],[w7,w36,w3,w28,w30,w77],[w8,w3,w28,w30,w194,w77],[w19,w8,w3,w30,w31,w77],[w19,w8,w28,w30,w51,w77],[w40,w3,w30,w31,w77],[w36,w8,w3,w30,w31,w77],[w36,w3,w30,w31,w77],[w8,w198,w3,w30,w31,w77],[w8,w3,w30,w31,w51,w77],[w72,w8,w3,w30,w31,w77],[w52,w8,w3,w30,w31,w77],[w8,w41,w3,w30,w31,w77],[w8,w3,w30,w31,w55,w77],[w199,w8,w3,w30,w31,w77],[w42,w8,w3,w30,w31,w77],[w8,w3,w187,w30,w31,w77],[w8,w29,w28,w30,w77],[w200,w8,w28,w30,w77],[w64,w40,w8,w3,w30,w77],[w40,w8,w120,w3,w28,w30],[w64,w8,w3,w30,w48,w77],[w8,w120,w3,w28,w30,w48],[w135,w8,w3,w28,w30,w48],[w8,w3,w28,w30,w48,w159],[w156,w8,w3,w28,w30,w48],[w43,w64,w8,w3,w30,w77],[w43,w8,w120,w3,w28,w30],[w43,w156,w8,w3,w28,w30],[w64,w36,w8,w3,w30,w77],[w36,w8,w120,w3,w28,w30],[w135,w36,w8,w3,w28,w30],[w8,w173,w3,w30,w77],[w64,w52,w8,w30,w77],[w8,w3,w176,w28,w30,w77],[w177,w8,w3,w28,w30,w77],[w8,w3,w28,w30,w51,w159],[w156,w8,w3,w28,w30,w51],[w8,w174,w3,w28,w30,w77],[w174,w3,w28,w30,w77],[w201,w3,w28,w30,w77],[w8,w180,w3,w28,w30,w77],[w135,w53,w0,w8,w6,w28],[w53,w0,w8,w3,w202,w28],[w203,w53,w0,w8,w3,w28],[w0,w8,w3,w28,w169,w77],[w204,w53,w0,w8,w3,w28],[w205,w53,w0,w8,w3,w28],[w53,w0,w8,w120,w3,w28],[w135,w53,w0,w8,w3,w28],[w53,w0,w8,w3,w28,w139],[w102,w53,w0,w8,w3,w28],[w38,w0,w8,w3,w31,w77],[w0,w41,w6,w28,w31,w77],[w59,w0,w8,w6,w28,w77],[w206,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w55,w110],[w138,w0,w8,w3,w28,w55],[w38,w0,w8,w3,w28,w110],[w38,w138,w0,w8,w3,w28],[w170,w0,w8,w3,w28,w77],[w207,w0,w8,w3,w28,w77],[w0,w8,w3,w61,w31,w77],[w42,w19,w0,w8,w28,w77],[w19,w59,w0,w8,w28,w77],[w56,w0,w8,w120,w3,w28],[w135,w56,w0,w8,w3,w28],[w0,w8,w41,w28,w55,w77],[w0,w8,w41,w120,w28,w31],[w199,w42,w0,w8,w28,w77],[w42,w0,w8,w120,w28,w31],[w0,w208,w8,w3,w28,w77],[w42,w0,w8,w3,w28,w110],[w42,w138,w0,w8,w3,w28],[w42,w0,w8,w120,w28],[w59,w0,w8,w3,w28,w140],[w209,w59,w0,w8,w3,w28],[w0,w8,w210,w3,w28,w77],[w211,w59,w0,w8,w3,w28],[w212,w59,w0,w8,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_5_1 : LevelN true s48_T 5 s48_d_5_1 := levelStep_fast (nl := 102) (nx := s48_x_4) (decHints s48_P 369 [0xb001e40071f07040,0x8248be0f051f04f6,0xe0e2f406b1c76b8,0xb52776b20f00ab07,0x2f772200740e03b4,0x4b57081f770703ff,0xf4b3bdb0891f043b,0x708bd4b3b0eb013,0xf830fcd023b4b14f,0x20844b3b830f7b23,0x3b4b72040f43b4b8,0x7000e4700e2f7050,0x841e71e00e87081e,0x2b33f0d3b4b8450f,0x480043f20f3b2b84,0xf75f747fa1f37f48,0x3fcb848457ff0f82,0x4b77b1f05775fac5,0xf2f1b3b2b24ffd3b,0xf00f1b3b34f1b63f,0x22b1f50f0e4803,0x60f44c1f7488b1e4,0x791fdb202881f4e7,0xd85f1b3ba2ffc73f,0x1f13f7cf3f74b2ba,0xb8d1f44f1b2b2ebd,0x88b88b31fe1f1e88,0x2086b86b001e83e0,0xa15c9164f54f960f,0x526d193fa0b83f0b,0xb93fa15c83f0b0ba,0x184f54f0b74f9a15,0xcda194f4ba0b3b16,0xb2b1ba0b2b0ba93,0x7fe0f52d0f1bac0f,0x3f1a3f30fa4f99a6,0xb0ba0b340f1a3f62,0x4f80f680fa1bb4f2,0xa0bb3f0ba1e480fc,0xfd4fab3f0b0bad4f,0x95]) s48_cfg s48_l_4 s48_n_4 rfl (by decide +kernel)
def s48_d_5_2 : List (List Nat) := [[w59,w0,w8,w120,w3,w28],[w135,w59,w0,w8,w3,w28],[w60,w0,w8,w3,w28,w140],[w209,w60,w0,w8,w3,w28],[w0,w68,w8,w3,w28,w77],[w60,w0,w8,w3,w28,w110],[w60,w138,w0,w8,w3,w28],[w60,w0,w8,w120,w3,w28],[w135,w60,w0,w8,w3,w28],[w213,w0,w8,w3,w28,w77],[w4,w0,w173,w3,w28,w77],[w5,w0,w173,w3,w28,w77],[w214,w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_5_2 : LevelN true s48_T 5 s48_d_5_2 := levelStep_fast (nl := 102) (nx := s48_x_4) (decHints s48_P 20 [0xf69e4f3b0ba5f4ba,0x19d105f1695f4ff4,0xba]) s48_cfg s48_l_4 s48_n_4 rfl (by decide +kernel)
def s48_d_5 : List (List Nat) := ((s48_d_5_0 ++ s48_d_5_1) ++ s48_d_5_2)
theorem s48_l_5 : LevelN true s48_T 5 s48_d_5 := (LevelN_append (LevelN_append s48_l_5_0 s48_l_5_1) s48_l_5_2)
def s48_x_5 := toC16 s48_d_5
theorem s48_n_5 : 173 = s48_d_5.length := by decide +kernel
def s48_d_6_0 : List (List Nat) := [[w8,w16,w3,w28,w30,w77],[w0,w8,w3,w46,w28,w77],[w0,w8,w3,w28,w48,w77],[w0,w8,w16,w3,w28,w45,w77],[w64,w0,w8,w16,w3,w28,w77],[w0,w8,w3,w49,w28,w77],[w0,w8,w3,w28,w34,w77],[w25,w8,w3,w28,w30,w77],[w25,w0,w8,w3,w28,w45,w77],[w64,w25,w0,w8,w3,w28,w77],[w8,w3,w11,w28,w30,w77],[w0,w8,w11,w6,w28,w77],[w19,w0,w8,w11,w28,w77],[w50,w0,w8,w3,w11,w28,w77],[w50,w0,w8,w3,w28,w77],[w0,w8,w3,w11,w28,w31,w77],[w0,w8,w3,w28,w51,w77],[w37,w0,w8,w3,w28,w77],[w0,w8,w20,w3,w28,w77],[w0,w20,w3,w28,w77],[w9,w0,w3,w28,w77],[w0,w8,w3,w28,w83,w77],[w12,w8,w3,w28,w30,w77],[w12,w0,w8,w6,w28,w77],[w12,w0,w8,w3,w28,w31,w77],[w0,w8,w3,w6,w28,w30,w77],[w19,w0,w8,w3,w28,w30,w77],[w0,w8,w3,w30,w31,w77],[w0,w8,w3,w28,w30,w48,w77],[w36,w0,w8,w3,w28,w77],[w64,w0,w8,w3,w30,w77],[w0,w8,w3,w28,w30,w51,w77],[w72,w0,w8,w3,w28,w30,w77],[w52,w0,w8,w3,w28,w77],[w13,w8,w3,w28,w30,w77],[w8,w3,w6,w28,w30,w77],[w7,w8,w3,w28,w30,w77],[w19,w8,w3,w28,w30,w77],[w8,w3,w30,w31,w77],[w40,w8,w3,w28,w30,w77],[w8,w3,w28,w30,w48,w77],[w43,w8,w3,w28,w30,w77],[w36,w8,w3,w28,w30,w77],[w64,w8,w3,w30,w77],[w8,w198,w3,w28,w30,w77],[w8,w3,w28,w30,w51,w77],[w72,w8,w3,w28,w30,w77],[w52,w8,w3,w28,w30,w77],[w44,w8,w3,w6,w28,w77],[w44,w19,w8,w3,w28,w77],[w0,w8,w3,w28,w195,w77],[w53,w0,w8,w3,w6,w28,w77],[w53,w0,w8,w3,w28,w77],[w0,w8,w3,w6,w28,w31,w77],[w0,w3,w6,w28,w31,w77],[w54,w0,w3,w6,w28,w77],[w0,w8,w6,w28,w45,w77],[w64,w0,w8,w6,w28,w77],[w0,w8,w3,w28,w55,w77],[w38,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w39,w77],[w7,w0,w3,w28,w31,w77],[w0,w21,w8,w3,w28,w77],[w0,w8,w3,w28,w61,w77],[w19,w0,w8,w3,w28,w31,w77],[w19,w0,w8,w28,w45,w77],[w0,w8,w3,w28,w31,w48,w77],[w56,w0,w8,w3,w28,w31,w77],[w56,w0,w8,w3,w28,w77],[w0,w8,w41,w3,w28,w31,w77],[w0,w8,w3,w28,w31,w55,w77],[w199,w0,w8,w3,w28,w31,w77],[w42,w0,w8,w3,w28,w31,w77],[w42,w0,w8,w3,w28,w77],[w0,w8,w3,w58,w28,w77],[w59,w0,w8,w3,w28,w45,w77],[w59,w0,w8,w3,w28,w77],[w0,w215,w8,w3,w28,w45,w77],[w60,w0,w8,w3,w28,w45,w77],[w60,w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_6_0 : LevelN true s48_T 6 s48_d_6_0 := levelStep_fast (nl := 173) (nx := s48_x_5) (decHints s48_P 2231 [0xbb20804073030055,0x1b2b203bb22320e0,0x55c5fb5f6cbb2b1b,0x460e0b5fc5fbbbb,0xb60baa624622e61e,0xe0cb00bb0044a0b0,0xbbbb002dac616170,0x4192b1c660a0b0ba,0x4056506036c92b01,0xe6460e353533090,0xb0b60baa6246299,0x3d0200dbab03349a,0x6161252533090202,0x55a0b0baab9339fc,0xe200dbab028040,0xe02b1b1b2b2200bb,0xbab556bd5f7cab72,0x92b4d36316d5f6ba,0x402c47c1492b3143,0x174c1f74554ebbc0,0x2124c0e4220e4717,0xb1b41b3b2b428142,0x10087f77f44552b4,0x46163630e0465656,0xe67990e646355350,0x2c1171016655440,0x5b995b91cc8c3310,0x511532fdc0e63511,0xba2ece3f2355366,0xd42f660e0bc00a0b,0xc690f614eb6d70f5,0x3c3c69b446693b6e,0x643e67652f3638c6,0x224a0b0b60baa644,0x270e5423ec432141,0xb44a0b0b40baa466,0x667cc4fbfb444c4f,0xa0f05651e01e47,0x351e162f0b0f04e1,0x5b0baa12c0f7d253,0xc00c015b11a0b0b,0x110c0c0d0f0c01e1,0x2ff0f82fe0f4e15b,0xe30e15bae15b1e19,0xe90e001f001e102f,0x9b3c0e16e9192e12,0xb9b29b24629b9b8d,0x70e1a2f37d319d15,0xa1e15b2e17252515,0xfa0f80a0b0b5b0ba,0x8d9b825501f088d0,0xb3b2b82288462288,0x9b11f8ad2b4b1b81,0x89b5588766778878,0x119d01331136688b,0xf0e100ad55009919,0x13b0f15b5b177021,0x121f11f93b31f17d,0xf0cd545ad40c0cbd,0x16ddb2f341fe5fc3,0x91b2b6ed670d2c3f,0x2c7100f18258fd51,0xe019f5f18c888b08,0x5059c052211f0eb2,0xf3b00f1f4b03b10f,0x2f88227303041f02,0x2ff1f35535f1f0,0xf51f3070d2fc2fab,0x2166107500e27561,0x71e0aa70e0b7a255,0x7e2f04f070b2f0e0,0x6522820f54845587,0x4487cfb6cfb88554,0x3b84b8b4bfb3b228,0xb3c88b8876678dd8,0x81f1fb67703ff2f9,0xb63c013f41b2b91f,0x6515b71788bfb1b2,0x562663614f3560e2,0x766aa60e0b6a260e,0x80e0776670e61e76,0x23f0220030f71f02,0x81e0402b1b1b2b70,0x48404086b86b001e,0x43f33f4450f440f,0x6b0e453f4a1f1e40,0xf472b1f0e4224c3f,0xb4b1b41b3b2b4724,0x240e0e5fc3f44002,0xb7034f0220063f40,0xe03b2b01b4b1b02,0x1e473f0e060f404,0xb228004497f6b440,0xb1b2b7885f720e87,0x87b87bd1f40402b1,0x88b00f5f2e844f0e,0x1f60f050f40f088b,0xe293f83f09c64f0d,0x4f84f74f3b04b3b0,0xf8c4fb4f8a3fa4f9,0x3bf1f4b4b02f3bb3,0xf1f4b3b0509c5d4f,0x3b4b4b3b02f3b4b,0xe502a5f80095f41e,0x1b4b1b02b702200,0xe064f70033f3b2b,0xe7006bf4fe4f7007,0x5fbb0e7070bb9c1,0xbbb2e0b7fa7f4848,0xb1b1b2bd7fc7f00b,0xbbb0dbab08040e02,0x6fab72e02b1b1b2,0xf7f6babab006be7f,0x255052278747bb7,0xf3b2b71b4b1b72b0,0x707793f783f73f43,0xe70018f08f16f770,0x84580e248826f481,0x1f483b84b4b83b54,0x16f06f05fe4f884a,0x36f484883b4b4b3b,0x8b4b3b3b84b4b83b,0x7774f7028f083b4b,0x1b72b77255752278,0x74878773b2b71b4b,0x484f44f43e7880e,0x747474c1f7438f04,0xf48444c443c0e40e,0xb1b41b3b2b458f48,0x8f08878f68f802b4,0xb3b2b8448d9b8778,0xb94f853f2b4b1b81,0xfb9b887447788789,0x72470798f088b89b,0xb4b1b72b772270e5,0x6f740e7a4f3b2b71,0x5051e03e74474773,0x2e40e044042e0400,0x1b2b2b42442a8f5c,0x81e0505442b1b1b4,0x1b2b27b7b20e0400,0xee1f7b7b00402b1b,0x30f71f07b7bb8f1,0x12322e3131905050,0xba1919933912120e,0xe60c9153131a0b0,0xe10c566e8fd8fc8f,0x9f2edf8f25335500,0x1e0a0b0b19f0baa0,0x49f39f29f0e0cd66,0x15f29610e340f59f,0xf441f21f493b2162,0x443369f46f004450,0x42446f94944156f1,0xe303443344212212,0xe433090400434310,0x66f66f4994221e90,0x446189f79f76f644,0x1662322326266363,0x41313114990e6446,0x4dd72f72f9919166,0xb122440e15b44a1f,0xfa9f99f5654415b5,0xbaa644642e67bb9,0x221125ed45a0b0b6,0xa0b0b40baa466233,0x5fd9fc9f44b1f40d,0x50063f401e46641,0x6262662322e30905,0x3aa40e0b9a493394,0xe060f403371f3224,0x1001149339411091,0x535065115b100fd1,0xa0b0ba2e9f00f235,0x9f500f57b7b15b11,0x7b2627b25f0e15bf,0xb0ba15b1e1232311,0xf1d1f2162225f4a0,0xc7b7b71f12266986,0x9115b113315b96f8,0xf532507cb09c995b,0x166152250cb0cb10,0xe0ab00a0b0ba2332,0x32a3fabab1af0af0,0x7bb4f2af1a6f656f,0x625f493b115f6a6f,0xb3f3b9123b6f1c4f,0x23564af53afb6f64,0xa60e0b6a23326632,0x86f66af5af44bd6a,0x50644667af80f646,0x60e3232330904056,0x60baa62462990e64,0x6f7664b1549a0b0b,0x31caaf3669af8afc,0xf0baabaf21125225,0xc3c9b9b66a0b0bca,0xaf7c6f79b96f76f3,0xf3667b129b9beafd,0x50bffaf0e6321954,0x211232236651c1bf,0x3bf2bf7b7ba0b0ba,0x7b7b5bf4bf7b7b66]) s48_cfg s48_l_5 s48_n_5 rfl (by decide +kernel)
def s48_d_6_1 : List (List Nat) := [[w0,w69,w8,w3,w28,w77],[w0,w8,w173,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_6_1 : LevelN true s48_T 6 s48_d_6_1 := levelStep_fast (nl := 173) (nx := s48_x_5) (decHints s48_P 70 [0x5236bf4315b441e1,0xb0b5b0baa1246225,0xbf7bf15b117114a0,0x4426f420f9bf5458,0x124622332442e15b,0x15b11a0b0b5b0baa]) s48_cfg s48_l_5 s48_n_5 rfl (by decide +kernel)
def s48_d_6 : List (List Nat) := (s48_d_6_0 ++ s48_d_6_1)
theorem s48_l_6 : LevelN true s48_T 6 s48_d_6 := (LevelN_append s48_l_6_0 s48_l_6_1)
def s48_x_6 := toC16 s48_d_6
theorem s48_n_6 : 82 = s48_d_6.length := by decide +kernel
def s48_d_7 : List (List Nat) := [[w0,w8,w16,w3,w28,w77],[w25,w0,w8,w3,w28,w77],[w0,w8,w3,w11,w28,w77],[w12,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w30,w77],[w8,w3,w28,w30,w77],[w44,w8,w3,w28,w77],[w0,w13,w8,w3,w28,w77],[w0,w8,w3,w6,w28,w77],[w7,w0,w8,w3,w28,w77],[w19,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w31,w77],[w54,w0,w8,w3,w28,w77],[w0,w8,w3,w28,w45,w77],[w64,w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_7 : LevelN true s48_T 7 s48_d_7 := levelStep_fast (nl := 82) (nx := s48_x_6) (decHints s48_P 948 [0x39e56c3e535533e5,0xcb01093930303030,0xa2b20e0ac02010e0,0xb1c2dbba2b0b90b9,0x92b2be6f99d6f2bb,0xe31e535d6f2b9e6f,0x20e33d32310e3db0,0xe530e5a30b30b3a3,0xb4d7cab9e36e5fc6,0x517e5f6f6e9f6f9a,0xb16bc616e52c5515,0xcc08c4c36cb630e,0x16c1f10e511b1b14,0x4645f1b635f1c1f6,0xaa35f12632f4dc62,0xb1a60b0b45f1b0b6,0x13151535f11b45f1,0xe542f31e1ece3f1,0xb1baa1120e15d121,0xe514e5a10b0b11b0,0xf00e16d116e570f2,0x19b3e11b1b19b090,0x111b5b1b0e11b1b1,0x52c0e5fc0e56c0e5,0xe52e25251e270f0e,0xf022f3b1e512f4b1,0x300e2b0f22a0f052,0x1b1b2b7d730ac62f,0xdcd0f172c0f1e22b,0xb1b22f2b82f71e0f,0xba2b3e25222b12f1,0x2f2b0b1b0b0b12f1,0x228d01f92ff0faa2,0x21f11fada2f0e29d,0xd231f1e23b4b4b3b,0x4b22f3bb2f41fcdb,0xb3b3e25223b12f4b,0x527e522f3b4b12f4,0xb2b1e20d0dd03e52,0xb1babf2b1e22b1b1,0x35303533e22bbbf1,0x2e90e0f0f001e13e,0xa320e3ed32312e31,0xe19e3133a30b30b3,0x130c000c316e9191,0xfd56cb6506d16bc6,0x914dd092f52f000f,0x32e133133d3f191d,0xe393934c2f310f9c,0x6d3f1651f1d2f610,0xf461f62461d91d99,0x1d90b6aad3f12604,0x3d3f191d91a60b0b,0xf3231d2e350e3035,0xb30b0b33a320e3e2,0x1661301e3aa330,0x3313e302e90e001f,0x9607f961614e320f,0xe1f2f15107f2e969,0x103f1210e31d1150,0x3a10b90b9a120e,0xd08da0f00e1eb113,0x3311331195b917b0,0x1f1193937b381f31,0xb911cbf910e92e19,0x290f0cc030031195,0xc13f501e29d2b0f2,0x917f93b30f14f50a,0xf20f310f9c327f3b,0x1e293932e231e281,0x3f150f61f40f123f,0x3b17f9927f3b43f3,0xb0b90b9a3b3e2322,0xe30e250e30353a3,0x30b3a323210e3a1f,0x2e93e21e01e3a30b,0xe230e20e3c2f330,0x3e21e9dbf91e21e3,0xc3e216617c3c2d3c,0x4b1b1f53f56dc653,0x16d2f6165f14b55f,0x3661f6324f1e291f,0x11e214b4b134f63f,0x122655f1665f12e2,0x5f4b0b6aa65f13e2,0xe160f151a60b0b5,0x211e230e173f1315,0xba10b0b110b1aa11,0x2c0f221e14dfb1cf,0x51f2e15b111e231f,0xe210e21e11e20e1,0x3e23e1]) s48_cfg s48_l_6 s48_n_6 rfl (by decide +kernel)
def s48_x_7 := toC16 s48_d_7
theorem s48_n_7 : 15 = s48_d_7.length := rfl
def s48_d_8 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_8 : LevelN true s48_T 8 s48_d_8 := levelStep_fast (nl := 15) (nx := s48_x_7) (decHints s48_P 41 [0xb1c22d5ac5cb56c5,0x7cfc0ea0baa23d5d,0x4c21ea2ebbc22c4d,0xea0b0ea0b1ea28c]) s48_cfg s48_l_7 s48_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 9 := lowSearch s48_B s48_l_8 (by decide +kernel)

def s49_T : Nat := 0x56fc060c56fc060c
def s49_R : List Nat := [0,1,2,3,4]
def s49_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s49_B s33_B s33_L (by decide +kernel)
def s49_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  unfold s49_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_0
  exact absurd hs (by simp)
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[2,3,9,10,18,19,20,21,22,23,25,26,28,30],[0,1,4,5,6,7,8,11,12,13,14,15,16,17,24,27,29,31])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := [0x4,0x8,0x200,0x400,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x10000000,0x40000000]
def s49_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x1000000,0x8000000,0x20000000,0x80000000]
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0]]
def s49_d_6 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_6 : LevelN true s49_T 6 s49_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 2 [0x1ffe0]) s49_cfg (LevelN_nil true s49_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 7 := lowSearch s49_B s49_l_6 (by decide +kernel)

def s50_T : Nat := 0x1232022212320222
def s50_R : List Nat := [0,1,2,3,4]
def s50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,5,13),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s50_s_0 : SliceProp true s50_R s50_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s50_B s29_B s29_L (by decide +kernel)
def s50_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s50_Z_ok : ∀ s ∈ s50_Z, SliceProp true s50_R s50_T s := by
  intro s hs
  unfold s50_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_0
  exact absurd hs (by simp)
def s50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s50_t : Tabs := (s50_C.map (mkCut true s50_Z),[],[[]],[1,5,9,17,20,21,25,28],[0,2,3,4,6,7,8,10,11,12,13,14,15,16,18,19,22,23,24,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s50_tp : TabsP true s50_R s50_T s50_t := mkTabsP (cutsGood s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM : List Nat := [0x2,0x20,0x200,0x20000,0x100000,0x200000,0x2000000,0x10000000]
def s50_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s50_C16 := toC16 s50_t.cuts
def s50_K16 := toC16 (s50_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_cfg : DagCfg true s50_R s50_T s50_E s50_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s50_PM s50_QM s50_C16 s50_K16 := mkDagCfg s50_B s50_tp (by decide +kernel)
def s50_P : List (List Nat) := [[0]]
def s50_d_5 : List (List Nat) := [[w0,w8,w3,w28,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_5 : LevelN true s50_T 5 s50_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s50_P 2 [0xde0]) s50_cfg (LevelN_nil true s50_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_L : LowN true s50_R s50_T 6 := lowSearch s50_B s50_l_5 (by decide +kernel)

def stop_T : Nat := 0x131c5f58001c0858
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,2,18),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffffffff,9,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffffffff00000000,9,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xcccccccccccccccc,9,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xffff0000ffff,7,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xcccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xcccccccc00000000,7,[0,2,3,4],false) := mkSlice (w := 34) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,6,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s50_B s50_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,6,[0,1,3,4],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xffff000000000000,6,[0,1,2,3],false) := mkSlice (w := 48) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x4444444444444444,6,[2,3,4,5],false) := mkSlice (w := 2) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xcccc0000cccc,6,[0,2,3,5],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xff00ff00000000,6,[0,1,2,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0x5555000055550000,6,[1,2,3,5],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xffff00000000,5,[0,1,2,3],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[1,2,3,5],false) := mkSlice (w := 17) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x5555555500000000,5,[1,2,3,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false) := mkSlice (w := 2) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x505050505050505,5,[1,3,4,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false) := mkSlice (w := 1) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x333300003333,5,[0,2,3,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x55555555,5,[1,2,3,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xffff,5,[0,1,2,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,4,[1,2,4,5],false) := mkSlice (w := 9) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xff000000ff00,4,[0,1,2,5],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xf000f000f000f00,4,[0,1,4,5],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,4,[0,2,4,5],false) := mkSlice (w := 10) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xff000000000000,4,[0,1,2],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x5555000000000000,4,[1,2,3],false) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x505000005050000,4,[1,3,5],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[1,3,5],false) := mkSlice (w := 17) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xaaaa000000000000,4,[1,2,3],false) := mkSlice (w := 49) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xff,4,[0,1,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,2,4],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x55005500000000,4,[1,2,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x505050500000000,4,[1,3,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,3,4],false) := mkSlice (w := 33) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x404040404040404,4,[3,4,5],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xcccc,4,[0,2,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x550055,4,[1,2,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffffffff,9,[0,1,2,3,4],false),(0xffffffff00000000,9,[0,1,2,3,4],false),(0xcccccccccccccccc,9,[0,2,3,4,5],false),(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xffff0000ffff,7,[0,1,2,3,5],false),(0x5555555555555555,7,[1,2,3,4,5],false),(0xcccccccc,7,[0,2,3,4],false),(0xcccccccc00000000,7,[0,2,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4,5],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false),(0xf0f0f0f00000000,6,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff000000000000,6,[0,1,2,3],false),(0x4444444444444444,6,[2,3,4,5],false),(0xcccc0000cccc,6,[0,2,3,5],false),(0xff00ff00000000,6,[0,1,2,4],false),(0x5555000055550000,6,[1,2,3,5],false),(0xffff00000000,5,[0,1,2,3],false),(0xaaaa0000aaaa0000,5,[1,2,3,5],false),(0x5555555500000000,5,[1,2,3,4],false),(0xaaaaaaaa00000000,5,[1,2,3,4],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false),(0x505050505050505,5,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false),(0xffff0000,5,[0,1,2,3],false),(0x333300003333,5,[0,2,3,5],false),(0x55555555,5,[1,2,3,4],false),(0xffff,5,[0,1,2,3],false),(0xaa00aa00aa00aa00,4,[1,2,4,5],false),(0xff000000ff00,4,[0,1,2,5],false),(0xf000f000f000f00,4,[0,1,4,5],false),(0xcc00cc00cc00cc00,4,[0,2,4,5],false),(0xff000000000000,4,[0,1,2],false),(0x5555000000000000,4,[1,2,3],false),(0x505000005050000,4,[1,3,5],false),(0xa0a00000a0a0000,4,[1,3,5],false),(0xaaaa000000000000,4,[1,2,3],false),(0xff,4,[0,1,2],false),(0xcc00cc00000000,4,[0,2,4],false),(0x55005500000000,4,[1,2,4],false),(0x505050500000000,4,[1,3,4],false),(0xa0a0a0a00000000,4,[1,3,4],false),(0x404040404040404,4,[3,4,5],false),(0xcccc,4,[0,2,3],false),(0x550055,4,[1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(45,[]),(0,[(0,0,2),(3,5,1)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(3,5,4)]),(14,[(1,0,1)]),(3,[(0,0,2),(1,2,3)]),(17,[(1,1,2)]),(0,[(0,0,2)]),(2,[(1,0,1)]),(0,[(1,0,2)]),(2,[(1,0,1),(1,5,2)]),(2,[(1,0,1),(0,2,3)]),(2,[(1,0,1),(3,2,3)]),(1,[(1,0,2)]),(1,[(2,0,2),(1,2,3)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(2,[(3,0,1)]),(2,[(3,0,1),(1,5,2)]),(3,[(3,0,2)]),(5,[(3,0,2)]),(2,[(3,0,1),(0,2,3)]),(2,[(3,0,1),(3,2,3)]),(0,[(3,0,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(1,1,2)]),(2,[(3,1,2),(1,0,2)]),(2,[(1,0,2),(2,5,1)]),(0,[(1,0,3)]),(1,[(1,0,3)]),(0,[(2,0,3),(1,5,2)]),(0,[(2,0,3),(3,5,4)]),(1,[(2,0,3),(3,5,4)]),(0,[(2,0,3)]),(1,[(2,0,3)]),(2,[(3,0,2)]),(2,[(3,0,2),(1,5,1)]),(2,[(3,0,2),(3,5,1)]),(2,[(3,0,2),(1,1,2)]),(0,[(0,0,4),(1,5,2)]),(0,[(0,0,4)]),(1,[(0,0,4)]),(0,[(3,0,4)]),(1,[(3,0,4)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(42,[(0,0,2)]),(45,[(0,0,2)]),(0,[(1,2,3),(2,5,0)]),(2,[(1,1,2),(2,5,0)]),(3,[(1,2,3)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(15,[(1,1,2)]),(4,[(0,2,3),(0,2,4)]),(34,[(1,1,2)]),(44,[(2,1,2)]),(13,[(1,2,3)]),(15,[(2,2,3),(1,1,2)]),(0,[(2,2,3),(1,5,0)]),(2,[(2,1,2)]),(0,[(2,2,3)]),(2,[(3,1,2),(1,5,0)]),(2,[(3,1,2)]),(1,[(3,2,3)]),(0,[(0,2,4),(1,5,0)]),(0,[(0,2,4)]),(0,[(3,2,4),(1,5,0)]),(1,[(3,2,4),(1,5,0)]),(0,[(3,2,4),(3,5,0)]),(1,[(3,2,4),(3,5,0)]),(0,[(3,2,4)]),(1,[(3,2,4)]),(0,[(3,3,4)]),(1,[(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,6,11,18,19,20,35,36,38,40,41,42,43,44,46,50,51,52,56,57,60],[0,1,2,5,7,8,9,10,12,13,14,15,16,17,21,22,23,24,25,26,27,28,29,30,31,32,33,34,37,39,45,47,48,49,53,54,55,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x8,0x10,0x40,0x800,0x40000,0x80000,0x100000,0x800000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x100000000000000,0x200000000000000,0x1000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x2000000000,0x8000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 118 118 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[4,9,12,5,6,10,11,3,23,14,24,17,15,19,0,2],[29,1,30,39,34,21,22,18,35,13,27,26,28,37,33,42],[16,47,92,88,31,51,20,36,38,60,67,40,68,93,41,126],[118,49,52,79,125,106,43,119,25,128,78,103,89,98,100,63],[122,32,120,62,127,123,124,129,131,132,133,135,87,95,8,90],[97,99,45,54,55,61,66,80,81,91,110,121,130,134,136,138],[139,71,72,146,149,150,155,94,7,101,44,46,48,53,57,64],[65,69,70,73,74,75,82,96,102,105,108,111,112,113,50,56],[58,59,137,140,141,142,76,77,143,144,145,147,148,83,84,85],[86,151,152,153,154,156,157,104,158,107,159,160,109,161,162,163],[164,114,115,165,166,167,168,116,117]]
def stop_d_5 : List (List Nat) := [[w97,w0,w80,w3,w28,w216]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0x31f]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 1 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[w97,w0,w80,w3,w28,w45,w217],[w97,w0,w8,w3,w28,w216,w77],[w59,w4,w80,w3,w28,w45,w217],[w59,w0,w80,w8,w3,w28,w216],[w0,w8,w3,w140,w218,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 1) (nx := stop_x_5) (decHints stop_P 33 [0xbb5d3b31fcc7c10f,0x2c5dd2fcc41f10f9,0xf7b5b5b20f51f41f,0x667b51f2261f7b61,0x7b30f11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 5 = stop_d_6.length := rfl
def stop_d_7 : List (List Nat) := [[w219,w0,w8,w28,w45,w77,w217],[w18,w59,w8,w28,w45,w77,w217],[w0,w8,w3,w28,w220,w77,w217],[w97,w0,w8,w3,w28,w45,w77,w217],[w59,w4,w8,w3,w28,w45,w77,w217],[w59,w0,w215,w8,w3,w28,w77,w217],[w59,w0,w80,w8,w3,w28,w45,w217],[w104,w8,w3,w28,w45,w77,w217],[w136,w8,w3,w28,w45,w77,w217],[w221,w0,w8,w3,w140,w45,w77],[w222,w104,w8,w3,w28,w77,w217]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 5) (nx := stop_x_6) (decHints stop_P 268 [0x88aa5b8b69c4e022,0x5b006c6c5b6c8b5b,0xc0e8a551ea65b1e6,0xd8b0e5b88db6c5b6,0xb53532b2b0e5bdb3,0x2b40f4b0c4b0c2b2,0x3773cc8b07073030,0x6814b4213b6b6b3b,0x4bbab7c3d7c4c0c2,0x4bbb5abbd0d7c0e1,0xc7cbb6c85dc0cbb4,0x2b7b6c7c9bbdbbb2,0xc5a52eacc7c10f7b,0x5b8a89b7b1b0c1b0,0x35b3d2c0e5b885ba,0x1c1c5b30b0b5b0b3,0x4841e81ccbcb5bcb,0xe89b7b90c90c0e8,0x2c0e7b0e87b7b87b,0xcbfbfb7b30b0b30d,0x2c7b62c6fbcbcb7b,0x7b20f20f7b2c50f1,0xe2f60f7b0e5b8b5b,0xf13c262630f7b7b,0xc55b17b2e17b7b3,0xb3550baa0b0c1b1b,0xecbabab335b0e0b2,0x2b7b0e55b1cab5b0,0xab5b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 11 = stop_d_7.length := rfl
def stop_d_8 : List (List Nat) := [[w117,w0,w3,w28,w77,w217],[w0,w8,w3,w28,w100,w77,w217],[w0,w8,w3,w100,w77,w217],[w223,w0,w8,w3,w77,w217],[w119,w0,w8,w3,w28,w217],[w17,w0,w8,w28,w45,w77,w217],[w0,w8,w3,w11,w28,w45,w77,w217],[w65,w0,w8,w3,w11,w28,w77,w217],[w0,w8,w3,w28,w51,w77,w217],[w37,w0,w8,w3,w28,w77,w217],[w0,w8,w3,w11,w142,w28,w77,w217],[w102,w0,w8,w3,w11,w28,w77,w217],[w0,w8,w3,w28,w224,w77,w217],[w18,w0,w8,w3,w28,w45,w77,w217],[w18,w0,w8,w28,w45,w77,w217],[w64,w18,w0,w8,w28,w77,w217],[w0,w8,w3,w28,w83,w77,w217],[w12,w0,w8,w3,w142,w28,w77,w217],[w102,w12,w0,w8,w3,w28,w77,w217],[w0,w8,w3,w225,w28,w77,w217],[w0,w8,w3,w30,w45,w77,w217],[w65,w0,w8,w3,w30,w77,w217],[w52,w0,w8,w3,w28,w77,w217],[w0,w8,w3,w124,w28,w77,w217],[w0,w8,w3,w28,w127,w217],[w0,w8,w3,w226,w28,w77,w217],[w0,w8,w226,w28,w77,w217],[w227,w0,w8,w28,w77,w217],[w74,w0,w8,w3,w45,w77,w217],[w0,w8,w3,w128,w28,w77,w217],[w0,w8,w3,w28,w228,w77,w217],[w137,w0,w8,w3,w28,w45,w77,w217],[w138,w0,w8,w3,w28,w45,w77,w217],[w0,w8,w3,w70,w28,w77,w217],[w229,w0,w8,w3,w28,w45,w77,w217],[w59,w0,w8,w3,w28,w45,w77,w217],[w59,w0,w8,w3,w28,w77,w217],[w87,w0,w8,w3,w28,w45,w77,w217],[w0,w8,w3,w28,w140,w45,w77,w217],[w0,w69,w8,w3,w28,w77,w217],[w0,w230,w8,w3,w28,w77,w217],[w0,w8,w3,w133,w28,w77,w217],[w0,w8,w3,w28,w231,w77,w217],[w0,w104,w8,w3,w28,w77,w217],[w104,w8,w3,w28,w77,w217],[w136,w8,w3,w28,w77,w217],[w0,w8,w3,w28,w232,w77,w217],[w0,w8,w3,w28,w233,w77,w217],[w0,w8,w3,w28,w234,w77,w217],[w0,w235,w8,w3,w28,w77,w217],[w0,w8,w3,w236,w28,w77,w217]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 11) (nx := stop_x_7) (decHints stop_P 3421 [0x41e01e67e91e01e4,0x5e6f2f61e0b9e09e,0x911e006fe41e01e4,0xe94b0e14b19192e1,0xb0e10b109fe01e63,0xe1661e171f61e10,0x6b13b3b113171713,0x1e41e63b16b6b11,0xe64e91191e09e41e,0x6171f610b10b9e01,0xe02001e21e41e616,0x41e01e41e6261e20,0xe65e01e63e91e05e,0xe01e45e31e098e31,0x5e01e61e91e05e41,0x22ae08b001e603f6,0xcabbbb8b89e05d00,0xfa85a85a8aa8aa86,0xb5bbb8b1e6a8b813,0xbbb6c6cbb5bbb6cb,0xb5b8b0e01e6bb6c9,0xb9b5b6d4e68b65b9,0x4880e08005e6bd65,0x94cbbabb85a54548,0x5b0e08b809b4c95b,0x15424211812285b0,0x1e6a8a85254141,0x65b5b0b0b9b1e65b,0x98b4480e5a42e67d,0x855215144205b4c9,0x1e69b0b0b9b0044,0xbbabb84c0880e080,0x81228005b0809b4c,0x51e68b1e6a8a8281,0xe18aa85e5152e17e,0x23f2b4b0e14b10c2,0xe2b1a2e11eab1e2b,0x13171713be11eab1,0xb16b6b116b13b3b1,0xe1410101411e2b3,0x14141010c14b14b,0xb113b131717131e1,0x58583b3b116b16b6,0x52b52b52e1588588,0x4c7b1e11e85ab5ab,0xfabab0d7b9b2b2b,0xabab882b2b882e16,0xe0b2bab2b7b7e18,0xc0b0b54542b0b2b,0x81f981f98b1b2b1b,0xb5332b9b09b00e0b,0x73211233589b2b52,0xb5b0b0b2ebeb237,0xcc8b5b0e0bfb66fb,0x5b9b091f995b4554,0x2b5b353552b32b30,0xe65bfb0b5b0b0b8,0x2b0b2b0e0b7dfb5b,0x20e0b91f1b2b1b0c,0xb5b2ebeb23773211,0x400e40ce45b5b0e0,0xb0e14b192e11e97e,0xa100e101a2e17e94,0x8e10e4abcbc81e0b,0x6b13b3b113171713,0x8001e0b3b16b6b11,0x42280e18208abbbb,0x6a8a822841411542,0x545484880080e01e,0x4c94c94c04c4c0aa,0x9b09b08b08b2e09b,0xb0b9b1e68b006060,0xa80e02e6fb6bd9b0,0xa85a282aa8aa28a8,0x8a8a8a668a8a822a,0x8cd5a85a8b8aa8aa,0xc8b5b5b8ba668a8a,0xc9b9b6c6c4c5b5b6,0x5b8b0e08b668b4c6,0x3f68b0e68b8b5b9b,0x6bd8b5b9b5b6d5b3,0x8009b668b5b8b6,0x88bbbb8ae08b6e05,0xbbbb81e61e820e82,0x9bbb5bbb8b1e66e8,0xb9b1e6bb9b9bbb4c,0x5bb585e68b65b9b5,0x40e14152e108b1e0,0x11e0565652b52b51,0x1f7b4b0e14b10c2e,0xfe01e6bba1f2b2ba,0x317171311667e107,0x16b6b116b13b3b11,0xc1b1b2b0b2b1e63b,0x70f8b2b0300b0b0,0x237732112332b02b,0xb0b2b0b2b0b2ebeb,0xf0b0b540b452b540,0x40f943f98b0b0b80,0xb5b0b0b9b09b00b,0xcc8b5b0e0bfb66fb,0x2b32b33c2b5b003,0xf995b440b0e52b40,0xb5b0b0b05b9c053,0x2bb1ffb5b0e65bfb,0x120b0b0c1b1b2b0b,0x2b0b2ebeb2377321,0xb5b0b40f1e0b2b0b,0x400e40ae45b5b0e0,0x91e24b0e94b4e9be,0x21e0b3e20e41e23e,0x70b70b30b520204e,0x23b26b26b23b230b,0x11218a88a8a8a8be,0x5c5c2a8a81140e14,0xb60f1d7b5e18aa82,0xe10125c5c27bdb9,0x25c5c2a8a8120e10,0xe1667e1014110041,0x1e240e24225c5c28,0x1e8a8a85e28220e1,0x1a8aa81e2a8a80e2,0x2dbdb3c3c63fdba1,0xa1e2a8a8a011081e,0x1e21665c261221a1,0x4ba4ba0ca081e508,0xb3a0841410a0e1aa,0xab6bab3ba3a72b72,0x855855858583ba6b,0x85ab5ab52b52b511,0x2b73fdb8b118b8aa,0x188babab8bdbdb2b,0xbaabab8a2b2b8a1e,0xb18bab18b8b12b1d,0x400e40ae42bab2bd,0x91194b0e94b6e9be,0xc81e0b81e180e48e,0xb30b081e1088bcb,0xbc6bbc3b830b70b7,0x83ffb10b10b3b86b,0x1e39e41e0b10dbc1,0xe9391e39112e91e4,0xfbcbcb81e32c1181,0x31a3fcb193ffb1e3,0x855a855a858581e,0x52b52b5252550815,0x1ea88dadcaa85252,0xb8ddb1e24ba0ca4b,0x5e20e51e2dbdb2b2,0x20246e2dba1e2ba8,0x3b23a72b72b3a420,0xc58bbe23b26b26b2,0x52b52b52525a5a5d,0xd2c1e2a8ddca5252,0xb2ba5e22c8d2b2b8,0xb5806fe000fe2db2,0x565652b52b52525b,0xbc1f2b2bc1f2c1e2,0x20e15e6261e21e6b,0x263e2822002e202e,0x11488a88a8a8a826,0xd1f8aa81e2a8a8a4,0xbdb3c3cd1fdbdc11,0x3c1db1e2a8a84e2d,0x478e41e215c21221,0xe40e34331e404740,0xe31e94b0e94b4e91,0x83e31e80e31e9391,0x2b12b12b22b8cbcb,0xbcb3b2b337370e32,0x3ffb1e33b2b6bcb6,0x7ce41e3fbcccbcbb,0x11e91e41e34470e4,0x391e34b0e14b192e,0xb100e101db2e11e9,0xe16e3fbcbcb81e3d,0x13b3b11337370e33,0xe81e33b16b6b116b,0xe1820880dbbbbb0,0xb2b313112b383228,0x54541e82662a82b7,0x89b7b90c90c887b8,0xd2c0e7b887b87b0e,0xb7bebfbdd7b37730,0xa09bbbbb0eaddebe,0xb3a3211200aa6da,0x662880b5b0b31311,0x90c7b8a854541ea2,0xa5ba5b8a89b7b90c,0x7335b3d2c2e5b88a,0xb5beb1cdd5b3775b,0x6e5256e01e5ddebe,0xb0e54b5851e01e56,0x1e61e2b4c2b1e24,0x7530e545452504fe,0x3b56b56b53b53575,0xbbbbb8115e6261e2,0x180e011022820085,0xb826625b85b85182,0x4140e181e18b1e85,0xe189b4c9114c85b8,0x110b19b0d8b3e180,0xbba0e1bcbc11fbfb,0x21a00a0e2a07cbb,0x6627ba3ca4181001,0x3e18a1e1cd2ea7c2,0xe18db7c4c117cdba,0x112b1db3d0d3e1a0,0xe51e1abab11e1f3d,0x52255050c54b54b0,0x575354501014501e,0x53b56b56b53b5357,0x2b2e51e155a7e57c,0xc2b8b118b8aa82e5,0xe2ba1181eab1e2b7,0xe1fab12b12b1eab1,0x9da7b81e2b1abab1,0x7b9bbbbb7b4d87ba,0x17323227b0e17b20,0xa9b01e6007273137,0xc1b0caa2b0b2b0ba,0x7b07b0e09b7b1b0,0xb7337b1e67b1e07b,0x6d6d2e61c67b3777,0xb5bdb119ba8a8db1,0x1b110cbbc3fbb7b5,0x13c20200e19b2d7b,0x90f2c4e101017b2d,0x17b0e1266211717b,0xe01cbcb111c1c133,0xe51e150052e01e50,0xe054e0554b54b587,0x35757535451e1450,0xb1e03b56b56b53b5,0x1e61e2b4c2bbb118,0x661d3f612b12bbe0,0x255a5e58b1e51e61,0x4b50c5522e52b5e5,0x50505a51500e54b5,0x3b53575753505454,0x1e28aa83b56b56b5,0x1e2b5e21e2be3f2b,0xe56e051b1e500fe2,0x4b51b51e01e53e31,0x631b1e31e1b4b0e5,0x51525de070e0701e,0xb53b5337370e3551,0xe6f3f61e33b56b56,0x1a2e11e01e1b1e31,0x1e01e61e35140e14,0x4b0e14b11b11b2e1,0xe074e01e631b1e3,0xe31663e13e3ae07,0x116b13b3b1133737,0xe51b54e33b16b6b,0xb0e50b0e50b0e51b,0xe50b55e3550b0e50,0xe54b54b51b0e50b0,0x5515152505757500,0xb56b53b503737303,0x1b31b1e35e1b3b56,0xbcbcbab1e3a8a81e,0xbabcbcbf1fab1e3a,0xc5a50b51b51b1e3a,0x1b5cb5ab1e35ed52,0xa9da1e1b31b1e35e,0xc1e31ccbcba1e32c,0x1e31c04fcbcbf1f1,0x35e91e40e34339e4,0x1e32c84d81e9391e,0xb14ffb1e3fbcbcb8,0xc1e1b1e3fb24fcbc,0x140e142e15b9b5b9,0x1e1b1ccbcb1c1e35,0x1e34b0e14b11b2e1,0x71019b2e11e1b31b,0x31ccbcb1c1e37101,0xb11037373033e16e,0x33b16b6b116b13b3,0x522e50b551b1e51e,0xe21e1b1e5256e31e,0xb1e34b0e54b51b51,0x1e3a500e5055e231,0xe21e3457545751e2,0x56b53b5337370e33,0x8b9b1e1b1e33b56b,0xdb49b1e29b8b9b9b,0xe20e32d335db49b5,0x1b4b0e1b1e23e1b1,0x6e37e231b1e34b0e,0x3e21e302720274e2,0xb26b23b2337370e3,0xb551b1e54e33b26,0x51b2e53e351e12e5,0x505a0e500e54b54b,0x5337370e34571714,0x12e1b3b56b56b53b,0x11a1e1b31b1e31b1,0xb1e3abcbcbab1e3a,0xb1e31abcb13cab30,0x3c49c9c9b9b9c1e1,0x1e33c113c59c43c5,0x1b4b4e1b1ccbcb1c,0x31b1e31b111b4b0e,0xe39c1e19c0e31e1b,0x717109c1ccbcb1c3,0xb3b1c337370e309c,0x1c1e33b1c6bcb6bc,0x1e313ccb13c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 51 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w17,w0,w8,w3,w28,w77,w217],[w0,w8,w3,w11,w28,w77,w217],[w18,w0,w8,w3,w28,w77,w217],[w12,w0,w8,w3,w28,w77,w217],[w237,w0,w8,w3,w28,w77,w217],[w0,w8,w3,w28,w30,w77,w217],[w44,w0,w8,w3,w28,w77,w217],[w74,w0,w8,w3,w28,w77,w217],[w137,w0,w8,w3,w28,w77,w217],[w138,w0,w8,w3,w28,w77,w217],[w0,w8,w63,w3,w28,w77,w217],[w0,w8,w3,w28,w45,w77,w217],[w64,w0,w8,w3,w28,w77,w217],[w65,w0,w8,w3,w28,w77,w217],[w0,w8,w120,w3,w28,w77,w217],[w87,w0,w8,w3,w28,w77,w217],[w0,w8,w3,w142,w28,w77,w217],[w102,w0,w8,w3,w28,w77,w217]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 51) (nx := stop_x_8) (decHints stop_P 1494 [0x9004b04b4b1e0400,0x2f21e070fcd4e05d,0xb050f30070771e00,0x3b3b006b06b6b003,0xe40b3e42e04092e4,0xa0f001e67e91e04,0x4545e634f61e0b8e,0x45454542e0440405,0x4b5ac804c9054545,0xacac9ac9ac4b9ac5,0xf00e4966ac9ac0b9,0x860609b00b09d0b0,0xb7532b2590f84d52,0xb56b66b53bab3570,0x667d7dc0f0b0bed3,0xe40e00b66cc7d44f,0xf0e4ac44944b44b0,0xb43474743420e412,0x4001e43b46b46b43,0x668e909909e40404,0xb08bf0f0e0fd0f09,0x4ffb1e0b60600b00,0xb660bfb64f665,0x3e0ec04b04b0e0ac,0x307070e020e022f,0x45ec43b06b06b03b,0xf545454042e0ec5,0x9ec1e05454580f48,0x1e69ec0b9ecec9ec,0x1f632f0b0b01f9e0,0x4944b44b3e45e6b,0x4743424400e474f4,0x43b46b46b43b4347,0x23e91e21e99e427e,0x4545400fe21e0b5e,0x4542252544244545,0x8b21129fc9a54545,0x9fcfc4b9fc14b1fc,0x142f1225c929fc0b,0xa84fa014d10a52f2,0x20e425c5c2db0b0b,0x32b172f2162f2121,0x13b3b62f23170b71,0xc23b16b6b72f5c6b,0x4944b44b3e425c5,0x4434fc4400e494f4,0xb443b4a4f3447477,0x2be43b3b446b46b6,0x9923e921121e95e4,0x225c5c21e0b21122,0x5c21c4f21b4f2121,0x24b54b225fc2525c,0xe25e4fd4f2205fd,0x5327572350e4f4f0,0x454543b26b56b23b,0x5454542442544545,0xb9fd2c1e29fd9a54,0xba0e282f3e29fd0,0xb0e30e700fe2db0b,0xe305f303934b34,0x3b373720e315f0e3,0x33e79e43b36b36b3,0xebeb91e7375e91e4,0xebeb81e72c892f89,0x5febeb25ffb1e7fb,0xb34b34b0e34e7fb3,0x30b0e300e30b3031,0x36b36b33b373720e,0x375454545454543b,0x91b91b91b54542e7,0xa9ebeb1b1e73791b,0xcebeba32e72caa2f,0xfebeb45f1c1e7371,0xe0abbbb81e71c55,0x6a8a81e23e04065f,0xe04b011f04b0e01e,0x11f3cbb11f2c1e21,0x7070e022e01e6bb,0x2003b06b06b03b03,0xd1d8c5e6261e29e0,0xe0fd0fb0fa0f08c1,0x1475f82f2142f120,0xd2d92f95f85f414d,0x1208c1d02662a2f2,0x4b1d8c14b18c8c21,0x26621d8c8c1d8c8c,0xb2f02d02e200200,0x61c2f212120e0606,0xd713a5f121f621f6,0x66b13b3bc2f23172,0xe026623b16b6b21f,0x4b04b0e040e0b5f0,0x7070e08c2e000f0,0xb006b06b6b003b03,0xf0f1e0abbbb83b3,0x121e01e6a8a82112,0xb00f9bbb00f00f21,0x612125e023e01e6b,0xd5f2421e61661c5f,0x2ad24b24b0e240e2,0xb2327272320e08c2,0xdcdc8b3b26b66b63,0xe252f2208b9d0ad,0xddc026622c3c3c2c,0xcad3c3cad2c1e20a,0x3c0200220026622,0x5f620e63e260602c,0xf5f0e01e1b26622e,0xe61e7a0ba0b3e040,0xb1e04b01b04b0e01,0xe00e71e61e7371e1,0xb03b070720e006f0,0x2e03e71e03b06b06,0x1e31e71e616f61e7,0xe346f41e336f26f,0x6f0e30e71b34b34b,0xb36b33b370720e35,0xb00b9b01e1b3b36,0x1c660b32e7db0bdb,0xb1e7371e1b01b1b0,0xe7072c0b2f01b661,0xf6666f1c1e760602,0xbed0b1e1b1e71c76,0xe2334386f0e301f0,0xb0e31e1b1e232e71,0x21e7371e24b31b34,0x71e2330396f3031e,0x6b33b3731e71e21e,0x1e73e233e73b36b3,0x34b0e340e3a6f0e3,0x700e3b6f3031b34b,0x6b36b6b333b3731e,0xbc0f0b1e1b3b3b33,0xebeb21e7211232f0,0xb21e73721121e1b2,0xebeb21e721122ebe,0x1d6f21c6f22e7372,0x1e7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 18 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w28,w77,w217]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 18) (nx := stop_x_9) (decHints stop_P 39 [0xf02f70fcd5d1e4b,0x90f774d9db0fa0f5,0xfed1e3bbe4b1e3b,0xbf0f77e0fd0f12fc,0xb1e3b01f7722f1e3,0x2e3b6]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xece3a0a7ffe3f7a7
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 44) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127886__k13

theorem PEqualNP.Outside.V_meta_127886__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17069663656077424551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17069663656077424551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127886__k13.upper, PEqualNP.Outside.V_meta_127886__k13.lower⟩
