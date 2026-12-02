import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127458__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 1012762419733073422
def w6 : Nat := 17216961135462248174
def w7 : Nat := 723401728380766730
def w8 : Nat := 10127624197330734220
def w9 : Nat := 4919131752989213764
def w10 : Nat := 15914838024376868060
def w11 : Nat := 18085043209519168250
def w12 : Nat := 3472328296227680304
def w13 : Nat := 15348501729628968192
def w14 : Nat := 16927600444109941482
def w15 : Nat := 18229723555195321596
def w16 : Nat := 14846905667382070794
def w17 : Nat := 18422818335611355050
def w18 : Nat := 13889313184910721216
def w19 : Nat := 18206079296368868520
def w20 : Nat := 18374966859414961920
def w21 : Nat := 13901135314323947754
def w22 : Nat := 12176793295623334140
def w23 : Nat := 18386788988828188458
def w24 : Nat := 3038287259199220266
def w25 : Nat := 4539697694678990592
def w26 : Nat := 16782920098433788136
def w27 : Nat := 1080880403494997760
def w28 : Nat := 8102099357864587376
def w29 : Nat := 17050888365133589664
def w30 : Nat := 6866968313454157644
def w31 : Nat := 9869789184413698296
def w32 : Nat := 10342674360942759816
def w33 : Nat := 18377781652132396810
def w34 : Nat := 16204198715729174752
def w35 : Nat := 47851476196393130
def w36 : Nat := 14468034567615334600
def w37 : Nat := 18432388630850633676
def w38 : Nat := 18431262713763659720
def w39 : Nat := 2233819500556328704
def w40 : Nat := 1075813776603614958
def w41 : Nat := 17213020425657839328
def w42 : Nat := 14703351238792891404
def w43 : Nat := 17153909778591706638
def w44 : Nat := 14482108531202509050
def w45 : Nat := 14699973487531969536
def w46 : Nat := 14612714913291487946
def w47 : Nat := 15983518966682279376
def w48 : Nat := 17348130476094714048
def w49 : Nat := 778571665642490574
def w50 : Nat := 3396328892856938274
def w51 : Nat := 13902824189954408688
def w52 : Nat := 15875430926332779600
def w53 : Nat := 12649678472152395660
def w54 : Nat := 4968672104816067828
def w55 : Nat := 5711777382218878788
def w56 : Nat := 16915778314696714944
def w57 : Nat := 12249977906276641280
def w58 : Nat := 6123863036051346684
def w59 : Nat := 12541590431802895884
def w60 : Nat := 4551519824092217130
def w61 : Nat := 14954993707731570570
def w62 : Nat := 868082074056920076
def w63 : Nat := 17339123139398922400
def w64 : Nat := 922126094231669964
def w65 : Nat := 14719114078010526788
def w66 : Nat := 18182435037542415444
def w67 : Nat := 913681716079365294
def w68 : Nat := 11596945995831746800
def w69 : Nat := 15402545749803718080
def w70 : Nat := 6124988953138320640
def w71 : Nat := 6704836252929907980
def w72 : Nat := 18429010879589711808
def w73 : Nat := 4340410370284600380
def w74 : Nat := 5497853135693827148
def w75 : Nat := 11574427654092267680
def w76 : Nat := 17294086455919964160
def w77 : Nat := 18442521884633399280
def w78 : Nat := 57421771435671756
def w79 : Nat := 14178673876263027908
def w80 : Nat := 15924971278159633664
def w81 : Nat := 3674993371882992384
def w82 : Nat := 5787213827046133840
def w83 : Nat := 4957412933946328268
def w84 : Nat := 14738254668489084040
def w85 : Nat := 9857404096456984780
def w86 : Nat := 17197820544983690922
def w87 : Nat := 768438411859724970
def w88 : Nat := 14754017507706719424
def w89 : Nat := 13892690936171643084
def w90 : Nat := 10304393179985645312
def w91 : Nat := 8574984534393648896
def w92 : Nat := 1220494122279768304
def w93 : Nat := 3526372316402430192
def w94 : Nat := 14916149568230969088
def w95 : Nat := 17149969068787297792
def w96 : Nat := 12731870419501494448
def w97 : Nat := 13474975696904305408
def w98 : Nat := 12610271374108307200
def w99 : Nat := 18446462603027742720
def w100 : Nat := 17940362863843014904
def w101 : Nat := 17506321826814554866
def w102 : Nat := 12153149036796881064
def w103 : Nat := 67555025218437360
def w104 : Nat := 6881323210852228864
def w105 : Nat := 18446727516610621680
def w106 : Nat := 6872316011595390720
def w107 : Nat := 18441865175543753386
def w108 : Nat := 5796221163741925488
def w109 : Nat := 18441958926089912302
def w110 : Nat := 18446649520004508160
def w111 : Nat := 12302613726933789184
def w112 : Nat := 12664028284309187232
def w113 : Nat := 732409065076558378
def w114 : Nat := 12302614457078229674
def w115 : Nat := 14371716490006272
def w116 : Nat := 17348130682253144304
def w117 : Nat := 18432372086636605632
def w118 : Nat := 18420003542893920160
def w119 : Nat := 18432283850828456064
def w120 : Nat := 18446639212082995360
def w121 : Nat := 14355361254539296
def w122 : Nat := 6872211557990727680
def w123 : Nat := 18432294880304474760
def w124 : Nat := 18401706982208700160
def w125 : Nat := 6144129543616877892
def w126 : Nat := 25333134456914010
def w127 : Nat := 6510615555426900570
def w128 : Nat := 18398892232440938240
def w129 : Nat := 6148820867675914240
def w130 : Nat := 11565420317396476032
def w131 : Nat := 18446742978492890880
def w132 : Nat := 14355223815585792
def w133 : Nat := 12297828652328593920
def w134 : Nat := 11579775678651015328
def w135 : Nat := 18432107379212156928
def w136 : Nat := 18441291187524247712
def w137 : Nat := 17709549861013353924
def w138 : Nat := 17721371990426580462
def w139 : Nat := 264913582878960
def w140 : Nat := 11574515958619894000
def w141 : Nat := 18389322083230547712
def w142 : Nat := 18391573883044757248
def w143 : Nat := 6148821597820354730
def w144 : Nat := 48115702584504570
def w145 : Nat := 12288259087233755784
def w146 : Nat := 18441678258566987946
def w147 : Nat := 6191981019813271022
def w148 : Nat := 11578931322440163504
def w149 : Nat := 17359952605507940586
def w150 : Nat := 18446727310452191424
def w151 : Nat := 1098596834357477376
def w152 : Nat := 18441942416235622634
def w153 : Nat := 9570329599017002
def w154 : Nat := 18388478139336556400
def w155 : Nat := 12295014589755599520
def w156 : Nat := 12297829339523361440
def w157 : Nat := 1085102528146640640
def w158 : Nat := 6158479458852884592
def w159 : Nat := 6148909172203540560
def w160 : Nat := 6867812411966971648
def w161 : Nat := 18446650207199275680
def w162 : Nat := 281406257299440
def w163 : Nat := 6144317216507887604
def w164 : Nat := 12297641778301501450
def w165 : Nat := 12302603487731753136
def w166 : Nat := 6867812704024747844
def w167 : Nat := 6146381377790825804
def w168 : Nat := 6151635617443676160
def w169 : Nat := 17726151576063570160
def w170 : Nat := 18080539541171272426
def w171 : Nat := 18441302182640528032
def w172 : Nat := 18437924482919213728
def w173 : Nat := 1098613327031897856
def w174 : Nat := 18080539360782645952
def w175 : Nat := 18441953411351902954
def w176 : Nat := 9581324715297322
def w177 : Nat := 66992049495081194
def w178 : Nat := 3689327842416599072
def w179 : Nat := 71776806272696480
def w180 : Nat := 18446650250148948650
def w181 : Nat := 18401613566669990410
def w182 : Nat := 6193857551154872480
def w183 : Nat := 18389322220669501216
def w184 : Nat := 18441395967546425324
def w185 : Nat := 1374442311598145536
def w186 : Nat := 3689345503322124336
def w187 : Nat := 18400299993871875930
def w188 : Nat := 17364456273855836410
def w189 : Nat := 6872222596056680970
def w190 : Nat := 71776849222369450
def w191 : Nat := 14355369844473890
def w192 : Nat := 3689330050029789730
def w193 : Nat := 12297906648934707440
def w194 : Nat := 6867531271997644622
def w195 : Nat := 17718557197709145572
def w196 : Nat := 6872316338012905292
def w197 : Nat := 6148914618222073156
def w198 : Nat := 6148914326164296960
def w199 : Nat := 2320233555377201184
def w200 : Nat := 18070969245931993800
def w201 : Nat := 5796784122285412466
def w202 : Nat := 18075472914279889624
def w203 : Nat := 14902075604643794638
def w204 : Nat := 6148831905741867530
def w205 : Nat := 737182964176846848
def w206 : Nat := 18432681367231662602
def w207 : Nat := 13775712468136176
def w208 : Nat := 737194002242800138
def w209 : Nat := 18397485201154441040
def w210 : Nat := 12659529495044140800
def w211 : Nat := 12659530096339562380
def w212 : Nat := 12297829236444146312
def w213 : Nat := 1085086035472220160
def w214 : Nat := 18446463333172183210
def w215 : Nat := 17361377254750290080
def w216 : Nat := 12297641735351828480
def w217 : Nat := 730144440490
def w218 : Nat := 45300909867069680
def w219 : Nat := 18398611856975790080
def w220 : Nat := 5787390436101386480
def w221 : Nat := 17361553176610775200
def w222 : Nat := 17723336826295808240
def w223 : Nat := 18420003886491303920
def w224 : Nat := 18084480250975681272
def w225 : Nat := 18446650104120060552
def w226 : Nat := 17723060866057041396
def w227 : Nat := 1084258154755919628
def w228 : Nat := 18432123923426184972
def w229 : Nat := 1130122761900851370
def w230 : Nat := 12659524727630441130
def w231 : Nat := 11574438692158220970
def w232 : Nat := 18422817605466914560
def w233 : Nat := 6149008514797120170
def w234 : Nat := 6147694899049332720
def w235 : Nat := 1098608009862384170
def w236 : Nat := 18379188984066604800
def w237 : Nat := 13599240851837040
def w238 : Nat := 18389322229259435810
def w239 : Nat := 57421479377895560
def w240 : Nat := 12297818344407081120
def w241 : Nat := 12295108391841366000
def w242 : Nat := 18446744009285042160
def w243 : Nat := 6153699838856156518
def w244 : Nat := 12288347529200335608
def w245 : Nat := 12297917687000660730
def w246 : Nat := 12302614311049341576
def w247 : Nat := 1093828449995198254
def w248 : Nat := 17352634144442609872
def w249 : Nat := 12299518258103495344
def w250 : Nat := 6157640548660565364
def w251 : Nat := 6144306221391607284
def w252 : Nat := 12297652773417781770
def w253 : Nat := 6147507294877799760
def w254 : Nat := 1094391408538685232
def w255 : Nat := 9757796331596458
def w256 : Nat := 13792205142556656
def w257 : Nat := 11574990612635754658
def w258 : Nat := 12295013902560832000
def w259 : Nat := 5787214514240901360
def w260 : Nat := 6144130127732430284
def w261 : Nat := 11574427697041940650
def w262 : Nat := 5787213964485087344
def w263 : Nat := 11574427722811744432
def w264 : Nat := 732408927637604874
def w265 : Nat := 18446463290222510240
def w266 : Nat := 45036683478958240
def w267 : Nat := 71776119077928960
def w268 : Nat := 18085032171453214960
def w269 : Nat := 18446743854666219468
def w270 : Nat := 281251638476748
def w271 : Nat := 12659513689564487840
def w272 : Nat := 11601167776886005920
def w273 : Nat := 17365863605790044400
def w274 : Nat := 9570295239278626
def w275 : Nat := 70369817935872250
def w276 : Nat := 3689347710935314994
def w277 : Nat := 71777192819753210
def w278 : Nat := 18432951589394120654
def w279 : Nat := 57984729979158734
def w280 : Nat := 14757958217511128270
def w281 : Nat := 2814792717434890
def w282 : Nat := 18446473641093696010
def w283 : Nat := 14757397466580831950
def w284 : Nat := 11038065953290
def w285 : Nat := 17316604797659443280
def w286 : Nat := 17294087486712115440
def w287 : Nat := 14757412919873166556
def w288 : Nat := 18374967203012345680
def w289 : Nat := 5782710158698238016
def w290 : Nat := 18436892299198529500
def w291 : Nat := 18446727173013237920
def w292 : Nat := 14974134298210127822
def w293 : Nat := 18422801799987261600
def w294 : Nat := 18422553765625859850
def w295 : Nat := 3689348741727466274
def w296 : Nat := 187647121205930
def w297 : Nat := 3689292666634436642
def w298 : Nat := 17361376567555522560
def w299 : Nat := 18398876083363901520
def w300 : Nat := 18374873400926579200
def w301 : Nat := 12252792698994076170
def w302 : Nat := 17361464872083148880
def w303 : Nat := 18432201129758315844
def w304 : Nat := 3544667365259161648
def w305 : Nat := 18446463633819894000
def w306 : Nat := 71777149870080240
def w307 : Nat := 17357137812790505696
def w308 : Nat := 13511005043687472
def w309 : Nat := 12297266423929547432
def w310 : Nat := 6148633211964773716
def w311 : Nat := 12302333050820930234
def w312 : Nat := 12288822045777242762
def w313 : Nat := 12659248767391674286
def w314 : Nat := 18084954904991541930
def w315 : Nat := 723578337436019370
def w316 : Nat := 18442520853841248000
def w317 : Nat := 14355429974016048
def w318 : Nat := 18374967890207113200
def w319 : Nat := 17361641274979971264
def w320 : Nat := 12288259233262643882
def w321 : Nat := 17362485906068730096
def w322 : Nat := 6148914669761680720
def w323 : Nat := 3689348801857008432
def w324 : Nat := 17207953798766456526
def w325 : Nat := 12297642422546596000
def w326 : Nat := 3689292726763978800
def w327 : Nat := 12297828695278266890
def w328 : Nat := 1085350949055099120
def w329 : Nat := 18389322289388977968
def w330 : Nat := 2464350951099802146
def w331 : Nat := 11577242403860029600
def w332 : Nat := 3473172721158008880
def w333 : Nat := 768437724664957450
def w334 : Nat := 176609055252640
def w335 : Nat := 18445336677350834170
def w336 : Nat := 18446738554676574970
def w337 : Nat := 275951648832250
def w338 : Nat := 22518341739479120
def w339 : Nat := 18446550907555369040
def w340 : Nat := 88304527626320
def w341 : Nat := 1083695196212432650
def w342 : Nat := 18446743708637331370
def w343 : Nat := 281105609588650
def w344 : Nat := 1085097073538173450
def w345 : Nat := 17361652519204354810
def w346 : Nat := 18374967589559402410
def w347 : Nat := 18445899635894321148
def w348 : Nat := 12320347724212513530
def w349 : Nat := 1030792151280
def w350 : Nat := 17361640450346250240
def w351 : Nat := 12321754755499010730
def w352 : Nat := 12249978636421081770
def w353 : Nat := 18446744069414584320

def s0_T : Nat := 8680820740569200760
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 15625477333024561368
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [2,4,32]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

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
def s2_d_1 : List (List Nat) := [[w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w6,w1],[w7,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8970181431921507452
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,64]
def s3_QM : List Nat := [1,2,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_1 : List (List Nat) := [[w8,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w4,w1],[w9,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8536140394893047414
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,16,32,64]
def s4_QM : List Nat := [1,8,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3]]
def s4_d_1 : List (List Nat) := [[w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w2,w4,w11],[w12,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 16782920098433788136
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64]
def s5_QM : List Nat := [2,4,16]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 4460883498590813672
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (17361641481138401520,4,[1,3,0],false) := mkSlice (w := 4) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (14757395258967641292,4,[2,3,0],false) := mkSlice (w := 2) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(18374966859414961920,4,[0,1,2],true),(12297829382473034410,4,[3,1,2],false),(17361641481138401520,4,[1,3,0],false),(1085102592571150095,3,[0,1,3],false),(14757395258967641292,4,[2,3,0],false),(71777214294589695,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_7
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(0,[]),(2,[(1,0,1)]),(3,[(3,0,2)]),(4,[(1,0,2)]),(3,[]),(3,[(0,0,2)]),(3,[(3,0,2),(3,3,1)]),(5,[]),(6,[(3,0,2)]),(6,[]),(2,[]),(2,[(2,0,2)]),(7,[]),(6,[(1,0,2)]),(4,[]),(0,[(2,0,1)]),(4,[(3,1,2)]),(3,[(0,0,1)]),(3,[(3,0,1)]),(6,[(1,1,2)]),(4,[(1,1,2)]),(4,[(3,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[3,5,6,7,8,10,11,12,13],[0,1,2,4,9,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128,256,1024,2048,4096,8192]
def s6_QM : List Nat := [1,2,4,16,512,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 24 24 127 9 7 128 72624976668147841 9223372036854775807 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,2,6,11,16,14,12,0,9,10,30,24,31,29,28,13],[25,32,21,41,44,56,60,76,5,26,27,15,33,34,35,36],[18,42,65,67,72,80,3,98,37,22,43,45,47,50,55,57],[58,59,61,66,68,69,71,70,112,77,78,79,87,88,89,90],[64,38,39,53,4,92,93,101,19,100,106,107,108,114,48,121],[54,130,63,131,73,74,81,82,83,86,23,91,115,75,118,40],[46,51,52,7,8,17,94,95,103,104,20,117,119,120,109,132],[133,138,143,84,85,97,102,113,116,124,62,125,126,127,96,134],[135,147,148,149,150,49]]
def s6_d_2 : List (List Nat) := [[w13,w14,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [7]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w16,w1,w17],[w2,w18,w19,w20],[w2,w21,w15,w20],[w22,w2,w18,w20],[w4,w14,w1,w23],[w4,w13,w14,w1],[w24,w14,w15,w20],[w25,w14,w15,w20],[w18,w26,w14,w20],[w2,w18,w15,w23],[w2,w18,w13,w15],[w24,w18,w15,w23],[w24,w18,w13,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 11 [507630274141532343]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 13 = s6_d_3.length := rfl
def s6_d_4_0 : List (List Nat) := [[w27,w28,w2,w4,w20],[w2,w4,w29,w1,w20],[w30,w2,w4,w1,w20],[w31,w2,w4,w1,w20],[w32,w2,w4,w1,w20],[w4,w6,w1,w33],[w7,w4,w34,w20],[w35,w5,w4,w20],[w2,w36,w1,w20,w37],[w27,w2,w4,w34,w20],[w2,w36,w1,w20,w38],[w39,w2,w4,w34,w20],[w40,w2,w4,w1,w20],[w2,w4,w41,w1,w20],[w2,w42,w6,w1,w20],[w2,w4,w43,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 13) (nx := s6_x_3) (decHints s6_P 22 [8584665255467794704,10446260903902912802,2]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w2,w44,w4,w1,w20],[w7,w18,w4,w20,w17],[w7,w45,w4,w1,w17],[w2,w18,w46,w4,w20],[w7,w18,w4,w14,w20],[w2,w4,w16,w1,w20],[w2,w4,w47,w1,w20],[w7,w2,w4,w48,w20],[w49,w2,w4,w1,w20],[w50,w2,w4,w1,w20],[w7,w2,w51,w4,w20],[w2,w4,w52,w1,w20],[w2,w53,w4,w1,w20],[w54,w2,w4,w1,w20],[w55,w2,w4,w1,w20],[w2,w4,w56,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 13) (nx := s6_x_3) (decHints s6_P 22 [1157619130311948656,85242150]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[w57,w2,w18,w15,w20],[w58,w2,w4,w1,w20],[w2,w59,w4,w1,w20],[w60,w2,w4,w1,w20],[w2,w18,w15,w20,w17],[w2,w4,w1,w19,w20],[w2,w4,w61,w1,w20],[w62,w2,w4,w63,w20],[w64,w2,w4,w1,w17],[w2,w65,w1,w15,w20],[w2,w21,w4,w1,w20],[w35,w2,w18,w15,w20],[w2,w4,w1,w66,w20],[w67,w2,w4,w1,w20],[w62,w68,w2,w4,w20],[w2,w4,w69,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 13) (nx := s6_x_3) (decHints s6_P 19 [16967030512576852231,16871659]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[w70,w2,w18,w15,w20],[w22,w2,w4,w1,w20],[w71,w2,w4,w1,w20],[w70,w2,w42,w4,w1],[w24,w4,w14,w1,w20],[w2,w18,w14,w15,w20],[w4,w14,w1,w20,w72],[w25,w4,w14,w1,w20],[w18,w14,w15,w20],[w2,w18,w4,w1,w23],[w2,w18,w4,w13,w1],[w24,w2,w18,w15,w20],[w24,w18,w4,w1,w23],[w24,w18,w4,w13,w1],[w24,w4,w1,w20,w72],[w24,w25,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 13) (nx := s6_x_3) (decHints s6_P 46 [12150759327635570611,7717763213749335927,14083531375646282679,5488547053677552321]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := [[w24,w18,w15,w20],[w2,w18,w15,w20,w72],[w25,w2,w18,w15,w20],[w73,w2,w18,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 13) (nx := s6_x_3) (decHints s6_P 16 [3995168478255150858,0]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4 : List (List Nat) := ((s6_d_4_0 ++ s6_d_4_1) ++ (s6_d_4_2 ++ (s6_d_4_3 ++ s6_d_4_4)))
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) (LevelN_append s6_l_4_2 (LevelN_append s6_l_4_3 s6_l_4_4)))
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 68 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := [[w74,w2,w4,w1,w20],[w0,w2,w18,w1,w20],[w62,w75,w2,w4,w20],[w0,w2,w4,w76,w1,w20],[w0,w2,w4,w1,w20,w77],[w78,w75,w2,w4,w1,w20],[w27,w0,w2,w4,w1,w20],[w7,w4,w6,w1,w20],[w35,w4,w6,w1,w20],[w2,w36,w4,w1,w20],[w2,w36,w1,w20],[w5,w2,w4,w20],[w2,w45,w4,w1,w11,w20],[w2,w4,w6,w1,w20,w77],[w78,w2,w4,w1,w11,w20],[w27,w2,w4,w6,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 68) (nx := s6_x_4) (decHints s6_P 219 [1175545194104229904,4899918594418208896,2495825632508772864,6234249281620100232,14046780159062720530,3166800782054928,9410585962175602977,1302062702072111658,81100137037570593,72059933922820608,13902729714684200451,13853143364251951648,16437630537189633794,940990768042696225,3298008153421917954,3387252419031470628,18508212949033743]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[w2,w79,w4,w1,w20],[w2,w4,w1,w33],[w2,w4,w80,w1],[w7,w4,w1,w20,w17],[w7,w2,w18,w4,w20],[w7,w2,w45,w4,w1,w20],[w7,w2,w4,w1,w20,w37],[w78,w7,w2,w4,w1,w20],[w7,w81,w2,w4,w1,w20],[w8,w2,w4,w1,w20],[w9,w2,w4,w76,w1,w20],[w9,w2,w4,w1,w20,w77],[w78,w82,w2,w4,w1,w20],[w27,w9,w2,w4,w1,w20],[w83,w2,w4,w1,w20],[w57,w2,w18,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 68) (nx := s6_x_4) (decHints s6_P 196 [3468299547377143824,2182241594546344032,6788298288729571814,12832251847273591269,1334401160722173640,11179134066546722945,937953286730379890,2445790319888979457,13069763890894871826,2318581011997277972,2450609520761634832,2589640233940414592,311294299532816417,1161982031249281040,3009501096595473]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[w57,w2,w4,w1,w15,w20],[w62,w57,w2,w4,w1,w20],[w2,w18,w4,w1,w20,w17],[w2,w4,w1,w15,w20,w17],[w62,w2,w4,w1,w20,w17],[w2,w45,w4,w1,w17],[w2,w84,w4,w1,w20],[w2,w65,w4,w1,w20],[w35,w2,w18,w4,w1,w20],[w35,w2,w4,w1,w15,w20],[w35,w62,w2,w4,w1,w20],[w85,w2,w4,w1,w20],[w70,w2,w18,w4,w1,w20],[w70,w2,w4,w1,w15,w20],[w62,w70,w2,w4,w1,w20],[w78,w70,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 68) (nx := s6_x_4) (decHints s6_P 206 [1301642592828838193,3511520189929272127,6999476167836897864,1518964313390252549,6220973899010243349,144134987928982591,7502718807186877954,4786174132551936,10160226845847486528,1531021303530066433,2319383291101355283,218428979990889921,216943561344483361,2418980774060823172,7841987549314704796,904173283791125]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := [[w2,w18,w4,w14,w1,w20],[w18,w4,w14,w1,w20],[w4,w14,w1,w20],[w24,w2,w18,w4,w1,w20],[w24,w18,w4,w1,w20],[w24,w4,w1,w20],[w2,w18,w4,w1,w20,w72],[w25,w2,w18,w4,w1,w20],[w2,w18,w15,w20],[w2,w18,w4,w1,w20],[w4,w86,w1,w20],[w87,w4,w1,w20],[w64,w2,w4,w1,w20],[w2,w88,w4,w1,w20],[w2,w42,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 68) (nx := s6_x_4) (decHints s6_P 262 [4526963818048261296,67832205242204164,153293361569598928,9088475205940068386,2283874985982004664,2363213290538060556,17329852001646770288,1224981364241133793,17435844907671518736,7138011956002025976,12460620206476161039,13522935528489549087,1081724841107889292,5201658673958493748,144118694117650432,16527688386030369538,9620222641751768593,17582906179162538501,4523399511016784,6936394461102473519,615040943133184,446727194627]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_4 : List (List Nat) := [[w2,w89,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_4 : LevelN true s6_T 5 s6_d_5_4 := levelStep_fast (nl := 68) (nx := s6_x_4) (decHints s6_P 20 [3472345682301419808,5243984]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5 : List (List Nat) := ((s6_d_5_0 ++ s6_d_5_1) ++ (s6_d_5_2 ++ (s6_d_5_3 ++ s6_d_5_4)))
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append s6_l_5_0 s6_l_5_1) (LevelN_append s6_l_5_2 (LevelN_append s6_l_5_3 s6_l_5_4)))
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 64 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := [[w0,w2,w4,w1,w20],[w2,w4,w6,w1,w20],[w7,w2,w4,w1,w20],[w9,w2,w4,w1,w20],[w57,w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 64) (nx := s6_x_5) (decHints s6_P 208 [2373696350230479121,16213261098605895952,18100019957915147014,2390884817964830523,3535649724685228818,2577218064483295838,4601800249892283682,1243821503294828795,1292802602667744786,11187242723684311323,2180620855383478756,14119383250137842210,1373916814817387040,15205000078387450386,1239582266577871602,1239317903888699889,2255647267368566290,24148]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := [[w2,w4,w1,w20,w17],[w35,w2,w4,w1,w20],[w70,w2,w4,w1,w20],[w2,w18,w4,w1,w20],[w2,w4,w1,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 64) (nx := s6_x_5) (decHints s6_P 218 [1367988320295916065,16427925095246336337,5993780102333622229,1454136353500848207,1230627389182120814,3815359684301361743,7305393676179429089,2936947513234974038,1302136331213874210,14820674920268239378,384198936767648847,14632810511995972033,1116912443863343341,708489409519531075,5768935681116287812,9548478947248489523,12840099199481814580,5324288589232064218,56501155864131]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_2 : List (List Nat) := [[w62,w2,w4,w1,w20],[w2,w45,w4,w1,w20],[w2,w4,w1,w20,w37],[w78,w2,w4,w1,w20],[w27,w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_2 : LevelN true s6_T 6 s6_d_6_2 := levelStep_fast (nl := 64) (nx := s6_x_5) (decHints s6_P 216 [3691578679636272144,5671161336873116736,4747709683768970526,6638114883644960816,5477204198703910737,454957398093864717,3472331625349776469,11597300234840245555,3545852780496485391,6225468050493288754,171421985675642099,10733837432892227938,3394976289561707315,16379644830639613527,4905585631491941713,8140910415916053556,16509705736298172381,343617]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ (s6_d_6_1 ++ s6_d_6_2))
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append s6_l_6_0 (LevelN_append s6_l_6_1 s6_l_6_2))
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 15 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 15) (nx := s6_x_6) (decHints s6_P 24 [16952383595392752395,17492480894318623596,7129998722713009316,6354735]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 8391460049216894068
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 4 2 4 85 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 7485096794202859488
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (17361641481138401520,4,[3,0,1],false) := mkSlice (w := 4) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(18374966859414961920,4,[2,0,1],true),(6148914691236517205,3,[2,1,3],false),(12297829382473034410,3,[1,3,2],false),(17361641481138401520,4,[3,0,1],false),(14757395258967641292,3,[0,3,2],false),(3689348814741910323,3,[2,0,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(0,[(2,0,2)]),(4,[]),(5,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[5,6,7,8,9,10,13,14],[0,1,2,3,4,11,12,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,128,256,512,1024,8192,16384]
def s8_QM : List Nat := [1,2,4,8,16,2048,4096,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 8 8 255 8 8 256 72340172838076673 18446744073709551615 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,3,0,7,6,2,10,9,11,5,12,8,4,17,13,14],[18,20,30,31,34,35,38,37,39,40,41,23,43,44,42,45],[36,22,19,21,15]]
def s8_d_3 : List (List Nat) := [[w90,w2,w4,w1],[w91,w6,w1,w20],[w0,w34,w1,w20],[w92,w2,w4,w20],[w93,w2,w4,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 5 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w28,w2,w4,w1,w20],[w91,w2,w4,w1,w20],[w0,w6,w1,w20],[w12,w0,w2,w1,w20],[w57,w4,w6,w1,w20],[w2,w4,w34,w1,w20],[w2,w4,w95,w1,w20],[w2,w96,w4,w1,w20],[w2,w97,w4,w1,w20],[w3,w70,w4,w1,w20],[w3,w2,w18,w1,w20],[w25,w2,w4,w1,w20],[w81,w2,w18,w1,w20],[w2,w98,w4,w1,w20],[w2,w98,w4,w1],[w12,w2,w45,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 5) (nx := s8_x_3) (decHints s8_P 21 [582659070600704178,38959520539]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w93,w2,w4,w1,w20],[w93,w2,w4,w20],[w68,w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 5) (nx := s8_x_3) (decHints s8_P 4 [43412]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ s8_d_4_1)
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 s8_l_4_1)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 19 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w2,w4,w1,w20],[w2,w4,w6,w1,w20],[w3,w2,w4,w1,w20],[w75,w2,w4,w1,w20],[w12,w2,w4,w1,w20],[w57,w2,w4,w1,w20],[w81,w2,w4,w1,w20],[w2,w4,w76,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 19) (nx := s8_x_4) (decHints s8_P 167 [7135709520957812736,6499591889123520512,369940930992835328,3010602877388032,72906421651057411,5826250616429656866,18152675437985337605,288838492183663432,45601977401413635,4764901871527797308,2459887567968095249,5117205553565776]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 8 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 8) (nx := s8_x_5) (decHints s8_P 24 [13989225739277002507,2421893311378823110,1]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 9218877819582417032
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,11,15),(3,7,15),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,7,[2,3,4,1],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,7,[2,3,4,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,7,11,20,23,24,27,29,30],[1,2,13,14,15,16,19,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,128,2048,1048576,8388608,16777216,134217728,536870912,1073741824]
def s9_QM : List Nat := [2,4,8192,16384,32768,65536,524288,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_7 : List (List Nat) := [[w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [114656]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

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
def s10_d_1 : List (List Nat) := [[w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w2,w4,w15],[w2,w15],[w62,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 3 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 3) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3761688987579986996
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32]
def s11_QM : List Nat := [1,2,8,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w4,w100],[w79,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w0,w4,w1],[w9,w4,w1],[w4,w1,w11],[w7,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 6365935209750747224
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,16,64]
def s12_QM : List Nat := [1,2,4,32,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 31 3 5 32 1057 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w2,w101],[w102,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w2,w1],[w3,w2,w1],[w2,w1,w15],[w62,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [16]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 18159353737259449346
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,10,11,12,13],[0,2,3,5,8,9])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,1024,2048,4096,8192]
def s13_QM : List Nat := [1,4,8,32,256,512]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 5 6 64 17043521 1073741823 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2272]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 18356952186023378624
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,9,10,12],[1,2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,128,512,1024,4096]
def s14_QM : List Nat := [2,4,8,16,32,256]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 5 6 64 17043521 1073741823 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [992]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 17285079119224172512
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[5,6,8,9],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,64,256,512]
def s15_QM : List Nat := [1,2,8,16]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 4017272166323075008
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s16_B s11_B s11_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(2,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,9,10,12,13],[1,2,3,4,11,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,512,1024,4096,8192]
def s16_QM : List Nat := [2,4,8,16,2048,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 63 6 6 64 1090785345 68719476735 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s16_d_3 : List (List Nat) := [[w2,w88,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [4]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w2,w4,w76,w1,w20],[w2,w4,w1,w20,w77],[w103,w2,w4,w1,w20],[w27,w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 12 [35597245875458]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 15 [8322109356397044448,152]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 6876533119725230704
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (67555025218437360,4,[4,0,1],true) := mkSlice (w := 4) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (14355442858917939,3,[4,0,2],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (17361641481138401520,5,[4,1,3,0],true) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (3689348814741910323,8,[4,0,3,2],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,3,4,2],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (1229782938247303441,3,[4,3,2],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (71776119077928960,4,[2,0,1],false) := mkSlice (w := 16) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (3689292520605548544,4,[2,0,3],false) := mkSlice (w := 16) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (23925738098196565,3,[4,1,2],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (281470681808895,6,[1,0,3,2],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(17361376567555522560,4,[0,1,3],false),(47851476196393130,3,[1,2,4],false),(187647121205930,4,[1,2,3],false),(67555025218437360,4,[4,0,1],true),(14699973487531969536,4,[0,2,4],false),(225176545447116,4,[0,3,2],false),(14355442858917939,3,[4,0,2],false),(17361641481138401520,5,[4,1,3,0],true),(71777214294589695,7,[0,1,4,2],false),(3689348814741910323,8,[4,0,3,2],false),(1085102592571150095,5,[1,0,3,4],false),(6148914691236517205,4,[1,3,4,2],false),(1229782938247303441,3,[4,3,2],false),(71776119077928960,4,[2,0,1],false),(3689292520605548544,4,[2,0,3],false),(217020518514230019,4,[0,3,4],false),(23925738098196565,3,[4,1,2],false),(2459565876494606882,4,[2,3,4],false),(281470681808895,6,[1,0,3,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[(1,0,2)]),(3,[(2,0,1)]),(4,[]),(3,[(2,0,2)]),(5,[(1,1,2),(0,3,0)]),(6,[]),(7,[(1,1,2)]),(4,[(1,1,2)]),(8,[]),(9,[(0,1,3),(1,4,0)]),(10,[(1,0,2)]),(8,[(0,0,3),(3,4,2)]),(11,[(1,0,1)]),(12,[]),(9,[]),(3,[]),(13,[(0,0,1)]),(13,[]),(5,[(2,0,1)]),(5,[]),(14,[(0,0,1)]),(15,[]),(16,[]),(0,[]),(5,[(1,1,2)]),(8,[(0,0,3),(3,0,2)]),(8,[(0,0,3),(1,0,1)]),(17,[(1,0,2)]),(9,[(1,0,2),(0,4,1)]),(9,[(0,1,2),(0,0,2)]),(8,[(0,0,1),(3,0,2)]),(9,[(0,1,2),(3,4,3)]),(8,[(1,0,1),(0,0,1)]),(8,[(0,1,3),(1,0,1)]),(4,[(3,1,2)]),(9,[(0,2,3),(1,0,3)]),(9,[(3,0,3),(0,2,3)]),(13,[(0,0,2)]),(5,[(2,1,2)]),(18,[(1,2,3),(0,4,1)]),(8,[(3,0,1),(3,1,3)]),(8,[(3,0,1),(3,4,2)]),(8,[(3,0,1),(0,0,2)]),(4,[(1,0,2)]),(8,[(1,0,1),(0,4,3)]),(9,[(0,0,2),(1,4,1)]),(9,[(0,2,3),(3,4,1)]),(14,[]),(17,[]),(9,[(2,1,3)]),(2,[]),(10,[]),(18,[(0,1,3)]),(9,[(0,1,3)]),(9,[(1,2,3),(0,4,1)]),(18,[(2,1,2)]),(18,[(1,2,3)]),(9,[(1,0,1)]),(8,[(0,0,3),(1,4,1)]),(8,[(3,0,3)]),(9,[(0,1,3),(2,0,2)]),(9,[(0,1,3),(1,0,2)]),(2,[(3,0,1)]),(9,[(2,0,2),(1,4,3)]),(9,[(1,1,3)]),(0,[(2,1,2)]),(9,[(2,1,3),(3,4,2)]),(9,[(3,0,3),(2,1,3)]),(9,[(2,1,3),(1,0,2)]),(9,[(3,1,3)]),(8,[(3,0,3),(1,4,1)]),(8,[(2,0,1),(3,0,3)]),(8,[(0,0,3)]),(9,[(3,1,3),(2,0,2)]),(8,[(3,0,3),(3,4,2)]),(8,[(3,0,3),(0,0,2)]),(9,[(0,2,3)]),(9,[(2,1,2),(0,0,2)]),(9,[(0,0,2)]),(8,[(3,0,2)]),(4,[(3,0,2)]),(8,[(1,0,1)]),(8,[(0,0,2),(3,4,3)]),(3,[(1,0,1)]),(14,[(3,0,1)]),(8,[(3,0,2),(3,4,3)]),(8,[(0,0,2)]),(18,[(3,2,3)]),(18,[]),(18,[(2,2,3)]),(9,[(0,1,2),(1,4,3)]),(8,[(0,0,1),(3,4,3)]),(8,[(3,1,2),(0,0,1)]),(8,[(2,0,1),(3,4,3)]),(9,[(3,1,2),(1,4,3)]),(9,[(3,1,2),(3,4,3)]),(8,[(3,0,1),(3,4,3)]),(9,[(3,1,2)]),(8,[(3,1,3)]),(9,[(0,2,3),(1,4,0)]),(9,[(0,2,3),(3,4,0)]),(8,[(0,1,3),(3,4,2)]),(8,[(3,2,3),(0,1,3)]),(8,[(3,1,2),(0,1,3)]),(9,[(1,0,3),(1,0,2)]),(9,[(1,0,3),(0,4,2)]),(8,[(0,1,2),(3,4,3)]),(8,[(3,1,2),(3,4,0)]),(8,[(3,1,2),(3,4,3)]),(9,[(0,1,3),(1,0,3)]),(9,[(1,0,3),(0,4,1)]),(9,[(3,0,3),(3,4,1)]),(9,[(0,1,3),(3,4,0)]),(9,[(0,0,1)]),(9,[(2,1,3),(1,0,3)]),(9,[(2,1,3),(2,0,2)]),(9,[(3,1,3),(1,0,2)]),(9,[(1,0,1),(2,4,2)]),(9,[(2,1,2),(1,4,3)]),(8,[(0,2,3)]),(9,[(2,1,2),(1,0,3)]),(9,[(3,0,3),(2,1,2)]),(9,[(0,0,1),(1,4,3)]),(9,[(3,2,3)]),(9,[(2,0,3),(1,0,1)]),(9,[(1,0,1),(0,4,2)]),(9,[(2,0,1),(1,4,3)]),(9,[(2,0,1),(3,4,3)]),(9,[(1,0,3),(2,0,1)]),(9,[(0,1,2)]),(8,[(0,0,1)]),(9,[(2,1,2)]),(9,[(1,1,2)]),(8,[(2,0,1)]),(8,[(3,0,1)]),(8,[(0,1,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(8,[(0,1,2)]),(9,[(2,0,2)]),(9,[(1,0,2)]),(8,[(3,1,2)]),(9,[(0,0,3),(3,4,1)]),(9,[(2,0,3),(3,4,1)]),(9,[(1,0,2),(2,4,3)]),(9,[(3,0,1)]),(9,[(2,0,1)]),(9,[(0,0,3)]),(9,[(3,0,3)]),(9,[(1,0,3)]),(9,[(2,0,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[4,5,6,9,11,12,14,17,18,19,21,22,24,25,26,27,28,30],[0,1,2,3,7,8,10,13,15,16,20,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,512,2048,4096,16384,131072,262144,524288,2097152,4194304,16777216,33554432,67108864,134217728,268435456,1073741824]
def s17_QM : List Nat := [1,2,4,8,128,256,1024,8192,32768,65536,1048576,8388608,536870912,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 153 153 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[4,0,1,19,17,2,8,10,21,24,25,7,12,50,16,20],[18,49,14,90,9,3,53,52,11,15,55,13,23,26,54,81],[74,71,22,51,88,37,59,36,61,30,56,38,57,29,79,87],[66,34,45,121,69,27,155,158,31,89,153,154,6,167,125,5],[156,111,166,168,185,33,219,58,78,163,169,186,196,213,215,84],[151,164,197,40,202,204,205,228,157,159,160,161,171,181,184,198],[200,201,214,220,221,226,229,162,172,173,176,178,188,190,195,199],[203,206,208,209,211,212,217,218,48,233,272,80,323,99,112,165],[170,175,180,187,189,192,207,210,216,225,230,232,235,236,237,239],[62,253,254,293,294,295,297,300,306,312,320,413,119,147,150,174],[179,182,183,191,227,231,234,238,244,250,255,256,258,260,263,273],[280,282,283,285,287,298,319,325,332,336,341,342,343,361,363,374],[113,115,194,39,222,223,224,240,241,247,249,267,268,269,270,271],[279,281,286,288,296,307,308,313,316,321,324,326,328,329,330,334],[335,338,339,86,352,353,357,362,365,366,399,401,419,449,152,177],[35,193,41,46,243,245,246,248,251,252,257,259,261,265,266,274],[276,278,289,290,291,292,303,304,305,310,311]]
def s17_d_3 : List (List Nat) := [[w104,w2,w37,w105],[w106,w1,w37,w107],[w108,w1,w109,w110],[w2,w111,w48,w105],[w2,w112,w1,w37],[w113,w114,w20,w105],[w115,w2,w116,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 7 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w2,w1,w118,w119,w99],[w2,w1,w118,w119,w120],[w121,w2,w1,w118,w120],[w122,w2,w118,w37,w105],[w2,w1,w118,w123,w99],[w2,w1,w124,w37,w120],[w122,w2,w1,w20,w119],[w35,w125,w1,w37,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 1 [1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w75,w2,w124,w37,w105],[w126,w127,w2,w37,w99],[w35,w75,w1,w123,w99],[w75,w2,w128,w37,w105],[w129,w106,w2,w1,w37],[w130,w2,w37,w105,w131],[w132,w130,w2,w20,w105],[w104,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 6 [4261221665]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w30,w2,w37,w105,w131],[w30,w133,w1,w37,w99],[w106,w75,w2,w37,w105],[w106,w2,w37,w105],[w134,w2,w20,w37,w105],[w106,w2,w1,w135,w37],[w2,w1,w37,w136,w131],[w75,w1,w37,w107,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 5 [252710673]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w2,w1,w137,w138,w99],[w139,w35,w2,w137,w99],[w140,w2,w137,w20,w99],[w2,w1,w137,w128,w99],[w2,w116,w137,w20,w99],[w2,w1,w137,w141,w99],[w2,w1,w137,w142,w99],[w133,w53,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 5 [278972533425]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w143,w2,w1,w37],[w35,w140,w2,w37,w105],[w144,w145,w1,w37,w99],[w145,w1,w146,w99],[w147,w148,w1,w37,w99],[w2,w149,w1,w37,w150],[w151,w2,w149,w1,w37],[w2,w48,w1,w146,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 0 []) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w2,w1,w117,w152,w99],[w153,w2,w1,w117,w99],[w2,w1,w154,w123,w99],[w140,w155,w2,w37,w99],[w129,w156,w1,w37],[w108,w57,w1,w109,w99],[w108,w133,w1,w37,w99],[w157,w108,w2,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 4 [3172004321]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w108,w1,w20,w107,w99],[w145,w1,w107,w77,w99],[w158,w2,w1,w37,w131],[w159,w145,w1,w37,w131],[w148,w2,w37,w105,w131],[w160,w2,w1,w37,w99],[w148,w133,w1,w37,w99],[w125,w2,w1,w37,w161]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 3 [45323]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_7 : List (List Nat) := [[w162,w125,w2,w48,w99],[w163,w2,w1,w37,w99],[w125,w164,w1,w37,w99],[w2,w165,w48,w20,w99],[w125,w2,w48,w105,w131],[w2,w111,w48,w1,w99],[w125,w133,w48,w1,w99],[w2,w111,w1,w37,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_7 : LevelN true s17_T 4 s17_d_4_7 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 7 [3185226414444785]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_8 : List (List Nat) := [[w166,w2,w1,w37,w99],[w167,w2,w1,w37,w161],[w167,w168,w2,w1,w37],[w168,w155,w2,w169,w37],[w168,w140,w155,w2,w37],[w155,w1,w170,w37,w99],[w151,w155,w2,w1,w37],[w2,w1,w37,w171,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_8 : LevelN true s17_T 4 s17_d_4_8 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 5 [298971617]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_9 : List (List Nat) := [[w155,w1,w37,w107,w99],[w113,w2,w37,w77,w150],[w2,w1,w37,w172,w99],[w113,w2,w37,w105,w131],[w132,w113,w2,w20,w105],[w113,w114,w1,w20,w99],[w173,w2,w48,w37,w105],[w173,w2,w37,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_9 : LevelN true s17_T 4 s17_d_4_9 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 10 [5011355242377483]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_10 : List (List Nat) := [[w2,w114,w48,w20,w105],[w2,w1,w174,w37,w99],[w2,w48,w1,w107,w131],[w2,w1,w117,w175,w131],[w176,w2,w1,w117,w131],[w115,w2,w1,w117],[w177,w2,w1,w117,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_10 : LevelN true s17_T 4 s17_d_4_10 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 10 [80535999889387981]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := (((s17_d_4_0 ++ s17_d_4_1) ++ (s17_d_4_2 ++ (s17_d_4_3 ++ s17_d_4_4))) ++ ((s17_d_4_5 ++ (s17_d_4_6 ++ s17_d_4_7)) ++ (s17_d_4_8 ++ (s17_d_4_9 ++ s17_d_4_10))))
set_option maxRecDepth 16384 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append (LevelN_append s17_l_4_0 s17_l_4_1) (LevelN_append s17_l_4_2 (LevelN_append s17_l_4_3 s17_l_4_4))) (LevelN_append (LevelN_append s17_l_4_5 (LevelN_append s17_l_4_6 s17_l_4_7)) (LevelN_append s17_l_4_8 (LevelN_append s17_l_4_9 s17_l_4_10))))
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 87 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w2,w1,w118,w37,w99,w120],[w2,w1,w118,w37,w120],[w178,w2,w1,w20,w118,w120],[w179,w2,w4,w1,w118,w120],[w122,w2,w1,w118,w37,w99],[w122,w2,w4,w20,w118,w105],[w122,w2,w4,w1,w124,w118],[w122,w2,w1,w118,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 34 [1286863040724955153,1517449307881197583,1707076581839950065,15407889]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w30,w2,w1,w118,w37,w99],[w75,w2,w118,w37,w99,w105],[w2,w1,w118,w37,w99,w180],[w129,w2,w1,w118,w37,w99],[w2,w4,w1,w20,w181,w99],[w182,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w124,w120],[w122,w2,w1,w20,w37,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 33 [945478919190000567,15061730060133269940,5467916496121739964]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w179,w122,w2,w4,w1,w20],[w75,w2,w1,w20,w119,w99],[w121,w75,w2,w1,w20,w99],[w75,w2,w1,w20,w183,w99],[w178,w75,w2,w20,w105],[w127,w2,w4,w20,w120],[w2,w1,w20,w37,w184,w120],[w30,w2,w1,w20,w37,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 31 [135654497594949299,6592159740772174611,15798270063915244561]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w75,w2,w1,w20,w119,w120],[w121,w75,w2,w1,w20,w120],[w185,w178,w2,w1,w20,w120],[w75,w2,w1,w20,w183,w120],[w35,w2,w1,w37,w120],[w2,w1,w20,w37,w109,w120],[w125,w2,w1,w20,w37,w120],[w75,w2,w1,w124,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 36 [14246209146115272719,8868004911016492471,15846921613153604059,13364962480037755]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w75,w2,w4,w20,w124,w105],[w122,w75,w2,w20,w37,w105],[w122,w75,w2,w1,w37,w131],[w186,w122,w75,w2,w20,w105],[w122,w75,w2,w1,w124,w37],[w30,w122,w2,w1,w20,w37],[w35,w122,w2,w1,w37],[w122,w2,w1,w37,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 43 [1564172950875102043,8866479563882564625,13067107530003835819,13941785530520286551,19665170]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w127,w2,w4,w20,w187,w99],[w126,w127,w2,w4,w20,w99],[w127,w2,w20,w37,w99],[w35,w75,w11,w37,w99],[w75,w2,w188,w37,w99],[w35,w75,w1,w37,w99,w180],[w35,w30,w2,w1,w37,w99],[w35,w125,w75,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 41 [7359421798102805551,7473271852927974178,13695206454080923569,428390350553853987]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w35,w75,w2,w37,w99,w105],[w139,w35,w75,w2,w37,w99],[w189,w75,w2,w4,w20,w105],[w189,w2,w1,w20,w37,w99],[w189,w2,w4,w20,w105],[w190,w75,w2,w1,w37,w99],[w75,w2,w1,w20,w123,w99],[w191,w75,w2,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 32 [1564164301582087521,3251417861048296885,6275250130769]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w192,w75,w2,w20,w105],[w190,w75,w2,w4,w105],[w191,w190,w75,w2,w1,w99],[w75,w2,w1,w128,w37,w99],[w75,w2,w4,w20,w128,w105],[w129,w75,w2,w20,w37,w105],[w129,w75,w2,w1,w37,w131],[w75,w2,w193,w4,w20,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 38 [6129781015655292507,17668190563377240923,1231090317787093857,24513066063]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w186,w129,w75,w2,w20,w105],[w129,w106,w2,w4,w1,w20],[w130,w2,w20,w37,w99,w105],[w130,w2,w1,w37,w99,w131],[w132,w130,w2,w1,w20,w99],[w30,w2,w1,w37,w77,w99],[w30,w2,w20,w37,w99,w105],[w139,w30,w2,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 22 [365371497596123825,148354954052483087,1034830263218]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w30,w2,w1,w37,w99,w131],[w194,w2,w1,w20,w37,w99],[w2,w1,w195,w20,w37,w99],[w75,w2,w37,w105,w131],[w132,w75,w2,w20,w37,w105],[w106,w75,w2,w1,w37,w99],[w106,w2,w1,w37,w99],[w75,w133,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 75 [2235261223897877,3391516119067988327,17856261378771070737,792745765951856672,15199952547274492939,8869758102347738897,8869758520922281295,17]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w75,w2,w1,w135,w37,w131],[w2,w1,w20,w37,w136,w99],[w75,w1,w20,w37,w107,w99],[w196,w2,w1,w20,w37,w99],[w197,w75,w1,w20,w37,w99],[w134,w2,w1,w20,w37,w99],[w106,w75,w2,w4,w20,w105],[w106,w2,w4,w20,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 39 [5724109414301980239,411242702773989654,17707642532512773394,4493417006024209682]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w198,w75,w4,w20,w105],[w106,w2,w4,w1,w37,w99],[w199,w75,w2,w1,w20,w99],[w35,w145,w1,w11,w37,w99],[w35,w2,w1,w200,w37,w99],[w201,w2,w1,w20,w37,w99],[w2,w1,w202,w20,w37,w99],[w127,w2,w203,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 22 [13020887541012452625,1196779785823157]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w140,w2,w4,w20,w33,w99],[w204,w2,w4,w1,w20],[w35,w2,w1,w137,w37,w99],[w35,w2,w1,w137,w99],[w35,w7,w125,w1,w37,w99],[w139,w35,w7,w2,w37,w99],[w7,w140,w2,w20,w37,w99],[w7,w2,w1,w128,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 32 [8863277731888331851,17804493605266958,5692679049857598450,2743]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w129,w2,w1,w137,w20,w99],[w2,w1,w137,w20,w109,w99],[w139,w2,w137,w20,w37,w99],[w132,w2,w1,w137,w20,w99],[w139,w2,w137,w20,w99],[w205,w2,w1,w137,w20,w99],[w2,w1,w20,w37,w206,w99],[w207,w7,w2,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 35 [16933845420181772022,5071352526594319094,17759648465888350271,2953867584]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w208,w2,w1,w20,w37,w99],[w7,w2,w116,w20,w37,w99],[w2,w53,w1,w209,w37,w99],[w35,w2,w53,w1,w37,w99],[w35,w82,w145,w1,w37,w99],[w2,w53,w1,w37,w77,w99],[w2,w53,w1,w37,w99,w131],[w82,w155,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 32 [4283537872965820528,795794677625398194,1713542622434095]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w2,w210,w1,w37,w99],[w82,w133,w1,w37,w99],[w2,w211,w1,w20,w37,w99],[w82,w212,w1,w20,w37,w99],[w2,w210,w4,w1,w37,w99],[w82,w133,w4,w1,w37,w99],[w145,w2,w1,w188,w37,w99],[w35,w213,w2,w1,w37,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 36 [1707171506590589440,12898432621537735413,1542616885214915]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w35,w2,w215,w1,w37,w99],[w143,w2,w4,w1,w20],[w216,w2,w1,w37,w214],[w145,w2,w1,w37,w99,w214],[w217,w129,w2,w1,w37],[w218,w35,w2,w1,w37,w99],[w35,w2,w1,w219,w37,w105],[w35,w220,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 38 [1234305778811863554,15959357929959780987,72108313610358561,2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_17 : List (List Nat) := [[w35,w145,w1,w37,w99,w180],[w35,w2,w221,w1,w37,w99],[w35,w2,w1,w123,w37,w99],[w35,w2,w1,w123,w99],[w35,w2,w222,w37,w99],[w35,w140,w2,w1,w37,w99],[w35,w140,w2,w4,w20,w105],[w35,w140,w2,w4,w223,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_17 : LevelN true s17_T 5 s17_d_5_17 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 46 [2573721433736749279,17375462483783516683,2471181117380670176,141776664898315441,8223]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_18 : List (List Nat) := [[w35,w140,w2,w37,w99],[w35,w129,w2,w1,w37,w105],[w35,w108,w2,w1,w37,w99],[w35,w125,w145,w1,w99],[w35,w145,w1,w224,w37,w99],[w35,w108,w145,w1,w37,w99],[w35,w145,w1,w37,w99,w225],[w35,w145,w1,w37,w99,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_18 : LevelN true s17_T 5 s17_d_5_18 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 37 [2645022491324129810,15132271701156369234,12731712288855498758,760576]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_19 : List (List Nat) := [[w139,w35,w145,w1,w37,w99],[w35,w145,w1,w135,w99],[w35,w148,w2,w1,w37,w99],[w35,w125,w2,w48,w1,w99],[w125,w147,w1,w37,w99],[w35,w125,w1,w226,w37,w99],[w35,w125,w148,w1,w37,w99],[w35,w125,w1,w37,w99,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_19 : LevelN true s17_T 5 s17_d_5_19 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 32 [792655477416659023,12708016863993417906,186044858535714823]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_20 : List (List Nat) := [[w139,w35,w125,w1,w37,w99],[w2,w48,w149,w1,w37,w99],[w2,w149,w1,w37,w99],[w35,w2,w48,w1,w37,w150],[w35,w2,w1,w37,w150],[w35,w151,w2,w48,w1,w37],[w35,w151,w2,w1,w37],[w35,w2,w48,w37,w99,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_20 : LevelN true s17_T 5 s17_d_5_20 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 48 [2585197476535595010,12758892035970900977,14442933163425599664,16522318696276406460,667090179250]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_21 : List (List Nat) := [[w139,w35,w2,w48,w37,w99],[w35,w2,w48,w1,w135,w99],[w139,w35,w227,w2,w37,w99],[w35,w2,w1,w117,w37,w99],[w35,w2,w1,w117,w99],[w144,w2,w1,w37,w99],[w35,w2,w1,w228,w37,w99],[w229,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_21 : LevelN true s17_T 5 s17_d_5_21 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 46 [11172035404818743504,1259027397761239963,5702232368782735795,5433160890196865832,2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_22 : List (List Nat) := [[w35,w230,w1,w37,w99],[w35,w231,w1,w37,w99],[w2,w1,w37,w146,w99],[w207,w35,w2,w1,w37,w99],[w144,w2,w4,w1,w37,w99],[w2,w1,w232,w37,w180],[w233,w2,w1,w20,w37],[w103,w233,w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_22 : LevelN true s17_T 5 s17_d_5_22 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 48 [5829828798069827106,17829752294893517691,16301625604103889060,2289261142221073]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_23 : List (List Nat) := [[w234,w2,w1,w37,w99],[w155,w216,w1,w37,w99],[w145,w2,w1,w37,w180,w131],[w235,w2,w1,w20,w37,w99],[w2,w1,w236,w37,w180],[w190,w213,w2,w1,w37],[w133,w2,w1,w37,w180],[w2,w1,w123,w37,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_23 : LevelN true s17_T 5 s17_d_5_23 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 59 [72387447711561489,28845760855374593,10326762171683615099,1305502305511766808,1307136111399610289,30]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_24 : List (List Nat) := [[w237,w2,w1,w20,w123,w99],[w213,w2,w1,w20,w238],[w78,w190,w213,w2,w1],[w239,w190,w213,w2,w1],[w191,w190,w213,w2,w1],[w2,w222,w37,w131],[w140,w2,w37,w77,w99],[w140,w2,w20,w37,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_24 : LevelN true s17_T 5 s17_d_5_24 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 63 [3551989128758502207,1390375595409492891,2388229974133708113,2246190245764391201,17705151731745238033,6277918382849]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_25 : List (List Nat) := [[w140,w155,w2,w4,w20,w99],[w140,w240,w2,w4,w20,w105],[w186,w140,w2,w20,w105],[w140,w2,w223,w37,w99],[w2,w1,w128,w37,w105],[w241,w2,w1,w37,w99],[w129,w155,w2,w1,w37,w99],[w129,w155,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_25 : LevelN true s17_T 5 s17_d_5_25 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 66 [13021516600121095515,13912167637665890852,6133510902910096066,75166404961110451,1707165482514301632,1220892214208914961,1172779700495]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_26 : List (List Nat) := [[w129,w2,w1,w37,w242],[w129,w133,w2,w1,w37,w131],[w129,w133,w2,w1,w37],[w157,w129,w2,w1,w37],[w129,w156,w4,w1,w20],[w186,w129,w240,w2,w1,w20],[w145,w1,w224,w20,w109,w99],[w108,w125,w2,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_26 : LevelN true s17_T 5 s17_d_5_26 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 54 [17400550153080979729,8151815985619014001,9363681985661374946,12326649606378191633,17303167807836452799,160]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_27 : List (List Nat) := [[w108,w145,w1,w20,w109,w99],[w108,w2,w1,w20,w109,w99],[w108,w2,w1,w37,w99,w131],[w108,w2,w1,w20,w135,w99],[w132,w108,w2,w1,w20,w99],[w125,w145,w2,w1,w77,w99],[w145,w2,w1,w37,w225,w131],[w243,w2,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_27 : LevelN true s17_T 5 s17_d_5_27 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 34 [4896825754081570592,8865231370723587375,3316813953639126965,539090978]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_28 : List (List Nat) := [[w243,w145,w1,w20,w99],[w145,w2,w1,w135,w77,w99],[w162,w145,w2,w1,w37,w99],[w158,w2,w1,w20,w37,w99],[w159,w145,w1,w20,w37,w99],[w145,w2,w1,w37,w105,w131],[w132,w145,w2,w1,w20,w105],[w244,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_28 : LevelN true s17_T 5 s17_d_5_28 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 41 [12685265793875162080,6979870766126849296,1661724848282660976,2376124591855326193,30107]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_29 : List (List Nat) := [[w145,w245,w1,w20,w37,w99],[w145,w133,w1,w37,w99],[w157,w145,w2,w1,w37,w99],[w145,w1,w20,w107,w99],[w145,w2,w246,w1,w20,w99],[w247,w2,w48,w1,w20,w99],[w2,w48,w1,w20,w109,w150],[w125,w2,w248,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_29 : LevelN true s17_T 5 s17_d_5_29 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 48 [12760862112645362144,1526552830168431367,12732347882550528031,16150561511132700452,163164291]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_30 : List (List Nat) := [[w148,w2,w20,w37,w99,w105],[w148,w2,w1,w37,w99,w131],[w125,w2,w249,w1,w37,w99],[w2,w249,w1,w37,w99],[w125,w155,w2,w1,w37,w99],[w125,w2,w48,w1,w77,w99],[w125,w2,w48,w77,w99],[w162,w125,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_30 : LevelN true s17_T 5 s17_d_5_30 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 49 [2284721661512039199,1220773595529588747,7382516557530857591,13898302402209123824,5729687081165304514,2214149916]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_31 : List (List Nat) := [[w125,w2,w48,w20,w99,w105],[w139,w125,w2,w48,w20,w99],[w125,w2,w48,w1,w99,w131],[w125,w250,w2,w1,w20,w99],[w2,w165,w1,w20,w37,w99],[w125,w240,w1,w20,w37,w99],[w125,w2,w1,w37,w105,w131],[w251,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_31 : LevelN true s17_T 5 s17_d_5_31 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 34 [941254656607095494,2162325070573400241,17375645961123675911,481223111380]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_32 : List (List Nat) := [[w125,w252,w1,w20,w37,w99],[w2,w111,w1,w37,w99],[w125,w133,w1,w37,w99],[w157,w125,w2,w1,w37,w99],[w253,w155,w2,w1,w37,w99],[w168,w155,w2,w1,w37,w77],[w168,w2,w1,w37,w77],[w167,w155,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_32 : LevelN true s17_T 5 s17_d_5_32 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 56 [12830174823655165952,5899818105859680119,2246206456586550095,3183500094706761475,5278829079147201,2969321339]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_33 : List (List Nat) := [[w155,w2,w1,w37,w161],[w2,w1,w37,w161],[w168,w155,w2,w1,w37,w99],[w168,w155,w2,w1,w37],[w155,w2,w48,w1,w37,w99],[w155,w2,w1,w135,w37,w99],[w2,w1,w170,w37,w77,w99],[w113,w2,w1,w37,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_33 : LevelN true s17_T 5 s17_d_5_33 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 66 [1259815989488890849,4574387815337932753,17848066546774310423,16254326886164979984,10085724568798951345,10351788758991312507,10311844285747419067,2164368775626505]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_34 : List (List Nat) := [[w151,w2,w1,w37,w77],[w2,w48,w170,w37,w77,w99],[w113,w2,w48,w37,w77,w99],[w254,w2,w48,w37,w99],[w2,w48,w37,w77,w150],[w151,w2,w48,w37,w77],[w162,w2,w48,w37,w99],[w2,w1,w37,w107,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_34 : LevelN true s17_T 5 s17_d_5_34 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 64 [12758991428016413889,733817772840782608,13415957255468810512,14754602766860095673,5291677557243074,2184124816104522736,2533302495]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_35 : List (List Nat) := [[w255,w2,w1,w37,w77,w99],[w256,w2,w1,w37,w99],[w156,w2,w1,w37,w99],[w156,w1,w37,w99],[w164,w2,w1,w37,w99],[w2,w1,w170,w20,w37,w150],[w113,w2,w1,w20,w37,w150],[w113,w151,w2,w1,w20,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_35 : LevelN true s17_T 5 s17_d_5_35 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 59 [28813833676501115,8871547970246914529,8210872589646983665,13237874884104577504,11176158639351640064,810702532785]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_36 : List (List Nat) := [[w113,w2,w20,w37,w99,w105],[w139,w113,w2,w20,w37,w99],[w113,w2,w1,w37,w99,w131],[w113,w2,w1,w20,w135,w99],[w132,w113,w2,w1,w20,w99],[w132,w2,w48,w1,w20,w150],[w2,w48,w37,w105,w131],[w132,w2,w48,w20,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_36 : LevelN true s17_T 5 s17_d_5_36 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 53 [2235954825087926774,12894075052641801212,2448194715677995281,16214631732728646417,17586291129083225073,13020359088817254176,276]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_37 : List (List Nat) := [[w133,w2,w48,w1,w37,w99],[w173,w2,w48,w1,w37,w99],[w173,w2,w1,w37,w99],[w2,w48,w1,w135,w131],[w2,w48,w1,w20,w107,w99],[w2,w114,w48,w1,w20,w99],[w139,w257,w2,w20,w37,w99],[w258,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_37 : LevelN true s17_T 5 s17_d_5_37 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 69 [365670456246123375,556107393784738144,6850399382198034238,207447105448444176,16071940451133493515,5638225392961978144,135752927180544]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_38 : List (List Nat) := [[w159,w2,w1,w37,w131],[w2,w1,w117,w37,w131],[w2,w1,w117,w131],[w2,w114,w1,w20,w37,w105],[w2,w116,w20,w37,w105],[w132,w2,w1,w20,w117],[w2,w1,w20,w117,w175,w99],[w176,w2,w1,w20,w117,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_38 : LevelN true s17_T 5 s17_d_5_38 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 73 [1306626680917398050,836432627926903327,3887273931070027745,16425080409357738251,1268778509841052687,12731982569708041231,6865163871725859097,231906709346]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_39 : List (List Nat) := [[w2,w230,w1,w37,w131],[w259,w133,w2,w1,w37,w99],[w260,w133,w2,w1,w37,w99],[w261,w2,w1,w37,w99],[w2,w1,w37,w107,w131],[w262,w212,w1,w20,w37,w99],[w197,w263,w1,w20,w37,w99],[w264,w2,w116,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_39 : LevelN true s17_T 5 s17_d_5_39 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 68 [2387102562440581666,7471673748478824710,12783039909857832966,17473159653103956327,5845725263913101333,586154331]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_40 : List (List Nat) := [[w168,w155,w2,w4,w169,w20],[w168,w140,w155,w2,w4,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_40 : LevelN true s17_T 5 s17_d_5_40 := levelStep_fast (nl := 87) (nx := s17_x_4) (decHints s17_P 4 [631187713883]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := (((((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ (s17_d_5_3 ++ s17_d_5_4))) ++ ((s17_d_5_5 ++ s17_d_5_6) ++ (s17_d_5_7 ++ (s17_d_5_8 ++ s17_d_5_9)))) ++ (((s17_d_5_10 ++ s17_d_5_11) ++ (s17_d_5_12 ++ (s17_d_5_13 ++ s17_d_5_14))) ++ ((s17_d_5_15 ++ s17_d_5_16) ++ (s17_d_5_17 ++ (s17_d_5_18 ++ s17_d_5_19))))) ++ ((((s17_d_5_20 ++ s17_d_5_21) ++ (s17_d_5_22 ++ (s17_d_5_23 ++ s17_d_5_24))) ++ ((s17_d_5_25 ++ s17_d_5_26) ++ (s17_d_5_27 ++ (s17_d_5_28 ++ s17_d_5_29)))) ++ (((s17_d_5_30 ++ s17_d_5_31) ++ (s17_d_5_32 ++ (s17_d_5_33 ++ s17_d_5_34))) ++ ((s17_d_5_35 ++ (s17_d_5_36 ++ s17_d_5_37)) ++ (s17_d_5_38 ++ (s17_d_5_39 ++ s17_d_5_40))))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 (LevelN_append s17_l_5_3 s17_l_5_4))) (LevelN_append (LevelN_append s17_l_5_5 s17_l_5_6) (LevelN_append s17_l_5_7 (LevelN_append s17_l_5_8 s17_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_10 s17_l_5_11) (LevelN_append s17_l_5_12 (LevelN_append s17_l_5_13 s17_l_5_14))) (LevelN_append (LevelN_append s17_l_5_15 s17_l_5_16) (LevelN_append s17_l_5_17 (LevelN_append s17_l_5_18 s17_l_5_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_20 s17_l_5_21) (LevelN_append s17_l_5_22 (LevelN_append s17_l_5_23 s17_l_5_24))) (LevelN_append (LevelN_append s17_l_5_25 s17_l_5_26) (LevelN_append s17_l_5_27 (LevelN_append s17_l_5_28 s17_l_5_29)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_30 s17_l_5_31) (LevelN_append s17_l_5_32 (LevelN_append s17_l_5_33 s17_l_5_34))) (LevelN_append (LevelN_append s17_l_5_35 (LevelN_append s17_l_5_36 s17_l_5_37)) (LevelN_append s17_l_5_38 (LevelN_append s17_l_5_39 s17_l_5_40))))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 322 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w75,w2,w203,w1,w20,w99],[w7,w122,w2,w4,w1,w20],[w82,w75,w2,w20,w37,w99],[w2,w4,w1,w20,w118,w99,w120],[w2,w4,w1,w20,w118,w120],[w122,w2,w4,w1,w20,w118,w99],[w122,w2,w4,w1,w20,w118],[w75,w2,w1,w118,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 200 [5422338665282047078,5289001371095865881,14606769856327205140,2083947593426713264,6538024595056667477,2604521098198444725,14975135830133289499,11065467720754070529,12812100543326569235,1950534787781172381,8361974775078254875,13532571023975773184,5821197240547462687,13334046830003078571,12347375674330496692,123642397988231948,12803751320370217712,7384525995545448945,19773947364086]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w75,w2,w4,w20,w118,w99,w105],[w2,w4,w1,w20,w118,w99,w180],[w129,w2,w4,w1,w20,w118,w99],[w2,w1,w118,w37,w99],[w2,w4,w1,w20,w265],[w266,w2,w4,w1,w20,w99,w180],[w266,w129,w2,w4,w1,w20,w99],[w122,w2,w4,w1,w20,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 143 [4619814655374405581,4613727516248524048,18158993366840647597,31531930257167840,1038221171170823,121898142056702011,2167885330532864798,8138075905876890080,12952860198570144851,1097666319791534525,12346989007724098498,13741803848100249845,12300831990083598500,987051]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w129,w75,w2,w4,w1,w20,w120],[w75,w2,w1,w20,w37,w99,w120],[w178,w75,w2,w1,w20,w99],[w75,w2,w4,w20,w120,w105],[w267,w75,w2,w4,w1,w20,w120],[w179,w75,w2,w4,w1,w20,w99],[w75,w2,w4,w11,w20,w120],[w75,w2,w1,w20,w37,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 146 [1085846885393046433,3410616767106210648,3446089102413323009,5417834344991276465,11655626467831787995,13284277572352225115,16551526548633335227,14058899226137835457,3457480491561343795,10454472182011638337,12588098736109209338,1121874711191575387,3394417733410075056,8897735251187527887,17635834301781859089,3]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w178,w75,w2,w1,w20,w120],[w179,w75,w2,w4,w1,w20,w120],[w216,w2,w4,w1,w20,w120],[w129,w2,w4,w1,w20,w120],[w178,w2,w1,w20,w99],[w2,w4,w1,w20,w17,w120],[w35,w2,w4,w1,w20,w120],[w240,w2,w4,w1,w20,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 183 [8428424913973402587,14687260660585050175,3412498993409301553,12700110489571272126,15785499259342747061,4115781746039830891,13670314644765532962,4115792743874273697,16155347423539573521,12760019222581325871,10606505442409520644,12761850721488188131,13397042529456853777,4121656997159440829,7771824540785524403,1241056371091029433,8112902963]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w2,w1,w20,w37,w120],[w178,w2,w1,w20,w120],[w75,w2,w4,w1,w20,w124,w99],[w122,w75,w2,w1,w20,w37,w99],[w122,w75,w2,w4,w20,w105],[w122,w75,w2,w4,w1,w20,w131],[w122,w75,w2,w4,w1,w20,w124],[w122,w75,w2,w1,w20,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 177 [8039808182079132123,12759561080300597142,3594221817480420113,16387210560182358323,3679773197480967604,865554485889536305,17523415200423788551,14780606371653029008,14433785025910017872,4364256052460447152,8956335282784508699,2018160075427532123,13334062978061909788,12740155103274566908,9293547042222378154,13452473428548383707,868334844520346970,12344999121191111851,1058557850675557803]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w35,w122,w2,w4,w1,w20],[w122,w2,w1,w20,w37],[w122,w2,w4,w1,w20,w77],[w127,w2,w4,w1,w20,w99],[w127,w75,w2,w4,w20,w99],[w127,w2,w4,w20,w99],[w35,w75,w4,w11,w20,w99],[w75,w2,w11,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 257 [16954728350095872469,15121149475246811916,9723487901678482769,9824749417862089484,6536143951881407157,6103931684582132907,5440571253202070443,6536336779472579403,11888010728450345999,6821629259667975083,2460003351430054374,16335982288723809862,3103440719013356689,6504645103836677355,16975269542145762338,6454906938954690233,12876563986958641611,10562535772260843310,13741396342529479394,16312691657616307490,2459281157063348881,2707388225489883739,9547218950364990]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w127,w4,w1,w20,w99],[w75,w2,w4,w188,w20,w99],[w35,w75,w4,w1,w20,w99,w180],[w35,w75,w2,w1,w37,w99],[w35,w75,w2,w4,w20,w99,w105],[w139,w35,w75,w2,w4,w20,w99],[w75,w2,w4,w268,w20,w99],[w189,w75,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 143 [1886522689948752939,5064879608626046113,10377021847945745942,15157746522267759145,8894693592975733210,2770265896255948295,34659335876508539,6320716517905773631,5978443272009558127,2577669906195002415,2242278825463755218,4943020023214331497,4596946017540515252,5]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w189,w2,w4,w1,w20,w99],[w75,w2,w1,w20,w37,w99,w180],[w192,w75,w2,w1,w20,w99],[w75,w2,w4,w20,w180,w105],[w190,w75,w2,w4,w1,w20,w99],[w190,w75,w2,w4,w1,w99],[w75,w2,w4,w222,w20,w99],[w75,w2,w4,w1,w20,w128,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 202 [3127224628057686566,2696162515136546696,13483596600100125074,18023213492035365557,4590564671733521218,8354942327470472199,6679174307643531793,1271625052061831464,6592280662063297855,13276430815960185947,18118016877665252325,13132247139023464255,1234711918430782898,6679174307683958891,7663935750569792029,5927900541982388918,1244161601645058586,15578514550725915364,35628026]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w129,w75,w2,w1,w20,w37,w99],[w129,w75,w2,w4,w1,w20,w105],[w129,w75,w2,w4,w20,w105],[w129,w75,w2,w4,w1,w20,w131],[w130,w2,w1,w20,w37,w99],[w75,w2,w1,w20,w37,w184,w99],[w30,w75,w2,w1,w20,w37,w99],[w30,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 132 [12489368107460008769,12298111574818813743,4340381471707870650,8282653756785081679,2277765004570602797,4254628478023102643,1373796945389619982,17343837950667621643,17343564677192031152,7273507031486427282,12731869866701679435,1945594623091012337,12733711596190922507,11022853949395112272,795933145443273483,48719]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w75,w2,w1,w20,w37,w109,w99],[w125,w75,w2,w1,w20,w37,w99],[w75,w2,w1,w37,w77,w99],[w75,w2,w20,w37,w99,w105],[w139,w75,w2,w20,w37,w99],[w75,w2,w1,w37,w99,w131],[w75,w2,w1,w20,w135,w37,w99],[w75,w2,w1,w20,w37,w99,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 181 [13911044646650186016,17296954510720564921,17294304272876500342,11885310776489417624,18091494183502197222,6525628950372573542,17705390959934578523,7368383707390157426,2890003940824002395,12804037484555150773,2259489478936162741,17296126136662083001,17293841817081668068,8877141671014756852,4568358396698363377,1997052912396794654,2283805022516084917,10547148969548647999,1442165599]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w270,w75,w2,w1,w20,w37,w99],[w132,w75,w2,w1,w20,w37,w99],[w186,w75,w2,w1,w20,w99],[w75,w240,w2,w4,w20,w99,w105],[w186,w75,w2,w20,w99,w105],[w75,w2,w4,w20,w105,w131],[w267,w75,w2,w4,w20,w105],[w2,w271,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 166 [93186565681648817,3527178264921181295,5386494318373701935,11867829666866152572,6575755065962905905,8954382168318360678,5409937733905054811,1005626484678987256,6582939603766559748,3268306159545988191,6565769003985112923,14245947424357237884,4995693045462844851,12955200685177316043,1897986259301937155,532424081677075]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w106,w75,w2,w4,w1,w20,w99],[w106,w2,w4,w1,w20,w99],[w75,w133,w4,w1,w20,w99],[w198,w75,w4,w1,w20,w99],[w75,w272,w2,w4,w1,w20,w99],[w75,w2,w4,w273,w20,w99],[w35,w2,w1,w11,w37,w99],[w145,w2,w1,w11,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 160 [7232768841599462752,512003135913571328,18176428567574154352,13452464062634667789,14267408080560703733,11053690636137569998,1915637025111776953,12768162349671954017,12347701353277741788,7331211798252305456,5766104236980178422,12890494395560049755,4760909390459331109,12390100959917646111,15489518198076887552,1746]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w274,w2,w1,w11,w20,w37,w99],[w275,w2,w1,w37,w99],[w2,w1,w200,w20,w37,w99],[w276,w2,w1,w20,w99],[w277,w2,w4,w1,w99],[w7,w82,w2,w203,w20,w99],[w82,w2,w203,w1,w20,w99],[w2,w1,w20,w278,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 177 [6919499382552444559,281728380023264,6998033148686640740,156147191602405473,12948046529141335558,6129692711060858483,2388348173044158432,2766345958229152224,13775180945913028901,10116848454466226508,5409187365770595328,16495297045614635804,338074218413442657,16146777272875877934,2]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w279,w2,w1,w20,w99],[w129,w2,w4,w1,w20,w33,w99],[w2,w280,w1,w20,w99],[w281,w2,w1,w37,w99],[w216,w2,w4,w1,w20,w282],[w2,w283,w1,w20,w99],[w284,w129,w2,w4,w1,w20],[w7,w127,w2,w4,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 155 [10610726470988745952,4681760222369553928,7214207339976146951,71499802687430726,265817998841897313,136796842980227886,1233425435803640094,2162627421083874150,18303949487982265956,4498864245007540480,2536329994229338937,3164698806100183362,4904774476457387074]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w7,w82,w2,w20,w37,w99],[w7,w2,w4,w285,w20,w99],[w35,w7,w2,w1,w37,w99],[w139,w35,w7,w2,w4,w20,w99],[w7,w220,w2,w4,w20,w99],[w7,w140,w2,w4,w20,w99],[w7,w2,w4,w1,w20,w128,w99],[w7,w129,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 148 [1307842995256770340,6918167028962341346,13238162909542093346,8897724783859754535,13824915816438266658,6880165594054473662,1953248828457443142,1953192904292193689,17450177706569546364,12831348343266683640,193703123584004458,12766050913168261234,12340003677664574452,1]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w7,w129,w2,w4,w20,w105],[w2,w1,w137,w20,w37,w99],[w2,w1,w137,w20,w99],[w7,w2,w1,w20,w37,w109,w99],[w7,w125,w2,w1,w20,w37,w99],[w139,w7,w2,w20,w37,w99],[w7,w2,w1,w20,w135,w37,w99],[w132,w7,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 177 [6537735492385844651,12334703706123342251,854541196577475406,5047240371513037183,7455161879916236614,17370578448010252630,795889733997061159,863548843448071236,14921658557280597574,12948891544333257569,819688053386142640,16976722418951406049,1612143033032124975,17370777779148231201,1269249144427499276,134932824321422849,16086002861991792920,71410256975424]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w7,w2,w4,w286,w20,w99],[w82,w2,w1,w209,w37,w99],[w2,w1,w209,w37,w99],[w2,w287,w1,w20,w99],[w2,w4,w1,w288,w99],[w35,w82,w2,w1,w37,w99],[w289,w2,w1,w20,w37,w99],[w82,w2,w1,w20,w37,w290,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 192 [6124989072445556148,8224050254750958626,2468573282711498754,31564924531950182,16172433959092039175,16157508103964832849,1320082598700441617,13105616834537782786,71496921790816545,7359517454346818321,1868996573235585644,2473077212784513618,2356076538210972082,5814747117953098514,757220589494018]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w82,w2,w53,w1,w20,w37,w99],[w2,w53,w1,w20,w37,w99],[w82,w145,w2,w1,w20,w37,w99],[w274,w82,w2,w1,w20,w37,w99],[w82,w2,w1,w37,w77,w99],[w82,w2,w1,w37,w99,w131],[w82,w2,w1,w20,w37,w99,w269],[w270,w82,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 142 [13115052495720876528,8122821370777311728,5842613971914372023,5327952636399367071,3023817973477365003,13144108316398173170,16238961780485790561,14296144231753212337,16233770236452607590,1533459524043768146,1541952997143421457,1287748176042795541,2455784183221607667,68353]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w82,w155,w2,w4,w1,w20,w99],[w186,w82,w2,w1,w20,w99],[w2,w210,w4,w1,w20,w99],[w82,w133,w4,w1,w20,w99],[w2,w4,w1,w20,w17,w291],[w2,w4,w1,w20,w291],[w2,w4,w63,w20,w99,w105],[w2,w292,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 182 [5386494335821128295,5409187297033832036,12683176851917915676,17471528938826105267,4674534086979571997,11091499541504200188,15280140480367956224,3845300986923840719,12761964620645863067,11212724683086207769,1385342539297528683,11185168024863841073,1382070384515027251,13381393110206400945,11212649730131317833,12817321935310707456,16168310794126405908,1]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_19 : List (List Nat) := [[w2,w4,w1,w20,w293,w99],[w2,w4,w1,w20,w294,w99],[w295,w2,w1,w20,w99],[w35,w2,w1,w188,w37,w99],[w2,w1,w188,w37,w99],[w35,w2,w285,w1,w37,w99],[w216,w2,w4,w285,w1,w20,w99],[w296,w2,w4,w285,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_19 : LevelN true s17_T 6 s17_d_6_19 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 170 [12698800282741717299,3502563589701525507,4265878013252055345,436856890635649968,2388348171633492478,3315262887881150944,176328825811894786,7382216116348855646,6917565453795958631,1590867984571950592,8079985636167254032,2672695280146719346,2184992]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_20 : List (List Nat) := [[w35,w2,w1,w37,w99,w214],[w35,w213,w2,w4,w1,w20,w214],[w35,w2,w4,w215,w1,w20,w99],[w216,w2,w4,w1,w20,w214],[w2,w1,w37,w99,w214],[w297,w2,w1,w20,w99],[w217,w129,w2,w4,w1,w20],[w217,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_20 : LevelN true s17_T 6 s17_d_6_20 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 166 [2449993548630597664,2324462823493805863,2363488582680109117,2954380189097730592,2395395478837667455,1330797334855016225,7088120460665319969,81082725050619410,1320082598839713281,17451976876012674562,9161644227114509159,266240556160516648,17501302624652114688,2062088790151]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_21 : List (List Nat) := [[w35,w2,w1,w219,w37,w99],[w218,w35,w2,w4,w1,w20,w99],[w35,w2,w4,w1,w20,w219,w105],[w35,w220,w2,w4,w1,w20,w99],[w35,w216,w2,w1,w37,w99],[w35,w2,w1,w37,w99,w180],[w35,w2,w4,w221,w1,w20,w99],[w296,w35,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_21 : LevelN true s17_T 6 s17_d_6_21 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 166 [2810248366521319968,6448916756380647463,106382287351981280,8109278694471342064,6318857829994268539,11491850238035459858,8886261437386721208,17636695451438420450,14939317533759304258,144690022905233960,5502996138033787,555485716464826135,1235528987799396944,1445288031386401]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_22 : List (List Nat) := [[w35,w2,w4,w222,w20,w99],[w35,w140,w2,w4,w1,w20,w99],[w35,w140,w2,w4,w20,w99],[w35,w129,w2,w1,w37,w99],[w35,w129,w2,w4,w1,w20,w105],[w35,w145,w2,w1,w37,w99],[w35,w145,w1,w37,w99],[w35,w125,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_22 : LevelN true s17_T 6 s17_d_6_22 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 221 [2675743340165737250,4765518631402745377,189743959094678050,2461817230662693063,11093029047211700860,6855804312667137522,16306146813904495147,6855188866335801105,16306262273327019513,9195125529774817105,539147979108716026,869722344112103291,8863842858398153472,16152713931532228531,6104549921686679585,2440805579149570048,17847982961645713341,14973611905909488572,3822977938314167485,12245922904577802784,154915850503213570,3271206627183711]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_23 : List (List Nat) := [[w35,w125,w1,w37,w99],[w35,w2,w48,w1,w37,w99],[w35,w227,w2,w1,w37,w99],[w35,w2,w298,w1,w37,w99],[w35,w2,w1,w37,w99,w105],[w139,w35,w2,w1,w37,w99],[w35,w213,w2,w1,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_23 : LevelN true s17_T 6 s17_d_6_23 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 262 [17504632612188184320,17662560445615436028,2157224989778812901,1093818485604212643,52336764138270749,16086068278918598720,11526387102354726449,7349878646320143870,554549341256179888,5710564602470944832,6104174101399733553,23456204343900945,12442432241178793291,17439633625174708499,2862740419019338850,13381695555079893627,229736567067113977,6319156864074428195,965492392794718261,14555017676328997133,1942494360320147103,1249737125806678096,4249063934019337041,6065878885901272373,1355]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_24 : List (List Nat) := [[w35,w2,w1,w135,w37,w99],[w270,w35,w2,w1,w37,w99],[w2,w4,w1,w20,w299,w99],[w35,w267,w2,w4,w1,w105],[w144,w2,w4,w1,w20,w99],[w229,w2,w4,w1,w20,w99],[w35,w230,w4,w1,w20,w99],[w35,w231,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_24 : LevelN true s17_T 6 s17_d_6_24 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 218 [1576457910337143120,4972209216769697712,373241326371560831,4013313855077759744,1152939860765750091,2461049100464836608,2451936632635633723,2565814921234940432,12907963814462044594,37066751952975193,15284638929987764338,267790981982718706,2450053856686900144,5413930582116607154,16297104607528952422,6225299284738645330,12629423314678683989,22912715587]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_25 : List (List Nat) := [[w220,w2,w1,w20,w37,w99],[w2,w4,w1,w20,w232,w180],[w2,w1,w232,w37,w99],[w233,w2,w4,w1,w20],[w216,w2,w1,w20,w37,w180],[w103,w216,w2,w4,w1,w20,w180],[w216,w2,w1,w37,w77,w99],[w234,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_25 : LevelN true s17_T 6 s17_d_6_25 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 210 [8582453522255393377,4753860918017458187,2384728524700326047,5913645422851598398,17678846166576763362,5995731490804618570,3316627348152910768,5934157393711288869,9706069266087973579,18024016398777854059,2675783533214175975,1004833240409580975,3176833316690580821,5899454652722785280,16243060517389472449,3459293568178504386,175648457728131131,14132037374105824336,672242]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_26 : List (List Nat) := [[w155,w216,w4,w1,w20,w99],[w145,w2,w1,w20,w37,w99,w180],[w2,w48,w1,w20,w37,w99,w180],[w213,w2,w1,w20,w37,w180],[w2,w221,w1,w20,w37,w99],[w2,w1,w37,w180,w131],[w190,w2,w1,w37,w99],[w2,w1,w20,w123,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_26 : LevelN true s17_T 6 s17_d_6_26 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 234 [10378087983387512880,13556133493226934189,794559532157620043,17385334862301696528,17514803584468824456,3537633450679984631,2460694384133343473,826146649219960051,1635719354164306176,1246409140678562321,16222286782594683279,1330653239062109686,12889407716715857697,2755921501272874499,1373912355570835489,2315022766058768625,1972771339277337099,12949884608821334198,5899452413713101744,22822567423380248]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_27 : List (List Nat) := [[w2,w1,w20,w123,w99],[w191,w2,w1,w20,w99],[w192,w2,w1,w300,w99],[w190,w192,w2,w1,w99],[w2,w1,w20,w238,w99],[w192,w2,w1,w20,w105],[w213,w192,w2,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_27 : LevelN true s17_T 6 s17_d_6_27 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 238 [804683229215927119,12764064611475608194,4254549446556245776,6003616273248006322,16154448315835876625,581299776763597393,7715065744545480990,3323976161051156018,1342375128256880933,2675457796431951139,16150667114159739169,11897932848931418677,12761431927881840864,1241227353371818422,4159553273873037875,12759603817538072851,13921494053417995033,14175098843205776156,6003608607351184892,482424268]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_28 : List (List Nat) := [[w301,w2,w4,w1,w20,w99,w180],[w240,w2,w4,w1,w20,w180],[w190,w2,w4,w1,w105],[w2,w4,w1,w20,w236,w180],[w190,w213,w2,w4,w1,w20],[w190,w213,w2,w4,w1],[w133,w2,w4,w1,w20,w180],[w191,w190,w2,w1,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_28 : LevelN true s17_T 6 s17_d_6_28 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 202 [2166302800721566664,4121657237891397939,4159553210122738510,11199098884835089307,3536357125711883163,4184858976939872619,2179600624150632789,5419153432712721377,5994796989757340872,2158292985254196684,14707844964290874293,16090037403694973781,5410253699002678609,5844076604630963377,9162892373830340971,18303721907338026534,10660020399054521090,5899452939332899346,13]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_29 : List (List Nat) := [[w2,w302,w1,w20,w37,w99],[w296,w129,w2,w1,w20,w37],[w296,w103,w129,w2,w4,w1,w20],[w2,w1,w20,w303,w37,w99],[w296,w2,w48,w1,w20,w37,w99],[w304,w2,w1,w20,w99],[w304,w2,w222,w20,w99],[w2,w222,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_29 : LevelN true s17_T 6 s17_d_6_29 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 210 [1152946867816178021,7724202647226418551,17443043143291184401,6190183772698567303,820137066466968837,795795117619624824,5934137540149729,5072182370293059851,7016922699919569376,4921106493174231520,3334462847689901131,5431729709392793931,6855114315469730113,7234507313502693416,2901551130855826502,5842652039038759233]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_30 : List (List Nat) := [[w2,w4,w222,w20,w131],[w140,w2,w1,w20,w37,w99],[w140,w2,w4,w20,w77,w99],[w140,w2,w4,w20,w105],[w140,w2,w4,w20,w223,w99],[w140,w2,w20,w37,w99],[w2,w1,w128,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_30 : LevelN true s17_T 6 s17_d_6_30 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 278 [2389773272148879535,5643537309514338628,1316199153424593956,7725332480672798,1633488006708425136,2981186344465840216,13280307280145675473,12347633183556469940,12662902941797155509,14186147370754648618,6580235920300357570,14448034369282094427,9834885794064217527,2746621528575400828,2052685921646369627,3899545923627023451,13527443433854803547,17641376694272630605,5439305446648006173,8007993142352878363,13280307934805314863,15169631640972788916,2676585902657368612,5425524195175072440,16172433967192122357,12625030142293594708,504468029513434427,11783]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_31 : List (List Nat) := [[w2,w4,w1,w20,w128,w105],[w129,w2,w1,w37,w77,w99],[w129,w2,w1,w20,w37,w105],[w129,w2,w1,w37,w131],[w241,w2,w4,w1,w20,w99],[w129,w155,w2,w4,w1,w20,w99],[w129,w155,w4,w1,w20,w99],[w129,w2,w4,w1,w20,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_31 : LevelN true s17_T 6 s17_d_6_31 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 248 [12653878213751779871,12955901389383526843,14296147162870528441,77335261919436562,14033546730963807232,3175466675436133874,17370713689842434321,9921337116446548264,3402640609469247387,12358180398360902327,1234886877632496469,13269998337989220370,9372608723392416548,9156443650325105448,16073673560904374312,12683174635765861473,12346337395006276819,7358306552335044352,4705502585377926221,11529522230175546031,13768377730242180678,13464311950853607671,1135182744664070842,3643186437700925756,53717790]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_32 : List (List Nat) := [[w129,w301,w2,w4,w1,w20,w99],[w129,w2,w4,w1,w20,w305],[w2,w193,w4,w1,w20,w105],[w129,w240,w2,w4,w1,w20,w105],[w129,w240,w2,w4,w1,w20],[w186,w129,w2,w1,w20,w105],[w306,w129,w2,w4,w1,w20],[w129,w133,w2,w4,w1,w20,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_32 : LevelN true s17_T 6 s17_d_6_32 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 122 [4843809552417871,10659176699099196331,3259125427678172131,11217247913263209371,2746616414544476315,14043326442720900412,3723258192091886531,12369999734584875929,4555562114015427256,17092062961518443195,3741908184616738361,17521842841120297183,1482]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_33 : List (List Nat) := [[w129,w133,w2,w4,w1,w20],[w157,w129,w2,w4,w1,w20],[w145,w2,w1,w224,w20,w37,w99],[w108,w145,w2,w1,w20,w37,w99],[w108,w2,w1,w20,w37,w99],[w125,w145,w2,w1,w20,w99],[w145,w2,w1,w20,w37,w99,w225],[w145,w2,w1,w20,w109,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_33 : LevelN true s17_T 6 s17_d_6_33 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 178 [2964120256280143666,5827414070829720105,18064243405409139387,12377613588542502157,16124309385193589534,13173134935455563041,16070846755136139440,795732370888982049,5814149829512659383,16118978976152663313,795759562058494577,15352194375184611855,16607397790642655,2157417757603123232,2721845570589884935,13615807425300210831,12731796504947503240,648520713371189248,3316567022511878623,1442559794947330]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_34 : List (List Nat) := [[w145,w1,w20,w109,w99],[w145,w2,w1,w37,w77,w99],[w145,w2,w1,w20,w37,w99,w105],[w139,w145,w2,w1,w20,w37,w99],[w145,w2,w1,w37,w99,w131],[w145,w2,w1,w20,w135,w99],[w132,w145,w2,w1,w20,w99],[w2,w48,w1,w20,w109,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_34 : LevelN true s17_T 6 s17_d_6_34 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 245 [14994486404193574667,363530470545108486,7876238881364929838,328511423178999808,13912393558537392251,12433310580940290,8205277763854139501,16097566569650368763,16129393548029918321,17366090658941308529,7856837541795792925,17296317295807803568,8205365365415285122,12682379575902605591,8900441601821978115,17333917218389892592,490907554446063645,796521770220718848,15415909850777592117,12042050712612495186,16077293561013161995,16110202722900379009,383334082068632945,17984287245892210911,7502422756265341019,9657335111677910512,2243887112]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_35 : List (List Nat) := [[w2,w307,w1,w20,w37,w99],[w2,w248,w1,w20,w37,w99],[w274,w125,w2,w1,w20,w99],[w125,w2,w1,w226,w20,w37,w99],[w125,w148,w2,w1,w20,w37,w99],[w148,w2,w1,w20,w37,w99],[w125,w2,w1,w37,w77,w99],[w125,w2,w48,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_35 : LevelN true s17_T 6 s17_d_6_35 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 233 [2163698183541237284,6346435769485719743,13258606648974319112,68976732848078688,536405408144196063,612491412806636830,17302978331041368064,152561989223221277,859329935761847842,1004690703351024416,6918668108534849574,3227182591751970,12245956848243512587,12806409810367683355,12682806014343246514,13267028221925373537,328529750098714096,9358247118415978240,10396982490148622,820793173961416176,12731905875972417035,837388814732954496,17357066636578455688,16072204338116749341,48202904209]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_36 : List (List Nat) := [[w308,w125,w2,w1,w20,w99],[w125,w2,w1,w20,w37,w99,w105],[w139,w125,w2,w1,w20,w37,w99],[w125,w2,w1,w37,w99,w131],[w155,w2,w1,w37,w77,w99],[w155,w2,w1,w37,w99],[w253,w2,w1,w37,w77,w99],[w2,w48,w1,w37,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_36 : LevelN true s17_T 6 s17_d_6_36 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 254 [7358319599504924144,2368694717233623520,9268986308788420618,16097597983047556598,860866056231974289,9880319242321498591,3517787537519014433,2157528786921192607,5971862244052567464,6364189905453129200,16069848282363928048,9535828626790289,17501270104183568224,17717274154210814237,2162010593295339782,17297718960203396731,1270541862763956765,13015929709179085279,9358231569321369191,2159302157045266365,16096253608238112646,17429044314427688609,31244161006944262,2157700438994981120,123393455733989242,12709158535489815007,2157535581211516673,16168310817251393690,65553]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_37 : List (List Nat) := [[w2,w48,w37,w77,w99],[w227,w2,w37,w77,w99],[w2,w1,w135,w37,w77,w99],[w2,w1,w37,w99,w242],[w162,w2,w1,w37,w99],[w2,w48,w1,w170,w20,w37,w99],[w2,w1,w170,w20,w37,w99],[w113,w2,w48,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_37 : LevelN true s17_T 6 s17_d_6_37 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 211 [16144201927161405195,433120800487308018,2135232961128832496,1126427251762650924,136919985863131622,12817011450514104670,16071783423556656624,72339074943354529,356312321329474622,3319680821429801440,338296653991576207,265777515589658254,6565670879974392752,1390882495883105,10511120841787401744,7354765286729264656,13636630431721854561,52532326272458530,16095970761778535264,3219378760984481,792741446194172502,10024440688929488670,762335]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_38 : List (List Nat) := [[w113,w2,w1,w20,w37,w99],[w2,w48,w1,w20,w37,w99,w150],[w2,w48,w1,w20,w37,w150],[w2,w1,w20,w37,w150],[w151,w2,w48,w1,w20,w37],[w151,w2,w1,w20,w37],[w2,w48,w20,w37,w99,w105],[w139,w2,w48,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_38 : LevelN true s17_T 6 s17_d_6_38 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 300 [554074124438211339,1968377879863531120,11664054311863417627,18248492360360124312,2160797495178944467,4735692330702148059,12685491289244172560,17343564139589213680,16193168208226803673,1765607733556809200,1202655785967017739,2157418906753022095,17994610646415645675,1372361601672008477,1851273092069919537,836295212940856110,12734077689220673811,2157423830618147712,1004549783633836259,12731877773263375206,13022170468342165681,14724665801626935476,1103862074428623704,6593213055153146708,14529139940330353931,813826670267855036,11177365894317793035,7398438435825448436,13457964374224834390,9250499853986946841,15005998408487443355,584060584006256704,6980486092545081776,5841464661923916280,149606814799899]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_39 : List (List Nat) := [[w2,w48,w1,w37,w99,w131],[w2,w48,w1,w20,w135,w99],[w132,w2,w48,w1,w20,w99],[w309,w2,w1,w20,w37,w99],[w310,w2,w1,w20,w37,w99],[w2,w311,w1,w20,w37,w99],[w312,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_39 : LevelN true s17_T 6 s17_d_6_39 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 251 [4115709911103395887,9332268772276486017,16921415972156128,440791049168687376,72287331306708465,16079009489414643467,12754281009084675521,1153215147416826032,130869030186692790,7790646813559742224,16110203468115214592,12816986019342450097,2159547425155978014,8609517323588503564,555742729089348064,7061661809518529342,5913822278019057478,152564248365367910,2478698491682103728,144698280896487543,8609652092693381632,12805160153257112032,2538449040967601,136]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_40 : List (List Nat) := [[w2,w313,w1,w20,w37,w99],[w257,w2,w1,w20,w37,w99],[w139,w227,w2,w20,w37,w99],[w2,w1,w314,w20,w37,w99],[w315,w2,w1,w20,w37,w99],[w2,w1,w37,w316,w99],[w240,w2,w1,w20,w37,w99],[w159,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_40 : LevelN true s17_T 6 s17_d_6_40 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 281 [18333304700936678,2675138964639217442,19811080809506337,5814147906860484978,1012038059165115665,3323292020217505297,7384810411616374784,16289827995957399761,2339374893006983698,2414599145122739968,103583922903212369,9889367909482964560,16221412536601150433,16611290407976449,8243353547965784123,1391805801981739017,16110355753078237459,7354777547907872401,2842334325362804258,2531694114958871296,1327196713828949490,36291039]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_41 : List (List Nat) := [[w2,w1,w37,w105,w131],[w132,w2,w1,w20,w37,w105],[w2,w1,w20,w117,w37,w99],[w2,w1,w20,w117,w99],[w317,w2,w1,w20,w99],[w2,w245,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_41 : LevelN true s17_T 6 s17_d_6_41 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 234 [11212809813067153905,3321899364457615839,16076374986564022751,14708183610842553281,17994622426504961691,3751413773971334669,11187206567276699547,1853712118611755487,17346089773137080497,459570024883031033,8336360510507234822,12802640761867418486,795730520193042016,812447748064480017,18429256388712067891,7162424562780146973,4254506785855266998,1203499822841815263,1373794909848461075,217411170987679219,7016998409891564318,2157754302651699680,536533252544995864,3607970792921067522,2190117]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_42 : List (List Nat) := [[w252,w2,w1,w20,w37,w99],[w2,w1,w318,w37,w99],[w2,w1,w20,w228,w37,w99],[w2,w230,w1,w20,w37,w99],[w231,w2,w1,w20,w37,w99],[w2,w1,w236,w37,w99],[w213,w2,w1,w37,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_42 : LevelN true s17_T 6 s17_d_6_42 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 237 [8072614884304905489,8870713741412073483,1255151766159096187,221017093713891611,12700453388937527408,17344171482338230275,365214549236479005,809367788051761928,6994196882004839227,7368545064532959774,2675138964639217442,7071163645966837281,13186674980943980102,6320353841650159616,6153639290014987387,17390052103092965764,7016922706310877687,3316627348152910768,6363050321984478993,14554443]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_43 : List (List Nat) := [[w133,w2,w1,w37,w99,w131],[w133,w2,w1,w37,w99],[w198,w2,w1,w37,w99,w131],[w157,w2,w1,w37,w99],[w2,w1,w135,w37,w131],[w270,w2,w1,w37,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_43 : LevelN true s17_T 6 s17_d_6_43 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 208 [14625289230310564096,913982303465657537,2162077470131557678,997462456951464315,8618789841481309680,14938739441239913841,13339087052363134900,3167032541313560955,16149362906257088768,1291412791411130657,72356662577533440,6917613818665632286,17502807252829954054,16081822732223789085,17298350439154084961,600488508575257059,16162326079648896350,1183910214110806038,22482942999660288]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_44 : List (List Nat) := [[w2,w1,w20,w37,w107,w99],[w255,w2,w1,w20,w37,w99],[w207,w2,w1,w20,w37,w99],[w212,w2,w1,w20,w37,w99],[w212,w1,w20,w37,w99],[w197,w2,w1,w20,w37,w99],[w197,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_44 : LevelN true s17_T 6 s17_d_6_44 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 247 [2172003715263635807,1983204374996967205,17663153405875988006,2314885607775690013,8865186012487963905,13237645086793144064,6163617758175383735,8192047840119824923,134856206564655127,5814341859191164408,13141978706400906741,2383844593679955889,1492626825352638745,16073787222628828337,16162030703146632913,216195734923501586,16174433834588594750,16154449324987982113,2387470774773617238,5913822259696882143,5622763037223031520,11777]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_45 : List (List Nat) := [[w2,w319,w1,w20,w37,w99],[w2,w114,w1,w20,w37,w99],[w320,w2,w1,w20,w37,w99],[w2,w321,w20,w37,w99],[w2,w116,w1,w20,w37,w99],[w2,w116,w20,w37,w99],[w253,w155,w2,w4,w1,w20,w99],[w168,w155,w2,w4,w1,w20,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_45 : LevelN true s17_T 6 s17_d_6_45 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 213 [8579885536761745947,5031782140416480,2440986182692110817,2163823655148212224,7790649021132169255,7039128416700603888,1320082945498118998,60250970889521077,365167466434159696,1504309345285047854,17671268534897980128,16174416242373879309,16069175558807100241,10214691178035416672,400008880464068696,16081793404023759071,9623561144515825248,1184264184995546336,1001230351029]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_46 : List (List Nat) := [[w168,w2,w4,w1,w20,w77],[w155,w2,w4,w1,w20,w161],[w2,w4,w1,w20,w161],[w168,w155,w2,w4,w1,w20,w99],[w168,w155,w2,w4,w1,w20],[w156,w2,w4,w1,w20,w99],[w156,w4,w1,w20,w99],[w322,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_46 : LevelN true s17_T 6 s17_d_6_46 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 220 [13046014381959942059,13455277469966478426,9048037224162702526,880409556115090301,16981241846094986634,9050716737831050745,12912123475029224317,3648442599174820118,1239384981918388542,13806248286348968243,15122942390418676727,13021236569605742073,13045816150686609614,16072479607163169694,4877402450904007841,16152462512325948006,12626141941554505281,317015454119751693,2158878827379626782,5071719510606209099,7016890785427694048,480]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_47 : List (List Nat) := [[w323,w2,w1,w20,w99],[w164,w2,w4,w1,w20,w99],[w2,w324,w1,w20,w99],[w325,w2,w4,w1,w20,w99],[w326,w2,w1,w20,w99],[w327,w2,w4,w1,w20,w99],[w258,w2,w4,w1,w20,w99],[w328,w2,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_47 : LevelN true s17_T 6 s17_d_6_47 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 203 [1246122726142250976,4256216134330736715,2307373561719110400,4746850473686035217,71499834631249950,12683175665941038155,2954365027759580739,1243010952766493491,2166759508759223812,8193843996427269088,1153398349090608896,1979080501473517057,17429077443516657671,12790682129654647837,5095971082063668758,3595056016368350310,25699]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_48 : List (List Nat) := [[w186,w240,w2,w1,w20,w99],[w186,w159,w2,w1,w20,w99],[w159,w2,w4,w1,w20,w131],[w2,w1,w20,w329,w99],[w2,w245,w4,w1,w20,w105],[w198,w2,w4,w1,w20,w105],[w2,w230,w4,w1,w20,w131],[w259,w133,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_48 : LevelN true s17_T 6 s17_d_6_48 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 186 [7234526387878234816,13740221961717416774,13883487896347031140,16097101221604013754,16089973108336967744,2459863780027555904,2531605878620496449,136324197329531499,1264950621384074078,11212612509682609083,16400873629619563451,12887818590521202003,12886688264651127738,6044846217763739898,12065462956438594085,13404491647385727618,3100422446993]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_49 : List (List Nat) := [[w261,w2,w4,w1,w20,w99],[w330,w2,w1,w20,w99],[w331,w2,w4,w1,w20,w99],[w332,w2,w1,w20,w99],[w333,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_49 : LevelN true s17_T 6 s17_d_6_49 := levelStep_fast (nl := 322) (nx := s17_x_5) (decHints s17_P 129 [8072456059626732390,16091002574288261781,2499515249468916945,5899756353202881067,4251463358014313267,7102512192922525700,7206601643542000438,6998036029583253574,7350912546736562273,230160435667992688]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := (((((s17_d_6_0 ++ (s17_d_6_1 ++ s17_d_6_2)) ++ (s17_d_6_3 ++ (s17_d_6_4 ++ s17_d_6_5))) ++ ((s17_d_6_6 ++ (s17_d_6_7 ++ s17_d_6_8)) ++ (s17_d_6_9 ++ (s17_d_6_10 ++ s17_d_6_11)))) ++ (((s17_d_6_12 ++ (s17_d_6_13 ++ s17_d_6_14)) ++ (s17_d_6_15 ++ (s17_d_6_16 ++ s17_d_6_17))) ++ ((s17_d_6_18 ++ (s17_d_6_19 ++ s17_d_6_20)) ++ ((s17_d_6_21 ++ s17_d_6_22) ++ (s17_d_6_23 ++ s17_d_6_24))))) ++ ((((s17_d_6_25 ++ (s17_d_6_26 ++ s17_d_6_27)) ++ (s17_d_6_28 ++ (s17_d_6_29 ++ s17_d_6_30))) ++ ((s17_d_6_31 ++ (s17_d_6_32 ++ s17_d_6_33)) ++ (s17_d_6_34 ++ (s17_d_6_35 ++ s17_d_6_36)))) ++ (((s17_d_6_37 ++ (s17_d_6_38 ++ s17_d_6_39)) ++ (s17_d_6_40 ++ (s17_d_6_41 ++ s17_d_6_42))) ++ ((s17_d_6_43 ++ (s17_d_6_44 ++ s17_d_6_45)) ++ ((s17_d_6_46 ++ s17_d_6_47) ++ (s17_d_6_48 ++ s17_d_6_49))))))
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 (LevelN_append s17_l_6_1 s17_l_6_2)) (LevelN_append s17_l_6_3 (LevelN_append s17_l_6_4 s17_l_6_5))) (LevelN_append (LevelN_append s17_l_6_6 (LevelN_append s17_l_6_7 s17_l_6_8)) (LevelN_append s17_l_6_9 (LevelN_append s17_l_6_10 s17_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_12 (LevelN_append s17_l_6_13 s17_l_6_14)) (LevelN_append s17_l_6_15 (LevelN_append s17_l_6_16 s17_l_6_17))) (LevelN_append (LevelN_append s17_l_6_18 (LevelN_append s17_l_6_19 s17_l_6_20)) (LevelN_append (LevelN_append s17_l_6_21 s17_l_6_22) (LevelN_append s17_l_6_23 s17_l_6_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_25 (LevelN_append s17_l_6_26 s17_l_6_27)) (LevelN_append s17_l_6_28 (LevelN_append s17_l_6_29 s17_l_6_30))) (LevelN_append (LevelN_append s17_l_6_31 (LevelN_append s17_l_6_32 s17_l_6_33)) (LevelN_append s17_l_6_34 (LevelN_append s17_l_6_35 s17_l_6_36)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_37 (LevelN_append s17_l_6_38 s17_l_6_39)) (LevelN_append s17_l_6_40 (LevelN_append s17_l_6_41 s17_l_6_42))) (LevelN_append (LevelN_append s17_l_6_43 (LevelN_append s17_l_6_44 s17_l_6_45)) (LevelN_append (LevelN_append s17_l_6_46 s17_l_6_47) (LevelN_append s17_l_6_48 s17_l_6_49))))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 387 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w7,w75,w2,w4,w1,w20,w99],[w7,w75,w4,w1,w20,w99],[w82,w75,w2,w4,w20,w99],[w75,w2,w4,w1,w20,w118,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 227 [3117893898660080452,13013373136801145572,13330930400405036610,1809967339205356446,7225528602536985761,12804122299399947844,1878479215054991806,7251110637318065082,7789891536402276708,3364799299626089467,1957864712371483950,13527496184119892971,2473130278455588123,2732325230854520107,1998351113644167883,5834861111622612420,6671038183001136415,6697404333447038409,1963817626431716188,272935186327077620]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w2,w4,w1,w20,w118,w99],[w266,w2,w4,w1,w20,w99],[w75,w2,w4,w1,w20,w99,w120],[w75,w2,w4,w1,w20,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 218 [14042324843480072672,1013200169392408335,265712632190082910,13186547430266526798,2162572282005076811,5624362631774092036,4733811573127136499,16150182527361745332,15785431171896291343,13410377964256410398,12151776189206434235,3117258336725744401,13672855624758441295,13632215347094334911,1972846790695433649,8019308052850420571,13482474207016235444,12942133380015922107,7276162076257614779,13767392110866184858,11652148550052279277,12226061039533406491,1017]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w2,w4,w1,w20,w99,w120],[w2,w4,w1,w20,w120],[w334,w2,w4,w1,w20,w99],[w122,w75,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 248 [1375127505564937947,5490753344349097779,3680317983245930971,3473314356479112155,1878866472222143023,8206423919198147354,13448572791158960385,5706961174062853947,4448915484665048503,4303805307285658587,1167471724026110778,1670853290603133744,1950370262532348723,1505076460756472547,4447921540428927793,2016271353355874996,5713855937901556796,5425636515371500488,9591273832154158364,10784533112575556283,16941674404087318987,12952837753266707260,66022840255435]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w122,w75,w2,w4,w1,w20],[w122,w2,w4,w1,w20],[w75,w2,w4,w1,w11,w20,w99],[w75,w2,w4,w11,w20,w99],[w75,w4,w1,w11,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 295 [13347767273972567995,4365390679656088014,13515517747362839323,14895686067376205839,13699827749210534321,13528454752064555953,907770797655563196,13424979852548356891,10052247380159414734,9851827094348007608,18211344992931203211,10065763694220720896,2814171181584795676,3124765921331376328,2612670476637592875,7214251805510836645,12876101595602007076,4764318798003221582,10512708445417391396,2607350477674691051,2966125414406836889,2676333496814973618,16956882394045147941,3108924265977303595,3106282094026960053,1954076457272885940,5640305836828631457,7017809316785295659,18318281964545121]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w75,w2,w4,w1,w20,w17,w99],[w35,w75,w2,w4,w1,w20,w99],[w75,w216,w2,w4,w1,w20,w99],[w75,w2,w4,w1,w20,w99,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 266 [4919901608133790020,4806515860684862357,14251970068079199682,14646185493921972149,8078053350942792907,11439059796771473244,11218944173883399163,2580566796688533852,8571363253739850098,10674731732676058515,6674886390961140828,9591483429090434908,13373796723352358809,8014528929372484788,2016379804468140341,10707672815740079945,14105812422532637995,18171780592906780947,8356628992389436016,17488059143758036779,18098776066393483603,12195513783840144171,1957698164185775963,17594257710293598898,41191156513]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w296,w75,w2,w4,w1,w20,w99],[w129,w75,w2,w4,w1,w20,w99],[w75,w2,w1,w20,w37,w99],[w75,w2,w4,w1,w20,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 263 [10960445659116024241,6110053305946128313,9840667247793978139,13083292909473846635,6600485851859623608,3110856130464197467,12804494817210604539,13164789828169846603,5918009251315758260,11723579273671294735,17490643573637044946,4360315411499007171,17435060639315899460,3394437982250033648,1997621926854433017,4553624173383996664,12989598435198412017,16499300207093894097,8017731121959248633,2252279317821506633,5718517025126674876,18320368382334753871,32857788321130166,4587955953321397175,4738547969810646595,5354289318396709231,304292]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w75,w2,w4,w1,w20,w99,w105],[w75,w2,w4,w20,w99,w105],[w139,w75,w2,w4,w20,w99],[w213,w75,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 251 [9458743098043051110,7262982080810390298,8947320522575426660,4970654238754782020,5455465135333569564,5173424068474706798,6616620974195060783,14662610754193674044,6574212155980629519,3117159105702509119,1115980070243187892,6987270732620987462,17704835373366382460,13525912649861543110,12877401825932850619,13486973752482421633,13487818523690163131,13241070751447688719,6609977490753567669,13094147479627676476,6574230003466855420,13094151808954871580,3120026676288141253,3334369363062015124,4851902144693626395,11918310580636722484,1207556962403388]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w75,w2,w4,w1,w20,w99,w131],[w267,w75,w2,w4,w1,w20,w99],[w7,w2,w4,w11,w20,w99],[w82,w4,w1,w11,w20,w99],[w35,w2,w4,w1,w11,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 301 [8072663625480858641,13520290657359442344,3390641904126373898,3142380696562872602,5718712868265763513,16139760931062531535,12978043426822639408,121672668792865857,3139883259186621427,12808155286334322987,5029037660082782021,17685643800132741918,13097950237430068194,12997207404843355324,5063280407475430469,2960578158685537380,7368472083229225513,7017279269783069732,12982508500102048276,7228861114749469250,7282692362349208646,7017279339781972548,7215525666078462561,4558242216234721830,3354938387264790052,23119576338297410]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w2,w1,w11,w20,w37,w99],[w2,w4,w1,w20,w335,w99],[w275,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w99,w336]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 246 [2604325387012166388,1320391362460444914,7017844509780362338,8567799507485934177,3546163894316096500,5842665294066959430,1319796780986417632,328203877297655298,8070503311052136801,8087108149253767232,16158915685814108224,16152772165895340609,12817315107065358069,2679118849563061030,5917222238321553953,232885787064743185,2541826110604372979,3469848034335216177,3348063]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w337,w2,w4,w1,w20,w99],[w7,w2,w203,w1,w20,w99],[w2,w203,w1,w20,w99],[w2,w4,w1,w20,w33,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 239 [73529944580470065,1177436297800913845,2070062315917743952,7722355258381645217,1238829721041726225,14145758347702571313,5063178496499803064,7226247207605847713,5072356209848704836,11621000379622353742,17604527787706945862,18168925665625334,18155689980463088,4620203798647055492,1727598230582084320,12698744119762335968,208299179465018883,206162625614]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w281,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w99,w282],[w284,w2,w4,w1,w20,w99],[w7,w82,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 245 [2161955420106718208,576464317193403195,6776247907562972190,16623314408455406207,3688749151324606881,7715065611680945551,232797482536473827,3544756498210034451,247981048771842881,2157280551672684081,3991374797781272160,7236042948471107680,5072240597462606662,1396504438955381987,17488675494637515825,11899708831035049206,3335351116086666836,5056333545320616235,2612848983926708782,94655044]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w7,w82,w2,w4,w20,w99],[w7,w82,w4,w1,w20,w99],[w7,w2,w4,w1,w20,w17,w99],[w35,w7,w2,w4,w1,w20,w99],[w7,w216,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 299 [13526916566020644651,2612699023343086402,3327793073035039909,2676596307863450277,16945728371494286002,7225571485363284517,12804122299399947844,11606254410174476722,1605051754805610084,4611761181497050646,6180562049070934827,13313454773909996851,1268129107743643842,4933253863964696619,14934609687604751244,1202611429676179,5148740293086139348,17648274968336932147,11044353181981361161,13279741565912442255,4130813737593432980,10132739351106892239,13351365478335268505,3001224657524114]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w7,w129,w2,w4,w1,w20,w99],[w7,w2,w1,w20,w37,w99],[w7,w2,w4,w20,w99,w105],[w139,w7,w2,w4,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 286 [13279891212795638458,12871708994589602484,13312945303539365978,18026612308548567730,3108233146685584441,11853380428951918873,8603639384694897323,17313040332219246084,5057856793800345095,16441784922257045041,10741612420781050354,1605047714231303953,4747155490057548102,4928643628411196831,7512395692177122374,16126135691511227492,9196809630763381872,1778726426235921476,4928701914171354906,11622050413666374676,1860440856798083610,15107837028936717338,16850236800920459737,18002190744648928065,1245756680816139628,10]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_13 : List (List Nat) := [[w267,w7,w2,w4,w1,w20,w99],[w82,w2,w4,w1,w20,w209,w99],[w2,w4,w1,w20,w209,w99],[w338,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_13 : LevelN true s17_T 7 s17_d_7_13 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 216 [12878384190306136160,7226250681770806418,5027217925635099492,8072514684784476164,12444647899646866245,9606713416279243,8224136066063118891,2500590991800216754,4763438878849902207,3148544260023902747,15854641043476766756,12889434031446078155,15865633676499550211,13970249283714154608,4252556946378862093,912619347358432,2676578548589469192,528116498829280]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_14 : List (List Nat) := [[w2,w4,w1,w20,w99,w339],[w340,w2,w4,w1,w20,w99],[w35,w82,w2,w4,w1,w20,w99],[w82,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_14 : LevelN true s17_T 7 s17_d_7_14 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 285 [3834147802533246315,13056271242750931285,13047795902372189874,1238824508513663830,3554486978664804634,3617252891826803537,3471169062324908587,9795384657474466739,12856412112330109442,1954884593336263345,3541255726388353809,2468576370122371346,11696448849553044076,3634412991607210466,17450264580212269522,3439573312564503161,8636813539396714279,10157815092199004146,17600838219613746562,3012670240172287020,13999544179376859855,1039295448962777533,11503870606233173442,89]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_15 : List (List Nat) := [[w82,w2,w4,w1,w20,w77,w99],[w82,w2,w4,w1,w20,w99,w105],[w82,w2,w4,w1,w20,w99,w131],[w35,w2,w4,w1,w17,w99],[w2,w4,w63,w1,w20,w17,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_15 : LevelN true s17_T 7 s17_d_7_15 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 248 [13186668059676441702,13111745136811465803,14143207494918455874,14296013273951257153,12917509070528366730,14480404873514945409,11836096211094750907,5368081592105593884,1243473039451313477,12137209090903113964,2308705736106750257,2423442040369629952,1005070357152902322,7829171285960678503,2676294047576256735,4285023177403409749,16151356833587697120,13970197954834419727,8854147237700334709,10651609000702920448,10416839942727404725,0]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_16 : List (List Nat) := [[w2,w4,w63,w1,w20,w99],[w341,w2,w4,w1,w20,w17,w99],[w341,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w17,w99,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_16 : LevelN true s17_T 7 s17_d_7_16 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 278 [8377950741715922953,13348673878713611291,16654303617559442,193755963742765083,13266324799669526571,13527460598419241915,1998740732552169656,4818953268535248059,3699074080137282224,4890987124284736037,13003708818092785867,4270539226858142575,3550653028549787707,3118257044235845942,4611791857982717956,5050257034688245824,16414269671346292385,13307163569938404049,14645758971650161081,12922326327199296463,12768157050919827900,244045461189135161,13059]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_17 : List (List Nat) := [[w139,w2,w4,w1,w20,w17,w99],[w2,w4,w1,w20,w99,w342],[w343,w2,w4,w1,w20,w99],[w35,w2,w4,w1,w188,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_17 : LevelN true s17_T 7 s17_d_7_17 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 215 [1657453660873134627,12915584391334331187,9284185124062313660,4853414825301887771,2387666328913955637,269618169768989152,2164717393315627067,17645176872572621585,4258249205368238102,8187879753604878816,5843789991075336672,73942934677180419,3319156228285989632,15861721731161919493,144158237105594368,3611165652629036878,34]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_18 : List (List Nat) := [[w2,w4,w1,w188,w20,w99],[w35,w2,w4,w285,w1,w20,w99],[w2,w4,w285,w1,w20,w99],[w35,w2,w4,w1,w20,w99,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_18 : LevelN true s17_T 7 s17_d_7_18 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 241 [2622944310685364447,1342635805381117554,2162772358178299970,11818577033884627167,8241975866064756752,2316085043377168864,2585101371593064960,14937879213630760736,2306355598260117006,13169213890092859840,18226630788973341617,16812633292465650,126342741180301339,13511487305359155228,1964046754471719715,6773979186143961124,176328817722573314,16083163772428012016,8205598252521617969,48263282]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_19 : List (List Nat) := [[w2,w4,w1,w20,w99,w214],[w217,w2,w4,w1,w20,w99],[w35,w2,w4,w1,w20,w219,w99],[w35,w216,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_19 : LevelN true s17_T 7 s17_d_7_19 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 249 [11471231347207569515,7731597692222189869,219886791575994384,4260409315819524147,1373914558097126144,144170443672297889,103354123612811824,4611751087243848750,725521407095644160,17723318989248205598,2513046938348034528,157065236080230432,4773268731124131623,8102663823382692319,218315113225003008,17990028157642815319,3712412886831027708,42777549079380029,12840645811384056256,93783241259460]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_20 : List (List Nat) := [[w35,w2,w4,w1,w20,w99,w180],[w296,w35,w2,w4,w1,w20,w99],[w35,w129,w2,w4,w1,w20,w99],[w35,w2,w1,w37,w99],[w35,w2,w4,w298,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_20 : LevelN true s17_T 7 s17_d_7_20 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 294 [5900298738123062306,16308647790273176203,2581161473010164275,2828788104744149053,146093380409107010,14051326982240600355,1544484252614713,17373035271887660917,14670674940322469349,3682523836812834131,2374042583147160149,2173971098537943714,17559291040020708608,3009090655054115869,15284638987585893198,18131218832991330845,16623306517009181,17721896659448693680,17842991237601296031,17388925823511539530,30115069885984711,10306768669322901423,12911984087493058033,74892156601676982,10741460395606784082,15325816618581570194,8072477256670584312,1430467652]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_21 : List (List Nat) := [[w35,w2,w4,w1,w20,w99,w105],[w139,w35,w2,w4,w1,w20,w99],[w35,w213,w2,w4,w1,w20,w99],[w35,w267,w2,w4,w1,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_21 : LevelN true s17_T 7 s17_d_7_21 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 254 [3732154114411899955,3900170651688702739,12919454750074937440,1004921317853442876,15221493406476268455,13381096312368464643,3472398953995165497,230277668910858259,250182038269272624,1949363803644195584,11485290729933839121,3499080791457254193,15356698724293358622,7731356109105406016,15105533974242739812,16110552696182032465,15307743050080472913,4724070064837580088,2113390215670058059,4098406991881761248,14636144049871041760,6187978142327856309,125958430195]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_22 : List (List Nat) := [[w2,w4,w1,w268,w20,w99],[w220,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w232,w99],[w216,w2,w4,w1,w20,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_22 : LevelN true s17_T 7 s17_d_7_22 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 277 [5074236596095316191,9359724962285571908,6945593264763011489,7225014126645609531,8503929092844192100,11753059207886222977,593097844923482548,12734897408693746440,9813822474888158977,12871193980638627868,13310461264846864881,2061232741703752584,13295786203441981468,10511546801302569400,508558077885987275,17717314331700594432,16157508104007722525,9455380950644820420,3819176112544580064,10559686972301400147,7052403418870799023,9707654005942026899,12838473111644416107,3110773078678971062,47425610984226]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_23 : List (List Nat) := [[w216,w2,w1,w20,w37,w99],[w216,w2,w4,w1,w20,w77,w99],[w103,w216,w2,w4,w1,w20,w99],[w296,w2,w4,w1,w20,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_23 : LevelN true s17_T 7 s17_d_7_23 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 265 [9753019450936283957,13283217774888476424,3861155843735749892,9604867961906644380,16112815497355337205,3856405885924001377,13021410896051292243,551245634980286804,18068705609286985072,9664155892392621597,11253581710661232021,13165348519781229023,374742820922735044,6166646212378153989,3863142035732346553,4907570026351899475,5543218228262524699,4164204344378604463,5914099397348633397,1338293202346648339,2175919292530471906,2387490754712970034,205347]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_24 : List (List Nat) := [[w2,w1,w20,w37,w99,w180],[w192,w2,w1,w20,w99,w180],[w192,w2,w1,w20,w99],[w103,w2,w4,w1,w20,w99,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_24 : LevelN true s17_T 7 s17_d_7_24 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 279 [10313435708083219535,2531888607383595042,1261512507664704332,2534508301036491057,1358663431095530515,16929878112906474037,512834170980094229,14065048528653332994,5917222395848671787,3323976155186083089,1310868008636330677,3542665098631450929,2531060863053538130,13550135229476364080,16070094572963432112,13414978624523600241,17546868814547976242,8138057528962668317,1309360619353399074,3497983341411636049,3691737022933774896,3472329133759083340,3977596776754581792,855836423]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_25 : List (List Nat) := [[w2,w4,w1,w20,w180,w105],[w213,w2,w4,w1,w20,w180],[w2,w4,w221,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_25 : LevelN true s17_T 7 s17_d_7_25 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 239 [12890333551206735467,7724571745811559224,16084240013753281297,4184179624740337009,3680306432589370129,12912157763673988595,9352658492536729885,10023449125591396737,6003608744976091923,4105092707817903563,9806617236510662507,11752725561201608954,13578880278941610401,4695881884598710966,3112745666956343323,1419111831317201375,2031599596447939344,7715065498194174431,11637707164165288753,11606087484371574195,13173920531]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_26 : List (List Nat) := [[w344,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w180,w131],[w267,w2,w4,w1,w20,w180],[w2,w4,w1,w300,w99,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_26 : LevelN true s17_T 7 s17_d_7_26 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 301 [6936589041381061702,7435548844512131904,5094330626351522580,4805651089148560966,7163838784359117926,7729043458997051748,16083282523998267346,2869099396255071601,3612787552533034675,1446273484054532403,1288916946265968945,6003906013008308083,12913260735461806931,3220675315190409254,3611379505398756546,2608202325388636707,3109368766223492919,5486267336305598994,5842613351073519283,7724556472534644403,11606639506989981171,3617836436972253857,53548787]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_27 : List (List Nat) := [[w190,w2,w4,w1,w20,w99],[w190,w2,w4,w1,w99,w180],[w190,w2,w4,w1,w99],[w2,w4,w1,w345,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_27 : LevelN true s17_T 7 s17_d_7_27 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 274 [16157572961186885744,844440769338866,2242237361109278211,16150791390097320482,16155784152405306102,216176129803763250,3828379792314670624,3109368767309816594,12910451390340092434,1653783363843436822,1373939963095364098,217071775445590433,216426897880477443,3130835926862988035,12712261737763689146,2160102132516782854,6144718263498927047,11625274114667071115,4278529271928245073,7148168158650450692,8503929089035559268,89151813793409]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_28 : List (List Nat) := [[w2,w4,w302,w1,w20,w99],[w2,w4,w1,w20,w346,w99],[w296,w129,w2,w4,w1,w20],[w296,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_28 : LevelN true s17_T 7 s17_d_7_28 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 271 [7807184849014474091,1249128030519016219,12759173092815747925,1527220274206809137,1735874117549371729,1374461078963229459,3315499890630480149,16198134172349368067,3665992632393270200,216180479582294837,6019152581801790295,4374443535303922515,3110624120483752831,2965945986664542898,12718692574369966894,1744337272362377910,6300851927602369555,5769202482511020304,3833496876495307231,2158685701579297199,9311225150832718600,5842666119847162593]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_29 : List (List Nat) := [[w296,w103,w2,w4,w1,w20,w99],[w2,w4,w1,w222,w20,w99],[w2,w4,w222,w20,w99],[w140,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_29 : LevelN true s17_T 7 s17_d_7_29 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 281 [4162170837929316353,3706470306747191040,1518051086343837017,12903127605374301009,3117727218936232066,1261540245122543540,4270455351885048648,4486853924623726086,9315207947208786200,1684417072910086470,9418224469314573160,3094733991877669560,4902183530522160004,17489308999937957368,5238955083303225357,18094209328958273716,9260440648192568107,1948852592650203824,13272587194918794448,3151142238057892744,12622267228171663915,13295384456118108851,17489871949864141490,9358379771255855117,13526764361453646265,13297080807415356920,34008]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_30 : List (List Nat) := [[w140,w2,w4,w20,w99],[w2,w4,w1,w20,w128,w99],[w129,w2,w1,w20,w37,w99],[w129,w2,w4,w1,w20,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_30 : LevelN true s17_T 7 s17_d_7_30 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 261 [15184029851660790715,2159678665325551092,13029679543520627624,3136953644540501490,4504022798347804152,2638877724491926923,2903703556446274272,266522546788491299,17547200676023515904,3315988395809040413,5226466065226166348,16107157020496789983,2318652178080148609,9621008356722505548,9160968305030378488,16092250252562827309,9566293199220256897,14434891254893923147,6107457205725988036,18158790848923612492,547220317541910186,18068705596402082416,18030475541862099229,1881395424420579613,13021794129979329580,5524697531124335798,12923393538105066698,2138]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_31 : List (List Nat) := [[w103,w129,w2,w4,w1,w20,w99],[w129,w2,w4,w1,w20,w105],[w129,w2,w4,w1,w20,w131],[w145,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_31 : LevelN true s17_T 7 s17_d_7_31 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 302 [1099512645765906464,7731356110008742434,12932400737359809058,15110437668253808730,17109183484589327438,2649456989149851036,9453983934962148554,13454706784114052600,12945630095849601720,16108121567957360120,13479207674168391825,15284639699177044666,4031630489622748659,656954042947955501,3639154150417162091,9994520749992435587,3211593420923335480,9358278508805259827,13310144775299052583,3326515457768733128,7722405842692993135,14177541962328082104,11694806067919408164,5494270460119555571,12973214632667447304,16099570551015726912,15254745064875193216,2159488274626710390,11311296211709899594,12611397271137869677,477908250761561813,7892719492128305328,812915086451154416,9917453638747818752,17787707657518177744,49744233655977997,827871]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_32 : List (List Nat) := [[w2,w1,w20,w37,w109,w99],[w274,w2,w1,w20,w37,w99],[w125,w2,w1,w20,w37,w99],[w2,w1,w37,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_32 : LevelN true s17_T 7 s17_d_7_32 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 233 [16155834563339169359,17501104828780781042,238936168951074852,3318767955341058527,2163276892328003668,2162572282273419487,11664041577092972767,912622582956047,540677192810467224,16162161543464738670,340167671376514546,2159897292662900814,2572082238484390939,1004930553942789895,9383265155569907592,2671161426286293557,2157479239497551346,801060192001241621,2326986549769873488,16068943654608732383,10024440688924473009,3004427626735619845,7392359768494997727,17632119209273981023,16080084927569177373,2161638835423673521,9201381117351026651,16069881425278624119,13969905180691464385,2]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_33 : List (List Nat) := [[w2,w48,w1,w20,w37,w99],[w2,w1,w20,w37,w347,w99],[w308,w2,w1,w20,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_33 : LevelN true s17_T 7 s17_d_7_33 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 190 [17636623065053474571,1988322428234718237,7705669411533429572,2157418672362097419,17293967162931345499,809244628549044176,16105070457525993695,836576562649102273,15058842944893214595,792892048244678128,17619219736875860191,15055619049366735901,1004512456782953743,16069038067338490008,15122927037266149585,338074205287296513,16168310808085005870,3458912810751242483,5556861399061099232,4470527275385556736,6980299821155876867,340167692069596676,9532717631948250926,33019717279819]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_34 : List (List Nat) := [[w227,w2,w1,w20,w37,w99],[w2,w298,w1,w20,w37,w99],[w2,w1,w20,w37,w99,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_34 : LevelN true s17_T 7 s17_d_7_34 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 262 [7862709107505886278,4268110878508212224,1396982768054875915,12733838887033792072,16070533110885822464,1170936181053984689,13262524786382074182,17403317437508685835,1232725832874691869,13079936687798586677,16069150591511762260,1175466266581818065,1246116184283366424,6133363420013080884,9159816169184511249,1403748662137446207,3944341778313638675,17610823195149857590,7161589003522067485,2148743770259862324,3992268168782885681,15122875144847044912,16082410758375333695,3346913]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_35 : List (List Nat) := [[w139,w2,w1,w20,w37,w99],[w213,w2,w1,w20,w37,w99],[w2,w1,w37,w99,w131],[w2,w1,w20,w135,w37,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_35 : LevelN true s17_T 7 s17_d_7_35 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 305 [4476000997228802865,3464642361302652977,1576786742079592307,16364793453779819315,12817113260028528881,2157700391938232632,4697590299767177692,5057844961466176307,3926608864399465973,8372307026600281955,7242940811221185639,6146103223796450134,13134295753466919153,1447208279661232484,17893224993657577951,16069030516172460532,2157434785955416497,16275997989680570286,15933156112038895100,16073395380311678737,18311056706179665377,6516558509738310400,2157237969147876767,17428738082711557509,3339419923061454929,14415442621191024651,16072015763870337157,12715160610241777601,17310437869319030003,859657529868701444,14833708992606216]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_36 : List (List Nat) := [[w2,w1,w20,w37,w99,w269],[w270,w2,w1,w20,w37,w99],[w132,w2,w1,w20,w37,w99],[w155,w2,w4,w1,w20,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_36 : LevelN true s17_T 7 s17_d_7_36 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 232 [1492345351090278495,356311053574800561,3316604115784687406,9159741654302793217,15568365431614882528,12905147406112129792,12715651319478694276,356711760095588611,13714891733200896,1490884993671057887,16212970826192958641,1296506663658554114,17428649096335543040,2158383149478772744,932772609776541871,13182123168543858432,16081808365558519797,9286191542335048865,15122864476712460047,4890967334230983998,12520252283881026679,1148945322431420954,17296828573216015968,11529285415951444765,160]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_37 : List (List Nat) := [[w155,w2,w4,w1,w20,w99],[w253,w2,w4,w1,w20,w77,w99],[w253,w2,w4,w1,w20,w99],[w103,w2,w4,w1,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_37 : LevelN true s17_T 7 s17_d_7_37 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 228 [6646182880957415424,2163775985268585723,1165855060655769972,14463363177192283961,339443310051204623,4115720136078365726,14969966243975827935,13906266894001446389,5621622951985021967,18162438814214604660,1004829384684642586,305695782797879870,266308356350673408,12877804844349074206,9597792590256539439,16150546264686190635,18061862816757025,2306408915461213632,266811400050072133,11387933994709836894,128951129975]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_38 : List (List Nat) := [[w2,w4,w1,w20,w99,w242],[w162,w2,w4,w1,w20,w99],[w2,w348,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_38 : LevelN true s17_T 7 s17_d_7_38 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 203 [17515364395417747936,5777538055425513757,13789465718456234720,16607039467515394,289943492047678960,206940263291093870,8174368928963771160,30117853409603969,7723975932857358955,216948896506576912,3751833913663688755,2604279053018857728,2162770317697736740,2163741182690542514,1130582313698674,4922997480830075908,8229]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_39 : List (List Nat) := [[w301,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w99,w305],[w349,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_39 : LevelN true s17_T 7 s17_d_7_39 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 193 [40582906539360256,16173678487322442564,16933702013571843905,16111471397017879780,1058416556058363537,30122237264675051,17515364472707945579,12912156170683382045,72110577559801922,17510060291184081712,8147875121982582829,32369691095822641,865499269547024497,229130320550748219,221012695314406174,528045074088190]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_40 : List (List Nat) := [[w2,w4,w1,w314,w20,w99],[w315,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w316,w99],[w2,w4,w298,w1,w20,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_40 : LevelN true s17_T 7 s17_d_7_40 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 286 [9809598731475124779,3134807397666148834,10168556352204571195,1379273655855491883,176356243253928228,5913862039759057410,1374641327265486981,1447713836333929492,11119698184448250643,9908234432175166869,1249758852308128223,1247931509924536725,15000912980430429701,15122909462479942368,10182079861984275978,1243300261016425184,12684114607225708036,5072332469203024006,5239966858008081475,3550074849355641958,16153836316575154483,3737498575971]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_41 : List (List Nat) := [[w240,w2,w4,w1,w20,w99,w105],[w240,w2,w4,w1,w20,w99],[w159,w2,w4,w1,w20,w99,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_41 : LevelN true s17_T 7 s17_d_7_41 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 212 [7354169695203273830,4148342004815971428,3694717673103674251,12926234976371806995,7724576005954417468,13375185337873083891,2184168009147944627,17548683905676307659,5523979350736483122,11039390442556464825,16085788286582208819,16083747578009008785,3941554242194947025,9848358765063283524,2176944292030203052,3815616729537098541,14640378936836900555,3653381830540145506,3843036406341383859,53682979]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_42 : List (List Nat) := [[w159,w2,w4,w1,w20,w99],[w186,w2,w1,w20,w99,w105],[w186,w2,w1,w20,w99],[w139,w2,w4,w1,w20,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_42 : LevelN true s17_T 7 s17_d_7_42 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 260 [2573437889299555122,18098607092322710636,5990725123446014578,3117654992935921336,7720105605463159332,3128819894648449860,17520466353778406226,7236025354544091437,12946779314710700870,3544665183771385667,3702925376754520543,3904959621909975775,231379157600252742,48418122770350897,13848570923784999647,3711810769126692346,17514551951604514872,3545202290047660333,2191910734197240596,7368845763939822516,3694749822019329588,870]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_43 : List (List Nat) := [[w2,w4,w1,w20,w105,w131],[w267,w2,w4,w1,w20,w105],[w306,w2,w4,w1,w20,w99],[w139,w2,w245,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_43 : LevelN true s17_T 7 s17_d_7_43 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 258 [17628793157602402527,1374505781017448902,4696677249667116531,2158251225247232276,12941956865888328669,1851325109568738073,1240516379349881665,1374010414527625655,12942108622115256759,4157730323191937209,16448821957049936686,12962403292850795313,4157837515374762828,3761521204672543155,3458817292986719091,12690613728957905664,218176122364561155,16365521402567984896,16153901826897944050,10361442107749765169,17524125335513426741,1277539172089934125,1880448264111161553,406259870190155933]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_44 : List (List Nat) := [[w2,w245,w4,w1,w20,w99],[w139,w252,w2,w4,w1,w20,w99],[w252,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w318,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_44 : LevelN true s17_T 7 s17_d_7_44 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 259 [3148775567783277362,2545419025755810603,3110644976976018283,2821544934375590795,7731593500354355232,7723143339195460395,16083809722711626283,3155674389093364498,11775565793974858545,1768701722593661923,1998244816858357018,13339163047664663227,5281184401337159347,16395762401069468603,11149671027751308465,7767335213458504635,7727646951121598138,11798203329646638479,843382257566497331,16095305293021523459,5621530274927871201,301238698337578499,123351468081998]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_45 : List (List Nat) := [[w139,w213,w2,w4,w1,w20],[w2,w230,w4,w1,w20,w99],[w231,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_45 : LevelN true s17_T 7 s17_d_7_45 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 240 [1919038812347823265,7152071438590771592,7725439397342241892,5072236543874460552,9379665580106391107,17450078720334410376,2572320806911796509,13998369596117819520,2545422569060706086,12877728534596174520,2705332023200351522,13349892730467311499,6000025852733063251,4374549350769325164,6438045585500583221,6193889821213348932,9548843664450898776,9823504235100627423,6092056441903193669]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_46 : List (List Nat) := [[w2,w4,w1,w20,w236,w99],[w213,w2,w4,w1,w20,w131],[w133,w2,w4,w1,w20,w99,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_46 : LevelN true s17_T 7 s17_d_7_46 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 180 [4818922257258529248,16095311705616277304,10233216293355260129,2162910088312915716,3311289248392687108,1473014714456097105,1471494881616413043,1246575818146333505,14718683453074998324,1446008509845782913,3706470881837320259,21406068735670135,14645143515316813994,11532209282701451008,1018290224]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_47 : List (List Nat) := [[w133,w2,w4,w1,w20,w99],[w198,w2,w4,w1,w20,w99,w131],[w198,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_47 : LevelN true s17_T 7 s17_d_7_47 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 218 [13347521534298603520,16173476712874808491,18210084614407046961,17072021305031452957,3593938884777122809,2160798956464763804,16113013051816471785,3525208889487002593,914284171905704704,2831693722454923838,1297223613619680119,4471196879543906835,2440988245343865507,2606224241752924219,6107569517962703540,3128629579346368295,2675666093257469295,13856450182241788755,1359864024078157060,539800884]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_48 : List (List Nat) := [[w2,w4,w350,w1,w20,w99],[w157,w2,w4,w1,w20,w99],[w2,w351,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_48 : LevelN true s17_T 7 s17_d_7_48 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 250 [13407974457812385899,1270859733272736433,1160521582649782714,2162016651464724480,8176158783120203891,4697593134243132481,1359880803211149571,531425010538003303,30260168214606622,18021745652392158315,4796578794343561501,216461627322393055,12817262364436338206,12682191675274764290,266753835192766978,3148925607763444480,1652873841734788147,193702553495696754,3828061895257162496,539538739]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_49 : List (List Nat) := [[w352,w2,w4,w1,w20,w99],[w2,w4,w1,w273,w20,w99],[w2,w4,w286,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_49 : LevelN true s17_T 7 s17_d_7_49 := levelStep_fast (nl := 387) (nx := s17_x_6) (decHints s17_P 235 [4986394435269636096,3852113828116149555,3861156085313524563,1059343535443366368,13563919846080747,5644824788415315,10461284984558449867,3544670457660913206,3725326127465362571,725887887273754683,7052691854876225584,7428513727004415537,3584867227804328723,13482426745536850739,266806392918548292,7952471703960368,2163752984925712432,5634531137606087539,197428]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := (((((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ (s17_d_7_3 ++ (s17_d_7_4 ++ s17_d_7_5))) ++ ((s17_d_7_6 ++ (s17_d_7_7 ++ s17_d_7_8)) ++ (s17_d_7_9 ++ (s17_d_7_10 ++ s17_d_7_11)))) ++ (((s17_d_7_12 ++ (s17_d_7_13 ++ s17_d_7_14)) ++ (s17_d_7_15 ++ (s17_d_7_16 ++ s17_d_7_17))) ++ ((s17_d_7_18 ++ (s17_d_7_19 ++ s17_d_7_20)) ++ ((s17_d_7_21 ++ s17_d_7_22) ++ (s17_d_7_23 ++ s17_d_7_24))))) ++ ((((s17_d_7_25 ++ (s17_d_7_26 ++ s17_d_7_27)) ++ (s17_d_7_28 ++ (s17_d_7_29 ++ s17_d_7_30))) ++ ((s17_d_7_31 ++ (s17_d_7_32 ++ s17_d_7_33)) ++ (s17_d_7_34 ++ (s17_d_7_35 ++ s17_d_7_36)))) ++ (((s17_d_7_37 ++ (s17_d_7_38 ++ s17_d_7_39)) ++ (s17_d_7_40 ++ (s17_d_7_41 ++ s17_d_7_42))) ++ ((s17_d_7_43 ++ (s17_d_7_44 ++ s17_d_7_45)) ++ ((s17_d_7_46 ++ s17_d_7_47) ++ (s17_d_7_48 ++ s17_d_7_49))))))
set_option maxRecDepth 16384 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2)) (LevelN_append s17_l_7_3 (LevelN_append s17_l_7_4 s17_l_7_5))) (LevelN_append (LevelN_append s17_l_7_6 (LevelN_append s17_l_7_7 s17_l_7_8)) (LevelN_append s17_l_7_9 (LevelN_append s17_l_7_10 s17_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_12 (LevelN_append s17_l_7_13 s17_l_7_14)) (LevelN_append s17_l_7_15 (LevelN_append s17_l_7_16 s17_l_7_17))) (LevelN_append (LevelN_append s17_l_7_18 (LevelN_append s17_l_7_19 s17_l_7_20)) (LevelN_append (LevelN_append s17_l_7_21 s17_l_7_22) (LevelN_append s17_l_7_23 s17_l_7_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_25 (LevelN_append s17_l_7_26 s17_l_7_27)) (LevelN_append s17_l_7_28 (LevelN_append s17_l_7_29 s17_l_7_30))) (LevelN_append (LevelN_append s17_l_7_31 (LevelN_append s17_l_7_32 s17_l_7_33)) (LevelN_append s17_l_7_34 (LevelN_append s17_l_7_35 s17_l_7_36)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_37 (LevelN_append s17_l_7_38 s17_l_7_39)) (LevelN_append s17_l_7_40 (LevelN_append s17_l_7_41 s17_l_7_42))) (LevelN_append (LevelN_append s17_l_7_43 (LevelN_append s17_l_7_44 s17_l_7_45)) (LevelN_append (LevelN_append s17_l_7_46 s17_l_7_47) (LevelN_append s17_l_7_48 s17_l_7_49))))))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 194 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := [[w75,w2,w4,w1,w20,w99],[w2,w4,w1,w11,w20,w99],[w7,w2,w4,w1,w20,w99],[w82,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 194) (nx := s17_x_7) (decHints s17_P 271 [12893721894204739581,15129015521741888435,2297390770054548923,17735141229406913279,1090137121694387012,17711491508793635064,5115578809852178260,6651530720566031951,13073672622901540031,8024401841778291963,17649879683525895639,13011170639662230322,4926141545363800562,6727598589460831581,4748434879598097876,17614785724748607372,11691143123334132755,72018787474032751,5097947943382791419,8384914105780866700,2281271622444022004,1152110668663955265,17605402445888040768,10133656224198631266,14162849624184097860,5426738866761384424,13170171344491639972,9065671127207175875,3133882188874184767,10073182317934791563,4825905156245364332,13674950658960323647,7796280602390213308,12969168234695613518,3586384662940603]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w2,w4,w1,w20,w17,w99],[w35,w2,w4,w1,w20,w99],[w216,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w99,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 194) (nx := s17_x_7) (decHints s17_P 289 [3126327951879766059,13597137701562282471,16069881677604389554,12694354383748138624,89800617235703554,5744619202914351423,629573656589597886,12715764772746607151,4252947118479695619,17650520681873538256,4541309236135557743,4395580903892152078,17831847663889412399,6901471068976281520,17823010881709867988,10312803604084418504,17503194844941454845,7563861005571951531,13311506595872213176,10055622673761368248,18210453044352223132,2737266962399742930,10343502706321099676,17766673010452238214,9930085179907565672,17432247357349071755,10030465434223520738,12878239630817279887,14683810371960817848,4304381025656749115,576302133729246147,17920693677018038179,18023954519442323980,8302371851365987100,3239059700716143071,1793470751175631]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := [[w296,w2,w4,w1,w20,w99],[w129,w2,w4,w1,w20,w99],[w2,w1,w20,w37,w99],[w2,w4,w1,w20,w77,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelN true s17_T 8 s17_d_8_2 := levelStep_fast (nl := 194) (nx := s17_x_7) (decHints s17_P 260 [2806629833800617611,8210935110933101419,8338119190346148346,17776393598661322227,13309200112460474950,13432983463384211256,2807641695669397238,4085688426940282547,9491543520593197235,1048076166931714271,6697108523695600847,10053951416017687007,5704803073601013580,14150076160370930358,13309438220470815620,1005065363589180290,14312254849543588937,10037551088795618180,2271220691770853247,13915550866068681211,17825219809415657599,9004797414396502003,17969228350503057615,8626072725527044005,2440887205453866999,9029510871105146829,17299435288168357662,6339570465035308851,11491639096452825340,4254354493332790904,17430918204307803632,16705530473151129557,626204834448575393]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_3 : List (List Nat) := [[w103,w2,w4,w1,w20,w99],[w2,w4,w298,w1,w20,w99],[w2,w4,w1,w20,w99,w105],[w139,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_3 : LevelN true s17_T 8 s17_d_8_3 := levelStep_fast (nl := 194) (nx := s17_x_7) (decHints s17_P 297 [14936538930695064784,8336216718434122510,6849921469359415070,4952606022625626958,11477423375139334075,1081725096344695030,13496082433664579331,17922277149803028084,12302580232751123401,10055281078216396219,10053081485847051144,1004804504523679931,10049843010355783769,10055279635036058079,1048171000570296973,2256860627564464312,4567763026136267461,9167274056192069435,3593823153308011313,14942864360646786878,18071079785380049994,14204189625651217233,12948783458734437306,3765893424656372214,13009563757099982731,3980196031902202040,1509672554987993759,2446328671856746739,17525466251625427631,2158195152743238966,15357016290210739124,12282718820626282224,4085780803508484943,6860939067058608307,13418109162080366810,13654785517312248635,7736]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_4 : List (List Nat) := [[w213,w2,w4,w1,w20,w99],[w2,w4,w1,w20,w99,w131],[w267,w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_4 : LevelN true s17_T 8 s17_d_8_4 := levelStep_fast (nl := 194) (nx := s17_x_7) (decHints s17_P 222 [17922273540249794740,4879803319348081738,8397882549279727499,4769254316390791352,934699565406964916,11094697139928348811,10054352106661082047,10076796163451486692,17005852276925397172,16084801678137271919,12616022879982269953,5899569257196957446,17863543278367674052,17310430606588503989,2197335363531368461,17868849526903272331,12963339926101862896,112370846277351288,9286145013343712139,16084799836829835021,8698602753348012369,18210146033185677086,4031715263994383219,9504571444258900867,8698769197366145072,125274999]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := ((s17_d_8_0 ++ s17_d_8_1) ++ (s17_d_8_2 ++ (s17_d_8_3 ++ s17_d_8_4)))
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append (LevelN_append s17_l_8_0 s17_l_8_1) (LevelN_append s17_l_8_2 (LevelN_append s17_l_8_3 s17_l_8_4)))
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 19 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w2,w4,w1,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 19) (nx := s17_x_8) (decHints s17_P 31 [17821020596545068603,3387550382136217041,7059196960010658748,17363644997585302607,318199031]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 9187178590111427264
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3435973836,8,[4,0,3,2],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4042322160,8,[4,0,3,1],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[1,2,0,5,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,10,[0,5,1,3,4],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(3435973836,8,[4,0,3,2],false),(4042322160,8,[4,0,3,1],false),(71777214294589695,8,[1,2,0,5,4],false),(17361641481138401520,10,[0,5,1,3,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[6,7,23,27,29,30,38,43,45,48,51,53,54,58],[2,4,16,22,31,35,37,39,42,44,55])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,8388608,134217728,536870912,1073741824,274877906944,8796093022208,35184372088832,281474976710656,2251799813685248,9007199254740992,18014398509481984,288230376151711744]
def stop_QM : List Nat := [4,16,65536,4194304,2147483648,34359738368,137438953472,549755813888,4398046511104,17592186044416,36028797018963968]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 4 4 2047 14 11 2048 (ofL [36046397799139329,1126449931223104,8392706]) (ofL [1152921504606846975,1152921504606846975,17179869183]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,3,2]]
def stop_d_10 : List (List Nat) := [[w2,w4,w1,w20,w99,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 29 [4468101010293658080,158243776632905761,319520]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9187178590111427264
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 6) (p1 := 22) (p2 := 23) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127458__k13

theorem PEqualNP.Outside.V_meta_127458__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187178590111427264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187178590111427264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127458__k13.upper, PEqualNP.Outside.V_meta_127458__k13.lower⟩
