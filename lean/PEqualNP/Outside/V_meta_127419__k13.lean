import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127419__k13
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
def w4 : Nat := 18446462603027742720
def w5 : Nat := 5497853135693827148
def w6 : Nat := 9838263505978427528
def w7 : Nat := 4919131752989213764
def w8 : Nat := 15914838024376868060
def w9 : Nat := 18085043209519168250
def w10 : Nat := 3472328296227680304
def w11 : Nat := 6076574518398440532
def w12 : Nat := 18062524867779689130
def w13 : Nat := 18442521884633399280
def w14 : Nat := 6072070850050544708
def w15 : Nat := 3688504376926679856
def w16 : Nat := 17294086455919964160
def w17 : Nat := 15986896717943201244
def w18 : Nat := 3617008641903833650
def w19 : Nat := 67555025218437360
def w20 : Nat := 5787213827046133840
def w21 : Nat := 18229723555195321596
def w22 : Nat := 18432388630850633676
def w23 : Nat := 13455272147882261178
def w24 : Nat := 3674993371882992384
def w25 : Nat := 18216212550151634124
def w26 : Nat := 6147507294877799760
def w27 : Nat := 12320347724212513530
def w28 : Nat := 14770906264011328764
def w29 : Nat := 17216961135462248174
def w30 : Nat := 17506321826814554866
def w31 : Nat := 9982943851654580874
def w32 : Nat := 723401728380766730
def w33 : Nat := 18446480178033922044
def w34 : Nat := 12144141700101089416
def w35 : Nat := 18446687779573189836
def w36 : Nat := 18446691284266504188
def w37 : Nat := 3689348801857008432
def w38 : Nat := 3689296025298862896
def w39 : Nat := 12153149036796881064
def w40 : Nat := 18446463685359501564
def w41 : Nat := 18446463633819894000
def w42 : Nat := 18446479971875491788
def w43 : Nat := 1151813179974356988
def w44 : Nat := 18446691078108073932
def w45 : Nat := 1148435428713435120
def w46 : Nat := 18446744060824649724
def w47 : Nat := 56281251459888
def w48 : Nat := 52982716575792
def w49 : Nat := 18446743854666219468
def w50 : Nat := 17361644779673285616
def w51 : Nat := 3689345503322124336
def w52 : Nat := 12297827174859843752
def w53 : Nat := 9838298827789478056
def w54 : Nat := 18446518884279202608
def w55 : Nat := 14987082344710328316
def w56 : Nat := 18446480126494314480
def w57 : Nat := 18446551594750136560
def w58 : Nat := 47851476196393130
def w59 : Nat := 18446479095702163200
def w60 : Nat := 18158790778715962368
def w61 : Nat := 70932776479359228
def w62 : Nat := 935637099275357436
def w63 : Nat := 18445899635894321148
def w64 : Nat := 18446462809186172976
def w65 : Nat := 17577817561837401072
def w66 : Nat := 18446674740052476144
def w67 : Nat := 18446740556131335372
def w68 : Nat := 52776558145536
def w69 : Nat := 18446687985731620092
def w70 : Nat := 206158430256
def w71 : Nat := 18379132960513182732
def w72 : Nat := 1080880403494997760
def w73 : Nat := 18446740762289765628
def w74 : Nat := 17361641274979971264
def w75 : Nat := 71777201409687804
def w76 : Nat := 14757448241684217084
def w77 : Nat := 17361588704580255984
def w78 : Nat := 768438411859724970
def w79 : Nat := 11577242446809702570
def w80 : Nat := 14973571339666640844
def w81 : Nat := 176652004925610
def w82 : Nat := 3689292726763978800
def w83 : Nat := 18082228416801733360
def w84 : Nat := 5832250510525092080
def w85 : Nat := 17364456273855836410
def w86 : Nat := 17316604797659443280
def w87 : Nat := 17348130476094714048
def w88 : Nat := 13511005043687472
def w89 : Nat := 3458817291183992832
def w90 : Nat := 13902824189954408688
def w91 : Nat := 12252792698994076170
def w92 : Nat := 11574427654092267680
def w93 : Nat := 18389322083230547712
def w94 : Nat := 3689292520605548544
def w95 : Nat := 16927600444109941482
def w96 : Nat := 18378908608601456640
def w97 : Nat := 18433163735008788672
def w98 : Nat := 1517736233240892688
def w99 : Nat := 71776119077928960
def w100 : Nat := 18374967890207113200
def w101 : Nat := 17289295789267348202
def w102 : Nat := 13889313184910721216
def w103 : Nat := 18422724877122972330
def w104 : Nat := 18446727516610621680
def w105 : Nat := 18432332555757604044
def w106 : Nat := 1157442765409226768
def w107 : Nat := 18446738554676574970
def w108 : Nat := 275951648832250
def w109 : Nat := 17721934948970067440
def w110 : Nat := 18446556061516125440
def w111 : Nat := 6124988953138320640
def w112 : Nat := 18446650250148948650
def w113 : Nat := 18446742978492890880
def w114 : Nat := 1229501458975559952
def w115 : Nat := 1229781834440708112
def w116 : Nat := 12297917687000660730
def w117 : Nat := 6148914326164296960
def w118 : Nat := 13524516048731159472
def w119 : Nat := 13527600178847789232
def w120 : Nat := 3689067335470166834
def w121 : Nat := 3689347710935314994
def w122 : Nat := 18374967933156786170
def w123 : Nat := 3679497040230888208
def w124 : Nat := 18446462946625126480
def w125 : Nat := 3689310181511073808
def w126 : Nat := 18374967203012345680
def w127 : Nat := 3544386989794013488
def w128 : Nat := 18446639555680379120
def w129 : Nat := 3544667365259161648
def w130 : Nat := 18420003886491303920
def w131 : Nat := 17361376567555522560
def w132 : Nat := 264913582878960
def w133 : Nat := 1085086035472220160
def w134 : Nat := 4553208699722678064
def w135 : Nat := 4557414331699900464
def w136 : Nat := 12659524727630441130
def w137 : Nat := 14974399220382941376
def w138 : Nat := 6148633211964773716
def w139 : Nat := 6129492621486216464
def w140 : Nat := 18374967065573392176
def w141 : Nat := 17361588498421825728
def w142 : Nat := 13889366167627297008
def w143 : Nat := 18432951804142485504
def w144 : Nat := 18374914082856816384
def w145 : Nat := 17289225145645247146
def w146 : Nat := 18374702976624234240
def w147 : Nat := 18388250265551646768
def w148 : Nat := 13563781601833008
def w149 : Nat := 18442505391958978800
def w150 : Nat := 67818908009165040
def w151 : Nat := 17361640450346250240
def w152 : Nat := 1085102528146640640
def w153 : Nat := 4543850550098067456
def w154 : Nat := 18429011085748142064
def w155 : Nat := 12295014589755599520
def w156 : Nat := 14754017507706719424
def w157 : Nat := 4918005835902239808
def w158 : Nat := 18374686483949813760
def w159 : Nat := 13527330841448594362
def w160 : Nat := 281406257299440
def w161 : Nat := 6148914669761680720
def w162 : Nat := 1085350949055099120
def w163 : Nat := 17216956720235866858
def w164 : Nat := 13527611216913742522
def w165 : Nat := 280375465148160
def w166 : Nat := 71777149870080240
def w167 : Nat := 3688501078391795760
def w168 : Nat := 14974415764596969420
def w169 : Nat := 5787219324604274000
def w170 : Nat := 3472331594762564400
def w171 : Nat := 3473172721158008880
def w172 : Nat := 12731870419501494448
def w173 : Nat := 18445336677350834170
def w174 : Nat := 70369817935872250
def w175 : Nat := 18397485201154441040
def w176 : Nat := 22518341739479120
def w177 : Nat := 18446550907555369040
def w178 : Nat := 88304527626320
def w179 : Nat := 18422818335611355050
def w180 : Nat := 18446743708637331370
def w181 : Nat := 11596945995831746800
def w182 : Nat := 17723336826295808240
def w183 : Nat := 11574515958619894000
def w184 : Nat := 18398892232440938240
def w185 : Nat := 6148820867675914240
def w186 : Nat := 278159262022908
def w187 : Nat := 18388477864458649392
def w188 : Nat := 18446515585744318512
def w189 : Nat := 14916149568230969088
def w190 : Nat := 3472275313511104512
def w191 : Nat := 14974187289516638208
def w192 : Nat := 18446518678120772352
def w193 : Nat := 1085099281151364108
def w194 : Nat := 71776995251257548
def w195 : Nat := 17578658688232845552
def w196 : Nat := 18446726485818470400
def w197 : Nat := 18446744009285042160
def w198 : Nat := 1030792151280
def w199 : Nat := 18229670572478745804
def w200 : Nat := 18442520853841248000
def w201 : Nat := 6148909172203540560
def w202 : Nat := 14757382013288497344
def w203 : Nat := 14974412466062085324
def w204 : Nat := 18379188984066604800
def w205 : Nat := 3689348595698578176
def w206 : Nat := 17361657973812822000
def w207 : Nat := 17361377598347673840
def w208 : Nat := 14771750482783227084
def w209 : Nat := 17365863605790044400
def w210 : Nat := 17294087486712115440
def w211 : Nat := 18084954904991541930
def w212 : Nat := 18446744072277895850
def w213 : Nat := 1126193396208964
def w214 : Nat := 18389322289388977968
def w215 : Nat := 14355429974016048
def w216 : Nat := 18427603481803795114
def w217 : Nat := 18445336332322122410
def w218 : Nat := 18427603477508827818
def w219 : Nat := 4223206983401724
def w220 : Nat := 18446744069414584320
def w221 : Nat := 5787125522518507520
def w222 : Nat := 6148914689804861440
def w223 : Nat := 4293984000
def w224 : Nat := 68399450148765936
def w225 : Nat := 3530593616420352048
def w226 : Nat := 18375811490503720752
def w227 : Nat := 6148633143245296964
def w228 : Nat := 18442520849547264000
def w229 : Nat := 1081988917374484272
def w230 : Nat := 58266402524430588
def w231 : Nat := 18389322297992282112
def w232 : Nat := 14636475454062540
def w233 : Nat := 5787969947448836096
def w234 : Nat := 23644258826453076
def w235 : Nat := 18445899634462730920
def w236 : Nat := 1085367493269127164
def w237 : Nat := 1431655764
def w238 : Nat := 23925733803229268
def w239 : Nat := 17362485906068730096
def w240 : Nat := 18085236379968318122
def w241 : Nat := 18443365278771576576
def w242 : Nat := 17361376773713952816
def w243 : Nat := 18445336402472927162
def w244 : Nat := 6147506951280416000
def w245 : Nat := 18445336333753450410
def w246 : Nat := 17362221198644281392
def w247 : Nat := 1084522862180368332
def w248 : Nat := 1431590212
def w249 : Nat := 23644190106976324
def w250 : Nat := 23644191533061444
def w251 : Nat := 18441958926089912302
def w252 : Nat := 71777214277877760
def w253 : Nat := 71777214289019050
def w254 : Nat := 18445336329458810880
def w255 : Nat := 12321755120565660330
def w256 : Nat := 6144129543616877892
def w257 : Nat := 18389322285107380224
def w258 : Nat := 6139344383112336688
def w259 : Nat := 1095499716259741488
def w260 : Nat := 18389322285110722608
def w261 : Nat := 18422818334185269930
def w262 : Nat := 18442520853589524480
def w263 : Nat := 57421775713927116
def w264 : Nat := 1085367441729519600
def w265 : Nat := 14771750688941657340
def w266 : Nat := 1085364194734243068
def w267 : Nat := 6148914618222073156
def w268 : Nat := 18446744073692839680
def w269 : Nat := 14757414019384794588
def w270 : Nat := 61925439783567580
def w271 : Nat := 1431590228
def w272 : Nat := 217070189811019824
def w273 : Nat := 18445899429735890892
def w274 : Nat := 18445899425441120256
def w275 : Nat := 4294770636
def w276 : Nat := 6148633141813706752
def w277 : Nat := 1081144286285725440
def w278 : Nat := 14974465448778661116
def w279 : Nat := 57421771435671756
def w280 : Nat := 18445883091680293104
def w281 : Nat := 13775712468136176
def w282 : Nat := 12658685808848187308
def w283 : Nat := 5787125728676937776
def w284 : Nat := 4294770684
def w285 : Nat := 281457796907004
def w286 : Nat := 6148914686941549908
def w287 : Nat := 17357137812790505696
def w288 : Nat := 12297829383904624638
def w289 : Nat := 17361553176610775200
def w290 : Nat := 14073963587174450
def w291 : Nat := 1084523068338798588
def w292 : Nat := 68962417282187508
def w293 : Nat := 18432388699570110428
def w294 : Nat := 18423099080443690752
def w295 : Nat := 17348130682253144304
def w296 : Nat := 6148914685509894144
def w297 : Nat := 12302333050820930234
def w298 : Nat := 18427322003959250874
def w299 : Nat := 13510798885257216
def w300 : Nat := 281251638476748
def w301 : Nat := 14355223815585792
def w302 : Nat := 17361658025352429564
def w303 : Nat := 18446479147241770764
def w304 : Nat := 18084954973711018682
def w305 : Nat := 18442521059999678256
def w306 : Nat := 6147507019999892752
def w307 : Nat := 4223155443794160
def w308 : Nat := 4294639530
def w309 : Nat := 12297829383904362410
def w310 : Nat := 844631088758832
def w311 : Nat := 70932570320928972
def w312 : Nat := 18374966855136706560
def w313 : Nat := 361783649685033040
def w314 : Nat := 12659601994092114160
def w315 : Nat := 12302603487731753136
def w316 : Nat := 18379190014858756080
def w317 : Nat := 18433233261939392508
def w318 : Nat := 12659613032158067450
def w319 : Nat := 12302614525797706426
def w320 : Nat := 6144129612336354644
def w321 : Nat := 18432388837009063932
def w322 : Nat := 217073488345903920
def w323 : Nat := 1081145317077876720
def w324 : Nat := 14758239890056400124
def w325 : Nat := 14973624116224786380
def w326 : Nat := 3675838002971751216
def w327 : Nat := 15982393049595305420
def w328 : Nat := 869138636011982076
def w329 : Nat := 868346987639799036
def w330 : Nat := 4293984240
def w331 : Nat := 93819265635668
def w332 : Nat := 18442240478376099840
def w333 : Nat := 17307597254805221376
def w334 : Nat := 280581623578416
def w335 : Nat := 4281401136
def w336 : Nat := 18229723349036891340
def w337 : Nat := 14757451540219101180
def w338 : Nat := 3689557434188427504
def w339 : Nat := 3688504170768249600
def w340 : Nat := 57421977594102012
def w341 : Nat := 18080539541171272426
def w342 : Nat := 14349700487641850
def w343 : Nat := 17714329420880539840
def w344 : Nat := 18437173705455828940
def w345 : Nat := 6148627697226764368
def w346 : Nat := 12302421286629079802
def w347 : Nat := 14620137398464752
def w348 : Nat := 18432372292795035888
def w349 : Nat := 12297922986990305228
def w350 : Nat := 12297266423929547432
def w351 : Nat := 18445618178097414144
def w352 : Nat := 18436892299198529500
def w353 : Nat := 4503668347895824
def w354 : Nat := 5787213758326657088
def w355 : Nat := 18446556422293378388
def w356 : Nat := 12297923210328604672
def w357 : Nat := 18085042994770803400
def w358 : Nat := 12297360243195183100
def w359 : Nat := 17361657819193999308
def w360 : Nat := 18085043140799691498
def w361 : Nat := 12297923201738670078
def w362 : Nat := 12302614457078229674
def w363 : Nat := 5787495302022910032
def w364 : Nat := 18080539609890749178
def w365 : Nat := 18084767257870336000
def w366 : Nat := 12659337080509235200
def w367 : Nat := 281397667364846
def w368 : Nat := 18070969460680358650
def w369 : Nat := 5797065451233300560
def w370 : Nat := 5787219341784143188
def w371 : Nat := 17362220992485851136
def w372 : Nat := 17362397610131038370
def w373 : Nat := 5787406842876461020
def w374 : Nat := 18433233055780962252
def w375 : Nat := 18429010054955990784
def w376 : Nat := 12297266286490593928
def w377 : Nat := 18446462525718331374
def w378 : Nat := 18432372086636605632
def w379 : Nat := 4785143324672016
def w380 : Nat := 18441958994809389054
def w381 : Nat := 18445843354642861260
def w382 : Nat := 12297829383904362490
def w383 : Nat := 18445242875265067690
def w384 : Nat := 72041032660807920
def w385 : Nat := 18446744073456844800
def w386 : Nat := 18446744072850558156
def w387 : Nat := 868294004923223244
def w388 : Nat := 18445898553562562304
def w389 : Nat := 18442521678474969024
def w390 : Nat := 18374967941746720764
def w391 : Nat := 18229722472863562752
def w392 : Nat := 18158791861047721212
def w393 : Nat := 14754073788958179312
def w394 : Nat := 18432107379212156928
def w395 : Nat := 18446462594437808126
def w396 : Nat := 12297923133019193326
def w397 : Nat := 1084258154755919628
def w398 : Nat := 18432123923426184972
def w399 : Nat := 3472328090069250048
def w400 : Nat := 4294963440
def w401 : Nat := 3674993578041422640
def w402 : Nat := 67553994426286080
def w403 : Nat := 18446744073456906480
def w404 : Nat := 4042322160
def w405 : Nat := 18446744069414646000
def w406 : Nat := 17361641481138339840
def w407 : Nat := 281470681805040
def w408 : Nat := 17361641481391042800
def w409 : Nat := 17361641477096141040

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

def s1_T : Nat := 17285079119224172512
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[5,6,8,9],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [32,64,256,512]
def s1_QM : List Nat := [1,2,8,16]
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

def s2_T : Nat := 18140776105324379072
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[6,7,8,11,12],[2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [64,128,256,2048,4096]
def s2_QM : List Nat := [4,8,16,32,1024]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 5 5 32 1082401 33554431 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 18163294447063858192
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[4,10,12,13,14],[0,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [16,1024,4096,8192,16384]
def s3_QM : List Nat := [1,32,64,256,512]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 5 5 32 1082401 33554431 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 18374400679646002192
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[3,0,4,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[3,0,4,2],false),(281470681808895,4,[0,1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[4,11,13,14,21,22,25,26,28],[0,3,5,6,9,24])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,2048,8192,16384,2097152,4194304,33554432,67108864,268435456]
def s4_QM : List Nat := [1,8,32,64,512,16777216]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 63 9 6 64 285942833483841 18014398509481983 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_5 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 4 [70112]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 13599952493558414524
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,128]
def s5_QM : List Nat := [1,2,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w6,w1,w2],[w7,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 17289582787572068336
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[4,5,6,8,9,10,13,14],[0,1,2,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,32,64,256,512,1024,8192,16384]
def s6_QM : List Nat := [1,2,4,4096]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 8 4 16 286331153 4294967295 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [2784]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 18307411834196524560
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,9,10,12],[0,5,6,8])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,512,1024,4096]
def s7_QM : List Nat := [1,32,64,256]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8536140394893047414
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,16,32,64]
def s8_QM : List Nat := [1,8,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_1 : List (List Nat) := [[w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w1,w9],[w10,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8391460049216894068
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32,64]
def s9_QM : List Nat := [1,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 4 2 4 85 255 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 2842940644609238900
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],true),(6148914691236517205,4,[2,3,1],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false),(18374966859414961920,3,[0,1,2],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[2]],[2,4,5,6,8,9,10,13],[0,1,3,7,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,16,32,64,256,512,1024,8192]
def s10_QM : List Nat := [1,2,8,128,2048,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 255 8 8 256 72340172838076673 18446744073709551615 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[4,3,2,1,5,6,0,8,9,10,11,12,13,14,15,36],[18,20,17,22,23,19,7,16,38,21,33,24,25,26]]
def s10_d_3 : List (List Nat) := [[w11,w8,w2,w3],[w0,w1,w12,w13],[w14,w1,w2,w3],[w15,w0,w1,w16],[w0,w17,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 5 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w10,w0,w1,w9,w3],[w18,w0,w1,w2,w3],[w19,w0,w1,w9,w3],[w0,w1,w8,w2,w3],[w0,w8,w2,w3],[w20,w0,w1,w21,w3],[w20,w0,w1,w3,w13],[w11,w0,w1,w2,w3],[w11,w1,w2,w3],[w0,w1,w16,w2,w22],[w0,w23,w1,w2,w3],[w19,w24,w0,w1,w2],[w0,w1,w2,w12,w3],[w0,w1,w2,w25,w3],[w0,w1,w16,w13],[w26,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 5) (nx := s10_x_3) (decHints s10_P 24 [10485338019486398006,8777671432]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w15,w0,w1,w2,w3],[w0,w27,w1,w2,w3],[w0,w1,w28,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 5) (nx := s10_x_3) (decHints s10_P 1 [10]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 19 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w1,w29,w2,w3],[w0,w1,w2,w9,w3],[w20,w0,w1,w2,w3],[w0,w1,w2,w21,w3],[w10,w0,w1,w2,w3],[w0,w1,w16,w2,w3],[w0,w1,w2,w3,w13],[w19,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 19) (nx := s10_x_4) (decHints s10_P 170 [4995621391641420049,10597394551368909073,1306044690835977524,3098952701255615745,12914937329037327136,3833747122446934572,2338499613230695857,210297089448149536,39195596670087243,874588593664512691,2378394284831312704,3013800831754284,4]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 8 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 8) (nx := s10_x_5) (decHints s10_P 24 [11698970508442804593,12948607276883321010,9]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 9114861777597660798
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64]
def s11_QM : List Nat := [1,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 3 6 2 4 1365 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s11_d_2 : List (List Nat) := [[w6,w29,w2],[w0,w1,w30],[w31,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 3 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w6,w0,w1,w2],[w0,w1,w29,w2],[w32,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 3) (nx := s11_x_2) (decHints s11_P 4 [8448]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 3 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 3) (nx := s11_x_3) (decHints s11_P 12 [205163978892336]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 3995879741670569844
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,4,5,6,8,9,10],[0,1,3,7,11,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,32,64,256,512,1024]
def s12_QM : List Nat := [1,2,8,128,2048,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 7 6 64 69810262081 4398046511103 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [36832]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 366222103249491216
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[4,8,10,12,16,18,20],[0,2,5,6,9,11,14,17,22,28])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,256,1024,4096,65536,262144,1048576]
def s13_QM : List Nat := [1,4,32,64,512,2048,16384,131072,4194304,268435456]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 7 10 1024 1154048505100108801 (ofL [1152921504606846975,1023]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_6 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [135136]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 8607636129915893620
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,16,32,256,512]
def s14_QM : List Nat := [1,2,8,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 5 4 16 69905 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 8639724766894651366
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s15_B s11_B s11_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,7,8,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,128,256,8192,16384]
def s15_QM : List Nat := [1,8,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 6 3 8 37449 262143 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [53216]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 8608199088459380598
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,4,5,6,8,9,10],[0,3,7,11])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,32,64,256,512,1024]
def s16_QM : List Nat := [1,8,128,2048]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 8 4 16 286331153 4294967295 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2784]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 1536876823719449940
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,4,6,8,10,12],[0,3,5,9,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,16,64,256,1024,4096]
def s17_QM : List Nat := [1,8,32,512,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 6 5 32 34636833 1073741823 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [53216]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 537942059789002612
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (264913582878960,3,[0,1,3],true) := mkSlice (w := 4) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (280375465148160,3,[0,1,2],true) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(264913582878960,3,[0,1,3],true),(2459565876494606882,5,[2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(4222189076152335,3,[0,1,4],false),(281470681808895,7,[0,1,2,3],false),(3689348814741910323,6,[2,3,0,4],false),(280375465148160,3,[0,1,2],true),(6148914691236517205,5,[2,3,1,4],false),(56294136361779,4,[0,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(16557098929935,3,[0,1,3],false),(1229782938247303441,4,[2,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1),(1,3,2)]),(2,[]),(3,[]),(4,[(0,0,3),(3,4,2)]),(1,[]),(5,[(0,0,1),(1,0,1)]),(1,[(0,0,1),(1,0,1)]),(5,[(2,0,1),(1,4,3)]),(6,[]),(5,[]),(1,[(0,0,1)]),(7,[(1,2,3)]),(4,[]),(4,[(3,1,2),(0,4,3)]),(4,[(0,2,3),(1,4,1)]),(4,[(0,2,3),(1,2,3)]),(4,[(0,2,3),(3,1,3)]),(4,[(0,2,3),(1,1,2)]),(8,[]),(4,[(1,2,3),(2,4,1)]),(4,[(2,2,3),(1,4,1)]),(4,[(2,2,3),(3,1,3)]),(1,[(1,0,2)]),(4,[(3,2,3),(1,4,1)]),(9,[]),(10,[]),(4,[(3,2,3),(1,0,3)]),(1,[(1,0,1)]),(4,[(2,2,3)]),(1,[(2,0,1)]),(11,[]),(5,[(0,0,1)]),(4,[(3,2,3)]),(4,[(2,0,3),(3,4,2)]),(9,[(3,1,2)]),(4,[(1,1,2),(0,4,0)]),(5,[(2,0,1)]),(5,[(3,0,1)]),(4,[(0,2,3),(1,1,3)]),(4,[(1,1,3),(0,4,2)]),(5,[(1,0,1)]),(4,[(3,1,3),(3,4,2)]),(4,[(0,2,3),(3,1,2)]),(4,[(0,2,3)]),(4,[(3,1,2)]),(4,[(1,1,2)]),(1,[(2,0,2)]),(4,[(2,2,3),(3,4,0)]),(4,[(0,0,2)]),(4,[(2,0,3)]),(4,[(1,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[2]],[2,4,5,6,8,9,10,13,16,17,18,20,21,22,24,25,26],[0,1,7,11,12,14,15,19,23,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,16,32,64,256,512,1024,8192,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s18_QM : List Nat := [1,2,128,2048,4096,16384,32768,524288,8388608,134217728,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 52 52 8191 17 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,268468228]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,5,10,9,25,32,3,13,2,12,19,37,29,16,11,6],[31,8,30,44,41,1,7,28,60,45,49,56,76,81,67,53],[57,61,63,69,33,54,58,88,89,84,51,52,55,62,21,68],[70,71,46,15,64,65,22,23,72,73,39,131,77,79,100,4],[14,20,59,127,75,74,78,82,85,86,96,163,105,107,50,66],[26,34,36,116,121,117,40,43,134,136,137,138,80,83,87,92],[93,90,98,99,102,103,104,168,108,115,109,113,128,17,18,24],[27,35,38,42,146,148,147,152,153,144,156,157,47,97,48,171],[172,111,112,175,95,118,122,123,91,94]]
def s18_d_3 : List (List Nat) := [[w0,w1,w16,w33],[w34,w16,w13,w35],[w0,w1,w16,w36],[w37,w0,w16,w35],[w38,w0,w1,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 5 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w39,w1,w2,w3,w40],[w39,w1,w2,w3,w41],[w0,w1,w16,w2,w42],[w43,w0,w1,w16,w4],[w34,w16,w2,w3,w35],[w0,w16,w25,w13,w35],[w34,w2,w25,w3,w35],[w0,w1,w16,w2,w44],[w45,w0,w1,w2,w35],[w45,w0,w1,w16,w35],[w45,w0,w1,w13,w35],[w0,w1,w16,w35,w46],[w47,w0,w1,w16,w35],[w48,w0,w1,w16,w49],[w0,w1,w16,w50,w35],[w19,w0,w1,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 5) (nx := s18_x_3) (decHints s18_P 6 [127444732941]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w51,w52,w2,w3,w35],[w48,w53,w2,w3,w35],[w34,w1,w16,w13,w4],[w0,w1,w16,w4,w54],[w0,w1,w55,w16,w4],[w0,w1,w16,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 5) (nx := s18_x_3) (decHints s18_P 4 [212642892]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ s18_d_4_1)
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 s18_l_4_1)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 22 = s18_d_4.length := rfl
def s18_d_5_0 : List (List Nat) := [[w0,w1,w2,w3,w57],[w58,w0,w1,w2,w3,w59],[w39,w1,w16,w21,w3,w4],[w39,w1,w2,w60,w3,w4],[w61,w39,w1,w2,w3,w4],[w39,w1,w16,w2,w3,w4],[w19,w39,w1,w2,w3,w4],[w62,w0,w1,w16,w3,w4],[w0,w1,w16,w63,w4],[w0,w1,w2,w21,w3,w41],[w0,w1,w2,w21,w3,w40],[w0,w1,w2,w3,w40],[w0,w1,w2,w3,w64],[w0,w1,w16,w65,w4],[w0,w1,w2,w3,w66],[w0,w16,w2,w25,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 22) (nx := s18_x_4) (decHints s18_P 54 [3677045928763051,5456968244193964108,984964506425013424,7740336921027242923,7524225250299366195,377356]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w0,w2,w25,w3,w35],[w19,w0,w1,w16,w3,w35],[w0,w1,w2,w3,w35,w67],[w68,w0,w1,w2,w3,w35],[w0,w1,w16,w2,w13,w35],[w0,w1,w16,w13,w35],[w0,w1,w16,w2,w35,w49],[w48,w0,w1,w16,w3,w35],[w19,w0,w1,w2,w13,w35],[w0,w1,w2,w3,w35,w46],[w47,w0,w1,w2,w3,w35],[w19,w0,w1,w2,w3,w69],[w0,w1,w2,w3,w35,w69],[w0,w1,w2,w3,w69],[w70,w0,w1,w2,w3,w35],[w19,w0,w1,w2,w3,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 22) (nx := s18_x_4) (decHints s18_P 54 [3191688138812144699,13099762668080008985,2592340292355142116,10541710447214558381,13165045123404030193,7740348081239766714]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w19,w72,w0,w1,w2,w35],[w19,w0,w1,w2,w35,w49],[w48,w72,w0,w1,w3,w35],[w52,w1,w2,w3,w35,w73],[w51,w0,w2,w3,w35,w73],[w48,w0,w1,w2,w3,w73],[w48,w0,w1,w2,w3,w49],[w0,w1,w74,w2,w3,w35],[w75,w0,w1,w2,w3,w35],[w48,w0,w76,w2,w3,w35],[w0,w1,w2,w50,w3,w35],[w0,w1,w77,w2,w3,w35],[w78,w0,w1,w16,w13,w4],[w34,w1,w16,w2,w3,w4],[w0,w1,w16,w25,w13,w4],[w34,w1,w2,w25,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 22) (nx := s18_x_4) (decHints s18_P 33 [15335404455413300443,17927183849914364588,6659616403932756545,12338763]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w0,w1,w28,w16,w3,w4],[w0,w1,w16,w2,w59],[w45,w0,w1,w2,w4],[w15,w0,w1,w16,w4],[w45,w0,w1,w16,w4],[w45,w0,w1,w13,w4],[w79,w0,w1,w2,w3,w59],[w0,w1,w28,w2,w3,w41],[w0,w1,w28,w2,w3,w69],[w19,w0,w1,w80,w2,w4],[w81,w0,w1,w2,w3,w59],[w0,w1,w2,w3,w41,w69],[w82,w0,w1,w2,w3],[w19,w0,w1,w2,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 22) (nx := s18_x_4) (decHints s18_P 62 [9358586063955870899,13143428181396609798,7986324031528620260,12899101413750208198,12914832128872313718,16112444214]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := ((s18_d_5_0 ++ s18_d_5_1) ++ (s18_d_5_2 ++ s18_d_5_3))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append s18_l_5_0 s18_l_5_1) (LevelN_append s18_l_5_2 s18_l_5_3))
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 62 = s18_d_5.length := rfl
def s18_d_6_0 : List (List Nat) := [[w0,w1,w2,w83,w3,w4],[w84,w0,w1,w2,w3,w4],[w0,w1,w2,w85,w3,w4],[w0,w1,w86,w2,w3,w4],[w58,w0,w1,w16,w2,w3,w4],[w58,w72,w0,w1,w2,w3,w4],[w39,w1,w2,w21,w3,w4],[w39,w1,w2,w3,w4],[w10,w0,w2,w21,w3,w4],[w0,w1,w16,w2,w21,w3,w4],[w0,w1,w16,w2,w22,w4],[w19,w0,w1,w2,w21,w3,w4],[w19,w0,w1,w2,w22,w4],[w0,w1,w87,w2,w3,w22,w4],[w0,w1,w87,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 62) (nx := s18_x_5) (decHints s18_P 269 [14684866386279877017,32680969869748624,12987135009497891991,13220458354428035506,10668893934760597431,411430664160973977,13186673592819003545,16407241416988965699,3708822009246144914,6562672899205858847,775148005313561057,13356436113292574749,16193824733329447829,77372706380542451,5899728172173263393,6220968773648585019,277869076672351029,1155098307519127293,3684519549754979105,219281310725929739,12912667115229492016,2669283163899181891,626549243064056258]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w0,w1,w2,w3,w63,w4],[w61,w0,w1,w2,w21,w3,w4],[w61,w0,w1,w2,w3,w4],[w88,w0,w1,w2,w3,w4],[w89,w0,w1,w2,w3,w4],[w0,w1,w2,w65,w3,w4],[w0,w90,w1,w2,w3,w4],[w10,w0,w1,w16,w3,w4],[w19,w24,w0,w1,w2,w4],[w0,w1,w16,w2,w3,w35],[w0,w1,w2,w3,w13,w35],[w19,w0,w1,w2,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 62) (nx := s18_x_5) (decHints s18_P 299 [699188877378309019,31537421098352795,5260212820656346407,3612462062245032596,8866311354419736581,4920104747425537547,15219804118474513299,12989422771971257145,8435049650620958083,11212591060692322645,1946313839497535968,9370595701414101106,9520473240374029093,2532471625100605304,2891619657120747320,2454914137536758501,846040112901641814,15259639450032125195,68038641538376996,14906105378513476252,17436266022731448568,3142151009923091355,11241813490645589291,11146674127182606383,11176905965658908945,11686771706905436410,14466038850527932602,180307283410625]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w0,w1,w2,w3,w35,w73],[w48,w0,w1,w2,w3,w35],[w78,w0,w1,w16,w2,w3,w4],[w0,w1,w16,w2,w25,w3,w4],[w0,w1,w2,w25,w3,w4],[w19,w0,w1,w16,w3,w4],[w0,w1,w16,w2,w13,w4],[w0,w1,w16,w13,w4],[w15,w0,w1,w2,w3,w4],[w19,w0,w1,w2,w13,w4],[w19,w91,w0,w1,w2,w3,w4],[w19,w0,w1,w28,w2,w3,w4],[w0,w1,w28,w2,w3,w4],[w19,w0,w1,w2,w3,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 62) (nx := s18_x_5) (decHints s18_P 300 [15100951300047482074,12339829988223789596,17370335368135486922,11902891880425467875,13857506780955650685,14618958236117957293,5760371900549364397,6282298432976081842,12987050607821667152,6148777802310452547,1114879325739753650,140511756469738291,12734916628593795891,9237654512650093755,13527488636118930160,13478067228154509387,9563164336053795627,15182964956489166923,3103537799172895934,13380792635842906494,16839803938732570400,12804493174158587488,17850372128375833378,15140874289000173506,5294837998048817203,5918258446904527689,15263477441863224066,3435027381955393395,3675491684728305340,3711866734546197275,27]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_3 : List (List Nat) := [[w0,w1,w2,w3,w41],[w19,w72,w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_3 : LevelN true s18_T 6 s18_d_6_3 := levelStep_fast (nl := 62) (nx := s18_x_5) (decHints s18_P 59 [12385737595209624427,7758388218808711862,7275202819659426668,7039972809135844140,12804607970498426959,3318923161945436289,247463999]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := ((s18_d_6_0 ++ s18_d_6_1) ++ (s18_d_6_2 ++ s18_d_6_3))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append (LevelN_append s18_l_6_0 s18_l_6_1) (LevelN_append s18_l_6_2 s18_l_6_3))
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 43 = s18_d_6.length := rfl
def s18_d_7_0 : List (List Nat) := [[w92,w0,w1,w2,w3,w4],[w58,w0,w1,w2,w3,w4],[w0,w1,w2,w21,w3,w4],[w10,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_0 : LevelN true s18_T 7 s18_d_7_0 := levelStep_fast (nl := 43) (nx := s18_x_6) (decHints s18_P 191 [6598974270601250228,13231311115291021147,6583771479993458613,12997102000490289124,11152519859011658053,10601253157790899035,14691144705159492443,2513907937273299760,1243399198789935390,15790424303484354881,11682064479938857698,10109802774441163264,15743032919942890480,3292713249523476439,9364775340425533470,2503458107273702266,11886836292416056754,192134199033530]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_1 : List (List Nat) := [[w0,w1,w2,w3,w35],[w0,w1,w16,w2,w3,w4],[w0,w1,w2,w3,w13,w4],[w19,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_1 : LevelN true s18_T 7 s18_d_7_1 := levelStep_fast (nl := 43) (nx := s18_x_6) (decHints s18_P 238 [1088877025115116002,12255123685104398577,6594742355465927503,9436088245222032443,13309184405714220603,14226170087433368147,5970417794863665654,14450797012724326902,3353907086828200382,17792752423244992359,476198260967377792,12700251471615847600,43676986130517173,7062699926036887990,18170787618869130031,1084456981177028854,1959822313449823232,13905997631403011020,13674189916524999359,2357022891615133877,17417420856450662088,12733771685634710338,8892272868344248247,828864369682134963,12750167428447648211,2298233066952855067,516543]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7 : List (List Nat) := (s18_d_7_0 ++ s18_d_7_1)
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := (LevelN_append s18_l_7_0 s18_l_7_1)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 8 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 8) (nx := s18_x_7) (decHints s18_P 36 [4955326586997776706,8944942832624486215,4355257666540538994,1511]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 2238323168904224528
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,256,512,4096]
def s19_QM : List Nat := [1,32,64,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 4 5 32 33825 1048575 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 1517736233240892688
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,8,10],[0,2,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [16,256,1024]
def s20_QM : List Nat := [1,4,32,64,512,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 63 3 6 64 4161 262143 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 6292750599097440084
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,4,8,9],[0,1,3,5])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,16,256,512]
def s21_QM : List Nat := [1,2,8,32]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 1521958357892535568
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,4,[2,0,3,4],false) := mkSlice (w := 2) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,4,[2,0,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(868082074056920076,3,[0,3,4],false),(23925738098196565,3,[1,2,4],false)]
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
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,8,10,12,16,17,18,20],[0,1,2,5,6,9,11,14,21,22,25])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,256,1024,4096,65536,131072,262144,1048576]
def s22_QM : List Nat := [1,2,4,32,64,512,2048,16384,2097152,4194304,33554432]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 2047 8 11 2048 (ofL [36046397799139329,131136]) (ofL [1152921504606846975,268435455]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[2,0,1,3]]
def s22_d_5 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 8 [13721670177]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 6077421889676334850
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,7,[2,0,3,4],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,7,[2,0,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,8,9,14,16,17,22,26,28],[0,3,5,6,24,25,27,29])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,256,512,16384,65536,131072,4194304,67108864,268435456]
def s23_QM : List Nat := [1,8,32,64,16777216,33554432,134217728,536870912]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [114656]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 18068717411758045888
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [64,128,2048,4096]
def s24_QM : List Nat := [4,8,16,32,256]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 31 4 5 32 33825 1048575 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 3636506358913136452
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,24,28),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[2,8,13,14,16,21,22,25,28],[0,3,5,15,24,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,256,8192,16384,65536,2097152,4194304,33554432,268435456]
def s25_QM : List Nat := [1,8,32,32768,16777216,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 9 6 64 285942833483841 18014398509481983 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [126944]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 1393603801387569990
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (56294136361779,3,[2,0,3],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
def s26_Z : List SliceD := [(4222189076152335,4,[0,1,4],false),(5787213827046133840,4,[1,3,4],false),(56294136361779,3,[2,0,3],false),(18446462603027742720,4,[2,3,1,0],true),(3689348814741910323,4,[2,0,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[(3,0,2),(1,3,1)]),(2,[]),(0,[(1,1,2)]),(1,[(1,0,2)]),(3,[]),(4,[]),(1,[(3,0,2)]),(1,[]),(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,6,8,9,12,16,17,18,20,24,28],[0,3,4,5,10,13,14,19,21,26])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,64,256,512,4096,65536,131072,262144,1048576,16777216,268435456]
def s26_QM : List Nat := [1,8,16,32,1024,8192,16384,524288,2097152,67108864]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 10 10 1023 12 10 1024 (ofL [1127000493261825,1127000493261825]) (ofL [1152921504606846975,1152921504606846975]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[8,6,2,9,5,7,1,0,3,4,10,11]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 6 [2254439]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 1 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w3,w35],[w94,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 1) (nx := s26_x_4) (decHints s26_P 25 [1451606316775934360,73523145330]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 2 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 2) (nx := s26_x_5) (decHints s26_P 26 [1369375830683160577,4482735342530859795]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 8748882743727376
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(1229782938247303441,4,[3,4,2],false),(14355442858917939,3,[0,2,4],false),(93823560602965,3,[1,2,3],false),(23925738098196565,3,[1,2,4],false)]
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
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(3,0,2),(1,3,1)]),(0,[(3,1,2),(1,3,0)]),(0,[(3,0,2)]),(3,[]),(0,[(3,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,8,10,12,16,17,18,19,20],[0,1,2,3,5,6,9,11,13,14,21,22,23,24,25,26,27,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,256,1024,4096,65536,131072,262144,524288,1048576]
def s27_QM : List Nat := [1,2,4,8,32,64,512,2048,8192,16384,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 10 10 524287 9 19 524288 (ofL [144115462954287105,18014432869285888,4294975488]) (ofL [1152921504606846975,1152921504606846975,2251799813685247]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,8,10,11,3,13,20,75,12,17,19,24,76,18],[22,23,36,109,14,15,16,21,25,62,124,33,81,26,27,29],[30,31,37,40,45,65,104,113,119,120,140,28,32,35,39,48],[52,53,54,55,56,60,61,66,67,68,69,70,71,72,73,78],[80,82,83,96,99,100,101,102,110,111,112,121,123,128,129,132],[135,171,4,34,41,42,43,44,46,47,50,51,57,58,59,63],[64,74,84,85,86,87,89,90,91,92,93,94,97,98,103,105],[106,107,108,116,117,122,125,131,133,134,136,137,141,142,143,144],[145,153,6,7,9,38,49,77,79,88,95,114,115,118,126,127],[130,138,139,149,156,157,158,161,163,165,172,173,182,183,188,201],[5,146,147,148,150,151,152,154,155,159,160,162,164,166,167,168],[169,170,174,175,176,177,178,179,180,181,184,185,186,187,189,190],[191,192,193,194,195,196,197,198,199,200,202,203,204]]
def s27_d_2 : List (List Nat) := [[w95,w96,w13],[w0,w97,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 2 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w98,w2,w3,w4],[w19,w95,w13,w4],[w98,w3,w13,w4],[w99,w95,w13,w4],[w95,w2,w3,w41],[w95,w2,w3,w96],[w19,w95,w3,w41],[w19,w95,w3,w96],[w95,w2,w100,w4],[w101,w2,w3,w4],[w0,w102,w96,w13],[w0,w2,w3,w97],[w19,w0,w3,w97],[w1,w103,w13,w104],[w0,w105,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 2) (nx := s27_x_2) (decHints s27_P 5 [5591524]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 15 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w106,w2,w9,w3,w4],[w29,w9,w3,w13,w4],[w19,w29,w9,w3,w4],[w29,w2,w3,w4,w107],[w108,w29,w2,w3,w4],[w29,w2,w109,w3,w4],[w29,w2,w3,w4,w110],[w106,w111,w2,w3,w4],[w111,w29,w2,w13,w4],[w106,w2,w3,w4,w112],[w29,w2,w3,w112,w104],[w29,w2,w3,w112,w113],[w106,w23,w2,w3,w4],[w26,w29,w2,w3,w4],[w114,w0,w2,w3,w4],[w27,w29,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 16 [1666050481908162576,96]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w0,w29,w2,w3,w41],[w115,w0,w2,w3,w4],[w116,w29,w2,w3,w4],[w0,w29,w2,w100,w4],[w117,w29,w2,w3,w4],[w0,w118,w2,w3,w4],[w7,w26,w2,w3,w4],[w7,w0,w2,w3,w41],[w0,w119,w2,w3,w4],[w7,w0,w2,w100,w4],[w26,w1,w2,w3,w4],[w120,w0,w2,w3,w4],[w121,w0,w2,w3,w4],[w0,w1,w2,w122,w4],[w20,w23,w2,w3,w4],[w123,w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 2 [7665007]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_2 : List (List Nat) := [[w0,w1,w2,w3,w124],[w125,w0,w2,w3,w4],[w0,w1,w2,w126,w4],[w20,w111,w1,w13,w4],[w127,w0,w2,w3,w4],[w0,w1,w2,w3,w128],[w129,w0,w2,w3,w4],[w0,w1,w2,w130,w4],[w95,w2,w3,w13,w4],[w95,w3,w13,w4],[w19,w95,w2,w3,w4],[w19,w95,w3,w4],[w95,w131,w2,w3,w4],[w95,w2,w3,w4,w104],[w132,w95,w2,w3,w4],[w133,w95,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_2 : LevelN true s27_T 4 s27_d_4_2 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 23 [11200823522028160847,7622573666948523]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_3 : List (List Nat) := [[w95,w2,w3,w4,w113],[w99,w95,w2,w3,w4],[w26,w102,w2,w3,w4],[w134,w0,w2,w3,w4],[w19,w0,w102,w13,w4],[w26,w102,w3,w13,w4],[w134,w0,w3,w13,w4],[w99,w0,w102,w13,w4],[w0,w102,w2,w3,w41],[w0,w102,w2,w3,w96],[w19,w0,w102,w3,w41],[w19,w0,w102,w3,w96],[w135,w0,w2,w3,w4],[w0,w102,w2,w100,w4],[w136,w102,w2,w3,w4],[w0,w137,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_3 : LevelN true s27_T 4 s27_d_4_3 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 19 [13315925407516951623,29804042324875]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_4 : List (List Nat) := [[w138,w1,w2,w3,w4],[w15,w0,w2,w3,w4],[w51,w0,w2,w3,w4],[w139,w1,w2,w3,w4],[w0,w1,w2,w3,w64],[w0,w1,w2,w140,w4],[w10,w0,w90,w3,w4],[w10,w0,w141,w3,w4],[w10,w0,w142,w3,w4],[w10,w139,w2,w3,w4],[w10,w0,w2,w3,w64],[w10,w0,w2,w3,w143],[w10,w0,w2,w140,w4],[w10,w0,w2,w144,w4],[w10,w145,w2,w3,w4],[w10,w26,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_4 : LevelN true s27_T 4 s27_d_4_4 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 0 []) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_5 : List (List Nat) := [[w10,w0,w2,w3,w41],[w10,w0,w2,w3,w96],[w10,w0,w2,w100,w4],[w10,w0,w2,w146,w4],[w10,w136,w2,w3,w4],[w0,w2,w3,w147,w4],[w148,w0,w2,w3,w4],[w10,w2,w3,w103,w4],[w10,w0,w3,w149,w4],[w150,w10,w0,w3,w4],[w10,w0,w151,w3,w4],[w152,w10,w0,w3,w4],[w15,w0,w65,w3,w4],[w0,w1,w2,w3,w66],[w0,w90,w1,w13,w4],[w88,w0,w90,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_5 : LevelN true s27_T 4 s27_d_4_5 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 0 []) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_6 : List (List Nat) := [[w0,w90,w1,w3,w66],[w153,w0,w90,w1,w3],[w0,w1,w2,w154,w4],[w0,w1,w2,w3,w41],[w45,w0,w1,w2,w4],[w15,w155,w2,w3,w4],[w26,w156,w2,w3,w4],[w15,w26,w2,w3,w4],[w157,w26,w2,w3,w4],[w114,w26,w2,w3,w4],[w26,w1,w2,w158,w4],[w99,w26,w1,w2,w4],[w0,w159,w2,w3,w4],[w0,w1,w2,w96,w13],[w0,w1,w158,w13,w104],[w1,w2,w103,w13,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_6 : LevelN true s27_T 4 s27_d_4_6 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 6 [28742216582]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_7 : List (List Nat) := [[w0,w2,w105,w13,w4],[w150,w0,w1,w13,w4],[w0,w1,w2,w100,w4],[w160,w99,w0,w1,w2],[w161,w1,w2,w3,w4],[w37,w0,w2,w3,w4],[w72,w0,w1,w2,w96],[w162,w0,w1,w2,w3],[w163,w2,w3,w4,w104],[w0,w164,w2,w3,w4],[w0,w1,w2,w146,w104],[w1,w2,w3,w103,w104],[w0,w2,w3,w105,w104],[w150,w0,w1,w3,w104],[w165,w166,w0,w1,w2],[w133,w0,w1,w2,w146]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_7 : LevelN true s27_T 4 s27_d_4_7 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 3 [2845483]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_8 : List (List Nat) := [[w167,w0,w2,w3,w4],[w167,w0,w3,w149,w4],[w148,w150,w0,w3,w4],[w0,w168,w2,w3,w4],[w169,w1,w2,w3,w4],[w170,w0,w2,w3,w4],[w171,w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_8 : LevelN true s27_T 4 s27_d_4_8 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 0 []) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_4 : List (List Nat) := (((s27_d_4_0 ++ s27_d_4_1) ++ (s27_d_4_2 ++ s27_d_4_3)) ++ ((s27_d_4_4 ++ s27_d_4_5) ++ (s27_d_4_6 ++ (s27_d_4_7 ++ s27_d_4_8))))
set_option maxRecDepth 16384 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append (LevelN_append (LevelN_append s27_l_4_0 s27_l_4_1) (LevelN_append s27_l_4_2 s27_l_4_3)) (LevelN_append (LevelN_append s27_l_4_4 s27_l_4_5) (LevelN_append s27_l_4_6 (LevelN_append s27_l_4_7 s27_l_4_8))))
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 135 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w29,w2,w9,w3,w4],[w111,w29,w2,w3,w4],[w29,w2,w3,w4,w112],[w106,w0,w2,w3,w4],[w0,w29,w2,w3,w13,w4],[w19,w0,w29,w2,w3,w4],[w0,w29,w2,w3,w4,w104],[w132,w0,w29,w2,w3,w4],[w0,w29,w2,w3,w4,w113],[w0,w172,w2,w3,w4],[w7,w0,w2,w3,w13,w4],[w19,w7,w0,w2,w3,w4],[w7,w0,w2,w3,w4,w104],[w132,w7,w0,w2,w3,w4],[w7,w0,w2,w3,w4,w113],[w20,w1,w2,w9,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 100 [1234730668376735744,793120618516056503,8251122398922885888,18014789352631474,12875904242016066315,513137164576500749,6632880101048454460,17298902437490332640,4271489]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w10,w0,w2,w9,w3,w4],[w18,w0,w2,w9,w3,w4],[w18,w0,w2,w3,w4],[w0,w1,w9,w3,w13,w4],[w19,w0,w1,w9,w3,w4],[w0,w1,w2,w3,w173,w4],[w174,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w107],[w108,w0,w1,w2,w3,w4],[w106,w20,w0,w2,w3,w4],[w0,w1,w2,w3,w175,w4],[w176,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w177],[w178,w0,w1,w2,w3,w4],[w20,w111,w1,w2,w3,w4],[w20,w1,w2,w3,w4,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 41 [13869708202514187268,630674457239023735,801362153387788212,9600506229627935]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w10,w20,w0,w2,w3,w4],[w20,w0,w1,w3,w13,w4],[w19,w20,w0,w1,w3,w4],[w1,w2,w3,w179,w4,w112],[w10,w0,w2,w3,w179,w4],[w0,w1,w2,w179,w13,w4],[w0,w1,w2,w3,w4,w180],[w0,w1,w2,w109,w3,w4],[w181,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w110],[w10,w111,w0,w2,w3,w4],[w111,w0,w1,w2,w13,w4],[w10,w0,w2,w3,w4,w112],[w0,w1,w2,w3,w112,w104],[w0,w1,w2,w3,w112,w113],[w0,w1,w2,w182,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 39 [12709476044902599680,13480085059103889338,14629973147668646657,1292312321]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w183,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w184,w4],[w10,w185,w0,w2,w3,w4],[w185,w0,w1,w2,w3,w104],[w185,w0,w1,w2,w3,w113],[w95,w2,w3,w4],[w10,w0,w2,w3,w4],[w0,w102,w2,w3,w13,w4],[w0,w102,w3,w13,w4],[w19,w0,w102,w2,w3,w4],[w19,w0,w102,w3,w4],[w0,w102,w131,w2,w3,w4],[w0,w102,w2,w3,w4,w104],[w132,w0,w102,w2,w3,w4],[w133,w0,w102,w2,w3,w4],[w0,w102,w2,w3,w4,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 72 [18383440656311786319,1367362383326829826,15056080974505911025,17732379287156079578,12402545111789015362,16055872608748297677,1120689587909395711,3400481743085572336,8945]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w99,w0,w102,w2,w3,w4],[w10,w0,w2,w21,w3,w4],[w0,w1,w2,w3,w63,w4],[w61,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w73],[w186,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w187,w4],[w88,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w188],[w48,w0,w1,w2,w3,w4],[w10,w0,w2,w3,w22,w4],[w10,w24,w0,w2,w3,w4],[w10,w0,w2,w3,w4,w35],[w10,w94,w0,w2,w3,w4],[w10,w0,w23,w2,w3,w4],[w0,w23,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 32 [5693598188511609647,1233228988097296668,12707857373331607801,35845]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w106,w10,w0,w2,w3,w4],[w89,w10,w0,w2,w3,w4],[w10,w0,w2,w3,w187,w4],[w88,w10,w0,w2,w3,w4],[w10,w0,w189,w2,w3,w4],[w190,w10,w0,w2,w3,w4],[w10,w0,w2,w3,w4,w188],[w48,w10,w0,w2,w3,w4],[w10,w0,w191,w2,w3,w4],[w10,w0,w16,w2,w3,w4],[w10,w0,w2,w3,w13,w4],[w19,w10,w0,w2,w3,w4],[w72,w10,w0,w2,w3,w4],[w10,w0,w131,w2,w3,w4],[w10,w0,w2,w3,w4,w104],[w132,w10,w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 28 [8282525366158820784,18027789400495036463,2103113935086489828,16698345459645]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w133,w10,w0,w2,w3,w4],[w10,w0,w2,w158,w3,w4],[w10,w0,w2,w3,w4,w113],[w165,w10,w0,w2,w3,w4],[w99,w10,w0,w2,w3,w4],[w0,w2,w3,w22,w4,w35],[w0,w1,w2,w22,w13,w4],[w0,w1,w2,w3,w4,w49],[w0,w1,w2,w65,w3,w4],[w0,w1,w65,w3,w4],[w0,w90,w1,w2,w3,w4],[w0,w90,w1,w3,w4],[w0,w1,w2,w3,w4,w192],[w24,w0,w1,w2,w13,w4],[w0,w1,w2,w3,w35,w104],[w133,w0,w1,w2,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 42 [1438917625618100239,79674602456818672,1311655851078007041,4547444023911761167,3155256309]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w0,w1,w141,w2,w3,w4],[w193,w0,w1,w2,w3,w4],[w194,w0,w1,w2,w3,w4],[w0,w1,w2,w195,w3,w4],[w0,w142,w1,w2,w3,w4],[w0,w1,w2,w3,w93,w4],[w94,w0,w1,w2,w3,w104],[w19,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w196],[w0,w1,w16,w2,w13,w4],[w155,w1,w2,w3,w13,w4],[w26,w0,w1,w2,w3,w4],[w26,w1,w2,w3,w13,w4],[w26,w1,w2,w3,w4],[w0,w156,w2,w3,w13,w4],[w15,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 41 [17300365778637423040,1082688897758572640,14920217689554889486,17888213035263133180,75462930579]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_8 : List (List Nat) := [[w15,w0,w2,w3,w13,w4],[w15,w0,w2,w3,w4],[w19,w0,w1,w2,w13,w4],[w0,w1,w3,w13,w4,w104],[w132,w0,w1,w3,w13,w4],[w0,w1,w2,w158,w13,w4],[w99,w0,w1,w2,w13,w4],[w0,w1,w2,w3,w4,w197],[w160,w0,w1,w2,w3,w4],[w0,w27,w1,w2,w3,w4],[w0,w1,w28,w2,w3,w4],[w0,w1,w2,w3,w13,w4],[w19,w0,w1,w2,w3,w41],[w0,w1,w2,w3,w4,w41],[w0,w1,w2,w3,w41],[w198,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_8 : LevelN true s27_T 5 s27_d_5_8 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 48 [13902659491847868161,17302567999206440961,10664452179305427331,18425456443563655084,3237288793484680115,9619589025036]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_9 : List (List Nat) := [[w19,w0,w1,w2,w3,w96],[w0,w1,w2,w3,w96],[w19,w72,w0,w1,w2,w4],[w19,w0,w1,w3,w4,w104],[w132,w19,w0,w1,w3,w4],[w0,w80,w2,w3,w4],[w0,w1,w2,w3,w4,w59],[w99,w72,w0,w1,w2,w4],[w0,w1,w2,w199,w3,w4],[w132,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w200,w4],[w0,w1,w131,w2,w3,w104],[w201,w0,w1,w2,w3,w4],[w0,w202,w2,w3,w4,w104],[w51,w0,w1,w2,w3,w4],[w51,w0,w2,w3,w4,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_9 : LevelN true s27_T 5 s27_d_5_9 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 31 [2509347028886981596,1234584230128918492,6862363364416356371,949]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_10 : List (List Nat) := [[w51,w0,w2,w3,w4],[w132,w0,w1,w2,w3,w104],[w0,w1,w2,w158,w3,w104],[w165,w0,w1,w2,w3,w104],[w166,w0,w1,w2,w3,w4],[w0,w116,w1,w2,w3,w4],[w0,w1,w76,w2,w3,w4],[w132,w0,w1,w2,w100,w4],[w0,w1,w2,w3,w100,w4],[w0,w1,w2,w100,w4],[w132,w0,w1,w2,w146,w4],[w0,w1,w2,w146,w4],[w0,w1,w2,w3,w4,w104],[w132,w133,w0,w1,w2,w3],[w136,w1,w2,w3,w4],[w0,w1,w203,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_10 : LevelN true s27_T 5 s27_d_5_10 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 38 [4599283810465729599,17580011425092096510,18428218475086659853,5711111755228320577,17442197286483344128,3]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_11 : List (List Nat) := [[w0,w203,w2,w3,w4],[w0,w1,w2,w3,w204,w4],[w165,w133,w0,w1,w2,w3],[w1,w2,w3,w103,w4],[w0,w2,w3,w105,w4],[w0,w1,w2,w3,w149,w4],[w0,w1,w3,w149,w4],[w150,w0,w1,w2,w3,w4],[w150,w0,w1,w3,w4],[w117,w0,w1,w2,w3,w4],[w205,w0,w1,w2,w3,w4],[w0,w1,w151,w2,w3,w4],[w152,w0,w1,w2,w3,w4],[w0,w1,w2,w206,w3,w4],[w0,w1,w207,w2,w3,w4],[w0,w1,w2,w3,w4,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_11 : LevelN true s27_T 5 s27_d_5_11 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 61 [17366426763211702306,17874524841879605971,1234309962377663203,1295082938233194335,1307485425232516383,2661821924966535004,2333298433]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_12 : List (List Nat) := [[w0,w1,w208,w2,w3,w4],[w0,w1,w2,w209,w3,w4],[w0,w1,w210,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_12 : LevelN true s27_T 5 s27_d_5_12 := levelStep_fast (nl := 135) (nx := s27_x_4) (decHints s27_P 3 [16467184]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_5 : List (List Nat) := (((s27_d_5_0 ++ (s27_d_5_1 ++ s27_d_5_2)) ++ (s27_d_5_3 ++ (s27_d_5_4 ++ s27_d_5_5))) ++ ((s27_d_5_6 ++ (s27_d_5_7 ++ s27_d_5_8)) ++ ((s27_d_5_9 ++ s27_d_5_10) ++ (s27_d_5_11 ++ s27_d_5_12))))
set_option maxRecDepth 16384 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 (LevelN_append s27_l_5_1 s27_l_5_2)) (LevelN_append s27_l_5_3 (LevelN_append s27_l_5_4 s27_l_5_5))) (LevelN_append (LevelN_append s27_l_5_6 (LevelN_append s27_l_5_7 s27_l_5_8)) (LevelN_append (LevelN_append s27_l_5_9 s27_l_5_10) (LevelN_append s27_l_5_11 s27_l_5_12))))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 195 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w0,w29,w2,w3,w4],[w7,w0,w2,w3,w4],[w0,w1,w2,w9,w3,w4],[w20,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w179,w4],[w111,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w112],[w185,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 195) (nx := s27_x_5) (decHints s27_P 212 [530872802633335520,12835465312169735006,13263153542184436276,4612269520448762396,4340910118163821280,1285427096982388749,8083167542564221122,2583464341491355648,17296390530049880064,1158234494075608993,14068716499881623708,16146025691194865606,1166168485644685074,6701357382619910146,11282062427014959469,2489679187911123424,2306428847749479692,2535265108862378720,3364960422326316545]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w0,w102,w2,w3,w4],[w0,w1,w2,w21,w3,w4],[w10,w0,w1,w2,w3,w4],[w10,w0,w2,w3,w4],[w0,w1,w2,w3,w22,w4],[w24,w0,w1,w2,w3,w4],[w0,w1,w2,w3,w4,w35],[w94,w0,w1,w2,w3,w4],[w0,w1,w16,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 195) (nx := s27_x_5) (decHints s27_P 219 [16164245963563790816,72006938619915289,16168750804719694095,2039914096214642838,1153081896625717490,16151895497640101135,10588106693180129428,559285486870373104,5693674935063228190,2234559625733046527,1129567673035595530,18141413822056866041,15057986837001092931,1013046102094705888,2071937379864747791,1231154364253543938,9330391258495039,3408664012371559152,17302807916132229369,12811633866698919843,17381065191579598351,2233821299407327813,10444146672025998114,2035382209595126257,17]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w0,w1,w2,w3,w13,w4],[w19,w0,w1,w2,w3,w4],[w72,w0,w1,w2,w3,w4],[w0,w1,w131,w2,w3,w4],[w0,w1,w2,w3,w4,w104],[w132,w0,w1,w2,w3,w4],[w133,w0,w1,w2,w3,w4],[w0,w1,w2,w158,w3,w4],[w0,w1,w2,w3,w4,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 195) (nx := s27_x_5) (decHints s27_P 306 [2235718492746991771,13930194672525798404,17577792273172602074,14120860048071525296,14059997180506218433,173095355960734975,13911650614825699183,5744053731938436607,2259905051939227382,10808570596429782300,8003178094609278449,2265047933962420510,1828213079596413234,571994674049500657,2413680219744369952,15624600855995871777,18359979477233044491,9171563327862075425,2246838430427211765,17389789073540850214,17319440085245815,13257048168948889983,7061221030431620223,2662822621773607279,9160886958386260831,153561130889904687,1107358990692609824,17447630098745218034,1301558129059697206,17370401668236076017,5699462659790401880,5409141053354630931,3529009033869237547,6123646074097502015,4822600300164687]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w165,w0,w1,w2,w3,w4],[w99,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 195) (nx := s27_x_5) (decHints s27_P 52 [16785435815803093296,8000355227486581009,2319229563852427539,4476881972120985759,2387406930584860207]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := ((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ s27_d_6_3))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 s27_l_6_3))
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 28 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 28) (nx := s27_x_6) (decHints s27_P 44 [12324575853048497152,916484399729150896,15258984644004458587,3279166719025071296,31867]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def stop_T : Nat := 15481622021756276
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294901760,4,[1,3,0,2],true) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,6,[5,0,2,1,3],true) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14355442858917939,5,[0,5,2,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (67555025218437360,4,[5,0,4,1],true) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689292520605548544,4,[0,5,2,3],true) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (858993459,7,[0,3,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446744069414584320,7,[3,0,1,2,4],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,3,2,4,1],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1229782938247303441,7,[5,3,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1431655765,5,[2,4,1,3],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214277877760,6,[0,1,2,4],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (23925738098196565,6,[2,4,5,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,5,3,2],true) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56294136361779,4,[0,5,3,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,0,4,1,3],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (93823560602965,4,[5,3,1,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085102592571150095,6,[0,5,3,1,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (217020518514230019,4,[0,5,3,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,0,5,2,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (281470681808895,6,[0,5,3,1,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,3,0],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (16557098929935,4,[0,5,3,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,5,2,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3472328296227680304,4,[0,5,4,3],true) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4042322160,4,[1,3,0,4],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (71776119077928960,4,[5,0,2,1],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (12297735558912431445,7,[3,0,5,1,2],false) := mkEqSlice (src := 0) (dst := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (6148914689804861440,6,[3,1,2,4],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14106333703424951235,8,[0,5,3,1,4],false) := mkEqSlice (src := 1) (dst := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (65535,4,[0,1,3,2],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (281470681743360,4,[3,0,1,2],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (361700864190383365,4,[5,3,1,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,0,1,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (14757226376558555955,8,[0,5,3,1,2],false) := mkEqSlice (src := 1) (dst := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (264913582878960,4,[1,5,3,0],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,5,3,4],true) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (14714328930390887475,8,[1,0,5,2,4],false) := mkEqSlice (src := 1) (dst := 3) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
def stop_Z : List SliceD := [(4294901760,4,[1,3,0,2],true),(18446462603027742720,6,[5,0,2,1,3],true),(14355442858917939,5,[0,5,2,4],false),(67555025218437360,4,[5,0,4,1],true),(3689292520605548544,4,[0,5,2,3],true),(858993459,7,[0,3,2,4],false),(18446744069414584320,7,[3,0,1,2,4],false),(16711935,7,[0,1,2,4],false),(6148914691236517205,9,[5,3,2,4,1],false),(1229782938247303441,7,[5,3,2,4],false),(1431655765,5,[2,4,1,3],false),(71777214277877760,6,[0,1,2,4],false),(23925738098196565,6,[2,4,5,1],false),(4222189076152335,3,[0,1,4],false),(1095216660735,3,[0,1,2],false),(6148820867675914240,4,[1,5,3,2],true),(56294136361779,4,[0,5,3,2],false),(17361641481138401520,6,[5,0,4,1,3],true),(93823560602965,4,[5,3,1,2],false),(1085102592571150095,6,[0,5,3,1,4],false),(217020518514230019,4,[0,5,3,4],false),(3689348814741910323,8,[3,0,5,2,4],false),(281470681808895,6,[0,5,3,1,2],false),(1085086035472220160,4,[1,5,3,0],true),(16557098929935,4,[0,5,3,1],false),(71777214294589695,8,[0,1,5,2,4],false),(3472328296227680304,4,[0,5,4,3],true),(4042322160,4,[1,3,0,4],true),(71776119077928960,4,[5,0,2,1],true),(12297735558912431445,7,[3,0,5,1,2],false),(6148914689804861440,6,[3,1,2,4],false),(14106333703424951235,8,[0,5,3,1,4],false),(65535,4,[0,1,3,2],false),(281470681743360,4,[3,0,1,2],false),(361700864190383365,4,[5,3,1,4],false),(1085102592318504960,4,[3,0,1,4],false),(14757226376558555955,8,[0,5,3,1,2],false),(264913582878960,4,[1,5,3,0],true),(5787213827046133840,4,[1,5,3,4],true),(14714328930390887475,8,[1,0,5,2,4],false),(252645135,4,[0,1,3,4],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,3,4)]),(2,[]),(3,[]),(4,[]),(5,[(1,1,2),(2,4,0)]),(5,[(0,2,3),(1,2,3)]),(6,[(1,0,1),(1,0,2)]),(7,[(1,1,2),(2,4,0)]),(7,[]),(2,[(1,0,1)]),(8,[(1,1,4)]),(9,[(1,2,3),(2,4,1)]),(10,[(1,2,3)]),(9,[(2,2,3),(1,4,1)]),(5,[(1,1,2),(0,4,0)]),(9,[(3,1,2)]),(9,[(1,1,2),(2,4,0)]),(11,[(1,1,2),(2,4,0)]),(9,[(0,2,3),(3,1,3)]),(7,[(3,1,2),(1,4,0)]),(5,[(3,1,2),(3,0,2)]),(9,[(0,2,3),(1,4,1)]),(9,[(0,2,3),(1,1,2)]),(11,[(2,1,2),(1,4,3)]),(9,[(1,1,2)]),(12,[(3,1,3),(3,4,0)]),(13,[]),(9,[(1,2,3),(0,2,3)]),(14,[]),(5,[(3,1,2),(0,2,3)]),(5,[]),(7,[(0,2,3),(1,1,3)]),(7,[(0,2,3),(1,4,0)]),(9,[(3,1,2),(0,4,3)]),(12,[(1,0,1),(0,0,1)]),(7,[(0,2,3),(1,2,3)]),(9,[(1,1,2),(1,4,3)]),(9,[(3,1,2),(2,4,3)]),(15,[]),(4,[(1,0,1)]),(16,[(1,0,1)]),(17,[(1,1,2),(1,0,1)]),(18,[(1,2,3)]),(19,[(1,2,3)]),(20,[]),(16,[]),(21,[(3,0,4),(0,3,4)]),(9,[(3,1,2),(0,2,3)]),(17,[(1,3,4)]),(9,[(3,1,3),(2,2,3)]),(22,[(1,2,3)]),(7,[(0,1,2),(1,1,2)]),(11,[(1,1,2)]),(21,[(1,0,3),(3,5,4)]),(21,[]),(23,[]),(24,[]),(9,[(1,1,3),(0,2,3)]),(25,[(2,3,4),(3,1,4)]),(5,[(0,2,3),(1,1,3)]),(9,[(1,1,3),(2,2,3)]),(2,[(3,1,2)]),(26,[]),(11,[(0,1,2)]),(7,[(2,2,3),(1,1,3)]),(11,[(3,1,2)]),(27,[(1,0,1)]),(28,[]),(1,[]),(11,[(3,0,1)]),(29,[(1,0,3)]),(7,[(0,2,3),(1,4,1)]),(5,[(0,2,3),(1,4,1)]),(11,[(0,2,3)]),(11,[(0,2,3),(1,2,3)]),(8,[]),(30,[(1,0,1)]),(7,[(1,2,3),(2,4,1)]),(7,[(2,2,3),(1,4,1)]),(25,[(1,0,2),(3,1,3)]),(9,[(0,1,2)]),(8,[(1,1,4),(2,1,2)]),(7,[(0,1,2)]),(31,[(1,0,2),(2,2,3)]),(31,[(1,0,1),(2,2,3)]),(9,[(2,1,3),(3,1,3)]),(9,[(2,1,2),(1,4,3)]),(9,[(3,1,2),(2,1,2)]),(9,[(2,1,3),(1,4,2)]),(25,[(1,1,3),(2,5,0)]),(25,[]),(7,[(1,1,2)]),(2,[(3,0,2)]),(2,[(1,0,1),(0,4,2)]),(11,[(3,1,2),(1,4,0)]),(31,[(1,2,3),(3,0,2)]),(9,[(2,1,2),(3,4,3)]),(9,[(2,1,3),(3,4,2)]),(9,[(3,2,3),(1,1,2)]),(7,[(2,1,2),(1,4,3)]),(21,[(2,3,4),(1,0,4)]),(7,[(2,1,3),(3,4,2)]),(11,[(2,1,3),(3,4,2)]),(9,[(1,1,3)]),(11,[(2,1,3)]),(25,[(1,1,4),(0,3,4)]),(5,[(0,2,3),(3,4,1)]),(25,[(0,3,4),(1,3,4)]),(32,[(1,1,2)]),(9,[(1,1,2),(3,4,3)]),(1,[(1,0,1)]),(17,[(2,0,1)]),(17,[(1,1,2)]),(33,[]),(18,[]),(17,[(1,0,1)]),(30,[(0,2,3),(1,2,3)]),(0,[]),(1,[(2,0,1)]),(34,[]),(26,[(1,0,1)]),(35,[]),(22,[]),(21,[(2,3,4)]),(9,[(0,2,3)]),(21,[(3,3,4)]),(25,[(1,1,3),(0,3,4)]),(36,[(1,2,3)]),(9,[(2,2,3)]),(25,[(2,3,4),(1,1,4)]),(25,[(1,1,4),(0,5,3)]),(7,[(1,1,3),(0,4,2)]),(31,[(1,2,3)]),(9,[(1,2,3)]),(7,[(1,1,2),(1,4,3)]),(25,[(1,3,4),(2,5,1)]),(25,[(1,1,3),(2,5,4)]),(7,[(1,1,2),(2,4,3)]),(36,[(1,2,3),(3,3,4)]),(9,[(3,1,3)]),(31,[(1,2,3),(3,3,4)]),(37,[]),(9,[(2,2,3),(0,2,3)]),(5,[(2,2,3),(0,2,3)]),(21,[(0,3,4),(1,0,4)]),(38,[]),(17,[]),(31,[(2,2,3)]),(5,[(1,1,3),(0,4,2)]),(9,[(1,1,3),(0,4,2)]),(25,[(1,1,3),(0,5,4)]),(11,[(1,1,3)]),(9,[(3,1,3),(3,4,2)]),(25,[(3,1,3)]),(7,[(3,1,2)]),(31,[(3,2,3)]),(25,[(0,3,4),(3,1,4)]),(7,[(3,1,3),(1,4,2)]),(19,[]),(7,[(3,1,3),(3,4,2)]),(25,[(3,1,4),(3,5,3)]),(25,[(0,3,4),(3,1,3)]),(7,[(3,1,2),(0,2,3)]),(25,[(3,1,3),(3,3,4)]),(21,[(1,3,4)]),(7,[(2,2,3),(3,1,3)]),(25,[(3,3,4),(1,5,1)]),(9,[(1,2,3),(2,2,3)]),(9,[(1,1,2),(2,4,3)]),(25,[(3,2,3),(3,1,4)]),(9,[(3,1,3),(1,4,2)]),(31,[(1,2,3),(2,5,0)]),(39,[(3,0,3)]),(25,[(2,3,4),(1,5,1)]),(25,[(0,3,4),(1,5,1)]),(5,[(0,2,3)]),(7,[(0,2,3)]),(25,[(3,1,3),(0,5,4)]),(5,[(2,2,3)]),(7,[(0,1,2),(1,4,0)]),(25,[(1,0,3),(3,1,3)]),(7,[(0,1,3),(1,4,2)]),(7,[(0,1,3),(3,4,2)]),(25,[(1,0,4),(1,1,4)]),(9,[(2,1,2)]),(7,[(3,0,2),(1,1,2)]),(25,[(3,0,3),(1,1,3)]),(5,[(3,0,2),(1,1,2)]),(31,[(1,0,2),(1,2,3)]),(36,[(1,0,2),(1,2,3)]),(11,[]),(5,[(1,0,1)]),(2,[(0,0,2)]),(7,[(1,1,2),(0,4,0)]),(5,[(1,0,1),(1,4,2)]),(31,[(1,0,3),(1,2,3)]),(5,[(1,0,2)]),(31,[(1,2,3),(1,0,1)]),(36,[(1,2,3),(1,0,1)]),(8,[(0,2,3),(1,1,4)]),(8,[(2,2,3),(1,1,4)]),(11,[(2,2,3)]),(25,[(1,1,3)]),(5,[(3,1,2)]),(25,[(3,1,3),(1,5,0)]),(5,[(3,1,2),(1,0,2)]),(9,[(2,1,3)]),(5,[(2,1,3),(1,4,0)]),(7,[(2,1,3),(1,4,2)]),(7,[(2,1,3)]),(36,[(2,2,3),(1,0,2)]),(36,[(2,2,3),(1,0,1)]),(25,[(0,3,4),(2,3,4)]),(7,[(2,2,3),(0,2,3)]),(25,[(0,3,4)]),(7,[(2,2,3),(1,2,3)]),(7,[(2,2,3),(3,2,3)]),(9,[(3,2,3),(2,2,3)]),(30,[(0,2,3)]),(30,[(2,2,3)]),(8,[(3,1,2),(3,2,3)]),(7,[(1,2,3)]),(7,[(0,2,3),(3,2,3)]),(6,[(1,3,4)]),(32,[]),(40,[]),(8,[(1,2,4),(1,1,4)]),(31,[]),(21,[(0,3,4)]),(8,[(1,1,4),(3,2,3)]),(8,[(1,2,3),(1,5,4)]),(5,[(1,2,3)]),(25,[(1,1,4)]),(8,[(1,1,4),(1,2,3)]),(8,[(1,1,4),(2,2,4)]),(8,[(2,2,4),(0,2,3)]),(8,[(2,2,4),(3,2,3)]),(36,[(3,3,4)]),(25,[(3,1,4)]),(36,[(2,2,3)]),(25,[(2,3,4)]),(8,[(3,1,4),(0,2,3)]),(8,[(3,1,4),(3,2,3)]),(8,[(3,1,4),(1,2,3)]),(8,[(3,1,4),(2,2,3)]),(8,[(3,1,2),(1,1,2)]),(8,[(1,1,2),(0,2,3)]),(8,[(1,1,3),(0,2,3)]),(25,[(3,3,4)]),(8,[(2,2,3),(1,1,2)]),(8,[(1,1,3),(2,2,3)]),(8,[(1,1,3),(0,5,2)]),(8,[(1,1,2),(1,5,3)]),(8,[(1,1,2),(2,5,3)]),(7,[(2,2,3)]),(8,[(3,1,2),(2,5,3)]),(8,[(1,1,2),(2,5,0)]),(8,[(3,1,2),(0,5,3)]),(8,[(3,1,3),(1,5,2)]),(7,[(3,2,3)]),(8,[(3,1,3),(3,5,2)]),(8,[(3,1,2),(0,2,3)]),(8,[(3,1,2),(1,2,3)]),(8,[(3,1,3),(2,2,3)]),(8,[(1,2,3),(0,2,3)]),(8,[(2,2,3),(0,2,3)]),(8,[(0,2,3),(1,5,1)]),(8,[(1,2,3),(2,2,3)]),(8,[(1,2,3),(3,0,2)]),(5,[(3,2,3)]),(8,[(1,2,3),(2,5,1)]),(8,[(2,2,3),(1,5,4)]),(8,[(2,2,3),(1,5,1)]),(8,[(3,2,3),(2,2,3)]),(8,[(3,2,3),(3,0,2)]),(8,[(1,0,3),(0,5,2)]),(8,[(1,0,2),(2,5,3)]),(8,[(3,0,3),(1,5,2)]),(8,[(3,0,3),(3,5,2)]),(8,[(1,2,4)]),(36,[]),(8,[(2,2,4)]),(8,[(3,1,4)]),(8,[(1,1,2)]),(8,[(3,1,2)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(8,[(3,2,3)]),(8,[(1,2,3)]),(8,[(1,0,2)]),(8,[(3,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[2,3,2]],[2,4,5,6,8,10,12,14,16,17,18,21,24,26,34,36,37,38,48,49,50,52],[0,1,7,9,11,13,15,19,20,22,23,25,28,29,30,32,33,35,39,40,42,44,46,51,54,55,56,58,60])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,16,32,64,256,1024,4096,16384,65536,131072,262144,2097152,16777216,67108864,17179869184,68719476736,137438953472,274877906944,281474976710656,562949953421312,1125899906842624,4503599627370496]
def stop_QM : List Nat := [1,2,128,512,2048,8192,32768,524288,1048576,4194304,8388608,33554432,268435456,536870912,1073741824,4294967296,8589934592,34359738368,549755813888,1099511627776,4398046511104,17592186044416,70368744177664,2251799813685248,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 292 292 536870911 22 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,512]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,274877906943]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,45,44,1,49,3,31,55,91,4,25,69,16,159,9,64],[28,57,51,36,11,81,123,147,74,59,56,215,63,241,222,50],[76,7,106,46,191,202,35,12,65,10,142,17,133,5,148,30],[154,32,48,179,22,108,29,52,176,92,27,14,201,66,124,203],[229,234,77,200,129,165,8,0,104,145,134,125,128,39,53,6],[83,136,23,58,127,68,13,61,90,265,37,122,217,292,98,207],[228,297,115,75,102,87,162,296,93,130,160,210,213,293,294,18],[137,38,78,177,204,218,313,34,356,101,143,168,287,289,336,371],[100,118,158,286,300,174,295,338,350,352,355,370,372,374,376,131],[138,161,166,175,232,298,312,323,324,325,327,328,332,334,343,348],[360,364,366,80,484,216,227,254,267,299,301,305,306,309,310,311],[315,316,326,330,333,335,349,353,354,358,363,368,373,375,379,380],[381,398,466,111,120,135,139,214,244,271,280,302,304,322,21,337],[341,345,351,357,365,47,73,386,392,394,488,132,235,284,285,303],[307,314,318,319,15,329,26,344,347,382,384,395,455,474,475,485],[152,189,198,245,257,264,272,282,317,413,320,339,342,359,362,369],[378,383,89,387,400,444,446,448,450,464,467]]
def stop_d_3 : List (List Nat) := [[w75,w211,w22,w212],[w213,w2,w22,w4],[w211,w214,w22,w212],[w215,w131,w216,w22],[w211,w22,w217,w104],[w215,w131,w22,w217],[w215,w131,w218,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 7 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w219,w0,w131,w22,w220],[w75,w0,w211,w22,w220],[w75,w221,w0,w22,w220],[w75,w0,w131,w22,w212],[w75,w222,w0,w131,w22],[w223,w75,w0,w1,w131],[w75,w1,w211,w179,w220],[w75,w1,w211,w3,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 2 [57903]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w75,w1,w131,w179,w212],[w224,w1,w211,w179,w220],[w224,w1,w211,w3,w212],[w224,w1,w131,w179,w212],[w225,w1,w211,w3,w212],[w0,w131,w226,w22,w220],[w227,w2,w22,w228,w4],[w51,w227,w131,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 1 [575]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w0,w211,w214,w22,w220],[w221,w0,w214,w22,w220],[w0,w131,w214,w22,w212],[w222,w0,w131,w214,w22],[w229,w0,w131,w22,w220],[w230,w0,w131,w22,w220],[w215,w0,w131,w231,w22],[w215,w29,w211,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 3 [48573444927]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w215,w7,w131,w3,w212],[w215,w1,w211,w179,w220],[w215,w1,w211,w3,w212],[w215,w1,w131,w179,w212],[w232,w2,w179,w4,w212],[w61,w233,w0,w22,w220],[w131,w179,w22,w46,w212],[w234,w2,w22,w235,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w211,w179,w22,w46,w220],[w211,w3,w22,w46,w212],[w236,w0,w22,w200,w220],[w237,w238,w2,w22,w4],[w131,w239,w179,w22,w212],[w239,w211,w179,w22,w220],[w239,w211,w3,w22,w212],[w2,w240,w22,w241,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 1 [559]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w242,w22,w243,w4,w212],[w244,w211,w22,w104,w220],[w211,w22,w200,w104,w212],[w0,w211,w22,w228,w104],[w131,w22,w245,w104,w212],[w0,w246,w22,w200,w220],[w215,w247,w0,w200,w220],[w215,w0,w131,w22,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 4 [108834735717391]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w215,w227,w131,w3,w220],[w248,w249,w2,w22,w4],[w250,w2,w22,w4,w220],[w162,w2,w179,w22,w212],[w215,w211,w179,w22,w220],[w215,w211,w3,w251,w220],[w252,w211,w22,w104,w212],[w253,w211,w22,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w211,w22,w245,w104,w212],[w253,w211,w22,w104,w212],[w215,w211,w3,w22,w212],[w0,w211,w22,w254,w104],[w255,w211,w22,w104,w220],[w215,w221,w256,w3,w220],[w215,w256,w131,w179,w220],[w162,w131,w179,w22,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 3 [52331543599]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w162,w179,w22,w104,w212],[w215,w131,w179,w22,w212],[w215,w256,w131,w3,w212],[w215,w0,w131,w257,w22],[w258,w0,w131,w22,w220],[w259,w0,w131,w22,w220],[w0,w131,w260,w22,w220],[w215,w131,w261,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 1 [2655]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w215,w0,w22,w262,w220],[w215,w263,w0,w131,w220],[w37,w29,w211,w3,w220],[w253,w1,w211,w197,w220],[w37,w1,w211,w3,w212],[w253,w1,w211,w197,w212],[w264,w0,w22,w200,w220],[w171,w29,w211,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_10 : List (List Nat) := [[w171,w1,w211,w3,w212],[w166,w244,w1,w211,w220],[w166,w1,w211,w200,w212],[w1,w211,w3,w217,w104],[w166,w1,w131,w245,w212],[w213,w1,w2,w3,w4],[w29,w211,w3,w214,w220],[w1,w211,w3,w214,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_10 : LevelN true stop_T 4 stop_d_4_10 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 3 [13944224815]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_11 : List (List Nat) := [[w1,w265,w211,w179,w220],[w1,w265,w211,w3,w212],[w1,w265,w131,w179,w212],[w166,w1,w211,w245,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_11 : LevelN true stop_T 4 stop_d_4_11 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ (stop_d_4_3 ++ (stop_d_4_4 ++ stop_d_4_5))) ++ ((stop_d_4_6 ++ (stop_d_4_7 ++ stop_d_4_8)) ++ (stop_d_4_9 ++ (stop_d_4_10 ++ stop_d_4_11))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append stop_l_4_3 (LevelN_append stop_l_4_4 stop_l_4_5))) (LevelN_append (LevelN_append stop_l_4_6 (LevelN_append stop_l_4_7 stop_l_4_8)) (LevelN_append stop_l_4_9 (LevelN_append stop_l_4_10 stop_l_4_11))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 92 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w0,w131,w22,w200,w73,w220],[w61,w0,w131,w22,w49,w220],[w88,w194,w0,w131,w22,w220],[w266,w0,w131,w3,w22,w220],[w75,w0,w131,w22,w220],[w215,w0,w131,w3,w22,w220],[w61,w267,w2,w22,w4,w220],[w75,w0,w1,w131,w200,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 13 [17451257442963878447,445746616846204707]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w219,w0,w1,w131,w3,w220],[w223,w0,w1,w131,w3,w73],[w266,w0,w1,w131,w3,w212],[w266,w222,w0,w1,w131,w3],[w75,w0,w1,w211,w3,w220],[w75,w221,w0,w1,w3,w220],[w75,w0,w1,w131,w179,w220],[w75,w0,w1,w131,w3,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 11 [17455924643727864367,5734487980743745331,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w75,w222,w0,w1,w131,w3],[w75,w0,w1,w131,w22,w220],[w75,w0,w1,w131,w220,w268],[w138,w269,w2,w3,w4,w220],[w0,w131,w187,w22,w49,w220],[w88,w0,w131,w93,w22,w220],[w138,w2,w93,w22,w4,w220],[w224,w0,w1,w211,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 6 [175882985081903]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w224,w0,w1,w131,w179,w220],[w224,w0,w1,w131,w3,w212],[w224,w222,w0,w1,w131,w3],[w171,w0,w131,w3,w22,w220],[w225,w0,w1,w211,w3,w220],[w225,w0,w1,w131,w3,w212],[w225,w222,w0,w1,w131,w3],[w270,w138,w2,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 7 [1871609517474250607,415]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w271,w234,w1,w2,w22,w4],[w37,w0,w131,w3,w22,w220],[w272,w0,w131,w3,w22,w220],[w51,w0,w131,w22,w200,w220],[w227,w2,w22,w200,w4,w220],[w227,w1,w131,w3,w104,w220],[w51,w0,w131,w3,w273,w220],[w227,w1,w2,w3,w274,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 9 [17401700023019318573,372570]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w275,w227,w1,w2,w3,w4],[w276,w227,w1,w2,w3,w4],[w248,w227,w1,w2,w3,w4],[w227,w2,w3,w22,w4,w220],[w247,w51,w0,w131,w3,w220],[w0,w131,w3,w214,w22,w220],[w0,w131,w214,w22,w220],[w277,w51,w0,w131,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 9 [17962593366247223775,629173]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w0,w278,w131,w3,w22,w220],[w215,w279,w0,w131,w22,w220],[w215,w0,w29,w131,w3,w220],[w215,w7,w0,w131,w3,w220],[w215,w0,w1,w211,w3,w220],[w215,w0,w1,w131,w179,w220],[w215,w111,w0,w1,w131,w220],[w215,w0,w1,w131,w3,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 13 [6338393541348113215,17762068277816393151,569210]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w215,w222,w0,w1,w131,w3],[w215,w279,w0,w131,w3,w220],[w2,w179,w22,w280,w4,w212],[w281,w2,w179,w22,w4,w212],[w87,w2,w179,w63,w4,w212],[w138,w282,w3,w22,w4,w220],[w283,w0,w3,w22,w49,w220],[w221,w0,w3,w22,w46,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 3 [3573077021151]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w61,w20,w138,w22,w4,w220],[w284,w61,w20,w0,w22,w4],[w284,w138,w2,w179,w22,w4],[w271,w138,w2,w179,w22,w4],[w88,w2,w179,w63,w4,w212],[w131,w2,w179,w22,w49,w212],[w132,w2,w179,w22,w49,w212],[w234,w2,w22,w63,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 8 [6889359719920242540,45308]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w74,w2,w179,w22,w4,w212],[w2,w179,w22,w4,w46,w212],[w285,w2,w179,w22,w4,w212],[w70,w2,w179,w22,w4,w212],[w2,w179,w22,w235,w63,w4],[w2,w179,w22,w235,w4],[w2,w211,w179,w22,w49,w220],[w0,w131,w179,w22,w46,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 18 [1147411516778721951,7837946840056514992,11819062098258351]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w284,w234,w0,w2,w22,w4],[w286,w2,w179,w22,w4,w220],[w138,w287,w3,w22,w4,w220],[w61,w138,w2,w22,w4,w212],[w138,w2,w3,w22,w235,w4],[w138,w288,w2,w3,w22,w4],[w271,w234,w0,w2,w22,w4],[w234,w138,w2,w22,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 5 [3113567582079759]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w138,w289,w3,w22,w4,w220],[w290,w267,w2,w3,w4,w220],[w271,w234,w2,w22,w63,w4],[w284,w234,w138,w2,w22,w4],[w271,w61,w138,w2,w22,w4],[w291,w138,w3,w22,w4,w220],[w61,w138,w131,w22,w4,w220],[w271,w234,w138,w2,w22,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 4 [12162020990047]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w271,w234,w2,w22,w4],[w292,w267,w2,w22,w4,w220],[w138,w2,w3,w293,w4,w220],[w138,w2,w294,w22,w4,w220],[w138,w2,w22,w200,w4,w220],[w138,w295,w3,w22,w4,w220],[w2,w211,w3,w22,w49,w212],[w0,w131,w3,w22,w46,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 11 [6849461853160942893,814916230072831486]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w61,w0,w2,w22,w235,w4],[w286,w2,w3,w22,w4,w212],[w0,w211,w3,w22,w46,w220],[w291,w0,w22,w200,w4,w220],[w0,w131,w22,w200,w46,w220],[w61,w291,w0,w22,w4,w220],[w284,w291,w0,w3,w22,w4],[w222,w0,w131,w3,w22,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 10 [9161445754567183455,13396205314807]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w236,w0,w131,w3,w22,w220],[w284,w61,w0,w131,w22,w4],[w61,w0,w288,w2,w22,w4],[w286,w222,w2,w3,w22,w4],[w238,w286,w2,w22,w4,w220],[w296,w286,w2,w3,w22,w4],[w237,w286,w2,w3,w22,w4],[w297,w2,w298,w22,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 5 [1215960901580485167,4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w2,w239,w179,w22,w4,w212],[w0,w131,w239,w179,w22,w220],[w0,w289,w239,w3,w22,w220],[w0,w131,w239,w3,w22,w212],[w0,w239,w211,w3,w22,w220],[w222,w0,w131,w239,w3,w22],[w295,w2,w179,w22,w4,w212],[w88,w2,w298,w22,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 10 [8036656422466797679,63744705014512]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w299,w2,w179,w22,w4,w212],[w300,w301,w2,w179,w4,w212],[w88,w131,w179,w22,w4,w212],[w132,w301,w2,w179,w22,w212],[w88,w211,w179,w22,w4,w220],[w88,w211,w3,w22,w4,w212],[w2,w302,w179,w22,w4,w212],[w0,w2,w22,w200,w303,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 9 [16089705598978857885,54314370627401121]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w2,w179,w22,w303,w212],[w2,w304,w179,w22,w4,w220],[w2,w304,w3,w22,w4,w212],[w242,w2,w179,w22,w4,w212],[w242,w304,w179,w22,w4,w220],[w242,w304,w3,w22,w4,w212],[w0,w2,w240,w22,w241,w220],[w0,w242,w22,w243,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 13 [12286116646439816940,12978795162244086703,12644719]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w242,w179,w22,w4,w212],[w0,w242,w22,w305,w4,w212],[w306,w0,w242,w22,w4,w220],[w132,w211,w179,w22,w4,w220],[w132,w211,w3,w22,w4,w212],[w132,w131,w179,w22,w4,w212],[w244,w2,w211,w22,w4,w220],[w2,w211,w22,w200,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 19 [14901301823837761903,6611565527963409918,13663119697537350491]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w0,w211,w22,w200,w104,w220],[w131,w2,w22,w245,w4,w212],[w0,w131,w22,w245,w104,w220],[w244,w0,w131,w22,w104,w220],[w0,w131,w22,w200,w104,w212],[w247,w0,w22,w200,w104,w220],[w162,w0,w22,w200,w104,w220],[w215,w0,w131,w22,w200,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 20 [15226594450200787327,2808416309481518324,11511478065032844111,217862036]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w307,w0,w131,w22,w200,w220],[w256,w244,w2,w22,w4,w220],[w256,w2,w22,w200,w4,w212],[w244,w2,w22,w245,w4,w220],[w2,w22,w200,w245,w4,w212],[w223,w0,w2,w22,w245,w4],[w2,w22,w245,w4,w212],[w308,w0,w2,w22,w245,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 18 [18146933485856582613,13649238808328103601,6]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w0,w309,w2,w22,w200,w4],[w277,w227,w2,w22,w4,w220],[w227,w131,w3,w22,w104,w220],[w215,w0,w131,w3,w273,w220],[w310,w0,w131,w3,w22,w220],[w227,w2,w179,w22,w4,w220],[w2,w179,w22,w273,w4,w212],[w111,w227,w2,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 10 [573173071962044093,119511697038188]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w227,w2,w3,w22,w4,w212],[w227,w222,w2,w3,w22,w4],[w311,w227,w2,w22,w4,w220],[w227,w2,w3,w22,w274,w4],[w275,w227,w2,w3,w22,w4],[w249,w227,w2,w22,w4,w220],[w276,w227,w2,w3,w22,w4],[w248,w227,w2,w3,w22,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 3 [24148311103]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w227,w2,w312,w22,w4,w220],[w252,w227,w2,w22,w4,w220],[w275,w311,w0,w2,w22,w4],[w0,w131,w246,w3,w22,w220],[w215,w247,w0,w131,w3,w220],[w2,w211,w179,w22,w104,w220],[w2,w211,w3,w22,w104,w212],[w131,w2,w179,w22,w104,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 5 [967316716777935]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w162,w0,w2,w179,w22,w220],[w162,w0,w2,w3,w22,w212],[w162,w222,w0,w2,w3,w22],[w131,w211,w179,w22,w104,w220],[w131,w211,w3,w22,w104,w212],[w211,w179,w22,w104,w220],[w211,w3,w22,w251,w104,w220],[w201,w211,w3,w22,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 9 [6860384944900207471,28443396861]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w211,w3,w22,w104,w220,w212],[w211,w3,w22,w104,w212],[w0,w211,w22,w245,w104,w220],[w313,w0,w3,w22,w104,w220],[w252,w0,w211,w22,w104,w220],[w215,w0,w211,w3,w22,w220],[w0,w314,w3,w22,w104,w220],[w221,w256,w3,w22,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 22 [13530062166821035964,15347809823750866357,5899685789058922879,18252924348748996090,199]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w215,w221,w0,w3,w22,w220],[w256,w131,w179,w22,w104,w220],[w131,w179,w22,w104,w212],[w162,w0,w131,w179,w22,w220],[w162,w0,w179,w22,w104,w220],[w215,w0,w131,w179,w22,w220],[w215,w0,w131,w3,w251,w220],[w0,w315,w131,w3,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 20 [5745525487993090687,3025310140893746175,18266541802686576799,9871241]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w256,w131,w3,w22,w104,w212],[w215,w256,w0,w131,w3,w220],[w162,w0,w131,w3,w22,w212],[w162,w0,w3,w22,w104,w212],[w215,w0,w131,w3,w22,w212],[w0,w131,w3,w316,w22,w220],[w307,w0,w131,w3,w22,w220],[w0,w131,w3,w22,w317,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 12 [5757849373874487131,16715285753952719871,2879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w162,w111,w0,w131,w22,w220],[w162,w222,w0,w131,w3,w22],[w0,w318,w3,w22,w104,w220],[w162,w222,w0,w3,w22,w104],[w215,w0,w131,w214,w22,w220],[w215,w111,w0,w131,w22,w220],[w215,w222,w0,w131,w3,w22],[w215,w277,w0,w131,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 4 [42254182452228815]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w215,w0,w131,w312,w22,w220],[w215,w252,w0,w131,w22,w220],[w132,w2,w179,w22,w104,w212],[w319,w2,w179,w22,w4,w220],[w319,w2,w3,w22,w4,w212],[w215,w0,w289,w3,w22,w220],[w215,w20,w256,w3,w4,w220],[w215,w256,w2,w179,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 10 [4277181554837943247,927654190879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w215,w2,w179,w22,w4,w212],[w215,w256,w2,w3,w4,w212],[w320,w2,w179,w22,w4,w220],[w2,w179,w22,w321,w4,w212],[w320,w2,w3,w22,w4,w212],[w132,w133,w2,w179,w22,w212],[w279,w162,w0,w2,w3,w212],[w279,w162,w222,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 9 [11169206899607977759,14753723967]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w279,w0,w131,w3,w316,w220],[w307,w279,w0,w131,w3,w220],[w279,w162,w0,w131,w3,w212],[w279,w162,w222,w0,w131,w3],[w279,w0,w318,w3,w104,w220],[w279,w313,w0,w3,w104,w220],[w279,w162,w0,w3,w104,w212],[w279,w162,w222,w0,w3,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w37,w0,w131,w199,w3,w220],[w322,w0,w1,w131,w3,w220],[w323,w1,w211,w3,w4,w212],[w1,w29,w211,w3,w197,w220],[w37,w0,w29,w131,w3,w220],[w1,w131,w211,w3,w197,w212],[w1,w211,w3,w197,w220,w212],[w1,w211,w3,w197,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 14 [14686064522280005564,14968876626623799803,35594740]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w37,w0,w1,w211,w3,w220],[w37,w221,w0,w1,w3,w220],[w37,w0,w1,w131,w3,w212],[w264,w0,w1,w131,w3,w212],[w37,w222,w0,w1,w131,w3],[w264,w222,w0,w1,w131,w3],[w264,w0,w131,w3,w22,w220],[w279,w264,w0,w131,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 5 [6847996053481387887,0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_34 : List (List Nat) := [[w264,w0,w1,w3,w200,w220],[w171,w0,w29,w131,w3,w220],[w171,w0,w1,w211,w3,w220],[w171,w0,w1,w131,w3,w212],[w171,w222,w0,w1,w131,w3],[w1,w29,w209,w211,w3,w220],[w1,w209,w211,w3,w212],[w0,w131,w199,w3,w214,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_34 : LevelN true stop_T 5 stop_d_5_34 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 11 [2368636068066291807,13934033952924702201,491]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_35 : List (List Nat) := [[w0,w1,w131,w3,w226,w220],[w272,w0,w1,w131,w3,w212],[w272,w222,w0,w1,w131,w3],[w1,w2,w211,w3,w204,w212],[w244,w1,w211,w3,w104,w220],[w1,w211,w3,w200,w104,w212],[w166,w0,w1,w211,w200,w220],[w0,w1,w211,w3,w228,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_35 : LevelN true stop_T 5 stop_d_5_35 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 14 [17978296855356633215,17406339700598402840,2817691429]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_36 : List (List Nat) := [[w1,w131,w3,w245,w104,w212],[w166,w0,w1,w131,w245,w220],[w166,w244,w0,w1,w131,w220],[w166,w0,w1,w131,w200,w212],[w307,w0,w1,w131,w3,w212],[w223,w51,w0,w1,w131,w3],[w223,w162,w0,w1,w3,w104],[w0,w1,w265,w131,w200,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_36 : LevelN true stop_T 5 stop_d_5_36 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 7 [6852494425566081871,13810]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_37 : List (List Nat) := [[w0,w1,w324,w131,w3,w220],[w307,w222,w0,w1,w131,w3],[w227,w1,w2,w3,w228,w4],[w223,w227,w1,w2,w3,w4],[w162,w1,w2,w3,w179,w212],[w166,w1,w2,w211,w179,w220],[w166,w1,w2,w211,w3,w212],[w166,w1,w131,w2,w179,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_37 : LevelN true stop_T 5 stop_d_5_37 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 5 [1007613823558447583,162]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_38 : List (List Nat) := [[w0,w29,w131,w3,w214,w220],[w0,w1,w211,w3,w214,w220],[w221,w0,w1,w3,w214,w220],[w0,w1,w131,w3,w214,w212],[w222,w0,w1,w131,w3,w214],[w229,w0,w1,w131,w3,w220],[w51,w0,w325,w131,w3,w220],[w162,w1,w211,w3,w104,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_38 : LevelN true stop_T 5 stop_d_5_38 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 10 [9170206198175954383,17617861786520915442,181]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_39 : List (List Nat) := [[w0,w1,w278,w131,w3,w212],[w222,w0,w1,w278,w131,w3],[w230,w0,w1,w131,w3,w220],[w0,w1,w131,w3,w316,w212],[w222,w0,w1,w131,w3,w316],[w326,w0,w1,w131,w3,w220],[w162,w1,w131,w3,w179,w212],[w162,w0,w327,w131,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_39 : LevelN true stop_T 5 stop_d_5_39 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 3 [16834996412639]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_40 : List (List Nat) := [[w162,w1,w3,w179,w104,w212],[w166,w1,w211,w179,w104,w220],[w166,w1,w211,w3,w104,w212],[w166,w1,w131,w179,w104,w212],[w0,w1,w265,w211,w3,w220],[w221,w0,w1,w265,w3,w220],[w0,w1,w265,w131,w179,w220],[w0,w1,w265,w131,w3,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_40 : LevelN true stop_T 5 stop_d_5_40 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 8 [17622401674320674111,3941961706]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_41 : List (List Nat) := [[w222,w0,w1,w265,w131,w3],[w328,w0,w1,w131,w3,w220],[w166,w1,w29,w211,w3,w220],[w166,w7,w1,w131,w3,w212],[w166,w1,w131,w211,w179,w220],[w166,w1,w131,w211,w3,w212],[w166,w1,w211,w179,w220],[w166,w1,w211,w3,w220,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_41 : LevelN true stop_T 5 stop_d_5_41 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 8 [3889916419603166591,14414991]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_42 : List (List Nat) := [[w166,w1,w211,w3,w212],[w166,w0,w1,w211,w245,w220],[w166,w1,w131,w179,w212],[w132,w166,w1,w2,w179,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_42 : LevelN true stop_T 5 stop_d_5_42 := levelStep_fast (nl := 92) (nx := stop_x_4) (decHints stop_P 14 [7850033369491109263,6884595009789726652,572355]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ stop_d_5_6) ++ (stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)))) ++ (((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14))) ++ ((stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17)) ++ (stop_d_5_18 ++ (stop_d_5_19 ++ stop_d_5_20))))) ++ ((((stop_d_5_21 ++ stop_d_5_22) ++ (stop_d_5_23 ++ (stop_d_5_24 ++ stop_d_5_25))) ++ ((stop_d_5_26 ++ (stop_d_5_27 ++ stop_d_5_28)) ++ (stop_d_5_29 ++ (stop_d_5_30 ++ stop_d_5_31)))) ++ (((stop_d_5_32 ++ stop_d_5_33) ++ (stop_d_5_34 ++ (stop_d_5_35 ++ stop_d_5_36))) ++ ((stop_d_5_37 ++ (stop_d_5_38 ++ stop_d_5_39)) ++ (stop_d_5_40 ++ (stop_d_5_41 ++ stop_d_5_42))))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 stop_l_5_6) (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14))) (LevelN_append (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17)) (LevelN_append stop_l_5_18 (LevelN_append stop_l_5_19 stop_l_5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_21 stop_l_5_22) (LevelN_append stop_l_5_23 (LevelN_append stop_l_5_24 stop_l_5_25))) (LevelN_append (LevelN_append stop_l_5_26 (LevelN_append stop_l_5_27 stop_l_5_28)) (LevelN_append stop_l_5_29 (LevelN_append stop_l_5_30 stop_l_5_31)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_32 stop_l_5_33) (LevelN_append stop_l_5_34 (LevelN_append stop_l_5_35 stop_l_5_36))) (LevelN_append (LevelN_append stop_l_5_37 (LevelN_append stop_l_5_38 stop_l_5_39)) (LevelN_append stop_l_5_40 (LevelN_append stop_l_5_41 stop_l_5_42))))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 340 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w2,w21,w22,w200,w4,w220],[w0,w131,w2,w22,w200,w35,w220],[w329,w0,w131,w3,w22,w4,w220],[w0,w131,w21,w3,w22,w49,w220],[w88,w0,w131,w3,w22,w35,w220],[w0,w131,w3,w22,w73,w220],[w61,w0,w131,w22,w4,w220],[w132,w194,w0,w2,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 57 [3620666834562512402,5829262376790067871,3679787582405696347,1396946273719562037,2590766088074657054,5476564008910353119,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w61,w0,w2,w22,w4,w49,w220],[w88,w194,w0,w2,w22,w4,w220],[w75,w0,w2,w22,w4,w220],[w138,w2,w3,w22,w4,w35,w220],[w0,w1,w131,w3,w200,w73,w220],[w223,w0,w1,w131,w2,w3,w35],[w330,w0,w1,w131,w2,w3,w35],[w330,w0,w1,w131,w3,w13,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 41 [18218206457196820401,14209974767348216625,17528270075415914364,16641415655788065730,310590005760201971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w266,w0,w1,w131,w3,w220],[w75,w0,w1,w131,w3,w220],[w330,w132,w0,w1,w2,w3,w35],[w331,w138,w1,w2,w3,w4,w220],[w271,w138,w1,w2,w3,w4],[w330,w0,w1,w2,w3,w332,w35],[w330,w160,w0,w1,w2,w3,w35],[w0,w131,w2,w93,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 68 [1490420968076292881,3716865433829225713,2158824360952459679,17719119560215527235,3255383401204499767,17497288360898778175,17879144843761749680,16111909672254667649,3338327213472898]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w132,w0,w2,w93,w22,w220],[w0,w333,w2,w93,w22,w4,w220],[w334,w0,w2,w187,w22,w4,w220],[w335,w0,w2,w187,w22,w4],[w0,w2,w187,w22,w4,w49,w220],[w88,w0,w2,w93,w22,w4,w220],[w0,w131,w2,w3,w93,w49,w220],[w0,w2,w336,w3,w93,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 45 [10514813316935425055,3255272458381560793,16010542841586639062,13114063062002221519,2374203796870865346,543873406269626297]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w0,w337,w2,w3,w187,w4,w220],[w0,w131,w195,w3,w22,w220],[w224,w0,w1,w131,w3,w220],[w10,w0,w131,w3,w22,w49,w220],[w88,w94,w0,w131,w3,w22,w220],[w132,w338,w0,w2,w3,w22,w220],[w10,w267,w2,w3,w22,w4,w220],[w285,w94,w0,w2,w3,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 47 [13005088796800693687,4674544093957015479,9181528971994819411,13111503905038909270,12967867752246127091,169461829990320]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w10,w0,w239,w3,w22,w4,w220],[w225,w0,w1,w131,w3,w220],[w15,w138,w2,w3,w22,w4,w220],[w61,w138,w1,w2,w22,w4,w220],[w284,w138,w1,w2,w3,w22,w4],[w138,w17,w2,w3,w22,w4,w220],[w114,w138,w2,w3,w22,w4,w220],[w234,w138,w1,w2,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 26 [10158978036298170396,11864955453504045535,2207959182716412628,3423]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w271,w138,w1,w2,w3,w22,w4],[w138,w1,w2,w3,w4,w49,w220],[w0,w1,w131,w3,w63,w49,w220],[w0,w1,w131,w3,w22,w46,w220],[w284,w61,w0,w1,w2,w22,w4],[w286,w1,w2,w3,w22,w4,w220],[w0,w1,w131,w239,w3,w22,w220],[w0,w2,w199,w22,w200,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 27 [3246360917652221229,6886922965452119965,14460857657980561406,20710583096]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w0,w131,w199,w3,w22,w104,w220],[w311,w0,w2,w22,w4,w220],[w0,w76,w131,w3,w22,w4,w220],[w0,w1,w131,w22,w200,w104,w220],[w0,w2,w22,w200,w273,w4,w220],[w339,w0,w2,w22,w200,w4,w220],[w223,w0,w1,w2,w22,w200,w4],[w227,w1,w131,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 34 [7383401172808758049,17451188184473795647,11489253269528031989,12320682683358099163]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w0,w1,w131,w3,w273,w104,w220],[w227,w1,w2,w3,w22,w4,w220],[w227,w1,w2,w3,w273,w4,w220],[w227,w1,w2,w3,w4,w220],[w339,w0,w2,w3,w273,w4,w220],[w275,w0,w1,w2,w3,w273,w4],[w247,w0,w1,w131,w3,w104,w220],[w51,w0,w131,w2,w3,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 26 [9437493901351628635,17978113505884069021,1654808317934599974,72325962623794]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w162,w0,w1,w2,w3,w22,w220],[w51,w0,w131,w3,w22,w104,w220],[w51,w0,w131,w3,w22,w220],[w162,w0,w1,w131,w3,w22,w220],[w162,w0,w1,w3,w22,w104,w220],[w215,w0,w1,w131,w3,w22,w220],[w215,w0,w1,w131,w3,w220],[w132,w51,w0,w2,w3,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 57 [14192143798776837009,6872030782009087535,17590797588737494271,10478745450626277185,14959105746025444245,5899550545327109873,9179170255106202362,2511779515]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w0,w2,w214,w22,w4,w220],[w340,w0,w2,w22,w4,w220],[w132,w0,w203,w2,w3,w22,w220],[w2,w341,w3,w22,w4,w112,w220],[w87,w2,w179,w22,w4,w212],[w0,w2,w179,w22,w280,w4,w220],[w281,w0,w2,w179,w22,w4,w220],[w0,w87,w2,w179,w63,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 62 [17437691050492632860,7392511025608771391,7203051403140808553,17006094803997254641,1075275152841422959,7848713319333671647,18066947394860174316,16133292030992654161,1104]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w281,w0,w9,w3,w22,w4,w220],[w342,w0,w2,w3,w22,w4,w220],[w0,w2,w343,w3,w22,w4,w220],[w0,w87,w2,w3,w344,w4,w220],[w20,w0,w3,w22,w280,w4,w220],[w0,w2,w3,w22,w280,w4,w212],[w281,w0,w2,w3,w22,w4,w212],[w0,w87,w2,w3,w63,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 4 [23940758926654799]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w345,w0,w2,w3,w22,w4,w220],[w0,w346,w2,w3,w22,w4,w220],[w347,w0,w2,w3,w22,w4,w220],[w0,w2,w3,w348,w22,w4,w220],[w0,w289,w2,w3,w22,w49,w220],[w285,w0,w9,w3,w22,w4,w220],[w20,w138,w2,w3,w22,w4,w220],[w0,w349,w2,w3,w22,w49,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 6 [15561540759119065979,413919]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w221,w0,w2,w3,w22,w49,w220],[w183,w0,w2,w3,w22,w49,w220],[w20,w138,w3,w22,w63,w4,w220],[w61,w20,w0,w22,w63,w4,w220],[w20,w0,w3,w22,w4,w46,w220],[w285,w20,w0,w3,w22,w4,w220],[w284,w20,w0,w3,w22,w63,w4],[w138,w2,w179,w22,w63,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 24 [17995398178194116431,17554982907646369747,11460954051886141321,16715971836435888568]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w138,w2,w179,w22,w4,w220],[w2,w179,w22,w63,w4,w212],[w0,w131,w2,w179,w22,w49,w220],[w132,w0,w2,w179,w22,w49,w220],[w234,w0,w2,w22,w63,w4,w220],[w0,w74,w2,w179,w22,w4,w220],[w0,w2,w179,w22,w4,w46,w220],[w285,w0,w2,w179,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 72 [17783324714606600074,14866150569129307180,3314001571912374014,1989370279359212779,17685502682335395711,8573058240335781681,7803879568945955551,2157328889708725023,15128076805237657494,10347977755692433279,487440759185709553,1903]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w284,w0,w2,w179,w22,w63,w4],[w138,w2,w3,w22,w251,w4,w220],[w350,w131,w3,w22,w63,w4,w220],[w350,w2,w3,w22,w351,w4,w220],[w285,w350,w2,w3,w22,w4,w220],[w138,w2,w3,w22,w63,w4,w212],[w61,w138,w0,w2,w22,w4,w220],[w284,w138,w0,w2,w3,w22,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 37 [8169263538902381343,2952601584048906847,125290827918406495,14631958782503231437,17392703509399461734,1511]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w234,w138,w0,w2,w22,w4,w220],[w271,w138,w0,w2,w3,w22,w4],[w138,w2,w3,w22,w4,w112,w220],[w20,w267,w2,w3,w22,w4,w220],[w138,w2,w3,w22,w4,w212],[w234,w138,w2,w22,w63,w4,w220],[w271,w138,w2,w3,w22,w63,w4],[w138,w131,w3,w22,w63,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 45 [17775975526297177944,13479041643999631133,18060311014044289271,12751429541291563832,12617855683190127270,17356502660241404158,5265386758138]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w61,w138,w2,w22,w4,w220],[w88,w138,w2,w3,w22,w4,w220],[w138,w2,w3,w22,w351,w4,w220],[w285,w138,w2,w3,w22,w4,w220],[w284,w138,w2,w3,w22,w4],[w234,w138,w2,w22,w4,w220],[w138,w2,w3,w22,w352,w4,w220],[w353,w138,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 42 [12751049494973033759,12750997632295567279,11651609849910017837,12752803378924170666,3298311140759632079,170259519]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w354,w267,w2,w3,w22,w4,w220],[w138,w2,w3,w22,w4,w355,w220],[w331,w138,w2,w3,w22,w4,w220],[w138,w356,w2,w3,w22,w4,w220],[w271,w138,w2,w3,w22,w4],[w138,w131,w2,w3,w22,w4,w220],[w132,w138,w2,w3,w22,w4,w220],[w138,w2,w3,w22,w4,w49,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 36 [17622378905062944250,18048208467561244701,17599980431863590211,16118656637270167363,11469873361518982273,16658242454715626589,278317]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w88,w267,w2,w3,w22,w4,w220],[w132,w0,w9,w3,w22,w49,w220],[w290,w0,w2,w3,w4,w49,w220],[w0,w289,w3,w22,w63,w4,w220],[w0,w2,w357,w3,w22,w4,w220],[w358,w0,w2,w3,w22,w4,w220],[w132,w20,w0,w3,w22,w49,w220],[w0,w131,w2,w3,w22,w49,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 18 [17849117528748360415,5520006772004523864,3534745988203675295]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w132,w0,w2,w3,w22,w49,w212],[w61,w0,w2,w22,w63,w4,w212],[w0,w74,w2,w3,w22,w4,w212],[w0,w2,w3,w22,w4,w46,w212],[w285,w0,w2,w3,w22,w4,w212],[w0,w2,w3,w22,w235,w63,w4],[w0,w2,w3,w22,w235,w4],[w0,w2,w22,w200,w63,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 47 [2950340406984036332,11094176992554246124,14636641665847254939,17536931120761208518,14929979132345108509,18325392839151661556,3601102006236702385,988219962117708575]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w291,w0,w2,w3,w22,w4,w220],[w0,w2,w211,w3,w22,w49,w220],[w0,w131,w2,w22,w200,w49,w220],[w291,w0,w131,w3,w22,w4,w220],[w291,w0,w3,w22,w63,w4,w220],[w0,w131,w3,w22,w63,w49,w220],[w88,w0,w131,w3,w22,w49,w220],[w0,w131,w3,w22,w46,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 48 [1215805867212271640,17516426161981107699,17406939329438218269,6846482082126833949,3838473498954776379,2158804166332320755,3441020332966237001,13110]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w61,w0,w131,w22,w63,w4,w220],[w284,w0,w131,w3,w22,w63,w4],[w0,w2,w359,w3,w22,w4,w220],[w0,w116,w2,w3,w22,w49,w220],[w61,w0,w2,w22,w351,w4,w220],[w285,w61,w0,w2,w22,w4,w220],[w284,w61,w0,w2,w22,w4],[w285,w301,w0,w2,w3,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 33 [16090591918332616573,13854640216328762769,7574488182277816340,17915115653306471199,163110475588365]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w284,w0,w2,w3,w22,w351,w4],[w0,w2,w360,w3,w22,w4,w220],[w286,w0,w2,w3,w22,w4,w220],[w286,w2,w3,w22,w4,w220],[w284,w285,w0,w2,w3,w22,w4],[w0,w361,w2,w3,w22,w4,w220],[w0,w288,w2,w3,w22,w63,w4],[w297,w2,w179,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 28 [18267127104983035080,17983400567073241373,2157458146729503005,11212705682324639127,27756]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w297,w2,w3,w22,w251,w4,w220],[w20,w362,w2,w3,w22,w4,w220],[w297,w2,w3,w22,w4,w212],[w0,w297,w2,w298,w22,w4,w220],[w20,w0,w239,w3,w22,w4,w220],[w363,w0,w2,w3,w22,w4,w220],[w0,w2,w239,w179,w22,w4,w220],[w0,w2,w239,w3,w22,w112,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 26 [1953342575443685815,17586801852398607259,17922389110352246029,17360246892079563021,5920254237]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w20,w0,w3,w22,w4,w64,w220],[w0,w2,w239,w3,w22,w4,w212],[w88,w0,w239,w3,w22,w4,w220],[w0,w131,w239,w3,w22,w220],[w0,w2,w364,w3,w22,w4,w220],[w0,w295,w9,w3,w22,w4,w220],[w0,w295,w2,w179,w22,w4,w220],[w0,w295,w2,w3,w22,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 26 [130269664672030194,17950774083590332895,17533775018674201055,3034849183868175714,172511]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w88,w0,w365,w3,w22,w4,w220],[w178,w301,w0,w2,w3,w22,w220],[w88,w0,w366,w3,w22,w4,w220],[w88,w2,w179,w22,w4,w212],[w88,w0,w131,w179,w22,w4,w220],[w132,w301,w0,w2,w179,w22,w220],[w367,w301,w0,w2,w3,w22,w220],[w0,w2,w368,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 42 [1006839233848144687,13448770894019947574,5340699984595104177,17794531325851529951,16093330427890920480,14696054180926114290,17434242307448045262,682891238614993437]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w132,w301,w0,w9,w3,w22,w220],[w108,w301,w0,w2,w3,w22,w220],[w369,w0,w2,w3,w22,w4,w220],[w88,w0,w2,w3,w344,w4,w220],[w132,w301,w20,w0,w3,w22,w220],[w88,w0,w131,w3,w22,w4,w212],[w132,w301,w0,w2,w3,w22,w212],[w88,w0,w211,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 16 [17807211769474620447,2263654720706920237,16091130533026340348,2585655457]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w88,w301,w0,w131,w3,w22,w220],[w132,w347,w0,w2,w3,w22,w220],[w88,w0,w136,w3,w22,w4,w220],[w20,w0,w302,w3,w22,w4,w220],[w370,w0,w2,w3,w22,w4,w220],[w0,w2,w302,w179,w22,w4,w220],[w0,w2,w302,w3,w22,w4,w212],[w0,w131,w2,w3,w22,w303,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 14 [8866249618671732271,12258229333910577375,51093983]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w20,w0,w2,w3,w22,w303,w220],[w0,w2,w179,w22,w303,w220],[w370,w0,w302,w3,w22,w4,w220],[w0,w2,w3,w22,w303,w212],[w0,w2,w304,w3,w22,w4,w220],[w0,w242,w9,w3,w22,w4,w220],[w0,w242,w2,w179,w22,w4,w220],[w0,w242,w2,w3,w22,w4,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 39 [3443597804518437344,14569075508382835450,6123258453231803902,9299368940819910380,16116308193931272671,16121473768277786017,1050008337628833]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w132,w0,w2,w371,w3,w22,w220],[w0,w242,w304,w3,w22,w4,w220],[w0,w242,w179,w22,w4,w220],[w20,w0,w2,w371,w3,w22,w220],[w0,w242,w3,w22,w4,w212],[w0,w242,w22,w305,w4,w220],[w0,w2,w372,w3,w22,w4,w220],[w300,w290,w0,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 61 [4463544277223210559,3670629267704766304,3407850499111842272,1081069466392933107,3401046414871019772,17523258675343261379,8506723478017269650,17560061776461032684,2441112581983660829,3441031392185102108,277189033945]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w373,w0,w2,w3,w22,w4,w220],[w300,w2,w179,w22,w4,w212],[w300,w0,w2,w22,w200,w4,w220],[w0,w131,w2,w3,w22,w374,w220],[w132,w0,w211,w3,w22,w4,w220],[w132,w0,w131,w179,w22,w4,w220],[w132,w0,w131,w3,w22,w4,w212],[w0,w2,w211,w22,w200,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 51 [13836148401952968384,13746307538173689550,14901583298814474938,17207144833050869446,3312785515767012848,12817063722258330367,16103497833793658359,11177363293043648945,9933480330687853023,73951]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w0,w131,w2,w22,w245,w4,w220],[w244,w0,w131,w2,w22,w4,w220],[w0,w131,w2,w22,w200,w4,w212],[w247,w0,w2,w22,w200,w4,w220],[w0,w131,w22,w200,w104,w220],[w0,w2,w9,w22,w200,w4,w220],[w0,w2,w22,w251,w200,w4,w220],[w256,w0,w2,w22,w200,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 59 [9783185975797461471,16139526648565456717,15911001820810042289,17847796238217082923,18094895745039578637,14926373656545770703,12482885225922308285,1134216342142239199,16103389162315166204,12229585794497]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w0,w2,w22,w200,w245,w4,w220],[w0,w2,w22,w245,w4,w220],[w244,w0,w2,w22,w200,w4,w220],[w244,w0,w2,w22,w4,w220],[w0,w2,w22,w200,w4,w212],[w0,w2,w22,w200,w4,w104,w220],[w0,w2,w375,w22,w200,w4,w220],[w223,w0,w2,w22,w200,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 68 [2157541840987746751,1007066612611378588,1006407018325597970,13824763790725441042,13667206185453607889,1053099171689971046,13970038629500109279,12825080101047228890,15452625420062407455,2159033389977181691,49924652444]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w227,w131,w2,w3,w22,w4,w220],[w0,w131,w3,w22,w273,w104,w220],[w0,w2,w179,w22,w273,w4,w220],[w376,w2,w3,w22,w273,w4,w220],[w0,w2,w3,w22,w377,w4,w220],[w227,w0,w2,w3,w22,w4,w220],[w227,w2,w3,w22,w273,w4,w220],[w227,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 46 [17707803952082186351,10082701929935399965,1853107126905976879,8141135677984042043,16099349999430924927,6709788202095145425,15122943641381887899,15257962414522498296,3889933846444505]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w0,w2,w3,w22,w273,w4,w212],[w311,w0,w2,w22,w273,w4,w220],[w275,w0,w2,w3,w22,w273,w4],[w247,w0,w131,w3,w22,w104,w220],[w162,w0,w2,w3,w22,w4,w220],[w0,w2,w211,w3,w22,w104,w220],[w0,w131,w2,w179,w22,w104,w220],[w0,w131,w2,w3,w22,w104,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 33 [12825195439292266383,9515532968966485868,16108564389127180767,2026056684244381393,2157754044970492383,10877285873429115438,1336173418176991]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w162,w0,w2,w3,w22,w220],[w215,w0,w131,w2,w3,w22,w220],[w0,w131,w211,w3,w22,w104,w220],[w0,w211,w3,w22,w104,w220],[w221,w0,w3,w22,w104,w220],[w0,w131,w179,w22,w104,w220],[w0,w131,w3,w22,w251,w104,w220],[w256,w0,w131,w3,w22,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 101 [1255974283102482211,16275767283084955125,12836874102514907639,16275828027393178565,16275828450444817850,14907441825049353724,1061824062816122299,6566795673523515871,17428664867742413346,15424261151350175155,17705041979290509535,13066549703848459805,13182563373916560885,2159460489593943477,16088260913466006415,6553264517657000433,17428718480960642865,15332493172213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w201,w0,w131,w3,w22,w104,w220],[w0,w131,w3,w22,w104,w212],[w162,w0,w131,w3,w22,w104,w220],[w162,w0,w131,w3,w22,w220],[w162,w0,w3,w22,w104,w220],[w0,w131,w3,w378,w22,w104,w220],[w215,w0,w131,w3,w22,w104,w220],[w215,w0,w131,w3,w22,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 82 [18011508863538175474,8006829151186969055,14769754801077947995,6583135784628510603,17294630761557593739,17438745967715300828,207023874688102445,17370987406998576628,16095915634497410573,18383119249027772385,4135144550733120223,5330013319770132959,17650133739381144655,16118134546714566429,2160042128081550833,16276004784035782460,207095411509278704,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w0,w116,w2,w3,w22,w104,w220],[w132,w0,w2,w179,w22,w104,w220],[w132,w0,w2,w3,w22,w104,w212],[w132,w215,w0,w2,w3,w22,w220],[w0,w319,w2,w3,w22,w4,w220],[w379,w0,w2,w3,w22,w4,w220],[w215,w0,w2,w214,w22,w4,w220],[w215,w0,w2,w3,w22,w112,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 20 [3311935594379631394,85004355796086752,17974983228989054857,4397]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w215,w20,w0,w3,w22,w4,w220],[w215,w0,w2,w179,w22,w4,w220],[w215,w0,w2,w3,w251,w4,w220],[w215,w256,w0,w2,w3,w4,w220],[w215,w0,w2,w3,w22,w4,w212],[w0,w2,w3,w22,w374,w112,w220],[w20,w0,w3,w22,w321,w4,w220],[w0,w2,w179,w22,w321,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 33 [3310729426385108767,1359859686022159344,3313226418575318516,1359918028746317601,17436161027453427189,17294631058812441311,1359976147119498765,28243964014070]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w0,w2,w3,w22,w380,w4,w220],[w320,w0,w2,w3,w22,w4,w220],[w0,w2,w3,w22,w321,w4,w212],[w132,w0,w2,w3,w22,w374,w220],[w340,w0,w2,w22,w321,w4,w220],[w132,w0,w136,w3,w22,w4,w220],[w132,w133,w0,w2,w179,w22,w220],[w132,w133,w0,w2,w3,w22,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 18 [9308366565758043711,17875595727816037087,3312802094904712291,623541272465]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w279,w162,w0,w2,w3,w4,w220],[w279,w162,w0,w2,w3,w220],[w279,w162,w0,w131,w3,w104,w220],[w279,w162,w0,w131,w3,w220],[w279,w162,w0,w3,w104,w220],[w15,w0,w2,w3,w381,w4,w220],[w15,w0,w131,w199,w3,w4,w220],[w330,w0,w1,w2,w199,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 33 [3312981225224872273,18163825528713318833,4175168898810761517,16073648533573656473,395978863138]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w0,w1,w131,w199,w3,w197,w220],[w323,w0,w1,w211,w3,w4,w220],[w323,w0,w1,w131,w3,w4,w212],[w0,w1,w29,w131,w3,w197,w220],[w0,w1,w131,w211,w3,w197,w220],[w0,w1,w211,w3,w197,w220],[w221,w0,w1,w3,w197,w220],[w0,w1,w131,w3,w197,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 60 [3313458704425427679,16100982152973224802,14349277181685774370,16121798084711660491,17446697277248633378,1018371801937134125,16139527486642568443,9371423205702225186,13599940885275140028,2512975804167569035,10341101165962037503,33528]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w37,w0,w1,w131,w3,w220],[w264,w0,w1,w131,w3,w220],[w0,w382,w1,w131,w3,w13,w4],[w330,w0,w1,w211,w3,w13,w4],[w330,w0,w1,w2,w3,w381,w4],[w0,w382,w1,w2,w3,w332,w4],[w330,w0,w1,w2,w3,w383,w4],[w160,w0,w382,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 33 [9380424874690738483,16297960952748453369,13395386729317282527,2512845843738013183,3687869970191166975,16140064396271694559,79679856]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w171,w0,w1,w131,w3,w220],[w0,w1,w29,w131,w209,w3,w220],[w0,w1,w209,w211,w3,w220],[w0,w1,w131,w209,w3,w212],[w132,w384,w0,w1,w2,w3,w212],[w223,w0,w1,w2,w199,w3,w4],[w51,w0,w131,w199,w3,w220],[w162,w0,w1,w199,w3,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 71 [10111476126075096132,3665775262987334367,17956660458999564488,13167342000550138669,3665691562532915127,14281722658457111498,13587938354129187051,2201060361278191407,3425985268353888479,16074219045272358391,1564351450345552690,20023281]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w272,w0,w1,w131,w3,w220],[w166,w0,w1,w131,w199,w3,w220],[w227,w1,w2,w199,w3,w4,w220],[w275,w0,w1,w2,w199,w3,w4],[w0,w1,w2,w211,w3,w204,w220],[w0,w1,w131,w2,w3,w204,w212],[w339,w0,w1,w131,w3,w104,w220],[w0,w1,w211,w3,w200,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 29 [3665767107736474107,17777232852788915709,17522938533409452845,17312645569171452127,18141135776070439981,23368512557]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w0,w1,w131,w3,w245,w104,w220],[w244,w0,w1,w131,w3,w104,w220],[w0,w1,w131,w3,w200,w104,w212],[w51,w0,w1,w131,w3,w200,w220],[w162,w0,w1,w3,w200,w104,w220],[w166,w0,w1,w131,w200,w220],[w307,w0,w1,w131,w3,w200,w220],[w307,w0,w1,w131,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 71 [17921303820906021599,17312645923585340034,16074523505699322653,17921866771127972930,17723557255959118893,15921232032774953087,13493593329794174827,4818687929443759446,13067395816659103221,5484808182110607544,13814042798604664253,18249394398858491583,56151187501]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w223,w0,w1,w131,w3,w104],[w227,w1,w2,w3,w200,w4,w220],[w223,w0,w1,w2,w3,w273,w4],[w0,w309,w1,w2,w3,w200,w4],[w223,w0,w1,w2,w3,w245,w4],[w162,w0,w1,w3,w104,w220,w385],[w162,w0,w1,w2,w3,w4,w212],[w162,w222,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 32 [13643388924542152927,4818778570434244366,3314159901453573082,13650691133241620212,16118941466899736335,17811605646507456961,30477]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w162,w0,w1,w29,w2,w3,w220],[w162,w0,w1,w2,w3,w179,w220],[w162,w0,w1,w2,w3,w212],[w162,w222,w0,w1,w2,w3],[w166,w0,w1,w2,w211,w3,w220],[w166,w0,w1,w131,w2,w179,w220],[w166,w0,w1,w131,w2,w3,w212],[w0,w1,w131,w3,w214,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 54 [10336597390365053663,10347284382612917753,8133396670806164217,17789745206802739959,3310518320632738093,16074804959972932645,3831985295713846098,6137835942694908127,17893609963871687391,6024062531513463597,2701962133764505]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w277,w51,w0,w1,w131,w3,w220],[w162,w0,w1,w211,w3,w104,w220],[w162,w0,w1,w131,w3,w104,w212],[w162,w222,w0,w1,w131,w3,w104],[w0,w1,w278,w131,w3,w220],[w0,w1,w131,w3,w316,w220],[w162,w0,w1,w29,w131,w3,w220],[w162,w0,w1,w131,w3,w179,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 41 [18090105046081337017,18109782705304367979,3313614546556285217,12768062413473821141,445292669588286975,7124689942641443551,7124689572692213681,8330738]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w162,w111,w0,w1,w131,w3,w220],[w162,w0,w1,w131,w3,w212],[w162,w222,w0,w1,w131,w3],[w162,w24,w0,w1,w131,w3,w220],[w0,w318,w1,w3,w104,w220],[w313,w0,w1,w3,w104,w220],[w162,w0,w1,w29,w3,w104,w220],[w162,w0,w1,w3,w179,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 54 [17582861169564019707,16094608314400228653,10524339687687847762,3419061573597198127,16132225913220694775,17705744566921854290,17811458338045494829,7721069438549577773,3310914430541172475,12747086625333501792,2513006521665659381,9834926058993]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w162,w0,w1,w3,w104,w220,w212],[w162,w0,w1,w3,w104,w212],[w162,w222,w0,w1,w3,w104],[w162,w0,w1,w3,w104,w220,w386],[w162,w0,w1,w3,w104,w220,w268],[w166,w0,w1,w211,w3,w104,w220],[w166,w0,w1,w131,w179,w104,w220],[w166,w0,w1,w131,w3,w104,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 36 [16094584077568570959,2446689209668204576,3314633792541913311,7274922186147766050,13092846884751276175,14295233821041634806,3990997781034770939,2409537553720031]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w0,w1,w265,w131,w3,w220],[w166,w0,w1,w29,w131,w3,w220],[w166,w7,w0,w1,w131,w3,w220],[w166,w0,w1,w131,w211,w3,w220],[w166,w0,w1,w211,w3,w220],[w166,w221,w0,w1,w3,w220],[w166,w0,w1,w131,w179,w220],[w166,w0,w1,w131,w3,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 99 [6513013847240499935,17430456431726519007,17424245826092521005,14943751940729071149,3310553503317751483,16099168367346170916,16586189813851027554,14011507392411057340,16988829997377384683,7124531593881267697,16989473106530645689,18141966733247640916,14221184284363786029,4818723557157501115,3312606088304393157,13616121082828853124,10020153234845430495,10048707194174993119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w166,w387,w0,w1,w131,w3,w220],[w166,w0,w116,w1,w2,w3,w220],[w132,w166,w0,w1,w2,w179,w220],[w132,w166,w0,w1,w2,w3,w212],[w0,w116,w1,w2,w3,w204,w220],[w132,w0,w1,w2,w3,w204,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 340) (nx := stop_x_5) (decHints stop_P 8 [10049551648952477365,488159]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ ((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19))) ++ ((stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22)) ++ ((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26))))) ++ ((((stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29)) ++ (stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32))) ++ ((stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)) ++ ((stop_d_6_36 ++ stop_d_6_37) ++ (stop_d_6_38 ++ stop_d_6_39)))) ++ (((stop_d_6_40 ++ (stop_d_6_41 ++ stop_d_6_42)) ++ ((stop_d_6_43 ++ stop_d_6_44) ++ (stop_d_6_45 ++ stop_d_6_46))) ++ ((stop_d_6_47 ++ (stop_d_6_48 ++ stop_d_6_49)) ++ ((stop_d_6_50 ++ stop_d_6_51) ++ (stop_d_6_52 ++ stop_d_6_53))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append (LevelN_append stop_l_6_16 stop_l_6_17) (LevelN_append stop_l_6_18 stop_l_6_19))) (LevelN_append (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22)) (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 stop_l_6_26))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29)) (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32))) (LevelN_append (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)) (LevelN_append (LevelN_append stop_l_6_36 stop_l_6_37) (LevelN_append stop_l_6_38 stop_l_6_39)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_40 (LevelN_append stop_l_6_41 stop_l_6_42)) (LevelN_append (LevelN_append stop_l_6_43 stop_l_6_44) (LevelN_append stop_l_6_45 stop_l_6_46))) (LevelN_append (LevelN_append stop_l_6_47 (LevelN_append stop_l_6_48 stop_l_6_49)) (LevelN_append (LevelN_append stop_l_6_50 stop_l_6_51) (LevelN_append stop_l_6_52 stop_l_6_53))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 430 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w131,w2,w21,w3,w22,w4,w220],[w0,w131,w2,w3,w22,w35,w220],[w132,w0,w2,w21,w3,w22,w4,w220],[w132,w0,w2,w3,w22,w35,w220],[w61,w0,w2,w21,w22,w4,w220],[w61,w0,w2,w22,w4,w220],[w0,w141,w2,w3,w22,w4,w35,w220],[w0,w141,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 227 [17848927799656772367,2590474478177488385,9000177725484236924,3904397413906046844,10173060670233821460,17951202410022849869,3677122270607909137,1144742139083043696,17573876088055217609,1953223802952232934,1964725141399632560,4702041358625529870,5116093910204994765,16059509498570698779,12803763544494709612,2003272921817946881,16087221116095017984,16071463627828025810,16059516162205879250,2277568570079868876,788164320031615408,13218630179999569954,1234867909149486183,19789]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w2,w3,w22,w4,w73,w220],[w186,w0,w2,w21,w3,w22,w4,w220],[w186,w0,w2,w3,w22,w4,w220],[w0,w2,w21,w3,w22,w4,w49,w220],[w88,w0,w2,w3,w22,w4,w35,w220],[w0,w1,w2,w21,w3,w200,w4,w220],[w0,w1,w131,w2,w21,w3,w113,w220],[w0,w1,w131,w2,w3,w200,w35,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 143 [12942202882241851636,3904397302391894265,17656911374230049603,14079153355959580864,17993060375294244710,6050625095312454544,1108849106528358531,3761444641976873193,13327207911140881169,10733236475120508843,7818494428511932912,3391758291250160415,16222793751347650348,2183753217428848897,10123120105509098047,32589]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w329,w0,w1,w131,w3,w4,w220],[w0,w1,w131,w2,w3,w13,w35,w220],[w0,w1,w131,w21,w3,w113,w220],[w19,w0,w1,w131,w3,w35,w220],[w0,w1,w131,w3,w73,w220],[w0,w1,w131,w2,w3,w49,w220],[w61,w0,w1,w131,w3,w4,w220],[w132,w0,w1,w2,w21,w3,w113,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 191 [17577889863820906785,13970504629784409073,16437627970724105720,18149772477559469265,2257961447032158495,17927316377001300473,8940508453778998029,1713575477984299825,13092382467972734897,6176041866738643221,7130802265763033947,1563130673000699313,17369050183755960735,5944561340755603777,9363840354041680927,14848333847256304398,8938514082108078023,13175503495245804668,3509176155872825616,1900398034152134609,81030678897096014,67]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w132,w0,w1,w2,w3,w13,w35,w220],[w132,w194,w0,w1,w2,w3,w220],[w138,w1,w2,w3,w4,w220],[w0,w1,w2,w21,w3,w388,w4,w220],[w0,w1,w141,w3,w13,w4,w35,w220],[w0,w1,w2,w3,w389,w4,w220],[w0,w1,w141,w3,w13,w4,w220],[w75,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 190 [16484643574117334140,2255261806312603824,8062273347288059578,15130593107921650894,16348001222806863818,12474877115435431409,15288960649380840846,17713209091546019138,17763042527824195025,11339110981133696049,4427556604091608989,12644700907632755234,16654140683373168224,15601544244200540912,17524109458592801267,6158485353425337610,7811550192351872972,11480498734409471596,17525004230586549584,1448]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w186,w0,w1,w2,w21,w3,w113,w220],[w0,w1,w2,w3,w390,w4,w220],[w186,w99,w0,w1,w2,w3,w220],[w0,w1,w151,w21,w3,w4,w113,w220],[w0,w1,w151,w21,w3,w4,w220],[w160,w0,w1,w2,w3,w13,w35,w220],[w0,w1,w2,w391,w3,w4,w113,w220],[w0,w1,w2,w391,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 121 [67570775922703887,17671858860110909276,795731967805085440,14219672086329393635,13022307550187402436,6048867301581964484,16093910081574145868,16098413673513351138,2252329305611138704,12672077396027650841,10439164431262290422,15521952943352780230,2271827561750065779,7405824871130433457]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w47,w0,w1,w2,w3,w13,w4,w220],[w330,w0,w1,w2,w3,w13,w4,w35],[w330,w0,w1,w2,w3,w4,w35],[w0,w1,w2,w392,w3,w4,w220],[w0,w2,w187,w22,w4,w220],[w0,w2,w3,w187,w63,w4,w220],[w0,w1,w131,w2,w3,w93,w220],[w132,w0,w1,w2,w3,w93,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 216 [5752696994067431896,940495673393609535,13780466598433636204,18428975703020196053,6625838476851117847,18184444317036560187,2827545194508710236,3463137002901345599,3074311942750876552,2163366637324600554,17420517774323744810,191124610705698349,17496985582226517495,15613734657129363725,2373676476894277730,12295620895094002384,2670403612871633573,5891208593764382034,1004845943211590133,3024112242396594137,1005957476432018959,13237377524432953305,16211159993838407159,16997695415076495033,12992531677841372799,39326]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w1,w333,w2,w3,w93,w4,w220],[w334,w0,w1,w2,w3,w187,w4,w220],[w335,w0,w1,w2,w3,w187,w4],[w0,w2,w195,w3,w22,w4,w220],[w0,w1,w131,w195,w3,w220],[w224,w0,w1,w2,w3,w4,w220],[w0,w1,w2,w3,w154,w4,w220],[w0,w142,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 273 [18148330657015598175,2033791911082262741,15190872505206046205,17442174231788784994,15326245546089057674,1029931354247189680,14974978735794494717,17365615847795527489,8883270787944870133,3496280352878186079,7812732858827802143,13236461226609826134,6581364641966305509,12977035566651913563,1538857092576033093,13526487520324727131,17711326631101692759,6061656265711547511,9785292146446025759,7405824349959391156,13061658410047294661,67570989417199606,1089042082179321692,14031008766168079728,6931894774914872063,10444581532792679532,9380768848491286770,7811251043208036893,3415400956118413922,15]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w10,w0,w131,w3,w22,w4,w220],[w10,w0,w2,w3,w22,w4,w104,w220],[w132,w94,w0,w2,w3,w22,w4,w220],[w132,w94,w0,w2,w3,w22,w220],[w10,w0,w2,w3,w22,w4,w49,w220],[w88,w94,w0,w2,w3,w22,w4,w220],[w330,w10,w0,w1,w2,w3,w4],[w10,w0,w1,w131,w3,w113,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 158 [2494481800460969767,17448056421796188658,11591986144212021761,17371686542852096547,17500977108876996530,11598071820579717574,1121672901682232121,13150488458907072441,16937634672382525118,13796213073632426255,17906219184156717583,1111404905990320885,8912392741420670754,5905264474025181663,15295034477303893307,14975508963653276146,17594792783830437841,16212413279777918240,17420780092089414387,17154126309937061505,1006777302208348080,64451]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w19,w94,w0,w1,w131,w3,w220],[w132,w338,w0,w1,w2,w3,w220],[w0,w393,w1,w2,w3,w4,w220],[w160,w94,w0,w1,w2,w3,w220],[w330,w94,w0,w1,w2,w3,w4],[w225,w0,w1,w2,w3,w4,w220],[w138,w1,w2,w3,w22,w63,w4,w220],[w138,w1,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 219 [2285329756250627985,9042409837900652305,358576104095670033,14319551339129320161,18184438734419676945,17987622764470585692,8656437627281709042,17985518695936190259,16999812746606227442,1008752160017692601,7848625667554992026,16123978342633468127,18206379784145227728,15753836743690628411,14253839772729459408,8625650448918234801,14297922111523048504,1007575823091365553,2060388865608916922,15200334467034652556,18029302237676677108,11592170938596872009,11592059438413852076,17500887751290334892,14559562357213375912,3412036571783887524,806144655425485]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w15,w0,w2,w3,w22,w63,w4,w220],[w0,w1,w131,w2,w3,w22,w49,w220],[w132,w0,w1,w2,w3,w22,w49,w220],[w61,w0,w1,w2,w22,w63,w4,w220],[w0,w1,w2,w3,w63,w4,w49,w220],[w0,w1,w74,w2,w3,w22,w4,w220],[w0,w1,w2,w3,w22,w4,w46,w220],[w285,w0,w1,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 94 [15712478558410141738,1150101597137375455,3963081699739897342,13028559949822147231,61376914448412686,4465980923917827792,2530232575970103088,8203080208266288251,11178444593931821522,13172127546581423775,17550564925220999028,264483869]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w284,w0,w1,w2,w3,w22,w63,w4],[w0,w1,w2,w239,w3,w22,w4,w220],[w0,w1,w295,w2,w3,w22,w4,w220],[w88,w0,w1,w131,w3,w22,w4,w220],[w132,w301,w0,w1,w2,w3,w22,w220],[w0,w1,w2,w3,w303,w220],[w0,w1,w242,w3,w4,w220],[w0,w131,w2,w199,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 127 [16360999167766884566,2266561235137841908,14716279593189982662,2439456906997257984,16109929054750056912,7780812811213412355,3395156408474152704,3401241303334450250,6121573915924759786,3841347622166353140,3395153586935505376,2531145999757538099,10590179970524574251,2243502889000735475,34757195199869481]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w2,w199,w3,w22,w4,w220],[w132,w0,w1,w131,w3,w22,w4,w220],[w0,w1,w131,w2,w22,w200,w4,w220],[w0,w1,w2,w22,w200,w4,w220],[w0,w1,w131,w2,w3,w273,w4,w220],[w0,w1,w2,w3,w22,w273,w4,w220],[w0,w1,w2,w3,w273,w4,w220],[w247,w0,w1,w131,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 176 [9651248094799470491,1285797652984614943,9377013959950334047,5553332819444070267,6570689378777791309,16080627688858155825,11468454363378295762,11322878901342796583,17842556179121162178,13175203550027807687,13236773772904029629,3409081352185086967,8898220002561260322,3102410427114183501,15405079063249073697,15119192914557659129,1225544777971725273,2159131236910170235,8946716344805190806,261853683835]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w1,w131,w2,w3,w22,w104,w220],[w0,w1,w131,w3,w22,w104,w220],[w51,w0,w2,w3,w22,w4,w104,w220],[w51,w0,w2,w3,w22,w4,w220],[w132,w0,w1,w2,w3,w22,w104,w220],[w215,w0,w1,w2,w3,w22,w4,w220],[w215,w0,w1,w2,w3,w4,w220],[w132,w0,w76,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 174 [4774491802503816258,5847278080781301428,7130143082889459121,13094415716035720627,16085998961184045560,7749303720299003745,12708994651702113135,3680071987846418920,13004635474197328975,9842088214848837751,14323261247738748723,17505227189940850534,17829629145248646259,3981008320128606020,14093288481336948147,4635713426119478524,7405824349964970875,13164932957359865548,2387704911583970806,16051]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w76,w2,w3,w22,w4,w220],[w0,w1,w2,w3,w22,w321,w4,w220],[w0,w1,w2,w3,w321,w4,w220],[w132,w133,w0,w1,w2,w3,w22,w220],[w0,w2,w341,w3,w22,w4,w220],[w0,w87,w2,w9,w3,w22,w4,w220],[w0,w87,w2,w179,w22,w4,w220],[w0,w87,w2,w3,w22,w4,w112,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 168 [14577904126835363739,2126023872050427076,2458270769362216177,15344369127521727352,68460923212538847,13839381463867464223,14109794250351575285,3675253748053058367,18105138347808418912,2949873883709352724,13454536913769406123,7472377438402227082,773130719520403679,12365507279765942495,17663024325972437915,1004560783514512181,9384921571966058533,12321852494191075131,16085083872755523499,12248693279267]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w20,w0,w2,w3,w394,w22,w4,w220],[w0,w87,w2,w3,w22,w4,w212],[w0,w2,w3,w22,w280,w4,w220],[w281,w0,w2,w3,w22,w4,w220],[w0,w87,w2,w3,w63,w4,w220],[w0,w87,w2,w3,w22,w4,w104,w220],[w132,w0,w2,w3,w394,w22,w4,w220],[w0,w2,w3,w22,w112,w49,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 168 [12613777572065590768,17663025017109846831,18358114279305947957,2584801118905580422,5470867408270786255,13452514633194796319,680571287643050490,17402435935969850523,9259409319418424077,8873071059741499136,11179484447402018502,14302063670052521984,16125684222769296934,8867010287314667440,147731272507297536,16088209186709820416,1067633175798162483,15707728465452808627,17549135738614046515,16082407874760787981,14365916948806784]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w20,w0,w2,w3,w22,w63,w4,w220],[w20,w0,w3,w22,w63,w4,w220],[w0,w2,w179,w22,w63,w4,w220],[w0,w2,w3,w22,w251,w63,w4,w220],[w350,w2,w3,w22,w63,w4,w220],[w0,w2,w3,w22,w395,w4,w220],[w138,w0,w2,w3,w22,w63,w4,w220],[w138,w0,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 246 [16076494557869093087,17992125703586380464,12300243152100365117,16891024978548085498,18136241010640810417,16075913303634922253,12227801484726500016,5268634946941598363,13764002847976718042,23712017363697670,13299656484270488219,17817330205587201233,17143811780651231517,13386611869296114491,13014025939907770803,17590677999538200361,16077360016394414801,13380002851941142161,17600245324248637249,5120435495737810842,4736278598772542122,12913988485572850971,17296748055012075079,17766492858872465693,12750150000364042525,12989403732385112543,1966417149172494345,17848671018905352219,7257205148582962864,5268645451546621002,18073784146023544234,18090865511259335197,15130593979783612957,45]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w138,w2,w3,w22,w63,w4,w220],[w138,w2,w3,w22,w4,w220],[w0,w2,w9,w3,w22,w4,w49,w220],[w20,w0,w2,w3,w22,w4,w49,w220],[w0,w2,w3,w22,w63,w4,w212],[w0,w131,w2,w3,w22,w63,w4,w220],[w0,w131,w2,w3,w22,w49,w220],[w132,w0,w2,w3,w22,w63,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 236 [1124574557747103375,2157757291186232827,17498114157220373690,18022830570168703517,12817157627797515588,16073014973085687616,12817010472321524145,12817063248698531747,2157482671930547702,11664126425333837195,3263616452555562829,15129229376281161972,15200454819104936437,15202573305111097823,12752803456546437903,17643728900370438957,14933201752029154317,1106774986571334460,13791111825955757559,1005038280778587641,18364177832775573448,12230259179963177245,15913647262901598875,4463329772410014972,6637727209705692951,3600557013431479579,10096491743470809887,2158103401818734815,1094925250222582956,13969897496434646520,13970125832392361004,4465255885388127741,3705684167830527940,16129428691583156703,5156372112910831219,4465264121465797875,15544093676796043048,1101198249072016886,3040992297688561]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w132,w0,w2,w3,w22,w49,w220],[w61,w0,w2,w22,w63,w4,w220],[w0,w2,w3,w22,w63,w4,w49,w220],[w88,w0,w2,w3,w22,w4,w49,w220],[w0,w74,w2,w3,w22,w4,w49,w220],[w0,w74,w2,w3,w22,w4,w220],[w0,w2,w3,w22,w4,w46,w220],[w285,w0,w2,w3,w22,w63,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 212 [3674993404367327711,17839285739233337088,17528922089931617250,14857347630878310370,292603262563204797,13799556254455496708,11664114822915824449,16077292138967866876,2158505281206306001,4809823807358190749,16111132864054951183,2282531134946529745,18218678821276818737,12762958494156439345,17796400396995898609,14212794466999269695,17343195305292808316,16080592653600401469,2453044259591682449,8863119396440646104,17371001813424547526,3866654713835466565,2159954975570932703,3794548492947289069,17656911379057295311,5434775364015890368,11664052683739307782,16275822085770698575,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w285,w0,w2,w3,w22,w4,w220],[w284,w0,w2,w3,w22,w63,w4],[w0,w297,w2,w3,w22,w4,w220],[w0,w2,w239,w3,w22,w4,w220],[w0,w295,w2,w3,w22,w4,w220],[w88,w0,w2,w9,w3,w22,w4,w220],[w88,w0,w9,w3,w22,w4,w220],[w88,w20,w0,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 270 [3458820155958747035,14281761167036989314,2157666086003013174,4842882029709508537,13779906281269574035,14838571267525582323,16058870758949909604,2158414021744070464,6709784985216087051,17591327047984144084,1954038931376098589,8006022716186280159,1215720357079658937,13382921398178946548,13295102990213046154,14323271125945752393,4687681791981198182,16113349475092396532,16116480893557627617,2158443010746285537,5712733655860229358,3459897144926295175,8427673435205558308,2445981442794184603,17506602118309671391,2522053014603290658,17848365459542535264,4803862162838721266,5480311975816698779,1006998578832715999,122078436177683020,6561168117300403696,16839218551439023899,2160085849153379072,16077888077550265038,11465632294130267889,14835]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w88,w0,w2,w179,w22,w4,w220],[w88,w0,w2,w3,w22,w251,w4,w220],[w88,w0,w2,w3,w22,w4,w112,w220],[w88,w185,w0,w2,w3,w22,w4,w220],[w88,w0,w2,w3,w22,w4,w212],[w88,w0,w131,w3,w22,w4,w220],[w88,w0,w2,w3,w22,w4,w104,w220],[w132,w301,w0,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 169 [1953223161725501339,1993524505388030875,4464966803484547867,7812684368756260745,16078116415984048955,4975904463541876721,4174845254984211952,3004544967232648095,3673035087696929759,11808203631308193266,12939931874488475435,17556121134080188329,13240472859856404253,17049391355067768305,8933589126779223979,2373858658854081503,16106825969482820716,17419587768975554545,16135365083441130528,9723755857539100930,16347981924863705615,16078652479761882921,207080890161898242,1004868003893480945,10325994951744098634,16079315077940915703,61269455271072]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w132,w301,w0,w2,w3,w22,w220],[w88,w301,w0,w2,w3,w22,w4,w220],[w0,w396,w2,w3,w22,w4,w220],[w0,w2,w302,w3,w22,w4,w220],[w0,w2,w3,w22,w303,w220],[w0,w242,w2,w3,w22,w4,w220],[w0,w242,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 237 [2158547894879453919,18355422228507229023,16068894034870874983,14895478884366465521,3312312184703680180,17504961751493631998,18841248481612829,12358515249660490544,7616494825501296811,17294052226071161964,16112553142224110716,16113929977965967362,16087765738609050064,16176938940285010384,17293935573022225185,54093722768323597,4463975630501642975,11745109511432187851,3724527425889301839,382698234792137972,1359976265753644894,16078746845474597296,2882465334208430610,14302063670053044384,17450390766590232102,17438099329026028178,437657305491657005,17523326096264867662,10590547894695288722,4463685491418652416,10591305870431416876,3929686603744]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w300,w0,w2,w9,w3,w22,w4,w220],[w300,w20,w0,w2,w3,w22,w4,w220],[w300,w0,w2,w179,w22,w4,w220],[w300,w185,w0,w2,w3,w22,w4,w220],[w300,w0,w2,w3,w22,w4,w212],[w300,w0,w131,w2,w3,w22,w4,w220],[w132,w397,w0,w2,w3,w22,w4,w220],[w132,w0,w131,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 135 [17333297167918509556,206920121953857837,206884773672491815,3310729425070013945,15055534357370024033,284904482388601915,13902616650726576863,11227741949454715919,11227744092654616051,11542161584121889839,16082686316731282399,15055796078645590034,16135345211301457132,17203820133314645266,14182080481781485042,11186368430717931006,4378025713810143170,14114036313584046815,3310711072575959597,2462500473227263762,8879989886731620731]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w0,w131,w2,w22,w200,w4,w220],[w0,w2,w22,w200,w4,w220],[w0,w131,w2,w3,w22,w273,w4,w220],[w0,w2,w3,w22,w273,w4,w220],[w247,w0,w131,w2,w3,w22,w4,w220],[w0,w131,w2,w3,w22,w4,w104,w220],[w0,w131,w2,w3,w22,w104,w220],[w0,w131,w3,w22,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 294 [16087471338963480050,5702164330899698978,12860917674584235822,8872667600935415085,8929545082666230495,17459820088574966540,11358691761185460781,2512940619817231071,17852025792887650781,3665889884974710077,17490887980233448880,1382027275612113981,17808127889675855794,3312806404588805604,899433341637196769,18283970621051075452,17786893850060337965,155479624098439040,13242748200117506546,17994237190736819927,3312881529547092781,3665845631755411347,11357236043490528764,11509506849144436831,9515533923005215275,2118018721503997030,514219028929194271,5850984589361541664,4765163408345547487,2932761309273579300,4774451407345284142,4674548676233013170,3311908102147858243,3313195239567678324,6603453487056771988,6612460675488498399,12477425858333826955,2680450103296664287,18393509999251763935,3823093786925466925,10064800638177203117,17461264170420884191,62342231176493]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w132,w0,w2,w3,w22,w104,w220],[w0,w2,w3,w378,w22,w4,w104,w220],[w215,w0,w2,w3,w22,w4,w104,w220],[w215,w0,w2,w3,w22,w4,w220],[w132,w0,w2,w3,w22,w321,w4,w220],[w0,w2,w3,w22,w321,w4,w220],[w132,w0,w2,w3,w398,w22,w4,w220],[w132,w133,w0,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 135 [17457978199708553951,1381038716095911213,3312207169693111601,16079308555831090965,5971662558500959492,16117111208893820408,6927384162414492242,18181840456524393580,5971743616482137389,445286837019553279,17578639323198408511,14722352906516772141,3297724764247171020,7124677353299718402,12686359750396751346,3311661813523164665,4463102561917919078,11885015913416941532,17585987337579946719,2118599228483711778,879896515490592]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w132,w133,w0,w2,w3,w22,w220],[w132,w279,w0,w131,w3,w4,w220],[w279,w0,w131,w2,w3,w4,w104,w220],[w279,w0,w131,w2,w3,w104,w220],[w279,w0,w131,w3,w104,w220],[w132,w279,w0,w2,w3,w104,w220],[w132,w279,w133,w0,w2,w3,w4,w220],[w132,w279,w133,w0,w2,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 174 [3612574430729002818,17700885913404306514,1387354224503797293,2403668831109586609,10096102742556930529,16222776549075450057,5841550638434031025,6130829648027542239,12491678176213293845,6563351805312457553,6176041866738643291,3311582587265963355,1779211221927649254,12491531456908973451,16959167583542097291,1904746601908347253,7124502547182515541,4563576960770483197,4858]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w15,w0,w1,w131,w3,w13,w4,w220],[w15,w0,w1,w2,w3,w332,w4,w220],[w160,w15,w0,w1,w2,w3,w4,w220],[w330,w15,w0,w1,w2,w3,w4],[w399,w205,w0,w1,w2,w3,w4,w220],[w47,w15,w0,w1,w2,w3,w4,w220],[w15,w0,w1,w131,w2,w3,w4,w220],[w15,w0,w1,w131,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 103 [8934575532956916764,8210087606893004592,14083301460330087196,1084537633695315649,5905261108469620946,14974978744115989819,2088840237357781201,3733761697004998132,4430165978008846876,17807111966146284720,2241720260353269665,2284159674203632103,3148670350508263]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w132,w15,w0,w1,w2,w3,w4,w220],[w132,w205,w0,w1,w2,w3,w220],[w0,w1,w2,w199,w3,w13,w4,w220],[w330,w0,w1,w131,w2,w3,w4],[w0,w1,w131,w2,w199,w3,w113,w220],[w323,w0,w1,w131,w3,w4,w220],[w0,w1,w131,w3,w197,w220],[w330,w0,w1,w131,w3,w13,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 203 [13338596802712295170,13741682296842994174,2106908284150530558,1005273445232898109,7915986106073275325,16127631955755654107,15852050551659769330,13669474695974584283,18287934246623658941,4471795489028554164,14896253886146048735,16074459420388627447,1440183654167000434,3104089825312108863,14371795175814197551,13589380945716165787,4307039578708172795,1048132746368037043,15685383703843253753,10060041972209105242,15505313755200051385,15397051464419281675,16658237827619272890,16130727753389132763,6557202289965129586,18292289821268982780,87809477368795]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w330,w132,w0,w1,w2,w3,w4],[w0,w1,w2,w336,w3,w4,w113,w220],[w330,w0,w1,w2,w3,w332,w4],[w37,w0,w1,w2,w3,w4,w220],[w330,w160,w0,w1,w2,w3,w4],[w0,w1,w337,w2,w3,w4,w220],[w0,w1,w28,w131,w3,w4,w220],[w132,w0,w1,w208,w2,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 232 [16919127557317344108,16131826592629375184,12989431130296795090,4971406881047891932,81048635385359563,16132542543830140673,13669470245701398914,15842534347156353245,18209178999295500077,4313106232382340059,3701099047088819931,7811268668324017223,17436233453119075948,2032132917910830879,4281862683344973305,16131824393788818143,16409651130606273232,12989431130296795088,4971407100091224028,6700331646612974795,1007012873916776393,9915005012620276,7405824835412106626,16254038783095307673,2256832487568282098,14178823648341430777,16355824711714515448,79905868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w19,w0,w1,w2,w3,w4,w41,w212],[w171,w0,w1,w2,w3,w4,w220],[w0,w1,w131,w209,w3,w220],[w19,w0,w1,w2,w3,w96,w4,w212],[w132,w384,w0,w1,w2,w3,w220],[w0,w1,w2,w199,w3,w200,w4,w220],[w0,w1,w131,w199,w3,w104,w220],[w0,w1,w2,w199,w3,w4,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 203 [16085453754752757807,13003094743813836240,7812725157168715895,11592101734360157686,7058344855026398907,5201086655746192927,13315953889137953820,13599599548907256759,16108121714555448132,14391473369254508418,15768589032474594120,13514049637838411978,13310306766512966587,10036470426241358007,12695492265986338132,863669339358563827,13065862171716146619,15121668467616919030,13367492168061358355,2387289724247453973,1910334843117661986,3536765239251099409,1742642929235333979,7727570227523936139,28843430931]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w0,w1,w2,w199,w3,w273,w4,w220],[w311,w0,w1,w2,w3,w4,w220],[w0,w1,w76,w131,w3,w4,w220],[w0,w1,w131,w2,w3,w204,w220],[w339,w0,w1,w131,w2,w3,w4,w220],[w0,w1,w131,w3,w200,w104,w220],[w223,w0,w1,w131,w2,w3,w4],[w0,w1,w2,w3,w200,w273,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 214 [17642870494694924157,15524290666914707501,13220230743037473299,1747642688165669991,4546596105675628305,17370998664443589631,3539760111712145876,12723477692226278235,6195651063079054843,14651431994506589691,9782517109982319685,10583350536734255047,13011707858502888946,8788975414742167029,2107432677864038317,2677269990405739231,2489236640350582101,4240941223959531181,15821954094398829485,10072632587916994747,13174943944938344671,13650687345080463853,15195072274224046013,12447312787141410783,15842464734925019979,13671762834216697341,6267284790990207453,61763868165906289]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w339,w0,w1,w2,w3,w200,w4,w220],[w339,w0,w1,w2,w3,w4,w220],[w0,w1,w2,w3,w200,w4,w104,w220],[w223,w0,w1,w2,w3,w200,w4],[w0,w1,w131,w3,w104,w220,w385],[w162,w0,w1,w2,w3,w4,w220],[w51,w0,w1,w131,w2,w3,w220],[w162,w0,w1,w2,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 300 [13672257040695652988,9809356137661570396,14323271491015294322,3312910658015436134,7747172427180462867,7916194745743892363,13650675052884063853,13680769305929432447,15852067871329784543,15834053473379003467,9438336940479695691,13483229683402103691,9436201487454221343,13514048222196330891,10039905322851738335,2558875318823205045,3993561977858274754,13008295371253199666,14639908017611350855,3313436223970916143,17489954246821601066,13524603372516082733,807476370911444146,2165653888101233714,4903218278391566517,7718069943764554001,6582874804197896539,13970720134643007969,7780930549513788433,13484915562731516411,17436649109876817845,3311592967316130349,11736102424825925466,4790191674839991030,7124435412971876644,4774429192379101533,12963194896466498]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w166,w0,w1,w131,w2,w3,w220],[w51,w0,w1,w131,w3,w104,w220],[w51,w0,w1,w131,w3,w220],[w162,w0,w1,w131,w3,w104,w220],[w162,w0,w1,w131,w3,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 270 [5006695278765102773,16099055560712400372,13066834480598047138,5029206134738695510,2538160563554048181,3429685821799999161,12746798352322616216,10859041489948352406,6598934075047385451,17777318606925305273,17778983035164805165,1034448310557079813,17372888111194510769,12787678332887083053,1698665293734942133,12890462204722979551,18109374302778736565,18138450013434983787,12731877063839963693,9430431666627292662,12818983959423597467,18137609272160512784,12731877040714357293,13168444705550153398,14424456420313266975,1958502573173423025,13168444770056593259,13527442683319213855,12889147049561256690,17811555304134898420,16073928877946117645,16138136831935774561,13484306007977826226,3395166543770495922,8067678960]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w162,w0,w1,w3,w104,w220],[w166,w0,w1,w131,w3,w104,w220],[w166,w0,w1,w131,w3,w220],[w400,w0,w1,w131,w3,w104,w220],[w132,w51,w0,w1,w2,w3,w220],[w0,w1,w2,w3,w214,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 292 [11181864722966248299,13499187719728773627,3312955442105899963,5917654241456037803,16126033408656356107,17720307694732180914,4129927162823368456,5995809503737411987,3509161062887599605,2789172289035744603,12809045862291035443,3312033981732236790,13072660357990157116,14234568574410904918,17777047893626415963,6598582057614103813,3313459153140895925,8948084865746582620,15392228164181213919,17922280144025431546,18267408689466686509,2200942911945428013,16769951104043449045,13271937633448471889,2895686061469736725,8133276126485723317,12979104808203122357,3714155838655623350,4842973653828022667,5693940931738168212,17433937673500030016,18383678259758221660,6014998616181658995,3312710093377214359,7811096851063282106,6600393]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w132,w166,w0,w1,w2,w3,w220],[w0,w1,w265,w2,w3,w4,w220],[w340,w0,w1,w2,w3,w4,w220],[w132,w0,w1,w203,w2,w3,w220],[w401,w0,w1,w2,w3,w4,w220],[w132,w0,w1,w2,w3,w204,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 430) (nx := stop_x_6) (decHints stop_P 166 [13462678806660513461,14042060168268002640,6648533125649588062,5975368289006437829,14304338917552572501,14219204189266208454,2819602423386039285,5434743534431048311,7201647188413669740,1232009715582451935,4677620836377530649,1106791473913945886,15503784782522482928,69362057131296547,16114435952775667486,16095783684426150098,4914630039134466514,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))))) ++ ((((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24))) ++ (((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ stop_d_7_28)) ++ ((stop_d_7_29 ++ stop_d_7_30) ++ (stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 stop_l_7_28)) (LevelN_append (LevelN_append stop_l_7_29 stop_l_7_30) (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 264 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w2,w21,w3,w22,w4,w220],[w19,w0,w1,w2,w21,w3,w4,w220],[w0,w1,w131,w2,w21,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 238 [12373353483287852203,13185255048448767131,12340127599294681003,13185056947365919599,4680374122145607526,2517516391440264960,8008208567335985887,3404989664765997086,5225317994794533116,2534954869191726095,4656712090361475807,1082006335217623327,16610170360745180772,15139825597589600949,5855994166595580883,2314953680385660497,15352845896525287202,4274287138864860894,12761706144170986315,9065780237244110812,2518113289840442737,17745309565352735969,14648273471089500465,12775900504820302283,13237236750016543772,277179821841179]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w131,w2,w3,w35,w220],[w132,w0,w1,w2,w21,w3,w4,w220],[w132,w0,w1,w2,w3,w35,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 264 [1715905551228458961,14996842825396457503,18291326764300359623,1231472203850939649,1314858613590791439,1500186107336705295,14393885876007514445,15122276593919274488,8955392342080257812,13312835893493280945,8985790357901008156,14184024168789630860,1705491839367826904,18159937639488231229,14632700282613941249,4549235001590346060,2211773105603624467,15860202118502878004,5479536108402361727,1083985634285105523,17523703460408789813,1496534127784195888,17638645997520261361,15330450170948045968,3527129457587163384,806419086435097423,2174981880259096817,1788223493736805131,3448614591460683740,15995544247926222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w3,w63,w4,w220],[w61,w0,w1,w2,w21,w3,w4,w220],[w61,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 281 [14558625398679800480,8862163387889769637,11550056072793084394,915877835792384029,2162870492036991498,5538500426825129931,17312101722738455789,12733008530476159040,5424144695894687932,17144585188471983085,1979080982960778189,9993676101185164241,6781135567293862212,17418956746511155632,365987845744897856,15354200559327068404,14042704956819955420,15893448336673807109,4681499539759281925,15831572231487167179,1947469614871735660,16262528057278050331,1953156773865176273,17586304760092160432,12689738230925471842,4679270572619779329,17135444713576688369,923309324236803565,884460080589]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w1,w141,w2,w3,w4,w35,w220],[w0,w1,w141,w2,w3,w4,w220],[w0,w1,w2,w3,w4,w73,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 288 [13247550203817369515,2267782164415825872,10095031374575093953,10092721195552092942,13793594272553989391,12732541598588430533,6848722192296971056,9013067132891633860,2722373332058775933,17856807144923509291,2296129427375619397,8346594076628670416,1086443095919240146,13946544545672062709,3135135623423282456,9291634525499113951,15952433836387149708,12838059060806070859,15171548664141334002,17643067452718599469,10725548843481718538,1008723626813934796,809739515098690942,3509250568009674931,16111061177389222748,2036921567614388192,10608609420291055861,5019536254472790265,4662135318664383301,3841487644856726539,17709831052882104499,4219603680743716264,7154824850675659531]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w186,w0,w1,w2,w21,w3,w4,w220],[w186,w0,w1,w2,w3,w4,w220],[w0,w1,w2,w21,w3,w4,w113,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 260 [8579766108661349547,142994850442178839,5533536132361483844,4891462197622706417,12916697504235175092,15417333459576408896,14177529062057427964,1221444431611107125,9475838260924592369,17344353095751982859,1609461492758700960,1086714479771733068,12913162907236234441,1789441209404019904,1530996210141433646,6850836032700756211,12901459095708617493,3836879903485115568,4563823450353873675,6832228422532421109,1071029676618354603,4680383485032729871,3310566842576654583,6851174460158083027,17927446028791056127,3313444548218457920,9795630390014505892,16087054753276314079,1081907023701652562,6984748838230686724,7373201750388244182]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w19,w0,w1,w2,w3,w4,w35,w220],[w0,w1,w2,w3,w187,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 181 [12714138625451432875,5960728014240919482,7445258927791612083,11389031581492705599,18424502173166579739,12896924497811119629,10664034497421529791,711814524400798015,4512793759518602160,16887560331768223184,6746398649092340233,5330756752358835023,723401710325161328,602767462073523466,2029747552826603527,15191221127261934303,15014163125194970581,13087191260199202293,1109777827753603520,7122940553626449074,193826262829]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w1,w2,w195,w3,w4,w220],[w0,w142,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 238 [1111066072487611593,17363265270202092751,13519541772397375733,8429840268378558223,8764270701679253855,8043699006212448500,17947391108067233683,6075671534275721632,13027669946627046324,5211955555734942971,17615725461011822027,12999446209348024672,8427848270067578548,3124418127162471669,1496533367255255311,10445187506823557810,10181718795165785932,3526725937199892751,17489768545569199058,1123411050380829981,5414655881932508966,17383089526117920559,2274711381403873072,2500327860866191857,15623756469835081311,6898275917600099624,10204928001206907638,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w10,w0,w2,w3,w22,w4,w220],[w10,w0,w1,w2,w3,w13,w4,w220],[w10,w0,w1,w131,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 279 [11217091327405431723,15147001728338495351,15150375030049234181,17667042796726934789,18065598600640057810,17715667450108948250,12730298435787336474,7357463840682613498,4396108196658437382,16097604438574001952,7336466079631173474,11954407384960790590,14988126713387435038,11796252007864586689,15407944669000870586,9048805796039285,14317543613736796848,1088781452490952625,1092993526002014194,3109492217586086437,3110627449217110751,15144352288818257675,1005061482331852077,9065198457986383310,18291326764552018735,1346984058373918221,5832521010755293431,1517585621530188591,3138079793546056013,18426694285319332063,16090734944414543860,5588084832328676256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w10,w0,w1,w2,w3,w4,w104,w220],[w132,w94,w0,w1,w2,w3,w4,w220],[w132,w94,w0,w1,w2,w3,w220],[w10,w0,w1,w2,w3,w4,w113,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 303 [12809813235887447244,13722713316293589842,13168440311984337352,10707695077586285002,12876385559603099636,12690033109489294370,11599467383513637414,556114948820434091,13516646741383383548,16986344910046245708,10720466853593472017,4114553899838323532,16968362298524643595,9942145712151838393,1497744951394179599,2291968339546149143,14668106095383859691,14679760857233034132,13754239247396609713,1246454870236051710,10447991659970498556,8499639465387289420,1087512867813581197,2291970879347695283,16966747234716144107,9224515507989837663,16119151844331642205,16139524738770481603,2220542573744995938,1130419797192675243,13623244903173971215,14033131759243427775,12708330640848395297,1004882300997973471,8277370922706364089,96]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w19,w94,w0,w1,w2,w3,w4,w220],[w0,w1,w87,w2,w3,w4,w220],[w0,w1,w2,w3,w22,w63,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 216 [3139597376454645682,13234701735606482869,8906285694128779697,2016238361257153526,12684507089389233490,18306556211039089843,12756083862058020891,16913619780298200054,8088441522127287746,16913457153576536235,14990489402389254896,12682277815231154869,6917619120497950720,2674894852304593067,11577067875694675231,12230258891193712810,2162238272279409615,518722123266465290,2089684318569390815,1815153426166496,419345956677312991,8277560103649673359,5433290661838128633,1774498143]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w88,w0,w1,w2,w3,w22,w4,w220],[w300,w0,w1,w2,w3,w4,w220],[w0,w1,w131,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 266 [12700414959131761563,15505315010742714842,1947326676231970589,1946031883487916059,17428960373620461595,41640845845721113,2302319618163152,17303094110972819952,8096346248074084409,16126015906152220672,506661345418936706,1319829775583239,4825553412283112966,3421878300459200992,17150885245605593844,4542780773048053983,1094444185907233248,15053298915044078056,1113076199908540663,15140386231529978101,5835859033901567777,5832374256107726095,4594285100421287548,7874031540421742834,16931301445958753243,12610123490092568332,14933124016915357183,5433277250330816520,17686444750158218827,9358421936930165805,16093883206562491892,17849125216228283778,8932658897869540249,334401064379]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w0,w1,w2,w3,w22,w4,w104,w220],[w132,w0,w1,w2,w3,w22,w4,w220],[w0,w87,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 263 [16577693470303839759,11597021995184748976,6150244994010283844,17843533673152068111,9358375534349054880,3137667796129291766,16125188993974223540,7930259032480806273,12746251532720181983,50390550977426235,4362837909921980163,7256625946769197884,862283863994470299,3526830686438552335,180921101461065591,4403718409886236608,7256625427288883452,16217264418894242063,17492520891046903584,13038819166655540016,12442562287016816883,16130193538341974748,10164109862580912001,16121538609084329915,701081370693062368,1809878259257227727,12685147640024445611,16117038492398168842,18065505868605734034,8842545214423113553,3310146727615651968,17645208894528577785,16080544332051941661,66064289921704610,533397860851566]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w0,w2,w3,w22,w63,w4,w220],[w88,w0,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 217 [17004626681142632266,17312101600174489840,11171774784051280157,16080698377785449972,16115464822008443809,2161407724252802722,16068914887423482506,11105299300540549265,12889103817165157087,4680383135646305492,4679311414035063263,15407340840188461296,17079816782918835969,16089587816940305616,2253121285919732401,12817223972079721681,3233266622567924917,11176558952280169883,2097891231816601600,2103096222341211151,5414648185236938525,1993720218309830173,15014346904491990514,13533065099563097861,2003242080980901361,14988021138277136703,15920719321794150865,2454229537429138930,15014163124093520191,1126426612630095317,10662622870850879967,39713829391]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w300,w0,w2,w3,w22,w4,w220],[w0,w131,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 187 [16184529714908432816,13969917558013238257,16177053490012233209,17726173288911998450,919261277744914242,16083272313782148592,3457671531604410049,17527674802410554356,17941838799281453,4553208621368926014,9291659467814449712,13900377275801501938,8899385609058943223,8715170026470510445,15122820354244354319,15122808857081678884,12717353847218839029,13670156466196917751,13889677447087868708,2157834647925546791,15122961233601552156,17849893027504336377,1084255273347099949,14393724001102907317,1958493807701378768,15691349775062049247,493071280965008822]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w2,w3,w22,w4,w104,w220],[w132,w0,w2,w3,w22,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 209 [17681402682516915727,17537284398220906080,6987813525827292768,6201328105785177615,2158593064516318292,3656674605261774733,17789464010775544767,1097818670929493549,4348282355073168218,3576666505214473157,2158082741980900851,10082748116737393451,4085819366481542204,2753022929635160892,12758434901216268187,13991607081354366761,1017250367710334642,6986137660366385618,1221159140543147106,18352415940019286542,1013588921783893520,11664092902692294620,17563818159655477035,14032704014422847005,3188182463971908650,15982920771973595843,2158290876431408632,14828887708188925756,240701]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w279,w0,w131,w2,w3,w4,w220],[w279,w0,w2,w3,w4,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 217 [17397775833430300625,1084330606660096336,5834625870773453045,18064308592773756113,16076363936464580365,899901695295689456,15620685764541381757,17428171333049384375,9782030648142277782,15807985496357003148,869406664935387467,18366487894412279676,2081471772719414813,14467744262185603547,15622345837991351504,1097783563199827092,17975450463774531834,6684406971542784416,6684403807705587087,13604688211423590860,14760826572203986778,13771536832171708220,9087699873468128756,4543557044631108089,4348600632877314783,10040974640007071109,6236240602870706889,1699429451]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w132,w279,w0,w2,w3,w4,w220],[w15,w0,w1,w2,w3,w13,w4,w220],[w15,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 264 [18064344035378655601,8005910061897006987,10282493294710534345,14173192706049505785,3527094631572750701,12399271315347411215,10086021454087590671,5542607522223616332,14179794173515527369,17984828153885800669,17500898120754651129,3236729817495874578,14612453307388324652,6727674741530042029,12948343086638723080,11555494767129506996,17293853380457008308,2043826029903789597,2025738152602034655,17442190809814327085,13428659478508465693,6733005140222500268,800534590394429470,1108690014775079391,11577072583713027250,917054175824957502,11574257434813816125,17433960848682950816,3310642644691726109,418884384868740559,2373976641086279773,45]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w19,w0,w1,w2,w13,w4,w220],[w0,w1,w131,w2,w3,w13,w4,w220],[w0,w1,w131,w2,w3,w113,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 259 [2676760955044647506,2420956314106717109,13167597652033031348,4282657110995943359,12824863898471776782,14646342272724100022,14636201052516073019,8210830125507948091,1006515723812937675,6853898657518903167,13889865547949142480,13817746378349202192,4810621447717028546,12736879188954624948,13597541329226753986,12736393218388506332,16130688474277415751,5579711439018245588,17879256401969282575,16121622197295877901,18123040088941263088,2237024541133966460,13326397430918221304,1116644209630377693,13695226502229064638,13893058444908098815,17500954046684193015,13176986994845101555,13293513448047689904,13670353347486432767,14394033032691760564,795904710102790320,868189619222334459,13276450543517924539,468692368829]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w132,w0,w1,w2,w3,w13,w4,w220],[w132,w0,w1,w2,w3,w113,w220],[w0,w1,w151,w2,w3,w4,w113,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 254 [876796612974919626,4903307475316557836,14649131839802526523,14632972273111326540,12892450887863049713,13991218172926275822,15905504630248551106,13771439006204616143,13974867276884653020,3207420601201587091,14064939013694731019,16428503290065205378,17356804786644712479,13766940819393023483,807202058051464427,1008184868869221596,14897835271633387455,810155262276268738,15916841269736890259,3509160680469834987,3232648490971286283,854800934875368236,1139144611280763587,12734367540821671869,17330973902529039856,868345862150999837,868213091611906225,863489948450349256,12902263431268875211,14966221464729750320,13242765094686277831,15834053224733334973,114623455]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w0,w1,w151,w2,w3,w4,w220],[w0,w1,w2,w3,w4,w197,w220],[w160,w0,w1,w2,w3,w13,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 298 [17489098143005871601,3110618117075357453,12731877046905522114,4570550879190365910,8003526725859219240,1711580115887108624,3182680244433105163,9291638243177794690,15808318648209647628,873910268891279947,3292741741793423996,8965958826227170413,2301895134798376301,16072783797125324703,17344218955670340549,13097324467059678989,14839606223323467248,10647570669234276531,17974722871187182908,812131773592497949,810844994379123659,4337903483982232756,805080785770034117,14173784862484579211,12425427687802450099,18196938067348488128,868346466719501324,18189980875499453252,3182935284272581409,3241653839192890553,14684906859344428011,3817975155807530156,18378624723572274187,3887812443962796]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w160,w0,w1,w2,w3,w4,w220],[w198,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 225 [3873289965721925059,1221453012904632215,4039459534853909548,4326614449729487560,14337611580299783267,18096022334845194783,12912029806652996719,11272471026962451904,16946080863278315979,15896244071347456825,3509160680469834987,16995648952215522059,15919060210487669443,8429636786242524,15155441169533760178,12910741699947079443,5416076298806502338,12832513886723124188,3236728200461557234,18072312755649506092,1233988358891110429,10606517171960073906,3653240782281513665,14068890929761137330,264654432254152370]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w330,w0,w1,w2,w3,w13,w4],[w330,w0,w1,w2,w3,w4],[w19,w0,w1,w28,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 179 [14175583148892462155,5448312571670676665,13384695123450662300,18433467244258316771,14141548849323249051,13894954229586715569,13817282796490464753,12618523012191007203,2178558300030455764,17428928132574994429,14538949729670908751,14174485789227467961,11236723731124044985,980642161887092283,2805975542942076363,14658968236858896141,2441428064693645791,17366003309470359984,2003519014857429312,9800316691328131678,5425495396543738895,66970501696655419]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w1,w28,w2,w3,w4,w220],[w402,w0,w1,w2,w3,w4,w220],[w19,w0,w1,w2,w3,w4,w41,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 268 [6633269383567356336,14780280721166589467,12699409041295478299,1946697432632721841,9348575740925319936,12806619920117204763,1293952634335205121,17324455782665606861,16091732016345652032,292466652163660291,16059516162203780111,4592301636478262316,12858125641032607180,3151314334235280075,18176271279758556598,868205357655859651,18282036940880182140,1301866020177911837,8870059058133011468,3148715569628126641,8898000688029479547,7889140495433887100,3108298667184010539,4348431827718582827,17776188333588425557,2186128528208834605,16092915651989123762,4261065333856296400,3885899]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w1,w2,w209,w3,w4,w220],[w19,w0,w1,w2,w3,w96,w4,w220],[w0,w1,w210,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 299 [7718096766595358492,5027902854630427828,14106734313059239115,13411491120641194835,14051757763498876411,13002386647856433331,14106335337293924172,13964450551255815105,14212311196677747139,7729587495402978115,4343814458493875403,13118783970316141509,4344643830559079606,10040974639930631243,10111343312024386699,12852067937775669941,12804496057397605042,2158916229983326655,9621240099269268800,13065552933407481685,13021230000346858882,3124409182317567763,17488087744213483999,12881085151121723421,2160265246256643006,3393221534227934288,3183177563916543765,13955559796550578881,12880906453905095469,9421828551573471886,14033900080412208226,13527444095293402146,16946178076056496834,62114353316162524]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w19,w0,w1,w131,w3,w4,w220],[w19,w0,w1,w2,w3,w4,w104,w220],[w132,w99,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 245 [3107768374973506226,3101997365218542113,12884866637906489868,2413222503730847970,899922950638133035,15815915655229439101,2383112240448799199,5188060442090586305,901367627242534577,15050795945539650091,13891287993451010861,15336945673371174848,13084411969834696116,1005803772460684626,13168440327318899615,383869204113857361,6134662121419795205,12836813113896275445,14178391284308554931,9779478681377620159,13021230007248759852,13520352868210701507,14830000299837188897,13024608888069933770,13885937692971084795,13239369849873611700,14612718182302692046,13]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w132,w99,w0,w1,w2,w3,w220],[w0,w1,w131,w2,w199,w3,w4,w220],[w0,w1,w2,w199,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 276 [12393841044683415403,13024620974191591179,14477713996996725691,11670178779254536909,13483827836637433019,13527888298022723807,14612718177297285836,13793202585366357197,12392433716738313914,13165376054832913484,14611030358297330382,14613563633054956996,14996738057951952330,2440108709800702231,2500079588692792591,2169529616743610610,15099470447370231575,17378003725990382877,1232019132213493549,1247770606665736111,14407542205238590331,13913818405640437016,14996729232101409269,9007753238404727287,2149580211050347916,1481491799489713423,16221838662085702927,16417614121120386320,3310574472823435632,3312420417521107360,1767095518076116912,1292849138751816975,16108360831867805025,5610884035913317874,1301077388]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w132,w0,w1,w131,w3,w4,w220],[w0,w1,w131,w2,w3,w200,w4,w220],[w0,w1,w2,w3,w200,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 292 [12884849047810024114,16080988435632943634,2286468726333842963,2251786558492519214,4592316195350117298,3709580705074781681,17580366152733593467,6408940108604374159,3509283860371150735,3148800026947468155,14479841548456931647,14479424351431078779,8042645753569014079,18261953376245496285,13519102591389679574,14974201489264423647,6556962739807260864,13478183827141278651,15978128107843882620,12830205731559050278,13475102119127663282,8915855178989249211,5601839651619606028,15335058958846909405,11316556490448761577,6673726606816353660,15832929436456910191,18003209251485842870,17349782267021204743,17842431025638886685,17515307615282733357,15832924777520906541,14028959987898629558,17350254093595107527,7916162034371875117,899607273339030540,14415473121638055099,13670228340562967431,15451177744144924084,115195318]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w0,w1,w131,w2,w3,w4,w220,w385],[w0,w1,w131,w2,w3,w4,w104,w220],[w0,w1,w131,w2,w3,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 260 [15977565381251168015,15946434900930705373,15843063000502033741,15801913640428089821,7795120531606031323,18136767271875267915,5561296977120686381,1043669067971174107,13604846485942139867,13699768833267594683,10443319211441249205,3138106845673685727,12806848319027991007,5024699067091086096,16203823371240127412,12910362989841398704,3155769326376287042,7745078089516889483,15842341376739740450,6620839773893669197,3109090000329450162,6620841507443958261,1237961630975917599,16074106125237377826,1544204645794968705,1449905173879868596,3110670312848667275,12477418666089177035,12879093489457638580,6110053783879994184,7730631850248049375,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w1,w131,w3,w104,w220],[w0,w1,w131,w2,w3,w4,w220,w403],[w51,w0,w1,w2,w3,w4,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 197 [2286522262009884251,13699769391613343166,10041868275716710901,6609977552900832799,15555960170586931679,18163825832126100922,18075396889676337453,3314107127692984621,13506627303591043057,3313200108736851339,13311189945547939602,1006290132257337528,15976482147375976381,15784797207794683383,12406252718130060763,7405824633621699387,13599943831126399787,8997025535072981570,2453190604639403227,13355781057859205580,17972626652275095894,7753452995956820464,3717301338369294095,3312710478514402201,10817578401395415489,7752734837013321401,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w51,w0,w1,w2,w3,w4,w220],[w132,w0,w1,w2,w3,w104,w220],[w404,w0,w1,w2,w3,w4,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 283 [6674070129065155788,17422755250130972857,7733294059868879121,8736308243927178911,14742133942680905535,17361883206707367695,2291471279021059020,18216795972641463494,2060783256266018709,9358375542486792651,11599315068671102871,7718151588037660569,17375977601959900703,4463564359760204077,11052380796232351682,4572268661661114219,3110863500619639703,3323422514262122575,3109108885780386347,14646286869733680882,5715155613688081188,13843484917061694256,1316225377657876559,3509172697890028959,4802791047577087481,3509241048795886658,8045387881774198261,14712081434949126970,4340441691282183673,16149344981938813877,18426213356859542340,4752058197817125744,12843206669487193148,10035299780579238578,14323173414376520763,102]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w166,w0,w1,w2,w3,w4,w104,w220],[w166,w0,w1,w2,w3,w4,w220],[w400,w0,w1,w2,w3,w4,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 251 [3838286701975221708,6141881540555256771,7734312695203008363,6072740557607915151,4477667775839657739,3311565454216738131,16786425218741930850,2512823652330671979,13498349685159098039,13885659245828945285,14291245174991927378,4350071981397201644,14884128265296727695,13604969015631476412,14716704025447547848,14108870246634669372,3312032236222896316,17344807120635420593,6036384679378379309,10040974639537107909,14318719805198974091,14234546074251841436,12913524972554310595,13190774413394491068,12732836192480792054,795784932054447792,6141866714159385451,10030843221031193516,60]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w132,w0,w1,w76,w2,w3,w4,w220],[w0,w1,w76,w2,w3,w4,w220],[w132,w0,w1,w2,w3,w100,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 253 [4412721757531414465,17436843755441320209,13916669911860613540,17429649346235471055,14893985751916286219,1373476049720044319,3526877717555167660,13546763637338623052,5529294175074344012,5522808198988086257,10181719534974518473,1217046332453043597,1373370226373948175,3526653797320298681,14417099753545347313,8181439093607065855,5444114697700876537,16076248817659860145,1788231684047609090,10201472153805279117,18158777645510951161,12853622924081368875,12878059537670349518,14178105467507232192,18378610713437533391,3440954758150564908,13988374930521205794,14054380657740811058,15164637036770]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w0,w1,w2,w3,w100,w4,w220],[w132,w0,w1,w2,w3,w4,w220,w405],[w132,w133,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 256 [12686377495868661775,18352185167131516402,6629563710563965952,67747573168732703,15852935747413531900,12875808909675196639,8074931231125586638,2512905199341178876,18072329303500718330,3236728097079024640,1431911098378008590,12455887010776924342,805277004049734828,16995718427860282603,13458686982561710264,15901274447072770756,3107076309180729103,13982317072121351131,13818748845953919197,12422322823916739266,1021064886585494956,16942168909824533003,2466499096465959852,18173728705419918123,13313414317452877611,18163848825066510263,18092309627285876523,13992327524499272123,13420669319785401037,2386340154916447218,2157990360876454367,1367881573074067246,807476370718272459,13497487176215867695,81532072239]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w132,w133,w0,w1,w2,w3,w220],[w132,w0,w1,w2,w3,w4,w220,w403],[w404,w133,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 219 [16080993155008899883,13484095224656110097,12975699743528366779,14648277604646928207,14648840555537828673,1891410624319388485,3412109079155647554,17379289747123274481,16138682186214809885,17366708485732897761,17659446753801421330,15624800145110404882,4916713273943599976,3155859695435433670,15195390663149260204,15108478169583896792,14041146890959637192,13460901733316870381,1005375512796965947,10103278150089826102,5849915300605985247,8875200114960105951,13814353112086286148,2466683947690294118,17469708609442465478,2158352179441426461,4697020420223388640,5575412]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w0,w1,w406,w2,w3,w4,w220],[w407,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 223 [1287795693149289937,2814515720151134452,8138205802979433547,8276943538735520875,15934260027018649041,11303223424515480651,14539911755474946891,7092562547790552105,5414651346435497771,3108813888294758044,14173473763365138955,16481426158106821817,16072041098384816577,10202682609898304785,820614804224317651,4056507661389674511,7621413605386439499,1138127547485705999,3706731572117159863,15676357726505245707,10176247427863645592,11262267140375088531,11298136393979218844,11284958277233560395,53758824029771]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w0,w1,w2,w408,w3,w4,w220],[w0,w1,w409,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 264) (nx := stop_x_7) (decHints stop_P 217 [8138504870502987535,6661094405504191668,14174536528471805108,13506566103542053321,4907864335908096924,13357426307756399644,13482762373990312388,13385857302545517468,16481428287093717940,7190079331220605761,5434092408133083380,2183010292949804062,2409699379797248924,12852271643067624284,12876478491064740642,13191038296152197572,1668823100894263755,16844784292957680013,14174158199402075313,13385433238513339177,7552834706214707844,3009083794562698082,13020675885097529931,11262267488267422500,11262267140375071644,10242891]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)) ++ ((stop_d_8_13 ++ stop_d_8_14) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))))) ++ ((((stop_d_8_18 ++ stop_d_8_19) ++ (stop_d_8_20 ++ stop_d_8_21)) ++ ((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ (stop_d_8_25 ++ stop_d_8_26)))) ++ (((stop_d_8_27 ++ stop_d_8_28) ++ (stop_d_8_29 ++ stop_d_8_30)) ++ ((stop_d_8_31 ++ stop_d_8_32) ++ (stop_d_8_33 ++ (stop_d_8_34 ++ stop_d_8_35))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)) (LevelN_append (LevelN_append stop_l_8_13 stop_l_8_14) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_18 stop_l_8_19) (LevelN_append stop_l_8_20 stop_l_8_21)) (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 (LevelN_append stop_l_8_25 stop_l_8_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_27 stop_l_8_28) (LevelN_append stop_l_8_29 stop_l_8_30)) (LevelN_append (LevelN_append stop_l_8_31 stop_l_8_32) (LevelN_append stop_l_8_33 (LevelN_append stop_l_8_34 stop_l_8_35))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 100 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w1,w2,w21,w3,w4,w220],[w10,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 156 [18415126487221580263,17711179108900973560,12974778137324785656,7419951345105107194,3420293664787611254,17586314638164737650,9358422589022715699,16643720700599672429,10511147671815780687,16125991625071197362,17586301406902380817,13786351660318488861,16668657148235019228,3403950689308607953,10511211268319053269,16620848838685684697,3146833051056283253,13811235674704755903,8603683707457108668,17715163430465786615,3128589139891268533,17713191740552221151,103777715576283]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w1,w2,w3,w22,w4,w220],[w0,w2,w3,w22,w4,w220],[w279,w0,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 172 [9808447976471377783,13096724683376068763,2519613798281012201,8608762104713312119,8536427485153688991,11961489738774251127,6875340699155382751,8207416824541730300,11664105460174612599,2158809576247421172,9838597729079125649,16734078489660382875,18276133983993427953,6967595388316540807,11664154708535556923,13171373022725676538,16683557760020145075,10021036574379997879,12762632600403553054,10948787695695028070,16725915681713287791,7781]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w1,w2,w3,w13,w4,w220],[w19,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 167 [9416792599806391018,3095602604864293406,17560575839466136239,4506801047574821674,11862258181837147002,9359519759406109151,10024433118226435870,4484365999259623371,12464751966600056712,18211905591863320523,13510533055415794636,17708630801370567923,1971480676875349818,9735466222019901943,13823795204358688542,4295341118130156209,4247931486103331766,12947597271585729307,12746228935583021809,6553216742537765873,10110449779922677531,13969932041374870408,16408276171384167932,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w0,w1,w131,w2,w3,w4,w220],[w0,w1,w2,w3,w4,w104,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 222 [14415829958578731023,17892621553557800181,1118291353033772932,17892661616203236600,1118291627844587392,17866852248387386840,17527817288747283727,18185267787355983627,16858397326894763911,15947526379953781583,9277784010937718031,13511023731089537439,17734602336738606799,16072485907090684828,5544088426886903985,18137806779855524319,2157450526362426860,12402345685474729851,9015641158197985036,11598474541760765371,5702953573063374351,13118770626633359602,6985732992170665200,17460275851790584668,4350743661776342820,4353566935554781775,4334426636743998815,11600870079816841743,1797322704144756919,14973127617219747644,6871681543719941058,2160798458047754416,4340389206691069698,11460398587928591371,2178782474633446342,14105004910910197515,7190495775540601795]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w132,w0,w1,w2,w3,w4,w220],[w0,w1,w2,w3,w4,w220,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 184 [1509463778334720271,13010680482826141967,9580967489681969906,3190504286838126636,14325784192169144504,1086758458589037241,1220843925356359921,3175303059185159979,17370125313363996943,3526687450501041940,1656866356226751535,7129395087882580751,1120605717541679887,8010544926912858323,13769788844677656758,14919067175431567572,1005087089053070017,15555959828626877695,2440793753763389032,8138604720168231858,6673321352342151647,7071178752604740683,4280238678366108478,13972078962352082750,4288466872094633577,13807926636876904462,7374677348488362436,156]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w404,w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 71 [14538942455125662795,13275316919950861769,13466290224544580323,3344422718148299204,16407377668357355279,2440793712605753585,16409118385254286947,11269810356532867763,208919434396677734]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 12 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w3,w4,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 12) (nx := stop_x_9) (decHints stop_P 44 [17808349081098321500,17805534783250059059,8037341363675031303,12612883484372866302,7386950364343826532,106428079]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18431262451687795339
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [4, 12]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 20) (p3 := 53) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127419__k13

theorem PEqualNP.Outside.V_meta_127419__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431262451687795339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431262451687795339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127419__k13.upper, PEqualNP.Outside.V_meta_127419__k13.lower⟩
