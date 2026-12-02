import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127371__k13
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

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 14757395258967641292
def w1 := 16204198715729174752
def w2 := 15914838024376868060
def w3 := 17361641481138401520
def w4 := 17216961135462248174
def w5 := 2459565876494606882
def w6 := 11574427654092267680
def w7 := 5787213827046133840
def w8 := 12297829382473034410
def w9 := 13889313184910721216
def w10 := 868082074056920076
def w11 := 3472328296227680304
def w12 := 9838263505978427528
def w13 := 17506321826814554866
def w14 := 15046755950319947984
def w15 := 17651002172490708212
def w16 := 12731870419501494448
def w17 := 17072280789786094828
def w18 := 5497853135693827148
def w19 := 14468034567615334600
def w20 := 3617008641903833650
def w21 := 723401728380766730
def w22 := 16927600444109941482
def w23 := 3038287259199220266
def w24 := 12153149036796881064
def w25 := 6076574518398440532
def w26 := 4919131752989213764
def w27 := 18085043209519168250
def w28 := 18229723555195321596
def w29 := 12898506148373639936
def w30 := 13402917003337972224
def w31 := 18374966859414961920
def w32 := 1157442765409226768
def w33 := 13455272147882261178
def w34 := 9982943851654580874
def w35 := 6124988953138320640
def w36 := 17294086455919964160
def w37 := 13522827173100698538
def w38 := 17149969068787297792
def w39 := 18062524867779689130
def w40 := 5711777382218878788
def w41 := 17279449533789302732
def w42 := 12610271374108307200
def w43 := 14916149568230969088
def w44 := 12727366751153598624
def w45 := 3674993371882992384
def w46 := 1224997790627664128
def w47 := 1080880403494997760
def w48 := 5764695485306654720
def w49 := 15982393049595305420
def w50 := 11596945995831746800
def w51 := 3458817291183992832
def w52 := 13902824189954408688
def w53 := 18216212550151634124
def w54 := 18442521884633399280
def w55 := 67555025218437360
def w56 := 57646071807790284
def w57 := 18229445395933298688
def w58 := 18442505391958978800
def w59 := 18229670572478745804
def w60 := 17577549349719638016
def w61 := 17361376567555522560
def w62 := 17577814263302516976
def w63 := 3689292520605548544
def w64 := 17578658688232845552
def w65 := 18374686483949813760
def w66 := 71209853409623292
def w67 := 18445896337359437052
def w68 := 18432332555757604044
def w69 := 18446462603027742720
def w70 := 17578393774649966592
def w71 := 18378077429350272012
def w72 := 18226067696211984384
def w73 := 18389041707765399552
def w74 := 1084254856221035532
def w75 := 17365032426538859772
def w76 := 14754057296283758832
def w77 := 14973568041131756748
def w78 := 18226332609794863344
def w79 := 14699749187159851008
def w80 := 17364979443822283980
def w81 := 3674937296789962752
def w82 := 1081128824403456240
def w83 := 3688501078391795760
def w84 := 17577817561837401072
def w85 := 287948901242044416
def w86 := 18230289820863627264
def w87 := 217017207094444032
def w88 := 936467247734390784
def w89 := 220394906815758336
def w90 := 18226345803934399728
def w91 := 17582036387954159856
def w92 := 3746713415867891712
def w93 := 14699973487531969536
def w94 := 868913253308104704
def w95 := 14771525306237779968
def w96 := 18230554734446506224
def w97 := 17577830755976937456
def w98 := 14700029562624999168
def w99 := 18226349102469283824
def w100 := 1080863910820577280
def w101 := 18442240478376099840
def w102 := 14757170082422194176
def w103 := 18158790778715962368
def w104 := 216176080698999552
def w105 := 71776119077928960
def w106 := 17510262536618963712
def w107 := 1085086035472220160
def w108 := 18229710309516177648
def w109 := 3675217672255110912
def w110 := 922126094231669964
def w111 := 14902075604643794638
def w112 := 1084258154755919628
def w113 := 18432388630850633676
def w114 := 14178673876263027908
def w115 := 11719107999768421026
def w116 := 17316340571271331840
def w117 := 17316604797659443280
def w118 := 17352581299164987584
def w119 := 18398611856975790080
def w120 := 1152640029898506240
def w121 := 45300909867069680
def w122 := 17678035916428738560
def w123 := 17316605484854210800
def w124 := 47850746051952640
def w125 := 17294087486712115440
def w126 := 12249978636421081770
def w127 := 5832249823330324560
def w128 := 18419722480234004480
def w129 := 6872211557990727680
def w130 := 16131837570565786828
def w131 := 11601167776886005920
def w132 := 11529391657808076960
def w133 := 18437117630362799308
def w134 := 47851476196393130
def w135 := 17364192047467724970
def w136 := 11574515958619894000
def w137 := 18398892232440938240
def w138 := 17316604454062059520
def w139 := 17678299799219466240
def w140 := 768438411859724970
def w141 := 11574251045037015040
def w142 := 723578337436019370
def w143 := 18442520853841248000
def w144 := 67553994426286080
def w145 := 17207390986251857646
def w146 := 12252793386188843690
def w147 := 768437724664957450
def w148 := 18420003542893920160
def w149 := 18397485201154441040
def w150 := 6196671613727866880
def w151 := 12249977906276641280
def w152 := 17339123139398922400
def w153 := 12297641735351828480
def w154 := 6148820867675914240
def w155 := 48038393173158570
def w156 := 18422818335611355050
def w157 := 18446727516610621680
def w158 := 12659524727630441130
def w159 := 18446738554676574970
def w160 := 18446744009285042160
def w161 := 281406257299440
def w162 := 4222124651642880
def w163 := 71777149870080240
def w164 := 18379188984066604800
def w165 := 1085102528146640640
def w166 := 18446742978492890880
def w167 := 17365863605790044400
def w168 := 17294102948594384640
def w169 := 18014673391583296000
def w170 := 17361657973812822000
def w171 := 17721934948970067440
def w172 := 1152654100211371212
def w173 := 1080877104960113664
def w174 := 18374910784321932288
def w175 := 17294089754454848256
def w176 := 18442518586098515184
def w177 := 17510259238084079616
def w178 := 864707621330882304
def w179 := 17524614461899665408
def w180 := 280375465148160
def w181 := 18446687779573189836
def w182 := 1085099281151364108
def w183 := 18374950366740541440
def w184 := 14757448241684217084
def w185 := 18374702976624234240
def w186 := 264913582878960
def w187 := 18014674465325120250
def w188 := 17365598692207165440
def w189 := 18086362279875422890
def w190 := 720763587668257450
def w191 := 18378908608601456640
def w192 := 18446479095702163200
def w193 := 1081144286285725440
def w194 := 18301784464964780032
def w195 := 18446744069414584320
def w196 := 11719105792155230368
def w197 := 18420285430187556864
def w198 := 14323248256506029670
def w199 := 17723071912712929280
def w200 := 17216923606038006988
def w201 := 5787390436101386480
def w202 := 144945259259032306
def w203 := 17506056913231675906
def w204 := 18384256633160204288
def w205 := 18085032171453214960
def w206 := 723390690314813440
def w207 := 18374392862805521652
def w208 := 6076751127453693172
def w209 := 16493382798026228804
def w210 := 5642522443304027204
def w211 := 11718929183099977728
def w212 := 17867750050775891968
def w213 := 14323354221939181254
def w214 := 18301793295417542664
def w215 := 578721382704613384
def w216 := 12152963597288865792
def w217 := 144680345676153346
def w218 := 4268005072857399296
def w219 := 18301797710643923980
def w220 := 12153113714985830536
def w221 := 144689176128915978
def w222 := 17940354033390252272
def w223 := 16493524085270430916
def w224 := 17506319619201364208
def w225 := 17651011002943470844
def w226 := 4919281870686178508
def w227 := 6510792164482153210
def w228 := 6076759957906455804
def w229 := 12587011257156897804
def w230 := 13455119822572105776
def w231 := 4268016110923352586
def w232 := 7378810217756544204
def w233 := 15625503824382849264
def w234 := 16493532915723193548
def w235 := 1012760212119882764
def w236 := 6510781126416199920
def w237 := 2893606913523066920
def w238 := 4340410370284600380
def w239 := 144865785184168618
def w240 := 18375530539512954794
def w241 := 144856954731405986
def w242 := 18420566492847472544
def w243 := 868294004923223244
def w244 := 14902110926454845166
def w245 := 11718966712524218914
def w246 := 578862669948815496
def w247 := 144715667487203874
def w248 := 14178532589018825796
def w249 := 17940362863843014904
def w250 := 17940089119807373312
def w251 := 17940239237504338056
def w252 := 11574438692158220970
def w253 := 1012746966440738816
def w254 := 1012762419733073422
def w255 := 17433715636587003904
def w256 := 17216698429492559872
def w257 := 18374388447579140336
def w258 := 1157690018086580464
def w259 := 1013009672410427118
def w260 := 17506054705618485248
def w261 := 18384537154654240546
def w262 := 18302049378547658992
def w263 := 17506092235042726434
def w264 := 17650732843681447936
def w265 := 795729759346294784
def w266 := 13527405908887011328
def w267 := 12731676149540716544
def w268 := 52635820657147904
def w269 := 17650807902529930308
def w270 := 17072020291429597184
def w271 := 17072245467975044300
def w272 := 6510615555426900570
def w273 := 17072196900484849824
def w274 := 18084767257870336000
def w275 := 14901848220485156864
def w276 := 18302009641510227148
def w277 := 578937728797297868
def w278 := 9838113388281462784
def w279 := 2459528347070365696
def w280 := 14901859258551110154
def w281 := 3472540227093983472
def w282 := 18084778295936289290
def w283 := 5497994422938029260
def w284 := 16927554084232937664
def w285 := 3038240899322216448
def w286 := 4557361348983324672
def w287 := 9982791526344425472
def w288 := 12153140206344118432
def w289 := 9982802564410378762
def w290 := 3038251937388169738
def w291 := 3616990980998308386
def w292 := 11719116830221183658
def w293 := 12153151244410071722
def w294 := 8102099357864587376
def w295 := 8608349214746279936
def w296 := 2314885530818453536
def w297 := 15986934255957377024
def w298 := 12659337080509235200
def w299 := 15987159432502824140
def w300 := 17723336826295808240
def w301 := 3472275313511104512
def w302 := 14974187289516638208
def w303 := 2459715994191571626
def w304 := 9838301035402668714
def w305 := 13889366167627297008
def w306 := 18084954904991541930
def w307 := 361695345157406720
def w308 := 868068828377776128
def w309 := 14974412466062085324
def s0_T := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w3],[w5,w0,w3],[w6,w0,w3],[w7,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_1 : List (List Nat) := [[w8,w9]]
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w9,w0],[w8,w9,w3],[w8,w9],[w10,w8,w0],[w11,w8,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s2_d_2 : List (List Nat) := [[w12,w4,w3],[w8,w0,w13],[w8,w0,w14],[w8,w0,w15],[w8,w16,w0],[w8,w17,w3],[w18,w8,w3],[w8,w19,w3],[w20,w8,w3],[w21,w7,w0],[w0,w22,w3],[w23,w0,w3],[w24,w0,w3],[w25,w0,w3],[w10,w11,w8]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 15 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w12,w8,w0,w3],[w8,w0,w4,w3],[w5,w8,w0,w3],[w26,w8,w0,w3],[w6,w8,w0,w3],[w8,w0,w3,w27],[w21,w8,w0,w3],[w7,w8,w0,w3],[w8,w9,w0,w3],[w8,w0,w3,w28],[w10,w8,w0,w3],[w11,w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 18 [12734510242861429248,28423090]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 12 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [204618808509216]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w8,w16],[w22,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w8,w4,w3],[w26,w8,w3],[w8,w9,w3],[w11,w8,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 1777260121788389546
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(13107,4,[2,0,3],false),(39321,4,[0,2,3],false),(65280,5,[0,1,2],false),(61680,4,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,0)]),(0,[(1,0,1),(0,3,2)]),(1,[]),(2,[(2,0,1),(3,3,2)]),(3,[]),(2,[(0,0,2),(1,3,1)]),(0,[(1,0,1)]),(0,[]),(3,[(1,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(3,0,2)]),(2,[(3,1,2)]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,7,11,12],[0,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,128,2048,4096]
def s4_QM : List Nat := [1,4,16,64,256,512,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 15 15 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[4,0,2,7,3,9,14,16,11,12,5,10,24,13,15,19],[17,18,25,1,6,8,20,21,22,23,26,27,28]]
def s4_d_3 : List (List Nat) := [[w6,w8,w29,w3],[w8,w30,w0,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2225]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w8,w0,w1,w3,w31],[w32,w8,w0,w3,w31],[w8,w0,w14,w3,w31],[w8,w0,w14,w31],[w5,w11,w8,w3,w31],[w6,w8,w17,w3,w31],[w8,w0,w17,w3,w31],[w8,w17,w3,w31],[w18,w6,w8,w3,w31],[w7,w6,w8,w0,w31],[w11,w6,w8,w0,w31],[w8,w0,w2,w3,w31],[w8,w33,w0,w3,w31],[w34,w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 19 [1419230509414629650,2605125694]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 14 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w8,w0,w4,w3,w31],[w5,w8,w0,w3,w31],[w6,w8,w0,w3,w31],[w7,w8,w0,w3,w31],[w11,w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 14) (nx := s4_x_4) (decHints s4_P 113 [267176563002184211,9625198044398960,3540410614871186210,15837958191987077963,12745332390259531442,12790136140458392321,1049638742875457793,12989138957597346848,12876635828578372402,2]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 5 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 5) (nx := s4_x_5) (decHints s4_P 26 [3915148357264438195,433755027360926464]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T := 2170205185142300190
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16]
def s5_QM : List Nat := [1,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[w4,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w8,w4,w3],[w0,w4,w3],[w4,w3],[w5,w0,w3],[w26,w8,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [274960]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 1940518099399613166
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(13107,4,[0,2,3],false),(61680,4,[0,1,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,1)]),(2,[]),(3,[]),(0,[(3,1,2)]),(0,[]),(3,[(1,0,1)]),(2,[(0,0,2)]),(1,[(3,0,1)]),(3,[(3,0,1)]),(1,[]),(2,[(3,1,0)]),(3,[(3,1,2)]),(2,[(3,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,7,9,11,12],[0,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512,2048,4096]
def s6_QM : List Nat := [1,16,256,1024,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 14 14 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,5,6,10,7,4,20,14,15,16,18,8,19],[21,22,23,28,17,26,27,29,35,43,24,25,30,31,32,33],[37,40,41,45,9,34,36,38,39,42,44,11,12,46,47,48],[49,50,51,52,53,13]]
def s6_d_3 : List (List Nat) := [[w35,w0,w4,w36],[w33,w4,w3,w31],[w37,w4,w3,w31],[w8,w0,w38,w36],[w35,w38,w4,w3],[w35,w4,w36,w3],[w35,w4,w36],[w8,w38,w4,w36],[w4,w3,w39,w31],[w4,w36,w39,w31],[w40,w8,w31],[w8,w41,w3,w31],[w8,w42,w0,w36],[w35,w0,w36,w39],[w8,w0,w43,w36],[w8,w44,w0,w31]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 11 [1104075088128]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 16 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w35,w0,w4,w3,w31],[w11,w8,w4,w3,w31],[w45,w8,w4,w3,w31],[w8,w0,w1,w3,w31],[w32,w8,w0,w3,w31],[w8,w0,w38,w3,w31],[w46,w8,w0,w3,w31],[w8,w0,w4,w36,w31],[w47,w8,w0,w4,w31],[w35,w4,w3,w31],[w8,w1,w4,w3,w31],[w32,w8,w4,w3,w31],[w8,w38,w4,w3,w31],[w46,w8,w4,w3,w31],[w8,w4,w36,w3,w31],[w8,w4,w36,w31],[w47,w8,w4,w31],[w26,w8,w36,w3,w31],[w26,w8,w36,w31],[w47,w26,w8,w31],[w8,w0,w2,w3,w31],[w48,w8,w0,w3,w31],[w8,w42,w0,w3,w31],[w7,w8,w0,w36,w31],[w8,w0,w49,w3,w31],[w50,w8,w0,w3,w31],[w35,w8,w0,w36,w3],[w35,w8,w0,w36],[w8,w33,w0,w3,w31],[w51,w8,w0,w3,w31],[w8,w0,w43,w3,w31],[w11,w8,w0,w36,w31],[w8,w37,w0,w3,w31],[w8,w52,w0,w3,w31],[w8,w0,w3,w39,w31],[w8,w0,w3,w53,w31],[w8,w0,w36,w39,w31],[w48,w8,w0,w36,w31],[w8,w0,w36,w53,w31],[w51,w8,w0,w36,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 16) (nx := s6_x_3) (decHints s6_P 137 [12830810430211406336,12835562438542756361,148813269553204050,93187075236125483,6116264023468373936,9491179947939288456,1156325608587769915,1657381060375917227,10020790695196326311,15395134207200048,39140447860538235]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 40 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w8,w0,w4,w3,w31],[w8,w4,w3,w31],[w26,w8,w3,w31],[w7,w8,w0,w3,w31],[w35,w8,w0,w3,w31],[w11,w8,w0,w3,w31],[w45,w8,w0,w3,w31],[w8,w0,w36,w3,w31],[w8,w0,w36,w31],[w47,w8,w0,w31]]
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 40) (nx := s6_x_4) (decHints s6_P 240 [1450900223869067778,5416442334718279857,16293480577199618355,13525816771077978035,4630828799805955256,11257657854798332932,15790186244623911995,159416069480692787,8908369497759091148,17015505129608196322,4665662412987372075,3253441995129030157,295830462816531241,9057386612386751235,436480127493430390,12710023674027245708,3330367314557172917,7147215909806461052,13273856881112520211,6473799881158]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 10 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 10) (nx := s6_x_5) (decHints s6_P 28 [2533752399806466978,3942260678679880747,31587]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T := 12172289627275438316
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s7_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T := 282605188830462956
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(13107,4,[0,3,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,0,3)]),(1,[]),(0,[]),(0,[(0,1,2)]),(2,[]),(0,[(3,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,256,512]
def s8_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s8_d_3 : List (List Nat) := [[w8,w3,w53,w31]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [4]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w8,w0,w36,w3,w31],[w8,w0,w3,w31,w54],[w55,w8,w0,w3,w31],[w47,w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 12 [107752678569248]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 16 [4026502144629678560,2439]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T := 272741521554995448
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (572662306,4,[3,2,4],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (251662080,4,[0,4,1],false) := mkSlice (w := 8) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (1431655765,7,[2,1,3,4],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (252641280,4,[0,3,1],false) := mkSlice (w := 16) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (16711935,4,[1,2,0,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (1431633920,5,[1,2,3],false) := mkSlice (w := 16) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_9 : SliceProp true s9_R s9_T (4278255360,6,[0,2,1,4],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(572662306,4,[3,2,4],false),(251662080,4,[0,4,1],false),(286331153,4,[3,2,4],false),(1431655765,7,[2,1,3,4],false),(168430090,4,[1,3,4],false),(2863311530,7,[1,2,3,4],false),(252641280,4,[0,3,1],false),(16711935,4,[1,2,0,4],false),(1431633920,5,[1,2,3],false),(4278255360,6,[0,2,1,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_9
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[(0,0,2)]),(2,[(1,0,1),(0,3,2)]),(3,[(3,1,3),(0,2,3),(1,0,5),(3,4,6)]),(4,[(0,1,2)]),(3,[(1,1,0),(3,1,3),(0,4,3)]),(3,[(1,1,0),(3,1,3),(0,2,3)]),(5,[(1,0,1),(3,0,3),(0,2,3)]),(5,[(1,0,1),(3,0,3),(0,4,3)]),(6,[]),(7,[]),(5,[(1,0,1),(0,4,3),(0,2,3)]),(3,[(1,1,0),(0,4,3),(0,2,3)]),(5,[(1,0,1),(0,2,3),(1,0,5)]),(2,[(3,0,2)]),(2,[(1,0,1)]),(3,[(3,1,2),(3,4,3),(3,1,3)]),(5,[(3,0,2),(3,4,3),(1,5,1)]),(3,[(3,1,2),(3,4,3),(0,2,3)]),(5,[(3,0,2),(3,4,3),(0,2,3)]),(3,[(3,1,2),(3,1,3),(0,2,3)]),(3,[(3,1,3),(1,4,0),(0,2,3)]),(3,[(3,1,3),(2,4,0),(0,2,3)]),(3,[(3,1,3),(0,2,3),(1,1,5)]),(3,[(3,1,3),(0,4,2),(0,2,3)]),(3,[(3,1,3),(3,4,2),(0,2,3)]),(3,[(3,1,3),(3,0,2),(0,2,3)]),(3,[(3,1,3),(0,2,3),(1,4,5)]),(5,[(3,0,3),(0,2,3),(1,0,5)]),(8,[(0,0,2)]),(9,[(3,2,3)]),(3,[(3,1,3),(0,2,3),(1,0,5)]),(3,[(3,1,3),(0,2,3),(3,0,5)]),(3,[(0,0,3),(1,1,4),(0,2,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(3,[(0,0,3),(0,2,3),(1,0,5)]),(3,[(0,2,3),(1,0,4),(3,1,5)]),(8,[(0,0,2),(1,3,1)]),(8,[(1,0,2),(3,1,3)]),(8,[(2,0,2),(3,0,2)]),(3,[(0,2,3),(1,0,4),(0,5,3)]),(5,[(1,0,1)]),(2,[]),(5,[(1,0,1),(3,0,2)]),(5,[(1,0,1),(0,0,3)]),(3,[(1,1,0),(3,1,3)]),(5,[(1,0,1),(3,0,3)]),(5,[(1,0,1),(0,4,2)]),(3,[(1,1,0),(0,4,2)]),(5,[(1,0,1),(3,4,2)]),(3,[(1,1,0),(3,4,2)]),(5,[(1,0,1),(0,4,3)]),(3,[(1,1,0),(0,4,3)]),(5,[(1,0,1),(3,4,3)]),(3,[(1,1,0),(3,4,3)]),(5,[(1,0,1),(0,2,3)]),(3,[(1,1,0),(0,2,3)]),(3,[(1,1,0),(3,2,3)]),(5,[(1,0,1),(3,2,3)]),(5,[(2,0,1),(3,4,3)]),(5,[(2,0,1),(3,0,3)]),(3,[(3,1,0),(3,4,2)]),(5,[(3,0,1),(3,4,2)]),(5,[(0,0,2),(1,4,1)]),(5,[(0,0,2),(3,4,3)]),(3,[(0,1,2),(3,0,2)]),(5,[(0,0,2),(3,1,2)]),(5,[(3,0,2),(1,4,1)]),(3,[(3,1,2),(1,4,0)]),(9,[(0,2,3)]),(3,[(3,1,2),(0,4,3)]),(5,[(3,0,2),(0,4,3)]),(5,[(3,0,2),(3,4,3)]),(3,[(3,1,2),(3,4,3)]),(8,[(3,0,2)]),(5,[(3,1,3)]),(5,[(3,0,2),(0,2,3)]),(5,[(0,0,3),(1,4,1)]),(9,[(0,2,3),(1,4,1)]),(5,[(0,0,3),(3,4,2)]),(3,[(0,1,3),(3,0,2)]),(5,[(3,0,3),(1,4,1)]),(3,[(3,1,3),(1,4,0)]),(3,[(3,1,3),(2,4,0)]),(8,[(1,0,2)]),(5,[(3,0,3),(3,4,2)]),(3,[(3,1,3),(3,0,2)]),(5,[(3,0,3),(0,2,3)]),(3,[(3,1,3),(0,2,3)]),(9,[]),(3,[(0,0,2),(1,1,4)]),(5,[(0,1,2),(1,0,4)]),(3,[(3,0,2),(0,4,3)]),(5,[(3,1,2),(0,4,3)]),(3,[(3,0,2),(0,2,3)]),(5,[(3,1,2),(0,2,3)]),(2,[(3,1,0)]),(3,[(0,0,3),(1,1,4)]),(5,[(0,1,3),(1,0,4)]),(3,[(0,0,3),(0,2,3)]),(5,[(0,2,3),(1,0,4)]),(5,[(0,2,3),(1,1,4)]),(3,[(0,2,3),(1,0,4)]),(8,[(2,0,2)]),(5,[(0,2,3),(3,0,4)]),(3,[(0,2,3),(3,0,4)]),(5,[(0,2,3),(3,1,4)]),(3,[]),(3,[(1,1,0)]),(5,[(2,0,1)]),(3,[(3,1,0)]),(5,[(3,0,1)]),(5,[(0,0,2)]),(5,[(3,0,2)]),(3,[(3,1,2)]),(3,[(0,1,3)]),(5,[(0,0,3)]),(3,[(3,1,3)]),(8,[]),(5,[(3,0,3)]),(3,[(0,0,2)]),(5,[(0,1,2)]),(3,[(3,0,2)]),(5,[(3,1,2)]),(5,[(0,1,3)]),(5,[(0,2,3)]),(5,[(3,2,3)]),(5,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,19,22,23,24,25],[0,1,2,8,9,10,16,17,18,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,2048,4096,8192,16384,32768,524288,4194304,8388608,16777216,33554432]
def s9_QM : List Nat := [1,2,4,256,512,1024,65536,131072,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 130 130 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,10,11,2,44,30,43,5,120,57,91,15,31,86,7],[109,76,48,133,130,131,8,90,92,132,137,142,143,144,35,60],[140,141,45,89,102,3,136,24,155,156,71,183,6,134,135,139],[147,149,150,152,157,103,104,127,138,29,145,146,148,151,153,158],[159,160,55,59,164,67,68,175,77,180,119,12,154,161,56,162],[169,172,177,178,84,181,186,93,13,16,34,36,37,39,47,49],[51,53,58,63,163,165,167,168,170,69,70,173,174,72,73,74],[75,176,83,182,87,184,187,188,190,191,192,193,194,110,115,116],[121,14,19,20,38,46,50,52,54,64,166,171,78,179,185,189],[99,100,196,101,197,198,199,200,201,206,209,105,210,211,106,113],[128,129,4,9,17,18,21,22,23,25,26,27,28,32,33,40],[41,42,61,62,65,66,79,80,81,82,85,88,195,94,95,96],[97,98,202,203,204,205,207,208,212,213,214,215,107,108,111,112],[114,117,118,122,123,124,125,126]]
def s9_d_3 : List (List Nat) := [[w56,w8,w57,w58],[w56,w8,w59,w58],[w56,w8,w3,w60],[w56,w8,w61,w62]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w63,w8,w64,w28,w65],[w66,w63,w8,w3,w31],[w63,w8,w28,w65,w58],[w63,w8,w3,w65,w67],[w66,w63,w8,w3,w65],[w8,w0,w57,w31,w58],[w8,w3,w57,w65,w68],[w56,w8,w3,w57,w65],[w8,w0,w57,w65,w58],[w56,w8,w28,w58,w69],[w8,w3,w70,w65,w68],[w63,w8,w3,w65,w71],[w8,w0,w3,w72,w65],[w8,w0,w3,w60,w65],[w63,w8,w3,w73,w68],[w74,w63,w8,w3,w65],[w63,w8,w3,w75,w65],[w8,w76,w0,w3,w65],[w63,w8,w77,w3,w65],[w8,w3,w59,w65,w68],[w56,w8,w3,w59,w65],[w8,w0,w59,w65,w58],[w8,w0,w61,w78,w65],[w8,w79,w0,w61,w58],[w8,w0,w3,w80,w65],[w56,w81,w8,w61,w3],[w56,w8,w0,w61,w58],[w8,w0,w61,w62,w65],[w82,w8,w0,w65,w58],[w8,w0,w72,w78,w65],[w56,w8,w3,w62,w69],[w56,w83,w8,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 28 [14144030287105097985,13459775718731759946,741075368632]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 32 = s9_d_4.length := rfl
def s9_d_5_0 : List (List Nat) := [[w8,w0,w84,w28,w31,w69],[w8,w0,w64,w28,w31,w69],[w63,w8,w0,w3,w57,w31],[w63,w8,w0,w3,w28,w65],[w63,w8,w64,w28,w31,w69],[w63,w8,w3,w57,w28,w31],[w63,w8,w3,w28,w65,w31],[w63,w8,w3,w28,w65],[w85,w8,w0,w3,w31,w69],[w8,w0,w3,w86,w31,w69],[w87,w8,w0,w3,w57,w31],[w8,w0,w3,w57,w28,w65],[w8,w0,w3,w57,w65,w31],[w8,w0,w3,w57,w65],[w87,w8,w0,w64,w31,w69],[w8,w3,w28,w31,w68,w69],[w8,w0,w28,w31,w58,w69],[w8,w0,w3,w31,w67,w69],[w66,w8,w0,w3,w31,w69],[w8,w3,w28,w65,w68,w69],[w56,w8,w3,w28,w65,w69],[w8,w0,w28,w65,w58,w69],[w8,w0,w3,w65,w67,w69],[w66,w8,w0,w3,w65,w69],[w88,w8,w0,w3,w31,w69],[w8,w0,w3,w70,w65,w31],[w8,w0,w3,w70,w65],[w10,w63,w8,w3,w65,w31],[w10,w63,w8,w3,w65],[w8,w0,w3,w31,w71,w69],[w10,w8,w3,w31,w68,w69],[w8,w0,w3,w65,w71,w69],[w10,w8,w3,w65,w68,w69],[w8,w0,w3,w72,w31,w69],[w89,w8,w0,w3,w31,w69],[w8,w0,w3,w90,w65,w69],[w8,w0,w3,w91,w31,w69],[w81,w92,w8,w0,w3,w69],[w47,w92,w8,w0,w3,w69],[w92,w8,w0,w3,w65],[w8,w93,w0,w3,w58,w69],[w8,w0,w3,w60,w31,w69],[w94,w8,w0,w3,w31,w69],[w8,w0,w3,w84,w65,w69],[w8,w0,w3,w62,w31,w69],[w63,w8,w0,w95,w3,w31],[w8,w0,w3,w96,w31,w69],[w8,w0,w95,w3,w65],[w45,w63,w8,w0,w3,w65],[w8,w0,w3,w97,w31,w69],[w63,w8,w0,w3,w64,w65],[w47,w8,w0,w64,w31,w69],[w87,w63,w8,w0,w3,w65],[w81,w63,w8,w0,w3,w65],[w63,w8,w98,w0,w3,w65],[w8,w0,w3,w99,w31,w69],[w47,w63,w8,w0,w3,w65],[w63,w8,w3,w65,w31,w68],[w56,w63,w8,w3,w65,w31],[w63,w8,w0,w3,w65,w73],[w63,w8,w0,w3,w65,w68],[w63,w8,w3,w65,w68],[w56,w63,w8,w3,w65],[w63,w8,w0,w3,w65,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5_0 : LevelN true s9_T 5 s9_d_5_0 := levelStep_fast (nl := 32) (nx := s9_x_4) (decHints s9_P 323 [4736461956642365697,13478712763863513873,2450004034451123019,5425501969625846240,3281768091561474996,2306402793808801840,17302585685317713981,1153727450853408977,2395951576914134607,18101322603393601451,1450312001738683601,4702005405724716320,1158744586929836353,293134520370376978,1639666580286869520,12682712766730012096,1387461495335424257,4693258920328446208,5729976544771675889,1153203198630262008,3005058114441900308,2072800243868766209,5425438915835657839,63370095262368065,2390510820742458828,15297545189554179793,17371704370959210686,3098548292163473664,27207343963997]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_1 : List (List Nat) := [[w100,w63,w8,w0,w3,w65],[w8,w0,w77,w3,w31,w69],[w8,w0,w3,w59,w65],[w8,w79,w0,w61,w3,w65],[w8,w0,w61,w3,w65,w68],[w56,w8,w0,w61,w3,w65],[w81,w8,w0,w61,w3,w65],[w8,w0,w61,w65,w58],[w74,w8,w0,w3,w31,w69],[w83,w8,w0,w3,w31,w69],[w8,w0,w3,w78,w65,w69],[w8,w0,w78,w65,w69],[w8,w79,w0,w3,w58,w69],[w74,w8,w0,w3,w65,w69],[w8,w0,w3,w75,w65,w69],[w56,w81,w8,w3,w69],[w56,w8,w0,w3,w58,w69],[w56,w100,w8,w0,w3,w69],[w8,w0,w3,w62,w65,w69],[w83,w8,w0,w3,w65,w69],[w8,w0,w3,w65,w101,w58],[w8,w0,w77,w3,w65,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5_1 : LevelN true s9_T 5 s9_d_5_1 := levelStep_fast (nl := 32) (nx := s9_x_4) (decHints s9_P 159 [2396899064954175745,16209009827467267871,212724855115077329,15592323566443433064,12455968113177265094,9308900889502443756,1081443434668161024,5693694795546824387,1013323260501431321,1959680812544766996,1477177383884435696,6986259581399731988,17640605787124472627,14543828819303525409,17879846113380417793,17664953081959]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5 : List (List Nat) := (s9_d_5_0 ++ s9_d_5_1)
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := (LevelN_append s9_l_5_0 s9_l_5_1)
def s9_x_5 := toC16 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5 : 86 = s9_d_5.length := by decide +kernel
def s9_d_6_0 : List (List Nat) := [[w45,w8,w0,w3,w28,w31,w69],[w8,w102,w3,w28,w31,w69],[w63,w8,w0,w3,w28,w31,w69],[w63,w8,w3,w28,w31,w69],[w8,w0,w3,w103,w28,w31,w69],[w8,w0,w3,w103,w31,w69],[w104,w8,w0,w3,w28,w31,w69],[w104,w8,w0,w3,w31,w69],[w8,w0,w3,w57,w28,w31,w69],[w8,w0,w3,w57,w31,w69],[w87,w8,w0,w3,w28,w31,w69],[w87,w8,w0,w3,w31,w69],[w8,w0,w3,w28,w65,w31,w69],[w8,w0,w3,w28,w65,w69],[w105,w8,w0,w3,w28,w69],[w8,w0,w3,w106,w31,w69],[w8,w0,w3,w70,w31,w69],[w10,w63,w8,w3,w31,w69],[w10,w8,w0,w3,w65,w31,w69],[w10,w8,w0,w3,w65,w69],[w105,w10,w8,w0,w3,w69],[w8,w0,w43,w3,w69],[w8,w0,w3,w90,w31,w69],[w92,w8,w0,w3,w31,w69],[w47,w8,w93,w0,w3,w69],[w107,w8,w93,w0,w3,w31,w69],[w8,w93,w0,w3,w65,w69],[w45,w8,w0,w3,w84,w31,w69],[w8,w0,w3,w84,w31,w69],[w81,w8,w0,w3,w31,w69],[w45,w8,w0,w95,w3,w31,w69],[w8,w0,w95,w3,w31,w69],[w45,w63,w8,w0,w3,w31,w69],[w107,w45,w8,w0,w3,w31,w69],[w45,w8,w0,w3,w65,w69],[w8,w0,w3,w108,w31,w69],[w109,w8,w0,w3,w31,w69],[w47,w8,w102,w0,w3,w31,w69],[w63,w8,w0,w3,w64,w31,w69],[w8,w0,w3,w64,w31,w69],[w87,w63,w8,w0,w3,w31,w69],[w81,w63,w8,w0,w3,w31,w69],[w63,w8,w98,w0,w3,w31,w69],[w8,w98,w0,w3,w31,w69],[w47,w63,w8,w0,w3,w31,w69],[w63,w8,w0,w3,w65,w31],[w63,w8,w0,w3,w65],[w8,w0,w3,w53,w31,w69],[w8,w3,w53,w31,w69],[w110,w8,w3,w31,w69],[w100,w8,w0,w3,w31,w69],[w47,w8,w0,w3,w65,w69],[w8,w0,w3,w59,w31,w69],[w8,w0,w61,w3,w65],[w8,w0,w3,w65,w31,w68,w69],[w8,w0,w3,w31,w68,w69],[w56,w8,w0,w3,w65,w31,w69],[w8,w0,w3,w65,w31,w58,w69],[w8,w0,w3,w31,w58,w69],[w8,w79,w0,w3,w65,w69],[w8,w0,w3,w65,w68,w69],[w56,w8,w0,w3,w65,w69],[w81,w8,w0,w3,w65,w69],[w8,w0,w3,w65,w58,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6_0 : LevelN true s9_T 6 s9_d_6_0 := levelStep_fast (nl := 86) (nx := s9_x_5) (decHints s9_P 1611 [218360244089761879,46430611902713633,771648126928093218,6159630954042163744,9799066531181291,15830851067766235170,1018892307179909873,4826538574607266492,1446781667976884960,3459061395616763393,3389434082346476080,3562685967803335925,14192199373567492196,5720398569424291119,5723050528603267837,12826534399476654845,875320108201869838,2265577429448925634,2240284693945413875,17463886245062125123,6905560199833521969,3679711182149630976,1342664719867101952,104410629532971764,2284040941279710721,7796592478978711793,17638364600240841154,9292756656654172288,1009281326035504923,8292253179473670178,1157671463575361076,2688702987327575264,1302738095463461186,13912463883827806482,2674388437655809069,3013507461326339854,1158292683775681551,1197130762881719331,3540375909911552353,1446796905560482321,12539163900693835790,7683447843828145,121843596962701339,5730882787788124704,16149386959989669390,1445822537791823906,2517513363690364436,4657558808054395616,17334635680535548945,7673946921882747826,3827887897234707755,1081723741781822982,2432773930912624890,17357226202951260431,1306346331221066146,16158122844290883425,8998737619666854641,5179967778847716085,1017533144778239791,17734931266524807966,17310770729483190275,17527767856108995347,6049529654204841779,1460280355936481714,1953155968610352916,1274626404793454443,18174029366205353920,3483477202236539395,5102844880300285803,3472344642169805331,8211947930023693859,3544670916739948395,13254680094707938997,14407314344345080850,1243241987369349346,13810082387132436,2288766568705775100,14020258965001597232,18306888588693413634,2253897618556403601,2243569011930083689,8863683301089489450,17866391264842214182,17527940427720362047,12900160845252864803,17960180772023247202,1382661568736663187,17307392961380791808,2236304399032520624,15063980758574872779,13597697954686894768,4705338900108330172,3106427229234125761,13925740410509099505,2900284006952907800,13020205774763585744,13009796015441648828,2285771547736806428,16086609653478269967,15816903237117693728,1447585398373990904,4750019750034463,10212153890015732225,2174641046223195167,1157444144177733664,72354466507132944,8157177821396025665,1009372647042147377,1441765421135491727,2306421360921084161,3460329432145731808,6862926228461358862,6851125491559065077,2458403606267945078,2200113421454614561,531143866764397024,16196628023132905294,4295323595198824626,2576375790957618086,1447409492312048560,4255392786062235548,1297664683725410363,1158492043132257201,15001424332558962722,16149943461595229146,7769970296262155217,9867770585385271537,152561774390948576,1446814460426641758,7003414155759292190,7592856075017327903,4880146873954054579,3549389400126527035,16425680345224646193,4328306300955855056,6994094349344258876,1418917320161599713,15281854900421595681,4541582127534382615,211792009733543679,10305277615264576539,3960554267889176637,7779391194604680047,2498861361560051469,1087264488485600685,3354927533727309602,2366063274539221071,527906022945248]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_1 : List (List Nat) := [[w100,w8,w0,w3,w65,w69]]
set_option maxHeartbeats 0 in
theorem s9_l_6_1 : LevelN true s9_T 6 s9_d_6_1 := levelStep_fast (nl := 86) (nx := s9_x_5) (decHints s9_P 31 [2527374748257722676,8002388712163504864,32993989185314]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6 : List (List Nat) := (s9_d_6_0 ++ s9_d_6_1)
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := (LevelN_append s9_l_6_0 s9_l_6_1)
def s9_x_6 := toC16 s9_d_6
set_option maxHeartbeats 0 in
theorem s9_n_6 : 65 = s9_d_6.length := by decide +kernel
def s9_d_7 : List (List Nat) := [[w8,w9,w0,w3,w31,w69],[w8,w0,w3,w28,w31,w69],[w10,w8,w0,w3,w31,w69],[w11,w8,w0,w3,w31,w69],[w8,w93,w0,w3,w31,w69],[w45,w8,w0,w3,w31,w69],[w8,w102,w0,w3,w31,w69],[w63,w8,w0,w3,w31,w69],[w8,w0,w36,w3,w31,w69],[w47,w8,w0,w3,w31,w69],[w8,w0,w61,w3,w31,w69],[w107,w8,w0,w3,w31,w69],[w8,w0,w3,w65,w31,w69],[w8,w0,w3,w65,w69],[w105,w8,w0,w3,w69]]
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 65) (nx := s9_x_6) (decHints s9_P 964 [1517736921717043457,4702040589993051406,1215990453931888657,75999364731900416,5724603058938257665,17759666194663612018,2841774557657258788,11177377020395933810,2513024366391995061,15987703643553738016,13844096094220066340,99491858456732946,2675090903958386000,17367303021650727442,5769464345088054329,15353423483967177989,14997106678690885125,504503634201353735,16150154695868943198,5692627961443382560,5971916602327985934,1590298601011946208,6480966896804369943,72076565999075668,1325484035711244501,5981067278036438866,432661124249309537,5727561725055517660,15195245629134026611,5833099607285121273,6075164717070037611,310558500159966990,3484009834842763267,3315809682916183557,1202514499627839595,6995954263269971734,1446803461921248337,1163364869254291732,5904488901184065621,6134225008652865963,18168252201618583490,1109991585626961513,3409783671721450351,3099238569713084109,18379020815984189936,7300188921165932016,12853878597847756559,6061611088529414334,2171085913619500581,15821911998263312633,8102222681549277343,17357016461394423904,2873338276335448177,16152687970345213982,1130650144437493858,11502457339920650094,9082528655981129978,16145953185955195407,729475392848704241,8102222887700174366,17357016461394423904,16152969433640358019,1019540711334469667,16209548437558201895,1111561820184912352,3246814269179744509,2173319975920607262,10817681549982573536,8818902858440956522,6962674371023759309,17667639964380309155,17020527090009857955,17953927092018806960,16209300325570379968,9018327548604448,6967262141383311842,15736305857929782953,6856398115518720364,17953927517408580596,10529646916193808995,792827462055682226,17637869200199430624,442021912255971414,565188211277100]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
theorem s9_n_7 : 15 = s9_d_7.length := rfl
def s9_d_8 : List (List Nat) := [[w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 15) (nx := s9_x_7) (decHints s9_P 46 [8031526100317723483,13212277864637248950,795779838138620789,5551544013701102653,13887143141069068636,2]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T := 9404222468949967490
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128]
def s10_QM : List Nat := [1,4,8,16,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w21,w12],[w5,w6]]
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w12,w8,w3],[w5,w8,w3],[w6,w8,w0],[w21,w8,w0]]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 4 [272]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T := 3327647950551526958
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32]
def s11_QM : List Nat := [1,16,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T := 3237574583593610478
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(43690,4,[3,1,2],true),(65280,4,[0,1,2],false),(61680,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(2,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,10,11,13],[0,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,1024,2048,8192]
def s12_QM : List Nat := [1,16,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,3,2,4,5,6]]
def s12_d_3 : List (List Nat) := [[w23,w0,w3,w31],[w8,w0,w43,w3]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w5,w0,w3,w31],[w8,w9,w0,w3,w31],[w11,w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 8 [1363153152]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 18 [16289843329118519776,143632]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T := 13744632839234567870
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,128]
def s13_QM : List Nat := [1,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 3 6 2 4 1365 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w7,w4],[w26,w27]]
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w8,w4,w3],[w26,w8,w3],[w8,w0,w27],[w7,w8,w0]]
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 4 [272]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T := 4485090715960753726
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32]
def s14_QM : List Nat := [1,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w0,w13],[w111,w3]]
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w4,w3],[w5,w0,w3],[w0,w3,w27],[w21,w0,w3]]
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [12816]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T := 859637695904615406
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (50115,4,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
def s15_Z : List SliceD := [(50115,4,[0,1,3],false),(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,3,[0,3,2],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,1,2)]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,256,512,2048]
def s15_QM : List Nat := [1,16,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,2,0,5,6,3,4,7]]
def s15_d_3 : List (List Nat) := [[w112,w8,w0,w31],[w37,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w8,w0,w3,w31,w113],[w45,w8,w0,w3,w31],[w47,w8,w0,w31]]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 8 [1427178546]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 13 [517373424274840544]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T := 7957419012188434030
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64]
def s16_QM : List Nat := [1,16,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1 : List (List Nat) := [[w8,w114],[w115,w0]]
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w6,w8,w0],[w21,w8,w0],[w8,w9,w0],[w10,w8,w0]]
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [16]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [12816]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T := 4389950722111454444
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(39321,4,[0,2,3],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(61680,4,[0,1,3],false),(52275,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(2,[]),(3,[]),(4,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s17_QM : List Nat := [1,2,16,256,512,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,4,0,3,2,5,6,7]]
def s17_d_4 : List (List Nat) := [[w8,w93,w0,w3,w31],[w8,w0,w3,w31,w113]]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 5 [148482]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 2 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 2) (nx := s17_x_4) (decHints s17_P 21 [1009650959968510720,266646020577]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T := 779381026459806442
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (858993459,7,[0,3,2,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (15728880,4,[1,0,4],false) := mkSlice (w := 4) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (2863267840,4,[1,3,2],false) := mkSlice (w := 17) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (4042322160,6,[1,0,3,4],false) := mkSlice (w := 4) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (1347440720,3,[1,4,3],false) := mkSlice (w := 4) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (2290649224,4,[4,2,3],true) := mkSlice (w := 3) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (858980352,5,[0,3,2],false) := mkSlice (w := 16) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (2857740885,6,[1,0,2,4],false) := mkEqSlice (src := 0) (dst := 3) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(858993459,7,[0,3,2,4],false),(3435973836,6,[0,2,3,4],false),(3422604288,3,[0,2,4],false),(15728880,4,[1,0,4],false),(2863267840,4,[1,3,2],false),(808464432,4,[0,3,4],false),(4042322160,6,[1,0,3,4],false),(1347440720,3,[1,4,3],false),(2290649224,4,[4,2,3],true),(858980352,5,[0,3,2],false),(2857740885,6,[1,0,2,4],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(3,4,2),(0,5,3),(3,1,3)]),(1,[(0,2,3)]),(2,[]),(3,[]),(0,[(0,2,3),(3,1,3)]),(4,[(0,0,2)]),(0,[(2,0,1),(3,4,2),(0,5,3)]),(0,[(2,0,1),(3,4,2),(3,1,3)]),(5,[]),(0,[(2,0,1),(3,4,3),(3,1,3)]),(0,[(2,0,1),(0,2,3),(1,4,5)]),(0,[(2,0,1),(0,2,3),(3,1,3)]),(0,[(3,0,3),(1,4,1),(0,2,5)]),(5,[(3,1,2)]),(0,[(0,2,3),(0,0,4),(3,1,3)]),(1,[(0,1,3),(3,2,3)]),(4,[]),(0,[(0,2,3),(2,0,4),(3,1,3)]),(0,[(0,2,3),(1,4,1),(3,1,3)]),(0,[(0,2,3),(3,1,3),(0,5,0)]),(0,[(0,2,3),(3,1,3),(3,5,0)]),(6,[(3,2,3)]),(0,[(0,1,3),(3,1,3)]),(0,[(3,1,3),(0,4,0),(3,5,2)]),(7,[]),(1,[(0,0,1)]),(0,[(0,0,2),(3,4,3)]),(6,[(3,1,3)]),(1,[(3,2,3)]),(0,[(2,0,1),(3,4,2)]),(0,[(2,0,1),(3,4,3)]),(4,[(3,0,2)]),(0,[(2,0,1),(0,2,3)]),(0,[(2,0,1),(3,1,3)]),(0,[(0,0,3)]),(0,[(0,0,3),(0,2,3)]),(0,[(3,0,3),(3,4,2)]),(8,[]),(0,[(3,0,3),(1,4,1)]),(1,[(0,1,2)]),(0,[(0,2,1),(2,0,4)]),(9,[(0,2,1),(2,0,3)]),(9,[(2,1,2)]),(0,[(0,2,3),(0,0,4)]),(1,[(0,1,3)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,4,1)]),(9,[(0,1,2)]),(0,[(0,2,3),(2,4,1)]),(4,[(1,0,1)]),(0,[(3,1,3),(0,4,0)]),(0,[(3,1,3),(3,4,0)]),(10,[]),(6,[]),(1,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,3)]),(9,[]),(9,[(2,2,1)]),(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,11,13,14,15,20,22,23,25,27],[0,2,4,8,10,12,16,17,18,19,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384,32768,1048576,4194304,8388608,33554432,134217728]
def s18_QM : List Nat := [1,4,16,256,1024,4096,65536,131072,262144,524288,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 62 62 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[3,2,16,5,1,4,24,21,8,59,34,53,22,31,37,27],[28,54,62,52,67,68,69,66,70,63,64,71,76,65,13,77],[79,39,44,47,95,25,72,73,74,80,36,81,82,85,42,88],[89,90,91,92,96,97,107,29,75,78,83,84,87,93,94,98],[99,6,9,15,26,30,35,86,49,100,51,101,102,103,60,104],[105,0,7,10,11,12,14,17,18,19,20,23,32,33,38,40],[41,43,45,46,48,50,55,56,57,58,106,108,109,110,111,112],[113,114,115,116,117,61]]
def s18_d_4 : List (List Nat) := [[w105,w8,w0,w116,w3],[w105,w8,w0,w117,w61],[w8,w118,w31,w119,w69],[w120,w8,w0,w3,w119],[w121,w105,w8,w0,w3],[w105,w8,w0,w3,w122],[w105,w8,w0,w123,w61],[w124,w8,w0,w125,w61],[w126,w8,w0,w125,w61],[w105,w127,w8,w0,w61]]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 5 [83969567]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 10 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w8,w0,w3,w31,w128,w69],[w129,w8,w130,w3,w31,w69],[w131,w8,w0,w3,w31,w69],[w105,w131,w8,w0,w3,w69],[w105,w132,w8,w0,w3,w69],[w105,w6,w126,w0,w3,w69],[w8,w0,w116,w3,w31,w69],[w8,w0,w117,w61,w31,w69],[w105,w8,w0,w117,w3,w69],[w11,w8,w3,w31,w119,w69],[w8,w3,w31,w119,w133,w69],[w8,w0,w36,w3,w119,w69],[w55,w8,w0,w3,w119,w69],[w121,w8,w0,w3,w31,w69],[w105,w8,w0,w3,w119],[w134,w120,w8,w0,w3,w69],[w8,w0,w3,w135,w31,w69],[w134,w105,w8,w0,w61,w3],[w134,w8,w0,w125,w3,w69],[w55,w136,w8,w0,w31,w69],[w8,w0,w36,w3,w137,w69],[w8,w0,w138,w3,w31,w69],[w8,w0,w3,w139,w31,w69],[w105,w11,w126,w8,w3,w69],[w8,w0,w3,w122,w31,w69],[w105,w140,w8,w0,w3,w69],[w105,w141,w8,w0,w61,w3],[w105,w142,w8,w0,w61,w3],[w105,w8,w0,w61,w3,w143],[w105,w8,w0,w125,w61,w31],[w124,w105,w8,w0,w61,w3],[w105,w126,w8,w0,w61,w3],[w105,w8,w0,w125,w61],[w105,w126,w8,w0,w3,w65],[w105,w8,w0,w123,w3,w69],[w124,w8,w0,w125,w3,w69],[w144,w126,w8,w0,w3,w69],[w126,w8,w0,w125,w3,w69],[w105,w126,w8,w145,w3,w69],[w105,w127,w8,w0,w3,w69],[w105,w146,w8,w0,w3,w69],[w105,w147,w8,w0,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 10) (nx := s18_x_4) (decHints s18_P 109 [8890375320009520404,18092165779279707825,1089339703267869972,1738157233649283351,1425986356066846640,396592878739633472,13522910762128645922,17434010325283094047,1238583575176076219,6751102184671162139,41612807189]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 42 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w6,w8,w0,w3,w31,w148,w69],[w8,w0,w3,w31,w148,w69],[w141,w8,w0,w3,w31,w69],[w129,w6,w8,w0,w3,w31,w69],[w129,w8,w0,w3,w31,w69],[w6,w8,w0,w3,w65,w69],[w105,w6,w8,w0,w3,w31,w69],[w105,w6,w8,w0,w3,w69],[w8,w0,w3,w31,w149,w69],[w150,w8,w0,w3,w31,w69],[w105,w151,w8,w0,w3,w69],[w8,w0,w152,w3,w31,w69],[w8,w0,w117,w3,w31,w69],[w8,w0,w3,w31,w119,w69],[w134,w11,w8,w3,w31,w69],[w134,w8,w0,w36,w3,w69],[w134,w55,w8,w0,w3,w69],[w134,w8,w0,w61,w3,w31,w69],[w134,w8,w0,w3,w65,w69],[w134,w105,w8,w0,w3,w69],[w11,w153,w8,w3,w31,w69],[w153,w8,w0,w36,w3,w31,w69],[w55,w153,w8,w0,w3,w31,w69],[w153,w8,w0,w61,w3,w31],[w136,w8,w0,w3,w31,w69],[w8,w0,w3,w31,w137,w69],[w154,w8,w0,w36,w3,w31,w69],[w55,w154,w8,w0,w3,w31,w69],[w11,w8,w3,w65,w69],[w105,w11,w8,w3,w31,w69],[w105,w11,w8,w3,w69],[w140,w8,w0,w3,w31,w69],[w120,w8,w0,w3,w31,w69],[w105,w8,w0,w36,w3,w69],[w144,w8,w0,w3,w31,w69],[w55,w105,w8,w0,w3,w69],[w141,w8,w0,w61,w3,w31,w69],[w142,w8,w0,w61,w3,w31,w69],[w142,w8,w0,w3,w31,w69],[w8,w0,w61,w3,w31,w143,w69],[w8,w0,w3,w31,w143,w69],[w144,w8,w0,w61,w3,w31,w69],[w105,w8,w0,w61,w3,w31],[w105,w8,w0,w61,w3],[w155,w8,w0,w3,w31,w69],[w105,w8,w0,w3,w65],[w155,w8,w0,w3,w65,w69],[w8,w3,w65,w68,w69],[w105,w126,w8,w0,w3,w31,w69],[w126,w8,w0,w3,w31,w69],[w105,w8,w0,w125,w3,w31,w69],[w8,w0,w125,w3,w31,w69],[w124,w105,w8,w0,w3,w69],[w105,w126,w8,w0,w3,w69],[w144,w105,w8,w0,w3,w69],[w105,w8,w0,w125,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 42) (nx := s18_x_5) (decHints s18_P 1223 [4702286876353036304,7003514204472807440,7147881184774931538,13043321886512788006,1225542277725621838,16306209961734779488,3684753949224710144,7089223344494677506,16184578825346089232,8286678509577113937,293878567668814350,3679776388359917825,3521904111820031058,1233426853486527008,145010213359300864,1225278184402060142,4973695832434029344,76579888802697029,233536319955284907,6105831115349697283,4673903798580959759,1445967883727339842,869952158466900289,1010495235380220161,1157790146672737478,1013342630404165646,2790836153388957712,12988856339072626530,16234917156415020545,3539179508106125602,3387247939952951825,4050224091913234,3107029328020377862,2454462902334533675,16384717918282386947,229740097144533232,76617630671459836,16288691143128064002,15281858346098950929,13907433550184054033,1157442821024706694,5638581516968725768,1446015561885726176,16213311468639183147,1224997653188710657,4613674016269086224,8341014028129932225,5827788791676581632,13903515852845618500,1084811513557967919,1662637594398569313,16158183703125433861,16145686229562756915,1244143668190183472,135389536829050384,76579897727844833,3674954891895248400,145056115924623947,16457602596097892962,4786045270054240,2765815049491980339,221063439094678258,72356734232171537,461339217441325313,5787226814216830302,4469661130838855904,1009060433942749837,6711720126988093191,2834171945604358258,16145742078167810062,3315247473190122256,12992886036850545170,1009087860627742993,2319881690783899137,166072572772745779,941038182851535966,12683266977509409822,13911637962356104773,432456984508649753,1379809041223717394,1225278226522579505,6827516640780947680,1504222165553120340,1165889205260291073,17445485772183183773,17586329157286547874,17391527437154819152,1311392049652258288,1306310931781659057,17365905649763816206,18075040355561439552,2446522283599134800,8230079834079973715,1999698119]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 56 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w6,w8,w0,w3,w31,w69],[w7,w8,w0,w3,w31,w69],[w151,w8,w0,w3,w31,w69],[w8,w0,w3,w31,w156,w69],[w134,w8,w0,w3,w31,w69],[w35,w8,w0,w3,w31,w69],[w153,w8,w0,w3,w31,w69],[w154,w8,w0,w3,w31,w69],[w11,w8,w3,w31,w69],[w8,w0,w36,w3,w31,w69],[w55,w8,w0,w3,w31,w69],[w8,w0,w61,w3,w31,w69],[w8,w0,w3,w65,w31,w69],[w8,w0,w3,w65,w69],[w105,w8,w0,w3,w31,w69],[w105,w8,w0,w3,w69]]
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 56) (nx := s18_x_6) (decHints s18_P 948 [63710403662020832,2175157258498783152,153368817624992556,13838295020603318370,144310766600880266,4779179073109764528,161480874911750211,154005854355599920,3239036738077198,2440989721598034872,626002685505700610,197606772432090142,2513046938180783118,14762864598738001950,16150191950637764907,16229583395397246514,76582162791481682,10020562084931050690,149236791387361794,1155368266965799182,10025332226203442272,2315131820986930909,16220857675423751712,6633469188215282897,16149909161431007264,3612133380202709056,3686161240287535154,5999431668282338818,10025628643874586546,2531906049331307267,11662747065949299251,3253288841630659102,2473358219090715187,2319391441977358004,16298564645556337679,2531922606684254768,4268087861166719523,5426031824713038844,9521228698027707229,51870836642719876,4292970377199158192,9009852376483410400,2373433152330188941,16162729174870837216,488759890408394816,12798348345798951534,16146552644725510152,1261010163571163153,17518722110264000008,9331987297316396337,8945746519473000449,2513278037432942837,2509074273216241675,13066205124626829970,5931337191585546384,2445770165820908093,10417548180046012573,2657163644778812447,2170751238774256368,362170626389312512,2601748092562703434,13659945572986519044,17768245506491419,1437781688717521378,146681466000722203,4549746208380394457,72230307894662419,5842591493894960191,16285246195390087339,1519315412856084818,8119171102583100763,151953666752922105,6176041973596962592,6567826990382413887,10185831280464571317,2131012978324773]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 16 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 16) (nx := s18_x_7) (decHints s18_P 44 [18152614866993985210,11815962841043421996,7757092379830958603,10429422749707454138,83685724249099]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T := 1079191527864536826
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s19_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1504]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T := 864141364252511230
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11],[0,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048]
def s20_QM : List Nat := [1,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2]]
def s20_d_5 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 11 [2166761652007998944]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T := 49538470631177978
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (252645135,5,[0,1,4,3],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (2863289685,5,[2,1,0,3],false) := mkEqSlice (src := 0) (dst := 4) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(1145324612,4,[2,3,4],false),(3342387,4,[0,2,4],false),(252645135,5,[0,1,4,3],false),(13369548,4,[0,2,4],false),(2863289685,5,[2,1,0,3],false),(858993459,6,[0,2,3,4],false),(202116108,4,[0,3,4],false),(1431655765,6,[1,2,3,4],false),(3435973836,6,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(1,1,3),(3,2,4)]),(6,[(1,2,0)]),(5,[(3,1,3),(1,4,0)]),(7,[(1,1,2)]),(7,[(1,1,3)]),(5,[(1,1,3)]),(6,[]),(7,[(3,1,3)]),(5,[(3,1,3)]),(7,[(1,2,3)]),(7,[(3,2,3)]),(5,[(3,2,3)]),(7,[]),(8,[]),(5,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,21,23],[0,2,8,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608]
def s21_QM : List Nat := [1,4,256,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 20 20 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[1,0,2,3,6,8,17,11,21,20,9,7,23,26,12,14],[32,15,4,22,25,10,13,18,19,24,5,27,28,29,30,31],[33,16]]
def s21_d_4 : List (List Nat) := [[w8,w0,w31,w101,w157],[w158,w0,w31,w69,w157],[w158,w0,w31,w69,w159]]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w8,w0,w31,w54,w69,w157],[w105,w8,w0,w3,w54,w69],[w8,w0,w3,w31,w101,w69],[w8,w0,w3,w31,w69,w160],[w161,w8,w0,w3,w31,w69],[w162,w8,w0,w3,w31,w69],[w107,w8,w0,w31,w69,w157],[w163,w8,w0,w3,w31,w69],[w107,w158,w0,w3,w31,w69],[w158,w0,w3,w31,w69],[w8,w0,w3,w31,w164,w69],[w165,w8,w0,w3,w31,w69],[w105,w8,w0,w3,w69,w166],[w8,w0,w3,w167,w31,w69]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 47 [12830773549056860305,5191315541785575703,324457363109350155,1052929]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 14 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w8,w0,w3,w31,w54,w69],[w8,w0,w3,w31,w69,w157],[w107,w8,w0,w3,w31,w69],[w8,w0,w3,w31,w69,w166],[w105,w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 14) (nx := s21_x_5) (decHints s21_P 173 [72938652101059843,10439380082927665454,1056585258112647682,8145524613655960082,194265142468324099,8875533957389664283,2499510648857186619,1018855539847312320,13019961647337011131,1288083232942803732,410074183678178064,85902746304184411,12695894031703851534,577305641325101286,1456]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 5 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 5) (nx := s21_x_6) (decHints s21_P 49 [387417691111044656,986338555740579173,184715414254701326,16149530587778]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T := 4395017349002837246
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (61455,4,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s22_B s14_B s14_L (by decide +kernel)
def s22_Z : List SliceD := [(43690,4,[3,1,2],true),(21845,4,[1,2,3],false),(52275,4,[0,1,2],false),(61455,4,[0,1,2],false)]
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
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,1,0)]),(1,[(0,0,2)]),(0,[(0,2,0)]),(1,[(0,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,13],[0,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,4096,8192]
def s22_QM : List Nat := [1,256,512,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 8 8 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,8,4,5,6,7,9,10,11,12,13,14,15]]
def s22_d_3 : List (List Nat) := [[w8,w9,w28,w31]]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w8,w9,w0,w3,w31],[w8,w0,w3,w28,w31],[w10,w8,w0,w3,w31],[w11,w8,w0,w3,w31],[w8,w93,w0,w3,w31],[w8,w0,w3,w31,w113],[w8,w0,w36,w3,w31],[w8,w0,w3,w31,w54]]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (decHints s22_P 26 [1162790935998825488,70985453669]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 8 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w8,w0,w3,w31]]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 8) (nx := s22_x_4) (decHints s22_P 22 [12195768544517951968,14437941160647435]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T := 860467887313321724
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1431655765,7,[2,1,3,4],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (2290649224,4,[4,2,3],true) := mkSlice (w := 3) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (84215045,4,[3,1,4],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (4042264335,5,[1,0,2,3],false) := mkEqSlice (src := 2) (dst := 4) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s23_B s20_B s20_L (by decide +kernel)
def s23_Z : List SliceD := [(1431655765,7,[2,1,3,4],false),(858993459,6,[0,2,3,4],false),(251662080,4,[0,1,4],false),(2290649224,4,[4,2,3],true),(84215045,4,[3,1,4],false),(3435921408,4,[0,2,3],false),(1426085120,4,[1,2,4],false),(4042264335,5,[1,0,2,3],false),(855651072,4,[0,2,4],false),(2863311530,6,[1,2,3,4],false),(4278255360,6,[0,1,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,0)]),(1,[(1,0,1)]),(2,[]),(3,[(3,1,0)]),(4,[(0,0,2)]),(1,[(1,0,1),(0,4,2),(0,2,3)]),(5,[(1,0,1)]),(3,[]),(6,[(1,0,1)]),(5,[]),(0,[(1,1,0),(3,0,3),(0,2,3)]),(0,[(1,1,3),(0,2,4)]),(0,[(3,1,3),(1,4,0),(0,5,2)]),(0,[(3,0,3),(0,2,3),(1,0,5)]),(0,[(2,1,0)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(4,[]),(1,[(1,0,1),(0,4,2)]),(1,[(1,0,1),(0,2,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(1,[(3,0,2),(1,4,1)]),(6,[]),(1,[(3,0,2)]),(6,[(2,0,1)]),(5,[(3,0,2)]),(0,[(1,1,0),(3,0,3)]),(7,[(1,0,2)]),(0,[(1,1,0),(0,2,3)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(0,[(2,1,0),(0,2,3)]),(1,[(2,2,3)]),(0,[(1,1,3),(3,0,4)]),(8,[]),(0,[(3,1,3),(1,4,0)]),(0,[(3,1,3),(3,4,2)]),(9,[(0,1,2)]),(9,[(3,1,2)]),(7,[]),(0,[(1,0,3),(0,2,3)]),(0,[(1,0,3),(0,2,4)]),(0,[(3,0,3),(0,2,3)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(3,0,4)]),(0,[(2,2,3),(1,4,0)]),(9,[]),(10,[]),(1,[]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,20,21,22,23,24,25,27],[0,1,8,16,17,18,19,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s23_QM : List Nat := [1,2,256,65536,131072,262144,524288,67108864,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 55 55 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,3,9,7,1,0,6,4,20,50,17,16,36,48,14,49],[8,22,31,32,41,55,15,21,24,11,19,61,63,68,10,56],[57,58,23,59,60,64,37,73,26,30,65,66,69,70,40,71],[72,74,34,62,67,87,5,18,25,27,35,38,44,75,76,52],[77,78,53,83,84,88,90,96,97,98,54,12,13,28,29,33],[39,42,43,45,46,47,51,79,80,81,82,85,86,89,91,92],[93,94,95,99,100,101,102]]
def s23_d_4 : List (List Nat) := [[w107,w8,w168,w28,w65]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w107,w27,w28,w31,w69],[w0,w3,w169,w65,w69],[w0,w170,w27,w31,w69],[w171,w28,w31,w69],[w107,w35,w28,w31,w69],[w107,w8,w168,w28,w31,w69],[w107,w8,w28,w65,w31],[w172,w8,w0,w3,w31,w69],[w173,w8,w0,w3,w31,w69],[w47,w8,w0,w3,w174,w69],[w8,w0,w175,w3,w31,w69],[w8,w0,w3,w31,w176,w69],[w8,w0,w3,w177,w31,w69],[w178,w8,w0,w3,w31,w69],[w8,w0,w3,w99,w31,w69],[w8,w0,w3,w179,w31,w69],[w47,w8,w0,w65,w58,w69],[w107,w8,w0,w168,w3,w65],[w8,w0,w168,w3,w65,w69],[w107,w8,w0,w65,w31,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 93 [1689377754994197589,6125026434932792273,136710940158789120,72090656160551710,552550781752041489,4615824607576981564,12323063631385206609,4597]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 20 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w3,w27,w28,w31,w69],[w10,w3,w27,w31,w69],[w0,w3,w27,w31,w69,w157],[w107,w0,w3,w27,w31,w69],[w0,w3,w169,w31,w69],[w0,w3,w27,w65,w31,w69],[w180,w0,w3,w27,w31,w69],[w0,w3,w171,w31,w69],[w35,w3,w28,w31,w69],[w10,w35,w3,w31,w69],[w35,w0,w3,w31,w69,w157],[w107,w35,w0,w3,w31,w69],[w8,w0,w3,w103,w31,w69],[w8,w61,w28,w31,w69],[w107,w8,w3,w28,w31,w69],[w107,w8,w28,w31,w69],[w8,w3,w103,w28,w31,w69],[w8,w3,w28,w65,w31,w69],[w10,w8,w3,w31,w69,w157],[w10,w107,w8,w3,w31,w69],[w10,w8,w3,w65,w31,w69],[w180,w10,w8,w3,w31,w69],[w8,w0,w36,w3,w31,w69,w181],[w47,w8,w0,w3,w31,w69,w181],[w182,w8,w0,w3,w31,w69],[w8,w0,w3,w174,w31,w69],[w8,w0,w3,w64,w31,w69],[w8,w98,w0,w3,w31,w69],[w63,w8,w0,w36,w3,w31,w69],[w47,w63,w8,w0,w3,w31,w69],[w8,w3,w53,w31,w69],[w120,w8,w0,w3,w31,w69],[w100,w8,w0,w3,w31,w69],[w47,w8,w0,w3,w65,w69],[w8,w3,w59,w31,w69],[w8,w0,w3,w65,w31,w157],[w8,w0,w3,w183,w31,w69],[w8,w184,w3,w31,w69],[w8,w0,w3,w185,w69],[w107,w8,w0,w168,w3,w31,w69],[w8,w0,w168,w3,w31,w69],[w107,w8,w0,w3,w65,w31,w69],[w107,w8,w0,w3,w65,w31],[w180,w107,w8,w0,w3,w31],[w8,w0,w3,w65,w31,w58,w69],[w8,w0,w3,w31,w58,w69],[w100,w8,w0,w3,w65,w31,w69],[w8,w0,w3,w170,w31,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 20) (nx := s23_x_5) (decHints s23_P 1032 [292270767315239141,2162116369113880382,8321491280515188036,436299064780537347,4689476471752192006,1011814665712375046,3989634505573982219,17121376877965546,5479326519058780165,580893665380090848,3316338502141417310,1665775235980399622,440803765296957041,241847142596739886,400260716335164190,233630517524153614,221539382909329516,16146270108770558000,13164549832924977969,15266411343126574781,12683738930239749645,6777285065622776598,16202943281927402929,4471442075702853814,1360158419387946261,16151704870049562659,144158512451319411,5842609085087613502,273224331115435014,9570582465208557,152878369874907452,1157094983938738624,1324381615619969676,3315020208521216194,172860888826381060,3598500696317636878,6922615420623003872,4850027179853874722,144693546013810924,3997924472182518878,5238814594454913651,8319116149626810507,9025251999387501040,15015247593757423426,1171475835805491239,774636848690411728,2022469387524198677,4602627017643457536,16948843251695596337,1480292565171508501,12401536788713377300,5994673473795145745,3549377685463242172,13837822369553534660,1022687994686210114,198668836511264783,16289010880643859473,1448963915924328944,2167322839898391232,11386226101521052640,293091391446193686,12725836727580951806,16168732318901960201,1936632509440909408,288318343280320542,16168468517708240542,1010545770281050722,1446814396226934037,11385629152051978336,1591510113120687895,7466407939966772960,11243725615475974183,90425898206321920,1138353030381476670,7927175350119865121,54078384447619165,2315659594525639182,11171212961096458338,5934330643770701,14330624480217404436,25906826280771340,90423844958901525,652238854]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 48 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w0,w3,w27,w31,w69],[w35,w0,w3,w31,w69],[w8,w0,w3,w28,w31,w69],[w8,w3,w28,w31,w69],[w10,w8,w3,w31,w69],[w11,w8,w0,w3,w31,w69],[w45,w8,w0,w3,w31,w69],[w8,w0,w3,w31,w69,w181],[w63,w8,w0,w3,w31,w69],[w8,w0,w36,w3,w31,w69],[w47,w8,w0,w3,w31,w69],[w8,w0,w61,w3,w31,w69],[w8,w0,w3,w31,w69,w157],[w186,w8,w0,w3,w31,w69],[w107,w8,w0,w3,w31,w69],[w8,w0,w3,w65,w31,w69],[w180,w8,w0,w3,w31,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 48) (nx := s23_x_6) (decHints s23_P 977 [3748178187902036788,12015705158477755444,867439510822256780,1031371837805698608,12730791160788563907,1135716611665899533,4460032462746045197,667342643680002533,1027685219249098816,3539277159573365472,12345780559990370598,14042386061428115941,3617006248006897698,313444051376414813,4268088888306254260,136157763385668528,13774823252610094,4994497835965296645,16159219069414334478,289360949054370169,1375024915654120468,1026824089595938067,3679512450357601841,4711102829047253791,3548911274299601969,4757491027129794852,1094727597674414385,1518580663743353620,2612954307511988547,1088493769431527748,3179312720381109798,1026876859341550182,3680939611828466001,72955908759614209,1095240304575181299,1447365432250004247,17457132224059283779,7359557067609938816,5787172813140556402,13232639795952608,9291406582734522628,386992989955696352,289090211508564766,1991675154314341710,1088602289951582688,8205735516143940022,16163507208297187954,288845016104333947,16149386958538415625,12692940755694387386,13474976497122653643,6931697567783084796,5059305886521019426,17447139441144750134,16151597332419469488,18107985892147283,16162115081602089715,7466407939968881394,12817288383032713255,3623063484909161296,17429121439392627506,12685270206294470498,792645676301334208,12885311043951266573,2585116901213603543,1013064523135787010,9477122315100652072,9378829271488693125,12908595272917671200,2489098750200066632,11740894328219763339,12750264554584998061,1018622817229324528,3906387045701015040,586031067722547270,917802817251861006,6928333154423983051,7090396857133895458,2440989347563070176]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 17 = s23_d_7.length := rfl
def s23_d_8 : List (List Nat) := [[w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 17) (nx := s23_x_7) (decHints s23_P 46 [13767322309485089461,5959753430850277202,13022611925157398827,14174159268714746052,13030236236144038111,4]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T := 1076640660887502586
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (4042264335,5,[0,1,2,3],false) := mkEqSlice (src := 2) (dst := 4) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (252645135,4,[3,0,1,4],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (572662306,4,[4,2,3],true) := mkSlice (w := 1) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (2290649224,4,[4,2,3],true) := mkSlice (w := 3) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (1426085120,3,[1,2,4],false) := mkSlice (w := 8) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s24_B s22_B s22_L (by decide +kernel)
def s24_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(1431633920,4,[1,2,3],false),(4042264335,5,[0,1,2,3],false),(1145324612,4,[2,3,4],false),(252645135,4,[3,0,1,4],false),(572662306,4,[4,2,3],true),(2290649224,4,[4,2,3],true),(1426085120,3,[1,2,4],false),(3435973836,6,[0,2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,1,3),(3,2,3),(3,6,4)]),(1,[]),(0,[(1,0,1),(0,1,3),(3,2,3)]),(0,[(1,0,1),(3,1,3),(0,2,3)]),(0,[(1,0,1),(3,2,3),(3,5,4)]),(2,[(1,0,2)]),(0,[(1,0,1),(0,1,3)]),(3,[]),(4,[]),(5,[(0,1,0)]),(6,[(0,1,0)]),(6,[(3,1,0)]),(0,[(1,0,1),(3,1,3)]),(0,[(1,0,1),(0,2,3)]),(0,[(1,0,1),(3,2,3)]),(5,[]),(7,[]),(0,[(3,1,2),(1,4,3)]),(8,[(3,1,2),(1,4,3)]),(2,[]),(0,[(3,1,2),(3,4,3)]),(8,[(3,1,2),(3,4,3)]),(0,[(0,1,3),(3,2,3)]),(0,[(3,1,3),(0,2,3)]),(8,[(1,0,1)]),(0,[(2,0,1)]),(8,[(0,1,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(8,[(1,1,2)]),(0,[(1,1,2)]),(8,[(3,1,2)]),(0,[(0,1,3)]),(8,[(0,1,3)]),(8,[(3,1,3)]),(0,[(3,1,3)]),(8,[(0,2,3)]),(0,[(0,2,3)]),(8,[(3,2,3)]),(0,[(3,2,3)]),(8,[]),(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,20,21,22,23,25,26,27],[0,2,8,16,17,18,19,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s24_QM : List Nat := [1,4,256,65536,131072,262144,524288,16777216,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 42 42 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,8,7,16,6,15,9,42,19,43,44,28,5,13,46,20],[21,11,45,14,47,48,31,49,51,37,40,41,12,24,25,26],[27,50,59,60,62,34,35,64,36,39,0,2,3,4,10,17],[18,22,23,29,30,52,53,54,55,56,57,58,32,33,61,63],[65,66,38]]
def s24_d_3 : List (List Nat) := [[w0,w61,w187,w31]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [252]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w0,w3,w188,w27,w31],[w105,w0,w61,w27,w31],[w107,w0,w27,w65,w31],[w0,w3,w187,w31,w69],[w21,w0,w3,w188,w31],[w0,w3,w188,w189,w31],[w190,w0,w3,w188,w31]]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 7 [1886247521648]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 7 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w3,w27,w31,w54,w69],[w47,w0,w3,w27,w31,w69],[w0,w61,w27,w31,w69],[w107,w0,w3,w27,w31,w69],[w107,w0,w27,w31,w69],[w0,w3,w27,w65,w31,w69],[w105,w0,w3,w27,w31,w69],[w21,w47,w0,w3,w31,w69],[w120,w8,w0,w3,w31,w69],[w8,w0,w3,w65,w54,w69],[w8,w0,w3,w31,w101,w69],[w8,w0,w3,w31,w191,w69],[w8,w0,w3,w31,w191],[w47,w8,w0,w3,w31,w192],[w47,w8,w0,w3,w188,w31],[w8,w0,w3,w188,w31,w69],[w8,w0,w3,w188,w31],[w47,w8,w0,w3,w65,w69],[w105,w47,w8,w0,w3,w69],[w193,w8,w0,w3,w31,w69],[w105,w8,w0,w61,w3,w31],[w8,w0,w168,w3,w31,w69],[w107,w8,w0,w3,w65,w31],[w8,w0,w3,w31,w58,w69],[w8,w0,w3,w167,w31,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 7) (nx := s24_x_4) (decHints s24_P 100 [275922722549285156,7631072674578864,721058290015318043,4252059453796657707,9643562582478500651,4284248930778110795,6578434536183147419,1646488435697586219,2216716250]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 25 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w0,w3,w27,w31,w69],[w21,w0,w3,w31,w69],[w8,w0,w36,w3,w31,w69],[w8,w0,w3,w31,w54,w69],[w55,w8,w0,w3,w31,w69],[w47,w8,w0,w3,w31,w69],[w8,w0,w61,w3,w31,w69],[w107,w8,w0,w3,w31,w69],[w8,w0,w3,w65,w31,w69],[w105,w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 25) (nx := s24_x_5) (decHints s24_P 338 [2684801040143100964,1807932330208406564,5766109826689511434,16311480801846888886,1374125781378278337,73489182953431243,14249690836187103457,3536195146323004948,5999702732054070131,15785451714587537986,1441170942095002323,1215990801026519266,220134536740326845,1383769172688810086,13475051417544744321,1376888384202258699,725889128960935875,17370121138740470814,80503153055825952,1095359889624129692,14684760657194246164,16184545133824318155,13744619591467711942,14701945699085262274,3755444649768911616,216194089200398562,14090615828980476686,3943990231775422]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 10 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 10) (nx := s24_x_6) (decHints s24_P 46 [5789666836343749408,887785681698545744,11185670035225948754,240794871726251]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T := 67266652524182186
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3435973836,5,[0,2,4,3],false) := mkSlice (w := 2) s25_B s19_B s19_L (by decide +kernel)
def s25_Z : List SliceD := [(3435973836,5,[0,2,4,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,18,19,21,22,23],[0,2,4,6,8,10,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608]
def s25_QM : List Nat := [1,4,16,64,256,1024,65536,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w8,w0,w3,w31,w69]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2528]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def stop_T := 6869947612007941316
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,16,24),(4,1,17),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (9570295239278626,4,[5,4,2],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (9838263503687778304,4,[3,2,4],false) := mkSlice (w := 35) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,9,[5,2,1,4,0],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (2449995581255328256,4,[5,4,2],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (11141290,5,[1,2,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,9,[1,3,4,2,0],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3689292520605548544,5,[3,5,0,2],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,8,[3,5,1,2,0],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,9,[3,1,2,4,0],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (280375465148160,4,[2,1,5,0],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3458817291183992832,3,[5,4,0],false) := mkSlice (w := 12) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374966859414961920,8,[1,5,4,2,0],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11936128518282651045,6,[1,3,5,0,4],false) := mkEqSlice (src := 0) (dst := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71776119077928960,6,[5,1,2,0],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3422604288,4,[0,2,4],true) := mkSlice (w := 10) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689348813882916864,6,[3,2,4,0],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(9570295239278626,4,[5,4,2],false),(9838263503687778304,4,[3,2,4],false),(71777214294589695,9,[5,2,1,4,0],false),(2449995581255328256,4,[5,4,2],false),(11141290,5,[1,2,4],false),(4294967295,9,[1,3,4,2,0],false),(3689292520605548544,5,[3,5,0,2],false),(18446462603027742720,8,[3,5,1,2,0],false),(18446744069414584320,9,[3,1,2,4,0],false),(280375465148160,4,[2,1,5,0],false),(3458817291183992832,3,[5,4,0],false),(18374966859414961920,8,[1,5,4,2,0],false),(252641280,4,[3,0,1],false),(11936128518282651045,6,[1,3,5,0,4],false),(71776119077928960,6,[5,1,2,0],false),(3422604288,4,[0,2,4],true),(3689348813882916864,6,[3,2,4,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,4,2),(0,4,3),(1,6,2),(0,6,1)]),(2,[(0,4,2),(0,4,3),(1,6,2),(3,6,1)]),(3,[]),(4,[(3,1,2)]),(2,[(3,4,2),(1,5,1),(0,4,3),(0,7,1)]),(2,[(3,4,2),(1,5,1),(0,4,3),(1,7,1)]),(4,[(0,1,2)]),(2,[(3,4,2),(1,5,1),(0,4,3),(3,7,1)]),(2,[(3,4,2),(1,5,1),(0,4,3),(1,7,6)]),(2,[(3,4,2),(1,5,1),(0,4,3),(3,7,6)]),(2,[(2,4,1),(0,4,3),(1,6,1)]),(4,[(2,1,2)]),(5,[(2,4,3),(0,5,0),(3,6,4),(0,7,2)]),(5,[(2,4,3),(0,5,0),(3,6,2),(0,4,2)]),(5,[(2,4,3),(0,5,0),(1,5,0),(3,6,7)]),(5,[(2,4,3),(0,5,0),(3,5,2),(0,4,2)]),(5,[(2,4,3),(2,5,0),(3,6,4),(0,7,2)]),(5,[(2,4,3),(2,5,0),(3,6,2),(0,4,2)]),(5,[(2,4,3),(3,5,0),(3,5,2),(0,4,2)]),(6,[]),(5,[(2,4,3),(3,5,0),(0,4,2),(3,6,2)]),(5,[(2,4,3),(3,5,0),(0,4,2),(3,0,2)]),(7,[(2,4,3),(1,5,3)]),(8,[(2,4,2),(3,5,3),(0,4,3),(1,1,2)]),(5,[(2,4,3),(0,4,2),(1,6,0),(3,5,7)]),(2,[(2,4,1),(0,4,3),(1,6,2),(3,5,7)]),(2,[(2,4,1),(0,4,3),(2,6,2),(1,7,1)]),(5,[(2,4,3),(0,4,2),(3,6,0),(3,0,2)]),(7,[(2,4,3),(3,4,3),(1,5,6)]),(2,[(2,4,1),(0,4,3),(1,2,1),(3,6,7)]),(5,[(2,4,3),(0,4,2),(2,0,3),(3,7,2)]),(2,[(2,4,1),(0,4,3),(3,2,1),(1,7,6)]),(5,[(2,4,3),(0,4,2),(3,0,2),(1,5,7)]),(5,[(0,4,2),(0,5,0),(1,5,0),(3,6,7)]),(5,[(0,4,2),(1,5,0),(2,6,3)]),(2,[(0,4,3),(1,5,2),(3,5,1),(2,6,1)]),(5,[(0,4,2),(0,5,3),(1,5,3),(3,6,7)]),(8,[(0,4,3),(0,5,2),(1,5,2),(3,6,7)]),(1,[(0,0,2)]),(5,[(2,0,3),(3,5,4),(0,3,2),(2,4,7)]),(7,[(2,3,4)]),(5,[(0,4,0),(1,5,3),(0,4,2)]),(2,[(0,4,2),(1,5,1),(0,4,3)]),(8,[(0,2,3)]),(9,[]),(5,[(0,4,0),(1,5,3),(0,6,2)]),(5,[(0,4,0),(1,5,3),(3,1,2)]),(8,[(0,4,1),(1,5,2),(3,0,3)]),(8,[(0,4,3),(0,5,2)]),(8,[(0,4,2),(3,5,3)]),(5,[(0,4,0),(0,4,3),(0,4,2)]),(8,[(2,4,2),(3,5,3)]),(8,[(2,4,2),(0,4,3)]),(5,[(2,4,3),(0,4,2)]),(5,[(0,4,0),(2,4,3),(0,4,2)]),(8,[(0,4,3),(3,5,2)]),(5,[(0,4,0),(0,4,2),(1,6,0)]),(2,[(0,4,2),(0,4,3),(1,6,2)]),(7,[(0,4,3)]),(2,[(0,4,2),(0,4,3),(0,6,1)]),(2,[(0,4,2),(0,4,3),(1,6,1)]),(2,[(0,4,2),(0,4,3),(2,6,1)]),(2,[(0,4,2),(0,4,3),(3,6,1)]),(8,[(0,2,3),(2,4,5)]),(8,[(3,2,3),(3,5,4)]),(8,[(1,4,1),(0,5,3),(1,6,2)]),(8,[(1,4,1),(2,5,2),(0,6,3)]),(7,[(1,4,2),(2,5,3)]),(8,[(1,4,1),(2,5,2),(3,6,3)]),(8,[(1,4,1),(2,5,2),(3,0,3)]),(5,[(1,4,0),(2,5,3),(3,1,2)]),(5,[(1,4,0),(0,5,2),(1,6,3)]),(2,[(1,4,2),(0,5,3),(1,6,1)]),(4,[(1,2,1)]),(7,[(1,4,2),(1,5,3)]),(8,[(1,4,1),(0,5,3),(3,6,2)]),(8,[(1,4,1),(0,2,3),(2,5,6)]),(7,[(2,4,2),(2,5,3)]),(5,[(2,4,0),(1,5,3),(0,3,2)]),(7,[(2,4,2),(1,5,3)]),(5,[(2,4,0),(1,5,3),(0,6,2)]),(8,[(2,4,1),(1,5,2),(0,6,3)]),(5,[(2,4,0),(2,5,3),(3,6,2)]),(5,[(2,4,0),(1,5,1)]),(7,[(2,4,2),(1,5,0)]),(5,[(2,4,0),(1,5,1),(0,6,2)]),(5,[(0,4,2),(2,5,0),(1,6,3)]),(5,[(2,4,0),(3,5,2),(1,6,3)]),(8,[(2,4,1),(3,5,3),(1,6,2)]),(10,[]),(2,[(0,4,1),(3,5,4)]),(5,[(2,4,0),(0,4,3),(3,6,4)]),(11,[(2,4,3),(0,4,2)]),(5,[(2,4,0),(2,4,3),(0,4,2)]),(11,[(0,4,2),(3,5,3)]),(11,[(0,3,2),(2,4,5)]),(2,[(0,1,3),(3,5,3)]),(11,[(3,3,2),(3,5,4)]),(7,[(1,2,3),(3,4,5)]),(8,[(3,4,1),(1,5,2),(0,4,3)]),(5,[(3,4,0),(1,5,3),(0,4,2)]),(2,[(3,4,2),(1,5,1),(0,4,3)]),(8,[(3,4,1),(1,5,2),(0,2,3)]),(8,[(3,4,1),(1,5,2),(0,6,3)]),(5,[(3,4,0),(1,5,3),(3,1,2)]),(8,[(3,4,1),(1,5,2),(3,0,3)]),(4,[]),(8,[(3,4,1),(3,5,2),(3,0,3)]),(8,[(3,4,1),(3,5,3),(0,2,3)]),(8,[(3,4,1),(3,5,3),(3,0,3)]),(8,[(3,4,1),(3,5,3),(0,6,2)]),(8,[(3,4,1),(3,5,3),(2,6,0)]),(8,[(3,4,1),(0,2,3),(1,5,6)]),(12,[]),(8,[(0,2,3),(1,1,5)]),(8,[(0,4,2),(3,5,4),(1,1,2)]),(8,[(0,4,2),(1,5,0),(1,1,2)]),(8,[(0,4,2),(3,5,3),(0,4,3)]),(8,[(0,4,2),(1,4,2),(3,5,6)]),(8,[(0,4,2),(0,4,3),(1,6,2)]),(13,[]),(14,[(1,1,2)]),(8,[(0,4,2),(1,1,2),(3,0,3)]),(8,[(0,4,2),(0,1,3),(1,6,2)]),(5,[(2,4,3),(0,5,0),(3,6,4)]),(8,[(2,4,2),(0,5,1),(3,6,3)]),(5,[(2,4,3),(0,5,0),(3,6,2)]),(5,[(2,4,3),(0,5,0),(3,5,2)]),(8,[(2,4,2),(0,5,1),(0,4,3)]),(5,[(2,4,3),(0,5,0),(0,4,2)]),(7,[(2,4,3),(1,5,2)]),(5,[(2,4,3),(1,5,0),(0,4,2)]),(2,[(2,4,1),(1,5,2),(0,4,3)]),(8,[(2,1,2)]),(5,[(2,4,3),(2,5,0),(3,6,4)]),(2,[(2,4,1),(2,5,2),(3,6,4)]),(5,[(2,4,3),(2,5,0),(3,6,2)]),(5,[(2,4,3),(2,5,0),(0,4,2)]),(2,[(2,4,1),(2,5,2),(0,4,3)]),(5,[(2,4,3),(3,5,0),(3,5,2)]),(8,[(2,4,2),(3,5,1),(0,4,3)]),(5,[(2,4,3),(3,5,0),(0,4,2)]),(8,[(2,4,2),(3,5,1),(3,6,3)]),(5,[(2,4,3),(3,5,0),(3,6,2)]),(5,[(2,4,3),(3,5,0),(3,0,2)]),(8,[(2,4,2),(3,5,3),(0,4,3)]),(7,[(2,4,3)]),(5,[(2,4,3),(3,5,2),(0,4,2)]),(8,[(2,4,2),(3,5,3),(1,1,2)]),(8,[(2,4,2),(3,5,3),(2,1,2)]),(5,[(2,4,3),(3,5,2),(2,0,3)]),(8,[(2,4,2),(0,4,3),(1,6,2)]),(8,[(2,4,2),(0,4,3),(3,6,2)]),(5,[(2,4,3),(0,4,2),(0,6,0)]),(5,[(2,4,3),(0,4,2),(1,6,0)]),(2,[(2,4,1),(0,4,3),(1,6,2)]),(5,[(2,4,3),(0,4,2),(2,6,0)]),(2,[(2,4,1),(0,4,3),(2,6,2)]),(5,[(2,4,3),(0,4,2),(3,6,0)]),(5,[(2,4,3),(0,4,2),(1,6,3)]),(2,[(2,4,1),(0,4,3),(3,6,1)]),(8,[(2,4,2),(0,4,3),(1,1,2)]),(5,[(2,4,3),(0,4,2),(1,0,3)]),(2,[(2,4,1),(0,4,3),(1,2,1)]),(7,[(2,4,3),(1,2,3)]),(8,[(2,4,2),(0,4,3),(2,1,2)]),(5,[(2,4,3),(0,4,2),(2,0,3)]),(2,[(2,4,1),(0,4,3),(3,2,1)]),(5,[(2,4,3),(0,4,2),(3,0,2)]),(8,[(2,4,2),(1,1,2),(0,2,3)]),(5,[(2,4,3),(1,0,3),(0,6,2)]),(8,[(2,4,2),(1,1,2),(3,0,3)]),(8,[(0,4,3),(2,1,2),(3,6,3)]),(5,[(2,4,3),(2,0,3),(3,6,2)]),(5,[(2,4,3),(3,0,2),(1,5,6)]),(8,[(2,4,2),(0,2,3),(1,5,6)]),(8,[(0,4,3),(0,5,1),(1,6,2)]),(5,[(0,4,2),(0,5,0),(1,6,3)]),(5,[(0,4,2),(0,5,0),(1,5,0)]),(2,[(0,4,3),(1,5,2),(0,5,1)]),(8,[(2,4,2),(0,5,3)]),(2,[(0,4,3),(1,5,2),(3,5,1)]),(5,[(0,4,2),(1,5,0),(2,0,3)]),(2,[(0,4,3),(1,5,2),(2,6,1)]),(2,[(0,4,3),(2,5,2),(1,6,1)]),(5,[(0,4,2),(2,5,0),(3,5,0)]),(2,[(0,4,3),(2,5,2),(3,5,1)]),(8,[(0,4,3),(3,5,1),(1,6,2)]),(5,[(0,4,2),(3,5,0),(1,6,3)]),(5,[(0,4,2),(3,5,0),(1,0,3)]),(5,[(0,4,2),(3,5,0),(3,0,2)]),(2,[(0,4,3),(0,5,1),(1,6,2)]),(8,[(0,4,3),(0,5,2),(3,6,1)]),(8,[(0,4,3),(0,5,2),(1,5,2)]),(8,[(0,4,3),(2,5,2),(3,5,2)]),(2,[(0,4,3),(2,5,1),(3,5,1)]),(8,[(0,4,3),(0,1,2),(1,5,6)]),(8,[(0,4,3),(0,1,2),(2,4,6)]),(5,[(0,4,2),(1,0,3),(0,5,6)]),(5,[(0,4,2),(1,0,3),(3,5,6)]),(2,[(0,4,3),(1,2,1),(3,5,6)]),(5,[(0,4,2),(1,0,3),(0,4,6)]),(7,[(1,2,3),(0,4,5)]),(2,[(0,4,3),(1,2,1),(0,4,6)]),(8,[(0,4,3),(2,1,2),(1,6,5)]),(5,[(0,4,2),(2,0,3),(1,6,5)]),(5,[(0,4,2),(2,0,3),(3,6,5)]),(8,[(0,4,3),(2,1,2),(3,6,5)]),(5,[(0,4,2),(2,0,3),(3,6,2)]),(2,[(0,4,3),(3,2,1),(1,6,5)]),(2,[(0,4,3),(3,2,1),(3,6,4)]),(8,[(0,1,2),(1,1,2),(3,5,6)]),(5,[(1,0,3),(0,4,5),(3,1,2)]),(1,[(3,0,2)]),(8,[(1,1,2),(0,2,3),(2,4,6)]),(2,[(1,2,1),(0,5,3),(2,4,6)]),(5,[(1,0,3),(0,5,2),(2,4,6)]),(5,[(2,0,3),(3,5,4),(0,3,2)]),(5,[(2,0,3),(3,5,4),(3,3,2)]),(8,[(2,1,2),(0,2,3),(2,4,6)]),(5,[(2,0,3),(0,3,2),(2,4,6)]),(5,[(0,0,2),(1,5,3),(0,4,6)]),(8,[(0,1,3),(1,5,2),(0,4,6)]),(2,[(3,2,3),(1,5,1),(0,4,6)]),(5,[(3,0,2),(1,5,3),(0,4,6)]),(8,[(0,2,3),(2,4,5),(1,1,5)]),(8,[(0,2,3),(2,4,5),(2,1,5)]),(8,[(3,2,3),(0,5,1),(3,6,4)]),(5,[(3,3,2),(0,5,0),(3,6,4)]),(5,[(3,3,2),(2,5,0),(3,6,4)]),(5,[(0,4,0),(1,5,3)]),(2,[(0,4,2),(1,5,1)]),(5,[(0,4,0),(3,5,2)]),(8,[(0,4,1),(0,4,3)]),(5,[(0,4,0),(0,4,2)]),(2,[(0,4,2),(0,4,3)]),(7,[(2,4,2)]),(5,[(0,4,0),(0,3,2)]),(8,[(0,4,1),(0,2,3)]),(8,[(3,0,3)]),(5,[(3,1,2)]),(5,[(0,4,0),(3,1,2)]),(8,[(0,4,1),(3,0,3)]),(8,[(1,4,1),(0,5,2)]),(11,[]),(8,[(1,4,1),(2,5,2)]),(8,[(1,4,1),(0,5,3)]),(7,[(1,4,2)]),(8,[(1,4,1),(0,2,3)]),(8,[(1,4,1),(3,2,3)]),(8,[(1,4,1),(3,0,3)]),(5,[(2,4,0),(1,5,3)]),(8,[(2,4,1),(1,5,2)]),(5,[(2,4,0),(2,5,3)]),(2,[(2,4,2),(2,5,1)]),(15,[]),(5,[(2,4,0),(3,5,2)]),(8,[(2,4,1),(3,5,3)]),(11,[(0,4,3)]),(11,[(2,4,3)]),(11,[(0,4,2)]),(11,[(0,3,2)]),(2,[(2,4,2),(0,1,3)]),(8,[(2,4,1),(0,2,3)]),(5,[(2,4,0),(0,3,2)]),(8,[(2,4,1),(3,2,3)]),(5,[(2,4,0),(3,3,2)]),(11,[(3,3,2)]),(2,[(2,4,2),(3,1,3)]),(14,[]),(8,[(2,4,1),(3,0,3)]),(8,[(3,4,1),(1,5,2)]),(8,[(3,4,1),(3,5,2)]),(8,[(3,4,1),(3,5,3)]),(8,[(3,4,1),(0,4,3)]),(8,[(3,4,1),(0,2,3)]),(8,[(3,4,1),(3,0,3)]),(8,[(0,4,2),(3,5,4)]),(5,[(0,4,3),(3,5,4)]),(2,[(0,4,1),(1,5,2)]),(8,[(0,4,2),(1,5,1)]),(5,[(0,4,3),(1,5,0)]),(8,[(0,4,2),(3,5,1)]),(5,[(0,4,3),(3,5,0)]),(8,[(0,4,2),(1,5,0)]),(5,[(0,4,3),(1,5,1)]),(16,[]),(8,[(0,4,2),(1,4,2)]),(8,[(0,4,2),(0,4,3)]),(2,[(1,2,1)]),(8,[(0,4,2),(1,1,2)]),(5,[(0,4,3),(1,0,3)]),(2,[(0,4,1),(1,2,1)]),(8,[(0,4,2),(2,1,2)]),(5,[(0,4,3),(2,0,3)]),(5,[(0,4,3),(0,0,2)]),(5,[(0,4,3),(3,0,2)]),(8,[(0,4,2),(3,0,3)]),(5,[(0,4,3),(3,1,2)]),(7,[(1,4,3)]),(8,[(1,4,2),(0,4,3)]),(7,[(1,4,3),(3,2,5)]),(8,[(1,4,2),(0,2,3)]),(8,[(1,4,2),(0,5,3)]),(8,[(1,4,2),(3,0,3)]),(5,[(2,4,3),(0,5,0)]),(5,[(2,4,3),(1,5,0)]),(2,[(2,4,1),(1,5,2)]),(5,[(2,4,3),(2,5,0)]),(2,[(2,4,1),(2,5,2)]),(5,[(2,4,3),(3,5,0)]),(5,[(2,4,3),(0,5,2)]),(5,[(2,4,3),(3,5,2)]),(8,[(2,4,2),(3,4,2)]),(2,[(2,4,1),(0,4,3)]),(8,[(2,4,2),(3,4,3)]),(5,[(2,4,3),(0,0,3)]),(8,[(2,4,2),(1,1,2)]),(5,[(2,4,3),(1,0,3)]),(2,[(2,4,1),(1,2,1)]),(8,[(2,4,2),(2,1,2)]),(5,[(2,4,3),(2,0,3)]),(5,[(2,4,3),(3,0,3)]),(2,[(2,4,1),(3,2,1)]),(8,[(2,4,2),(0,1,3)]),(5,[(2,4,3),(0,0,2)]),(5,[(2,4,3),(3,0,2)]),(8,[(2,4,2),(0,2,3)]),(5,[(2,4,3),(0,3,2)]),(5,[(2,4,3),(3,3,2)]),(8,[(2,4,2),(3,0,3)]),(5,[(2,4,3),(3,1,2)]),(8,[(3,4,2),(1,5,1)]),(8,[(3,4,2),(3,5,3)]),(5,[(0,4,2),(0,5,0)]),(8,[(0,4,3),(0,5,1)]),(5,[(0,4,2),(1,5,0)]),(2,[(0,4,3),(1,5,2)]),(5,[(0,4,2),(2,5,0)]),(2,[(0,4,3),(2,5,2)]),(8,[(0,4,3),(3,5,1)]),(5,[(0,4,2),(3,5,0)]),(2,[(0,4,3),(0,5,1)]),(8,[(0,4,3),(1,5,2)]),(5,[(0,4,2),(1,5,3)]),(2,[(0,4,3),(1,5,1)]),(8,[(0,4,3),(2,5,2)]),(5,[(0,4,2),(2,5,3)]),(2,[(0,4,3),(2,5,1)]),(2,[(0,4,3),(3,5,1)]),(8,[(0,4,3),(0,1,2)]),(5,[(0,4,2),(1,0,3)]),(8,[(0,4,3),(1,1,2)]),(7,[(1,2,3)]),(2,[(0,4,3),(1,2,1)]),(8,[(0,4,3),(2,1,2)]),(5,[(0,4,2),(2,0,3)]),(2,[(0,4,3),(3,2,1)]),(5,[(0,4,2),(3,0,2)]),(8,[(3,4,3),(1,5,2)]),(8,[(3,4,3),(3,5,2)]),(5,[(0,0,3),(2,4,5)]),(5,[(1,0,3),(0,4,5)]),(2,[(1,2,1),(0,4,5)]),(8,[(1,1,2),(0,2,3)]),(8,[(1,1,2),(3,2,3)]),(8,[(1,1,2),(0,5,3)]),(5,[(1,0,3),(0,5,2)]),(8,[(1,1,2),(3,0,3)]),(5,[(2,0,3),(3,5,4)]),(5,[(2,0,3),(3,5,2)]),(2,[(2,2,1),(3,5,3)]),(8,[(2,1,2),(0,2,3)]),(5,[(2,0,3),(0,3,2)]),(8,[(2,1,2),(3,2,3)]),(5,[(2,0,3),(3,3,2)]),(8,[(2,1,2),(3,0,3)]),(5,[(2,0,3),(3,1,2)]),(5,[(3,0,3),(3,5,4)]),(2,[(3,2,1),(3,5,4)]),(2,[(3,2,1),(3,5,3)]),(8,[(3,1,2),(3,5,3)]),(5,[(0,0,2),(2,4,5)]),(5,[(0,0,2),(1,5,3)]),(5,[(3,0,2),(3,5,4)]),(5,[(3,0,2),(1,5,3)]),(8,[(3,1,3),(1,5,2)]),(2,[(3,2,3),(3,5,1)]),(8,[(0,2,3),(1,4,5)]),(5,[(0,3,2),(2,4,5)]),(8,[(0,2,3),(2,1,5)]),(8,[(0,2,3),(3,5,3)]),(5,[(3,3,2),(0,5,0)]),(8,[(3,1,4)]),(5,[(0,4,0)]),(2,[(0,4,2)]),(8,[(1,4,1)]),(2,[(2,4,2)]),(5,[(2,4,0)]),(7,[]),(8,[(3,2,4)]),(2,[(0,4,1)]),(8,[(0,4,2)]),(5,[(0,4,3)]),(8,[(1,4,2)]),(5,[(2,4,3)]),(2,[(2,4,1)]),(8,[(3,4,2)]),(8,[(0,4,3)]),(5,[(0,4,2)]),(2,[(0,4,3)]),(8,[(3,4,3)]),(8,[(3,1,2)]),(5,[(0,0,3)]),(2,[(0,2,1)]),(8,[(1,1,2)]),(5,[(1,0,3)]),(5,[(2,0,3)]),(2,[(2,2,1)]),(5,[(3,0,3)]),(2,[(3,2,1)]),(5,[(0,0,2)]),(8,[(3,1,3)]),(5,[(3,0,2)]),(5,[(0,3,2)]),(8,[(3,2,3)]),(5,[(3,3,2)]),(8,[]),(5,[]),(2,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,6,7,10,14,15,17,18,22,24,25,26,27,28,30,34,36,37,38,39,42,44,45,46,47,49,50,52,54,56,57,58,59,60,62],[0,1,3,4,5,8,9,11,12,13,16,19,20,21,23,29,31,32,33,35,40,41,43,48,51,53,55,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,64,128,1024,16384,32768,131072,262144,4194304,16777216,33554432,67108864,134217728,268435456,1073741824,17179869184,68719476736,137438953472,274877906944,549755813888,4398046511104,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,4503599627370496,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,8,16,32,256,512,2048,4096,8192,65536,524288,1048576,2097152,8388608,536870912,2147483648,4294967296,8589934592,34359738368,1099511627776,2199023255552,8796093022208,281474976710656,2251799813685248,9007199254740992,36028797018963968,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 432 432 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,4,21,115,5,91,46,108,8,42,24,55,45,288,60],[13,92,148,257,246,12,53,50,401,54,75,51,66,49,242,301],[98,241,355,238,48,135,65,291,57,123,249,79,94,93,261,262],[40,97,432,43,96,450,182,36,69,458,473,433,85,99,121,462],[483,472,263,269,271,434,435,438,439,440,441,147,478,481,345,346],[30,67,442,124,126,466,468,475,477,166,485,491,505,506,436,511],[546,313,314,81,101,102,446,448,451,457,459,461,469,153,154,479],[482,484,486,487,170,488,492,504,507,449,260,273,292,547,548,575],[71,80,88,445,447,453,455,456,460,463,464,465,149,467,476,160],[161,173,489,493,494,497,204,499,215,508,437,454,515,536,551,558],[560,402,414,23,73,89,100,105,106,116,125,452,132,471,474,480],[490,496,498,500,502,509,443,444,274,501,510,279,513,516,517,518],[519,296,521,524,525,533,535,544,552,553,555,562,569,570,571,572],[573,574,576,325,578,580,333,368,395,403,407,417,14,38,39,70],[72,76,86,107,122,141,155,164,165,167,174,201,206,207,503,247],[248,251,470,267,268,275,512,514,522,302,523,527,528,529,530,531],[532,534,537,538,539,540,541,542,543,545,549]]
def stop_d_5 : List (List Nat) := [[w153,w114,w3,w194,w31,w195],[w196,w8,w0,w3,w197,w195],[w8,w198,w3,w31,w69,w195]]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 3 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w129,w12,w153,w0,w3,w31,w195],[w12,w153,w0,w3,w199,w31,w195],[w12,w141,w200,w3,w31,w69,w195],[w201,w12,w200,w3,w31,w69,w195],[w202,w8,w0,w3,w31,w69,w195],[w8,w0,w3,w203,w31,w69,w195],[w5,w8,w0,w61,w3,w204,w195],[w141,w153,w0,w15,w31,w69,w195],[w153,w0,w15,w205,w31,w69,w195],[w206,w153,w0,w15,w31,w69,w195],[w201,w153,w0,w15,w31,w69,w195],[w153,w0,w3,w207,w31,w69,w195],[w208,w153,w0,w3,w31,w69,w195],[w153,w0,w15,w207,w31,w69,w195],[w208,w153,w0,w15,w31,w69,w195],[w153,w0,w209,w3,w31,w69,w195],[w210,w153,w0,w3,w31,w69,w195],[w21,w153,w0,w205,w31,w69,w195],[w21,w211,w0,w3,w31,w69,w195],[w8,w111,w3,w212,w31,w69,w195],[w21,w153,w0,w3,w212,w31,w195],[w8,w213,w3,w31,w69,w195],[w8,w0,w3,w214,w31,w69,w195],[w215,w153,w0,w3,w199,w31,w195],[w8,w111,w3,w70,w31,w69,w195],[w24,w0,w3,w199,w31,w69,w195],[w21,w216,w0,w3,w31,w69,w195],[w8,w114,w3,w194,w31,w69,w195],[w21,w153,w0,w3,w194,w31,w195],[w217,w153,w114,w3,w31,w69,w195],[w153,w114,w0,w3,w199,w31,w195],[w21,w218,w153,w0,w3,w31,w195],[w21,w153,w114,w28,w31,w69,w195],[w21,w63,w153,w114,w3,w31,w195],[w21,w153,w0,w199,w205,w31,w195],[w21,w201,w153,w0,w199,w31,w195],[w21,w153,w0,w199,w28,w31,w195],[w21,w11,w153,w0,w199,w31,w195],[w8,w0,w3,w219,w31,w69,w195],[w220,w0,w3,w199,w31,w69,w195],[w221,w153,w0,w3,w31,w69,w195],[w21,w153,w0,w222,w31,w69,w195],[w153,w0,w223,w3,w31,w69,w195],[w21,w153,w0,w224,w31,w69,w195],[w21,w153,w0,w225,w31,w69,w195],[w21,w226,w153,w28,w31,w69,w195],[w21,w63,w226,w153,w3,w31,w195],[w21,w63,w153,w0,w205,w31,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 3) (nx := stop_x_5) (decHints stop_P 114 [16149961100203450128,1519402883426033680,10380217759959548127,1517906648341941744,648711920271622367,1004549123209931605,1157670299856077552,1215790484549476384,563516274378614738,99375992095694617,1215706439145719537,17294109543166380441,4328204824121155853,37995895781855312]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w21,w227,w153,w0,w31,w69,w195],[w21,w63,w201,w153,w0,w31,w195],[w21,w228,w0,w3,w31,w69,w195],[w21,w228,w153,w0,w31,w69,w195],[w21,w229,w0,w3,w31,w69,w195],[w21,w153,w0,w3,w70,w31,w195],[w21,w153,w230,w0,w31,w69,w195],[w21,w231,w153,w0,w3,w31,w195],[w8,w200,w3,w222,w31,w69,w195],[w232,w8,w3,w31,w69,w195],[w8,w0,w233,w3,w31,w69,w195],[w8,w0,w234,w3,w31,w69,w195],[w235,w201,w8,w0,w31,w69,w195],[w201,w8,w0,w225,w31,w69,w195],[w226,w24,w153,w3,w31,w69,w195],[w142,w8,w0,w205,w31,w69,w195],[w236,w8,w0,w205,w31,w69,w195],[w236,w8,w0,w31,w69,w195],[w237,w238,w8,w3,w31,w69,w195],[w142,w24,w0,w3,w31,w69,w195],[w239,w8,w0,w3,w240,w69,w195],[w241,w8,w0,w3,w31,w69,w195],[w142,w115,w0,w3,w31,w69,w195],[w196,w8,w0,w3,w242,w69,w195],[w243,w8,w244,w3,w31,w69,w195],[w142,w220,w0,w3,w31,w69,w195],[w142,w245,w0,w3,w31,w69,w195],[w246,w8,w244,w3,w31,w69,w195],[w247,w8,w248,w3,w31,w69,w195],[w142,w218,w8,w0,w3,w31,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 3) (nx := stop_x_5) (decHints stop_P 54 [67850817569903903,2368613169717321951,86146680753164322,3828305756185301330,12626671339708788481,170292712914758387,18018620638168747504,160]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 78 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w153,w0,w3,w249,w31,w69,w195],[w8,w0,w61,w3,w249,w31,w69,w195],[w8,w0,w3,w250,w31,w69,w195],[w105,w8,w0,w3,w249,w69,w195],[w12,w141,w8,w0,w3,w31,w69,w195],[w129,w12,w8,w0,w3,w31,w69,w195],[w12,w6,w153,w0,w3,w31,w69,w195],[w12,w8,w0,w3,w199,w31,w69,w195],[w21,w12,w153,w0,w3,w31,w69,w195],[w201,w12,w8,w0,w3,w31,w69,w195],[w12,w153,w200,w3,w31,w69,w195],[w12,w141,w153,w0,w3,w31,w69,w195],[w12,w153,w0,w3,w205,w31,w69,w195],[w206,w12,w153,w0,w3,w31,w69,w195],[w201,w12,w153,w0,w3,w31,w69,w195],[w8,w0,w61,w3,w251,w31,w69,w195],[w142,w12,w8,w0,w3,w31,w69,w195],[w12,w252,w8,w0,w3,w31,w69,w195],[w253,w8,w0,w3,w31,w69,w195],[w254,w8,w0,w3,w255,w31,w69,w195],[w8,w0,w3,w255,w31,w69,w195],[w254,w8,w0,w61,w3,w31,w69,w195],[w105,w254,w8,w0,w3,w69,w195],[w8,w0,w256,w3,w257,w31,w69,w195],[w8,w0,w3,w257,w31,w69,w195],[w258,w8,w0,w256,w3,w31,w69,w195],[w8,w4,w61,w3,w59,w31,w69,w195],[w243,w8,w4,w61,w3,w31,w69,w195],[w259,w8,w0,w61,w3,w31,w69,w195],[w259,w8,w0,w3,w31,w69,w195],[w107,w8,w0,w4,w61,w3,w31,w195],[w8,w0,w61,w3,w13,w31,w69,w195],[w8,w0,w3,w260,w31,w69,w195],[w8,w0,w3,w194,w31,w69,w195],[w217,w8,w0,w61,w3,w31,w69,w195],[w5,w8,w0,w61,w3,w261,w69,w195],[w107,w5,w8,w0,w3,w261,w69,w195],[w5,w8,w0,w3,w204,w69,w195],[w8,w0,w3,w224,w31,w69,w195],[w8,w0,w3,w262,w31,w69,w195],[w21,w5,w6,w0,w3,w31,w69,w195],[w5,w141,w8,w0,w3,w31,w69,w195],[w5,w129,w8,w0,w3,w31,w69,w195],[w206,w5,w8,w0,w3,w31,w69,w195],[w5,w8,w0,w3,w199,w31,w69,w195],[w21,w5,w153,w0,w3,w31,w69,w195],[w5,w8,w0,w3,w205,w31,w69,w195],[w5,w201,w8,w0,w3,w31,w69,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 78) (nx := stop_x_6) (decHints stop_P 649 [135422487012876593,873943725249730768,10583741699078666547,153156613378868656,144363678746227681,3214444294704259107,3214493285185339875,1175723183667478789,2319636920809950721,13479291294905735120,1788211558657036041,76570199659899694,8465337955500371,117953343991642639,806389730990153489,1120578064943984659,1004739227513196026,16072094795312464355,4674649526438469424,13907407827372150784,8075241105836343633,16505155357260252703,13210254934936915440,689209135286181237,10942908925624381697,13228498539121869999,2314852407997731509,1021284628682968578,17679709240171451823,10877916427664576346,13580891578228501,10876447471406543105,6444375858149983775,7708545040080314133,6616929108923653936,1193463798754121563,6413213976485714689,11403360108551206161,1836908693299450077,5827417184758067547,72376316331376131,8129097422389383185,16213564626998415583,10380824816105224051,15123176673861704719,15051132269480664325,16167084632005479941,5827511665845732820,63460572578973143,1679692225754173697,16235886707318194720,18045773752522736370,1563611225821062413,2328671416969681519,114561420089844704,1153238537634664706,216338812687044865,1157694544455343374,6006567155667413856,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w8,w0,w61,w3,w263,w31,w69,w195],[w247,w8,w0,w61,w3,w31,w69,w195],[w142,w5,w8,w0,w3,w31,w69,w195],[w107,w5,w8,w0,w61,w3,w31,w195],[w5,w252,w8,w0,w3,w31,w69,w195],[w153,w0,w3,w15,w31,w69,w195],[w8,w0,w61,w3,w15,w31,w69,w195],[w8,w0,w61,w15,w31,w69,w195],[w107,w8,w0,w15,w31,w69,w195],[w8,w0,w3,w264,w15,w31,w69,w195],[w8,w0,w3,w264,w31,w69,w195],[w265,w8,w0,w3,w31,w69,w195],[w105,w8,w0,w3,w15,w69,w195],[w153,w0,w15,w31,w69,w195],[w8,w0,w264,w15,w31,w69,w195],[w265,w8,w0,w15,w31,w69,w195],[w105,w8,w0,w15,w69,w195],[w105,w8,w16,w0,w69,w195],[w8,w266,w0,w61,w3,w31,w195],[w107,w8,w266,w0,w3,w31,w195],[w105,w8,w266,w0,w3,w195],[w8,w267,w266,w0,w3,w31,w195],[w265,w8,w266,w0,w3,w31,w195],[w268,w8,w266,w0,w3,w195],[w26,w141,w153,w0,w3,w31,w69,w195],[w26,w153,w0,w3,w205,w31,w69,w195],[w206,w26,w153,w0,w3,w31,w69,w195],[w26,w201,w153,w0,w3,w31,w69,w195],[w8,w0,w61,w3,w269,w31,w69,w195],[w8,w0,w3,w269,w31,w69,w195],[w26,w8,w61,w3,w59,w31,w69,w195],[w21,w6,w0,w28,w31,w69,w195],[w8,w0,w270,w3,w31,w69,w195],[w6,w8,w0,w28,w148,w69,w195],[w8,w271,w3,w31,w69,w195],[w129,w153,w8,w0,w3,w31,w195],[w272,w0,w3,w31,w69,w195],[w6,w153,w8,w0,w205,w31,w69,w195],[w6,w8,w0,w205,w31,w69,w195],[w105,w6,w8,w0,w28,w69,w195],[w8,w0,w273,w3,w31,w69,w195],[w6,w8,w0,w108,w31,w69,w195],[w206,w153,w0,w3,w27,w31,w69,w195],[w20,w8,w0,w61,w3,w31,w69,w195],[w107,w8,w0,w3,w274,w31,w195],[w21,w115,w0,w3,w31,w69,w195],[w21,w8,w0,w3,w212,w31,w69,w195],[w215,w8,w111,w3,w31,w69,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 78) (nx := stop_x_6) (decHints stop_P 1193 [14342114339668989697,1103417183824777237,13183917863319101693,1224996762284535552,17699975442815049779,11741787558719451554,6582908563930417455,10417592793882818915,153222688524011824,9659650970305500502,383703174383404345,3523237772638822926,409989565024265525,704524665586383203,241796941721112585,1537700137570758883,2320199402599561553,3986545835695773442,2314885418110510350,63615552383496224,12670585551533252144,3183027655383573336,3454533935884669189,3409667958054593035,3531121248807485706,1270847554877260560,2306535761450653999,662188115138576643,1537418660786286849,5766078424667972433,16241552567055876368,3847497083146931792,16288958972455559170,153157786484743681,2450556469592989698,6164017695029154275,2440988393811748147,9042521650896942,6728623612143480866,671939189589155872,257676255649401097,5774183941067178353,64458175018931473,8431336855824275214,7301237756067205345,495961257777438722,153124594977484290,2315415366122295779,8111147812923140178,153222649098409733,1006997865642545429,2320199403795645703,3823053668310152450,16285616449018553683,2306408166816875014,2450523368602067714,10733510635677045280,16211077738274274575,11254490061704201903,12042356501335969617,3499463570599664405,3473876822678110473,689088136866665998,17831001315654063630,16456159730072608998,1237678550033571344,8133905607708180836,8422015116148510945,17592227689064240209,5000981271432816397,4716473081979534866,1010317131649413601,16669800243677036631,6300781367610668096,17582651655340494917,16145422604558475089,2342162562081099794,6057769643153683458,13209362409510273664,13185237556718697136,1085649500490018650,4778236951543136179,17592225490033189612,314695079737696897,7062846056305471886,17677822639015470048,1158907596276631030,795748931978996624,808296513226280453,16144950429999030373,12639668029851830994,16084484414487327233,16071078421250047856,17356891264491847808,137809166546]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w215,w8,w0,w3,w199,w31,w69,w195],[w215,w21,w153,w0,w3,w31,w69,w195],[w8,w0,w111,w3,w199,w31,w69,w195],[w21,w153,w0,w111,w3,w31,w69,w195],[w10,w8,w111,w3,w31,w69,w195],[w8,w102,w111,w3,w31,w69,w195],[w8,w0,w275,w3,w31,w69,w195],[w8,w0,w111,w61,w3,w31,w69,w195],[w21,w24,w0,w3,w31,w69,w195],[w21,w8,w0,w3,w194,w31,w69,w195],[w217,w8,w114,w3,w31,w69,w195],[w217,w8,w0,w3,w199,w31,w69,w195],[w217,w21,w153,w0,w3,w31,w69,w195],[w8,w114,w0,w3,w199,w31,w69,w195],[w21,w153,w114,w0,w3,w31,w69,w195],[w21,w218,w8,w0,w3,w31,w69,w195],[w21,w8,w114,w28,w31,w69,w195],[w21,w63,w8,w114,w3,w31,w69,w195],[w21,w8,w0,w205,w31,w69,w195],[w206,w8,w0,w3,w199,w31,w195],[w206,w8,w0,w205,w31,w69,w195],[w21,w153,w8,w0,w3,w199,w31,w195],[w21,w153,w0,w3,w199,w31,w195],[w21,w8,w0,w199,w28,w31,w69,w195],[w21,w11,w8,w0,w199,w31,w69,w195],[w153,w8,w0,w3,w199,w31,w195],[w8,w0,w3,w199,w28,w31,w69,w195],[w10,w8,w0,w3,w199,w31,w69,w195],[w8,w0,w3,w199,w276,w31,w69,w195],[w277,w8,w0,w3,w199,w31,w69,w195],[w107,w8,w0,w3,w199,w31,w195],[w21,w153,w8,w0,w205,w31,w69,w195],[w21,w201,w153,w8,w0,w31,w69,w195],[w21,w201,w8,w0,w31,w69,w195],[w21,w278,w153,w0,w3,w31,w69,w195],[w21,w153,w0,w200,w3,w31,w69,w195],[w21,w279,w153,w0,w3,w31,w69,w195],[w21,w226,w153,w0,w3,w31,w69,w195],[w21,w153,w0,w3,w205,w31,w69,w195],[w21,w153,w0,w205,w31,w69,w195],[w21,w201,w153,w0,w31,w69,w195],[w21,w153,w0,w3,w28,w31,w69,w195],[w21,w153,w0,w28,w31,w69,w195],[w21,w10,w153,w0,w3,w31,w69,w195],[w21,w11,w153,w0,w31,w69,w195],[w21,w63,w153,w0,w3,w31,w195],[w21,w8,w0,w61,w28,w31,w69,w195],[w21,w8,w0,w3,w57,w31,w69,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 78) (nx := stop_x_6) (decHints stop_P 757 [799404306872253197,5693425050190918061,4039152175646510587,1727617589888221200,6344993251348513040,5696491682712158431,16149932528907656716,99381626238010896,6205681976947511314,1689242486008979968,1015017322738417920,14988373314695733254,1004611133657984542,1213597345370805912,12109613489062170847,9024835715924256,1607222387702625009,17080756713033707296,944607846668612048,1084383308643430463,115887475835015316,16721289336824281775,16496890707945947359,1117137924439088107,1805363530660254485,1009094496186421024,76807553246232929,6857027236706517264,770116359675252208,18086469277807151883,13070958770510695339,8207378252918190266,12732211020520532820,13333195387878181744,17343566210573594807,2236796288751460097,17302567070895904240,10378828952454127381,4540923000781479684,17973989878616527025,139911175304354048,7569981301764136857,11221000843070472336,1698560236093673695,795802219717531536,7353032004452642965,6895287161369069323,1034477666951030699,25714501633815625,12916142609395986708,13740851693675103669,207508564773747441,16418169294969314283,16076701725994828273,4854602226042011280,1296226472528292637,4563818660259103839,17346370706828341682,4543000920051564449,6855591609393829362,12820258455247214069,12989295182471251952,3744098455324541210,11592060606142881604,17389522773502805426,18280087914198022669,2247719392705053921,1085879821595161086,4183267779995041813,17355463042104668641,2236911147402068193,1011234999924539071,3321192798949212228,1005430683780256027,6850031168859881626,1153221161238135552,2168834042622112031,13406640569782835519,16069104336308470553,3232]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w105,w21,w8,w0,w28,w69,w195],[w21,w8,w0,w3,w70,w31,w69,w195],[w105,w21,w11,w8,w0,w69,w195],[w8,w0,w280,w3,w31,w69,w195],[w221,w8,w0,w3,w31,w69,w195],[w21,w8,w0,w108,w31,w69,w195],[w21,w281,w8,w0,w31,w69,w195],[w21,w231,w8,w0,w3,w31,w69,w195],[w21,w8,w0,w3,w282,w31,w69,w195],[w153,w8,w0,w3,w222,w31,w69,w195],[w278,w8,w200,w3,w31,w69,w195],[w201,w278,w8,w0,w3,w31,w69,w195],[w141,w8,w0,w200,w3,w31,w69,w195],[w8,w0,w200,w3,w205,w31,w69,w195],[w206,w8,w0,w200,w3,w31,w69,w195],[w201,w8,w0,w200,w3,w31,w69,w195],[w10,w153,w8,w200,w3,w31,w69,w195],[w235,w153,w8,w0,w3,w31,w69,w195],[w10,w8,w200,w3,w31,w69,w195],[w235,w8,w0,w3,w31,w69,w195],[w153,w8,w0,w3,w224,w31,w69,w195],[w279,w226,w8,w3,w31,w69,w195],[w279,w8,w0,w3,w205,w31,w69,w195],[w279,w201,w8,w0,w3,w31,w69,w195],[w153,w8,w0,w3,w225,w31,w69,w195],[w226,w141,w8,w0,w3,w31,w69,w195],[w226,w201,w8,w0,w3,w31,w69,w195],[w226,w153,w8,w3,w28,w31,w69,w195],[w63,w226,w153,w8,w3,w31,w195],[w153,w8,w271,w3,w31,w69,w195],[w283,w153,w8,w3,w31,w69,w195],[w141,w8,w0,w205,w31,w69,w195],[w63,w153,w8,w0,w3,w205,w31,w195],[w206,w201,w8,w0,w31,w69,w195],[w63,w201,w153,w8,w0,w3,w31,w195],[w153,w8,w0,w284,w3,w31,w69,w195],[w8,w0,w284,w3,w31,w69,w195],[w285,w8,w0,w3,w31,w69,w195],[w23,w153,w0,w3,w31,w69,w195],[w286,w153,w8,w0,w3,w31,w195],[w216,w8,w0,w3,w31,w69,w195],[w228,w153,w8,w0,w3,w31,w69,w195],[w228,w8,w0,w3,w31,w69,w195],[w24,w153,w0,w3,w31,w69,w195],[w153,w8,w229,w0,w3,w31,w69,w195],[w8,w229,w0,w3,w31,w69,w195],[w211,w8,w0,w3,w31,w69,w195],[w153,w8,w0,w3,w70,w31,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 78) (nx := stop_x_6) (decHints stop_P 856 [6981157775743516706,17752950187379261454,6561961215375319653,16136943567002089361,459369781387202464,17428946107157013088,6980972031208382487,2316504286376257109,6152164915220779488,7928024615046144013,6209916462732207735,461463794837751141,16073665792182670878,17960549787991408816,738408919660698381,1005060140209713527,8498606962824510779,1004601852804598335,13673415497988833611,14648979220651466773,1157535124306988537,14776362123653001999,17423583701617720587,8867013436869921456,5830746106124858224,15110692004926896384,16145423220983332060,16073817721527140400,1225278234545887408,1521322640370106912,8511202761001520414,3513361103364074247,1585678217911525141,13478697403475165697,5763254001509855745,1679620275214865943,1004673906758168799,94658287453134811,6850010328392626223,14246497318687801604,17372369568261027261,1288047729810864909,1004618307077398544,16221530951327510796,1454125092557635956,7422915181275045751,5148389389246914631,824754685367813124,13897895670396219623,306239789211710531,4748843110181737459,1006400911741241134,2447452681684088668,10233603333414456816,1005813451696705028,3315529228534997356,6156668584283167409,12330296188485255648,5170377564456092416,3315597113861358560,18261201407312642,409837492264507204,17429472707741618210,860492106826877965,76578793032905999,860206221096452187,17369242337963008337,1225260655462543286,16073349434085158419,13110009030466476992,3166522068578451679,7202628213725531651,1278835241285423584,125867624471117582,410136726544069150,16164950551153213954,130849636355148496,8596816847712563742,15050799070131122400,64242]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w153,w8,w230,w0,w3,w31,w69,w195],[w8,w230,w0,w3,w31,w69,w195],[w287,w8,w0,w3,w31,w69,w195],[w34,w153,w0,w3,w31,w69,w195],[w238,w8,w3,w28,w31,w69,w195],[w238,w8,w3,w31,w69,w195],[w24,w8,w0,w61,w3,w31,w69,w195],[w107,w24,w8,w0,w3,w31,w69,w195],[w105,w24,w8,w0,w3,w69,w195],[w142,w8,w0,w3,w28,w31,w69,w195],[w107,w8,w0,w3,w57,w31,w195],[w239,w8,w0,w3,w57,w31,w69,w195],[w239,w8,w0,w3,w31,w69,w195],[w115,w8,w0,w61,w3,w31,w69,w195],[w107,w115,w8,w0,w3,w31,w69,w195],[w107,w8,w0,w3,w70,w31,w195],[w142,w10,w8,w0,w3,w31,w69,w195],[w105,w34,w8,w0,w3,w69,w195],[w288,w8,w0,w3,w108,w31,w69,w195],[w288,w8,w0,w3,w31,w69,w195],[w289,w8,w0,w3,w31,w69,w195],[w196,w8,w0,w3,w31,w69,w195],[w290,w8,w0,w3,w31,w69,w195],[w291,w8,w0,w61,w3,w31,w69,w195],[w8,w0,w244,w61,w3,w31,w69,w195],[w142,w8,w0,w3,w59,w31,w69,w195],[w142,w243,w8,w0,w3,w31,w69,w195],[w246,w142,w8,w0,w3,w31,w69,w195],[w142,w8,w0,w244,w3,w31,w69,w195],[w247,w142,w8,w0,w3,w31,w69,w195],[w142,w8,w248,w0,w3,w31,w69,w195],[w220,w8,w0,w61,w3,w31,w69,w195],[w245,w8,w0,w61,w3,w31,w69,w195],[w107,w292,w8,w0,w3,w31,w69,w195],[w107,w293,w8,w0,w3,w31,w69,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 78) (nx := stop_x_6) (decHints stop_P 587 [1427886365109060625,2307438400870879248,2167988530909876226,25526266515383318,8581079215935197218,3320016776674226401,1005429999274098756,72868354478653517,1445113507087390222,6919639420317523726,1244228472086257681,217349285399089375,1244228472086200577,3536486861591691364,17367570184552841993,2315415769827149837,1019269459622457346,963608751923967478,14523279739758874627,7383547141160374651,1159421733336658810,16072828646208854785,17501395937632717264,10880926020124388621,2238570609248278512,3675905174549689721,6981603305852636677,1007043352597682438,2316539187963158493,1021302761026883074,16169627060541758550,436301606273638496,17295516990900482478,1936655595681611021,432439438814286683,1153220653917539844,16149360642036068353,16203703065450142512,2310347712917201682,4689676775049244674,1157442778851107121,1367141567249255487,17945787891112087033,13556663145882827810,7859608190356345849,11055573912189296409,17407169030625413759,5118267162137362,393749267401797749,8662396531984]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 227 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w8,w0,w3,w249,w31,w69,w195],[w294,w8,w0,w3,w31,w69,w195],[w295,w8,w0,w3,w31,w69,w195],[w12,w6,w8,w0,w3,w31,w69,w195],[w21,w12,w8,w0,w3,w31,w69,w195],[w12,w153,w8,w0,w3,w31,w69,w195],[w12,w153,w0,w3,w31,w69,w195],[w154,w12,w0,w3,w31,w69,w195],[w12,w8,w0,w61,w3,w31,w69,w195],[w107,w12,w8,w0,w3,w31,w69,w195],[w105,w12,w8,w0,w3,w69,w195],[w8,w0,w1,w3,w31,w69,w195],[w254,w8,w0,w3,w31,w69,w195],[w8,w0,w256,w3,w31,w69,w195],[w8,w0,w4,w61,w3,w31,w69,w195],[w107,w8,w0,w4,w3,w31,w69,w195],[w105,w8,w0,w4,w3,w69,w195],[w296,w8,w0,w3,w31,w69,w195],[w8,w0,w3,w13,w31,w69,w195],[w217,w8,w0,w3,w31,w69,w195],[w8,w0,w14,w3,w31,w69,w195],[w5,w8,w0,w3,w261,w69,w195],[w279,w8,w0,w3,w31,w69,w195],[w8,w0,w297,w3,w31,w69,w195],[w5,w6,w8,w0,w3,w31,w69,w195],[w21,w5,w8,w0,w3,w31,w69,w195],[w5,w153,w8,w0,w3,w31,w69,w195],[w5,w8,w0,w61,w3,w31,w69,w195],[w107,w5,w8,w0,w3,w31,w69,w195],[w105,w5,w8,w0,w3,w69,w195],[w8,w0,w3,w15,w31,w69,w195],[w8,w0,w15,w31,w69,w195],[w8,w16,w0,w3,w31,w69,w195],[w8,w16,w0,w31,w69,w195],[w8,w266,w0,w3,w31,w69,w195],[w8,w266,w0,w3,w31,w195],[w26,w153,w0,w3,w31,w69,w195],[w26,w8,w0,w61,w3,w31,w69,w195],[w107,w26,w8,w0,w3,w31,w69,w195],[w105,w26,w8,w0,w3,w69,w195],[w21,w6,w8,w0,w3,w31,w69,w195],[w21,w6,w0,w3,w31,w69,w195],[w6,w8,w0,w17,w3,w31,w69,w195],[w8,w0,w17,w3,w31,w69,w195],[w18,w6,w8,w0,w3,w31,w69,w195],[w6,w8,w0,w3,w148,w69,w195],[w141,w8,w0,w3,w31,w69,w195],[w129,w8,w0,w3,w31,w69,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 227) (nx := stop_x_7) (decHints stop_P 3655 [76562362181685728,1215989564607811902,85006611215548672,67591506672750849,16212991750734550579,12889637354136993824,188603559127494161,77089294523609330,1013311093329632784,1347386744853761555,72389651114040833,1158234413529432321,4711666818892235024,351563363142336993,1373052536650469662,423670422082421518,72356734986944798,1225260658985013249,12541945649255547152,207448170771448289,4853248919867678,1153133710620680209,2162293305138806888,449799082789253935,144423155183390478,72164109496418574,9323262466160229889,72389651112989664,1010528159004670736,2162291974054219279,4467853602426314769,1950072593001283601,1109630372621062147,1095184506255654415,72354476371873548,1372086127147620398,1237928255341736705,8210346963749638915,3424139242185621729,2008850731500577291,1237928051596124045,2175276016571842832,10213616334145642381,72937215655539456,103023148567564594,2168502887468892526,691517076717708000,1094780442153120003,3110642769601205296,877923955228887347,6007839294412034099,17356870824825337105,6918392629969292848,6927102681828704000,7157781356365092435,3585361534837290339,7353874744912073811,153157580832514099,153159778813477346,2450840023366045474,14537868115817062915,2319918966201393667,2314885530816479776,3188282427552506370,9358513259141979948,4469823180117639180,1224997850488834056,16073364743339966736,2493626550893741552,1536927328121565312,1754242094590874910,1522234549747078465,2166232280262751825,15942138868621255904,3104316141430887155,16167931587230795025,1225278170120179843,2342158499864122080,1262561977467293442,72179777939002559,3461705767605047634,1153766422929768451,72340237263626256,8651515974841798958,22007470344877300,1346958855634813410,9616090111634266193,18167523679957008145,649337728677519376,16073614183208389004,4599574936577219312,10635020285353658624,1248975871772308270,14532849886735581125,25567425202552927,10668748379586379781,10096598804282305525,16516233538023287797,3442276191275532530,351845929040609792,1017848838167323150,2315413296399786016,2324105906479964192,2450840073296414450,6900429156564213916,17534148383094035704,1268644084990219604,6779058814102974480,1157442777488822752,1157707683789340928,2594602530138759681,83877356401394720,17748519209760870190,16169328872655019789,16148590912201618678,1253392541309479697,1268644084990219855,1179677102397894672,72372061659540270,16145422260621082926,2234383622533550098,135669899147137242,3319171115097522655,16159161997887451104,4904769921840373776,94017114387522272,16145651025245503758,12620759474614886416,17302285574981253879,292197137852522515,1010688749452599568,1215989608313172705,1153204083409944833,2310629252318552080,2936380048450729730,17500953165427674144,11181882281553879079,8205647444355060192,2157525495743706931,3537329027034017584,1215994851982442768,1157450053178356704,166071340072235024,16149366750851177986,78839579428192385,1154626916194455570,3320102026204405776,4467867703289384728,16145422325409439805,9332268570159112434,3665948917244108817,108333012877377792,1157428407081763086,16160037098311635424,945525028854181395,1842871776980426800,4643231140445417495,8579201570005188175,12878451291056505311,72149888543593362,2450866401939824113,1095373414262919408,8703427289777446389,54589738714137617,5832198914531460671,1222054332779459980,9293092023108392243,2042157536959798775,5834905400038995228,2489519226847443139,3986486111301664,2314323405465199106,10097642875656397314,2318265333495902752,2314885530516463648,2315415366068731936,15419585752086034626,9358547504854995423,843862033866186760,1009089441596307518,16145686212115496977,2513150430399172626,4567181653058715678,5786861977919314010,16381834156979396613,356031878124285793,75223226124686001,17883240001291227474,16145422260629418117,153264225657032722,5697482330071054687,1522234712679153744,613581069626689617,1009088904042514528,2176434896762700257,6137020967881639238,1157445857801408768,3765011358664428927,15560289524893697566,5842611345782112341,1153204092121516040,9156246041102786561,9299228512555819101,5842611347458753152,3666071400570093731,2166477780357951496,12695703437281805056,2167729920277679654,76562378540453973,3330270294169554993,2895820796441680991,1536291558892118018,3316910119270765854,4143098897403740417,1157514254933238400,9584258695601001184,3529752420757978897,3994001742967555,3531071740185686019,3392050816908067600,1287771237080159218,1225281327172977940,1752431328293356304,3602923888608091633,10416879716753809424,4582772782053981791,16821209492897760247,1051448923391628736,10595009704042228011,410833688756977424,16111080338051391522,213204470091453713,2450855471876165637,17750150565227551072,13899657597076002211,2021654846722684245,1024097582041088229,11172912870459454821,1009336290264482336,12966111825956569570,3522389262783874687,14033464965007991306,16285581417818153478,2306408296169472512,5900597329309736992,374737069604908904,17673449522931621905,4818870328821334280,6055946522165191634,13294773461952521489,1357979153089345126,13165265621472512241,7233957927871488203,12747548998204000500,15295020262511830118,7233957910211130978,15440100829705930996,12886562597534379330,3271502751190443702,4962982268492852548,16221483248939968690,1454121793002406148,1360102584003665393,12762622188587783170,1224997794638480401,72340173593051392,4616521675131060449,1737844790389694721,16265859462032604673,1779236588585738544,74505117945950238,612490742787539681,7516508607014259502,4746829332821852896,16437582415935915059,2158420542000939008,5238849913070044369,2182141234270383652,9386139211574534792,2607061100599190146,7719808040179725348,9803860377015189988,4937150411636359748,12701303013785208764,329459529354421315,8264610865434347371,10716875596897146001,2180561680468971748,10442925546864613241,17056424038403504020,8985500716927072656,1443204991174409081,6103708399336490007,13001990746451438340,9178159384668194140,5868035167599529043,13211156804746431307,8464326731011290292,5428260371732423860,95709828527959]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w6,w0,w3,w27,w31,w69,w195],[w6,w153,w8,w0,w3,w31,w69,w195],[w6,w8,w0,w3,w28,w31,w69,w195],[w6,w8,w0,w28,w31,w69,w195],[w10,w6,w8,w0,w3,w31,w69,w195],[w11,w6,w8,w0,w31,w69,w195],[w6,w8,w102,w0,w3,w31,w69,w195],[w63,w6,w8,w0,w3,w31,w69,w195],[w105,w6,w8,w0,w3,w69,w195],[w153,w0,w3,w27,w31,w69,w195],[w20,w8,w0,w3,w31,w69,w195],[w8,w0,w61,w3,w27,w31,w69,w195],[w107,w8,w0,w3,w27,w31,w69,w195],[w8,w0,w3,w274,w31,w69,w195],[w105,w8,w0,w3,w27,w69,w195],[w215,w21,w8,w0,w3,w31,w69,w195],[w21,w8,w0,w111,w3,w31,w69,w195],[w8,w0,w111,w3,w31,w69,w195],[w217,w21,w8,w0,w3,w31,w69,w195],[w21,w8,w114,w0,w3,w31,w69,w195],[w206,w21,w8,w0,w3,w31,w69,w195],[w206,w8,w0,w3,w31,w69,w195],[w21,w8,w0,w3,w199,w31,w69,w195],[w8,w0,w3,w199,w31,w69,w195],[w21,w7,w0,w3,w31,w69,w195],[w21,w153,w8,w0,w3,w31,w69,w195],[w21,w153,w0,w3,w31,w69,w195],[w21,w154,w0,w3,w31,w69,w195],[w21,w8,w9,w0,w3,w31,w69,w195],[w21,w8,w0,w3,w28,w31,w69,w195],[w21,w8,w0,w28,w31,w69,w195],[w21,w10,w8,w0,w3,w31,w69,w195],[w21,w11,w8,w0,w3,w31,w69,w195],[w21,w11,w8,w0,w31,w69,w195],[w21,w8,w102,w0,w3,w31,w69,w195],[w21,w63,w8,w0,w3,w31,w69,w195],[w21,w8,w0,w61,w3,w31,w69,w195],[w21,w107,w8,w0,w3,w31,w69,w195],[w105,w21,w8,w0,w3,w69,w195],[w8,w0,w2,w3,w31,w69,w195],[w8,w298,w0,w3,w31,w69,w195],[w105,w7,w8,w0,w3,w69,w195],[w278,w153,w8,w0,w3,w31,w69,w195],[w153,w8,w0,w200,w3,w31,w69,w195],[w8,w0,w200,w3,w31,w69,w195],[w279,w153,w8,w0,w3,w31,w69,w195],[w226,w153,w8,w0,w3,w31,w69,w195],[w141,w153,w8,w0,w3,w31,w69,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 227) (nx := stop_x_7) (decHints stop_P 3667 [2603125631447073040,7926617940425958528,7739453629633986817,378610602500694536,180152852072106014,13598420411487359042,16999760070872185508,13222711773789815056,13021332939071568436,16449666164431261956,869794921054216705,13019911472880256385,6090423751201120516,4962985487044215984,135463357838010546,16214084627432928785,1361215327594157300,5409951320894677471,4823711514636681441,16069433849112760321,1153235973004215841,16144859375344817120,63333308809875474,7070071070808477713,76611840193917442,869199146309914958,3755441348464248064,17583211856284161091,1298240173724693021,3319399284996081678,1153277615459598608,2167045069067010062,1158515888757937632,1157497681666441488,4631955373620594222,1245020386175756256,4900049384718614020,1011146080512905952,2325143964979683403,2166232744119714273,1158584061968647188,4003964237325278721,12686673205461639539,5425449564082618644,4943617760087163938,9386147497589753570,5417307296451689284,3191302036678554382,5413905386780263108,4910488483021726898,5200287437503014066,9287761765520121419,15849508768065905848,17001460091385849924,1432197470963697745,10284111649435554049,13767932048737305120,1189235123195863134,2310430309206199816,1792451206386307349,3103508025103618272,17797082509617442784,16150717633561817629,16809977018468343313,2161657010834180417,6927107669168797955,10706757307758612821,11036931340864034590,12731694856897693012,2352462323711980912,2185968001862702594,819855614114354004,6500199010310382924,584911964217431054,12684175058302707464,76562297472946176,2157506865006510352,13200249265126379539,9869369529643049479,135671287503589765,11399759405339950,144155944396326082,2368908935139565602,1017848847296225310,2314885401466118220,16285614524875153440,16106707767665108912,13898674844662387249,815721916036940745,76808141131550808,842455568138373934,3926576814272944976,16109927906522045683,2261616446517830449,14917635144120737273,17732912546863648272,6922048126486503740,16241688226837623040,798828251883904512,3593615333121569249,1157426230910120212,1158234413780242433,1571475963442630672,76590395157053696,16212977904785625105,13033752541340434464,9181589504616246802,167510528277131617,8003193418341746866,1634825618981781778,1949526135209259275,2453908532216336406,16075086608328363360,17393712843752239088,73859907791708957,17525263207512808961,3593779001534015164,9668679533444087304,12712269782735393024,123005368250781440,12319034848405670134,5057736660195226079,13115080605549203716,2189982750465529435,17825449294733734117,6224807456598222116,13071187001590119269,17727882366569628775,2663603370329459764,3409632500614256059,3338948928381262678,13211156805283285847,8458592893753716912,13638697327835264855,8120805396509850453,11227364967023703109,12848618654856687801,17974695057520528224,17904913196545315954,3960836390192643068,820907457420266895,2452697574565672544,18001160078988760672,14389173121854294325,10930440705857720475,16070901273614742574,10914780517096168482,8588242356521709751,826823469425199034,1061568552138902395,10930886590493520025,13227274112278666165,2952279948218019479,17389634425237405968,9430655852077404570,1360104748640913416,153264272411922448,4756505255016227940,12284548156679856144,16145691313653953291,10340211118415741473,12732156749603269470,7291168517301211392,5827695306361226607,17933599476335489515,12813262898797234385,2166775371931519754,612593666663062507,17522648818987441787,2137818407359926092,8876792206602251037,16071642496059712223,17601530653133632306,3665727473860961069,17199502798553459528,11476191277966377394,13236281317317008052,2137832336448419760,16941393086359317277,3593727004906547995,13743499187381252284,339037428457062074,806346300415934736,3316991092740675507,1157684074085908616,16073364743339966736,4661423535556726065,2883813605177918853,73835595072305952,5049574659984883201,16145719141863923204,1154048162224014288,16088579729974952123,12709687019472055857,3891708768049782275,17733118571021741555,17874804680469577794,1293410455569957145,1616263841887428832,1463390672434250207,2157711365587919115,10304483337878574612,2260844431098850828,2161800247944376174,188889363411697681,1158234405191291137,1225226554022235664,2396441680197406224,436289379309690656,418559889063809048,5051562580056946302,1011496881748838031,1153276505140420625,16157209984670957755,6918164405658972257,16150020637777760479,4843060793799934304,2368908865900208865,13478730187043549441,1585514464336168465,4908344590471275009,76562572585091809,16081823821088170510,16213257854845457473,73358410249015732,1225278234860458001,3319171178748348912,12245396525681090054,7436419216509526496,7052797673813916438,23694433401155808,842454686369066486,2158946059687041872,16072803938843352932,16213311469450893122,8302106778304310513,16212985809238618849,18543323750875489,1202478821905758993,8868014405410102769,3311168252858905723,10895185475792061572,12690661343007162847,11461678705207968775,153134530432196422,16110608079100384614,840598317817219649,8134968102008934451,2046119634052278103,1226181998832539150,13481055306444222640,805691636588852577,2478201026557337782,7737860234590432966,13124135021728625166,3509161159219645288,14718290686298717051,16302077073720895170,12829391633449362497,2999224152812061319,9422689264361517579,11496457871853046687,810850821882115179,1027347487948632032,75999953126555982,1734418149032198414,47883808164470814,45845548225519674,13186572766768271370,6137845412328809388,1157455170365468993,1099405044152865504,4690589078612222081,1522234962024636421,2450521293320226078,144713451801943584,2450840025762497026,2458413175958938122,144150510426132000,9592282515238945282,630505117583758350,4835669474205454,4818577836234247345,8349871818662157834,16142341406196841239,17316867430928091632,4818577905063826717,4818785827920285210,16150487993602551293,2238723400579100176,3687868862659436055,1689137030113592080,1657905279416603710,17415668021272371214,18159448144935462173,76572317900079376,72340173593051408,1153243858814959841,1157707747974711472,1153224226234045454,12889616598558573070,18173146007428869650,1223888588196681905,3310393326970088976,1011059305279930693,1013330923080167649,16102148637409337095,10022530145751009106,17429215401281974497,1184540289184908573,9596592326191362049,76570049968660544,16154892353366132784,17755814125045149810,1608312033485301037,8439169967586144571,17307339084033557248,17297291387424781613,13218660868778063133,8202512811322735479,514767638722063856,1970074910497109880,8742295551470433463,2204363877598440948,5494312331556732087,8776183939488905108,127422943]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w153,w8,w0,w3,w205,w31,w69,w195],[w8,w0,w3,w205,w31,w69,w195],[w206,w153,w8,w0,w3,w31,w69,w195],[w201,w153,w8,w0,w3,w31,w69,w195],[w201,w8,w0,w3,w31,w69,w195],[w153,w8,w9,w0,w3,w31,w69,w195],[w153,w8,w0,w3,w28,w31,w69,w195],[w10,w153,w8,w0,w3,w31,w69,w195],[w11,w153,w8,w0,w3,w31,w69,w195],[w63,w153,w8,w0,w3,w31,w195],[w8,w0,w299,w3,w31,w69,w195],[w8,w0,w3,w300,w31,w69,w195],[w136,w8,w0,w3,w31,w69,w195],[w23,w8,w0,w3,w31,w69,w195],[w286,w8,w0,w3,w31,w69,w195],[w8,w9,w3,w28,w31,w69,w195],[w105,w8,w9,w0,w3,w69,w195],[w24,w8,w0,w3,w31,w69,w195],[w11,w8,w3,w28,w31,w69,w195],[w8,w0,w61,w3,w28,w31,w69,w195],[w107,w8,w0,w3,w28,w31,w69,w195],[w8,w0,w3,w57,w28,w31,w69,w195],[w8,w0,w3,w57,w31,w69,w195],[w87,w8,w0,w3,w31,w69,w195],[w105,w8,w0,w3,w28,w69,w195],[w115,w8,w0,w3,w31,w69,w195],[w8,w0,w3,w70,w31,w69,w195],[w10,w11,w8,w3,w31,w69,w195],[w10,w8,w0,w61,w3,w31,w69,w195],[w10,w107,w8,w0,w3,w31,w69,w195],[w105,w10,w8,w0,w3,w69,w195],[w34,w8,w0,w3,w31,w69,w195],[w301,w8,w0,w3,w31,w69,w195],[w8,w0,w302,w3,w31,w69,w195],[w105,w11,w8,w0,w3,w69,w195],[w303,w8,w0,w3,w31,w69,w195],[w8,w0,w3,w108,w31,w69,w195],[w281,w8,w0,w3,w31,w69,w195],[w304,w8,w0,w3,w31,w69,w195],[w8,w0,w3,w64,w31,w69,w195],[w8,w305,w0,w3,w31,w69,w195],[w8,w0,w61,w3,w306,w31,w69,w195],[w142,w8,w0,w61,w3,w31,w69,w195],[w142,w8,w0,w3,w31,w69,w195],[w8,w0,w61,w3,w59,w31,w69,w195],[w8,w0,w3,w59,w31,w69,w195],[w243,w8,w0,w61,w3,w31,w69,w195],[w107,w8,w0,w61,w3,w31,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 227) (nx := stop_x_7) (decHints stop_P 3737 [7373201642356083467,11863665551703465799,3527197082373547691,9169891465385538335,16137010944098112252,808479740878779954,5480899416918063875,2242357341807731423,6061567158257725940,16090423983286120731,5742406164462353233,18132846376792339599,14609606524767252656,7016659221906239668,5479485924581224800,13133059146376220667,12733018286924182775,18100517088249203808,3510639518361477291,1592959389538431755,5524614588981703439,13815565615530158859,339097956463100095,6813795612250370065,16100562945149356823,3311398410899586626,6303873820408640790,13077287776226178607,5899650769375416496,2159296053064834557,16863733429374842341,5346617328772583680,4818757441407422901,11902441325526789627,15696647114480619079,12895031971788481977,6594164806854659391,5378665911525465002,12946261187157973980,4702110137794801733,6569013103344530496,1969299723747198384,17362884179138560476,3311348266590027611,4820463878907737107,14245424775556848414,16887264526922526957,6605192250141722035,16077291411991321514,6209883843879437154,440776885751137504,3310154582354826161,1009120789745754214,3310990851135561805,16158945493629599862,3310674596346070083,9668649457268535477,2352618370977625057,1779227645672754690,820463346945990446,16090816385756725505,2378206396064797281,129212483454972272,3310674024348114812,16586184711121067974,11762840505150210816,5768179840443085568,2679061258391520027,6205384408785371616,1010652698843749057,16929277572824433567,7052467820252455391,3310272028725091845,576762511864488215,1158003451971690257,86073129183549203,3319399362079375377,1153783839352296468,4644932999509565760,16216900412518203617,16212979747091714054,17799965116315393792,9664147423624177197,3316231596009381904,1225281327172944129,72587035158839840,7926637701447613953,698867642596920833,75999403370742062,3315178747240614942,27030522737794562,49684597140619464,4785147636351233,676066679164428305,795865274474684545,6167149661063239606,806350730905641472,7052371010708142947,74223642687646489,45118462945988946,12844914857190931272,12919643480821072425,2163225224257751860,337852701788864587,1158234417824530689,12690616538573692688,2643706719336158180,1864579396905487136,1010322403714904288,7927582194888150531,17600969007690048223,2162341366797022749,230211716715327764,232513935184572720,5993738815005682435,3666000748360176403,216243426591990495,2320201738524769795,3603495695801336578,73750970825383968,6980862001258180097,18020389439876596,4904443020616860420,7210619671261880800,88683588854481424,9870599367434276,146842950007120386,2314883335016292386,2314885530847813664,3611942015276810272,4367381271059107360,2315415366049858594,1013841410950176306,1432163425009656064,1373061749322809870,175377606500221054,75262528976519438,72389650861264913,6874513865590247441,2045160997607421435,9740707663068393502,5750562421975420944,1605042773638446609,5035383125979495956,7434869723702439408,17358056248868184569,208085762924930589,5058495881746472994,16081027464611592084,6935550317739294305,1662162517847204065,6980973348270417569,3906139814360402100,7161627684460511718,12046556593451853763,5891207612303123299,1157780113362837860,7003157073842097680,17023061379773569206,16219465511995564401,5698212520041499120,18118789448504047380,16226875666497390381,3544632184628392242,2157537166217122097,14372113286801696535,2158533937280303998,515423594660958487,8302323602176700641,72305195000861820,8939927702228514017,7012070651692495585,8967196320577320567,7128185432647972659,10082693572211385068,7086682423960715980,13124200895705196447,1020099555668509224,9363601766733865508,13006943448643149707,2158465245385068072,10036472010496325159,7794758445311605916,1215985772189141446,16586177345799959776,18005409865842831584,16083435286591168664,17559837801897393778,221118324751392913,16586180189417833502,3679268131372544768,85571704356270144,16357971254310732080,3310958274338284448,2307034073557497079,3460225976119779358,16366116444987290079,1013838056172829537,5700121953055456,1446805651422584321,1166505834943982660,4689450297932775440,3679794942670021638,10680220606771945369,5274607053222852919,4675598499054804740,3891708342136069955,5148141333837463828,3562632124446212916,3834628226906513237,13962108216751831566,221826488090252081,7038024933743657776,4067277418973587700,3703813898468647779,16285614524371840544,144680345674059265,16285898074353086946,2162794076330967744,3323658732646302210,2160164174439776772,7742214708501815463,1153169024489037300,2369174955126677534,13033752540170023168,1171218481901415954,1225264365525131280,1225261870718451728,8205301537071825168,3310711799014235676,1391066997387694104,4742256602202903056,3694955090918208631,1459186563852919111,3562754017680515392,3544668327329673953,2265837407805976881,2821231691605148481,4904748834442240263,1461210496709910965,1258493606561609281,10044964809757975075,2170985864275641442,3765258376286055926,14142083743515297310,11094094597467170498,4766040830555337282,5058402485434200626,1010105953288602724,73943121646193311,10155055369493021454,2158271795050901472,13970204390565024008,3311842887844507928,6918517347534630996,17793792704727878303,99080703731327200,266842398657807150,17617064933529231918,8479460437661725,5873220860976004220,13859312267095381531,4914610405956657191,99466239270674912,1028542761776833102,4746888750271914421,4625270348830340612,217067810354946112,3694077740383994804,2324422833260072518,8461845265658912,16150155654155264305,72340172829496083,1157426208310309166,153141083592725216,157659051795091939,3311014428049150002,1590299391840944472,1225842426047763219,1373055909039902979,9358273193445482801,3617006460428218643,12767952451071397424,1022619898062189874,4702286882110567169,3320018347077672433,12840610321499545859,16236852160397259321,3544668468560344369,1460260423311896801,8732782322681525313,3531113963389489300,12734323899282677657,5842668459698985925,8208172338050779546,2272116535709657401,4141472836880472370,1028959571326741399,13567800724249506935,13588566710022090932,12818577439832361404,3310647300731710972,8865670877823234520,8865660026669868219,2001176822721218939,10685163923096048060,13333917936980150651,4648523605803802263,14518209967704954585,14514377671571378411,1061855682283745467,805748194927147929,1838276879073597884,8157271896507777759,3769072320820180033,11822246228291960862,3709127232303874868,1013501318308506519,16247880846727753232,5238815434662340341,1013360599746426092,14900125286077829138,3312841033259074359,4122933532836291337,4552938232411273502,3779417495186890500,2314349388962587508,8301337039931192834,8377512581848790132,7238489000464414276,7450204909195451462,11837315925011756846,5063285638770648846,1975999588]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w206,w107,w8,w0,w3,w31,w69,w195],[w307,w107,w8,w0,w3,w31,w69,w195],[w252,w8,w0,w3,w31,w69,w195],[w308,w107,w8,w0,w3,w31,w69,w195],[w8,w0,w309,w3,w31,w69,w195],[w87,w107,w8,w0,w3,w31,w69,w195]]
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 227) (nx := stop_x_7) (decHints stop_P 400 [8452244088254328917,6301030415527278423,795843452388853108,3411331395190478709,13211158189657781862,17811270016890703447,8071950327609353608,10881294881481887813,819856712416682357,293881885166433637,1082277009474391115,5434442126139699778,1280518474808624587,6103894777713217820,5427417346049200356,17662627241660822859,5828156126697492256,14146339371140386644,16522382485119914209,10583271320220644530,3311048662859517489,4613732429081622007,8318185908839068727,3977707742507252551,16213206069608146446,639864196399448159,4684061238196543713,16580897110973546721,5058461702443905857,7433523191701779937,8477795364399173859,1257420289171987484,7544779389006984247,32050996086]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 150 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w12,w8,w0,w3,w31,w69,w195],[w8,w0,w4,w3,w31,w69,w195],[w5,w8,w0,w3,w31,w69,w195],[w26,w8,w0,w3,w31,w69,w195],[w6,w8,w0,w3,w31,w69,w195],[w8,w0,w3,w27,w31,w69,w195],[w21,w8,w0,w3,w31,w69,w195],[w7,w8,w0,w3,w31,w69,w195],[w153,w8,w0,w3,w31,w69,w195],[w154,w8,w0,w3,w31,w69,w195],[w8,w9,w0,w3,w31,w69,w195],[w8,w0,w3,w28,w31,w69,w195],[w10,w8,w0,w3,w31,w69,w195],[w11,w8,w0,w3,w31,w69,w195],[w8,w102,w0,w3,w31,w69,w195],[w63,w8,w0,w3,w31,w69,w195],[w8,w0,w61,w3,w31,w69,w195],[w107,w8,w0,w3,w31,w69,w195],[w105,w8,w0,w3,w69,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 150) (nx := stop_x_8) (decHints stop_P 1944 [563296336105567152,698228395267387707,1948386393303789675,13957694468438274993,3389820187946760195,15055587159775849987,1157445857785676033,17527463301577642043,16071160217829505264,1261571975715761537,576715873495267331,637804709352572974,16725789577740943617,579978674309138448,9946287216953163883,121644549202974730,1754521477827457058,877955808630414833,1765476178603364865,12684371664300740159,2157394687583473414,17339315992040074232,12689739335000502708,16204779137925646339,72339138011729618,10511138583543349550,18252962351755043328,76519348076928784,17438219503278195167,9240120382102376720,18396938949591568142,7746332764567678981,11671142264968806604,1346623754433397343,9260447603437584824,4530000977953504,9296468673695711489,1262551554980774432,5909006931110397243,9167998913249080593,1045876762907820531,13014166874449996651,5409373786269677241,14028925836417344698,1048300271942992560,7748561395001652351,17618293709725807135,4570012278848819027,9508423412422013951,6421561375350190280,17889622306809921387,16072234747072895261,4560822515881510033,868218413505029119,9259550676567056459,72480358238002696,396044122746523664,9804451966103912750,17637433348821386863,481980344641357235,9270836330201024520,194420124336003969,1522234910247649307,13826578527116726097,14266611386927769587,12959587137504733243,8910299842727032505,7420720187806029818,13961052308918446891,16788681607983149811,2517845805573587953,17418722355844188088,10357140254929616869,8897929749239944881,11464963327385514351,8897750528844617407,13528706748150559631,13299656825711060731,1998396585531397815,10306497093551504155,9253505937710974981,207035886255648896,2162204094401420040,722860778139320456,1157445857785676033,5378426193614311903,17438641829319741829,15848424722684448888,16070806715192295227,14924068380862561794,7747826663555022066,1949643816135662413,13597126739365972763,18401492692226666930,8500581659111774400,9803958856464920879,10334910737462053659,12518559477782816507,14675293831914049499,12517840159725707035,16126206886661963194,12306400432326032017,11651301229606057176,12718320312272947915,7713205495012493315,12761809055269290112,9803787796936207106,12153535902623463552,1157445857785676033,12311436344974741983,180246866188928475,9239984632429088178,16205622999892671728,14100774488823081202,13381232891580595018,11762008899365935881,3110645120954594208,14932594118817956528,4252245969333402381,17600968952429363259,2351405689731348765,2167149796476620576,17374746246703543615,1779428185749946860,15921266688553391823,13055784623621094203,788377578639559448,3034846796163248463,5750124256788458555,1342599952915220418,13310865249130973937,8980567081658313497,1423615365527858970,14754268653206303019,10020944409878382780,10306496559177208203,12725772528474012430,2512790932587309833,14028760305839643402,3388465167787471802,774808264986537476,13848624795995005872,16069441861083464170,11664231578626898978,8007440415114521283,2179482375111705092,5531879528070060056,10059662473791879995,1382029635756683627,8003654359505837553,2242583574531453623,8005343543664638911,12949308065247532050,16231319509263972595,17621254528551712496,5147351977854952585,4656593665678768287,3310286717076980753,16198304865538048051,765615992092167602,16085515383303256891,3940820139865998642,194415318292028219,4252436245369273131,12947914049155969504,15795209120295631619,205760285525532475,8003806055983353266,17413755316928518160,3311050561694856022,12928490590273188227,1274847528803308467,10023059013242470174,3545144188238364081,1271057024912798001,13335046475056980447,16108209507994237112,13335030446991415713,1781368372445360957,17587681550143459121,17619271356401164049,6661095494225399554,5328800825787263707,2662848886651614623,6661095494226027231,12295353847095470811,6673008323466058766,1106863150881633387,3117885185928617031,18063293524790125023,17843159169187437424,16112177977904563431,8022087390690784066,1124570278398671683,1964330640068692408,4805836350288944924,17964842368322281951,17709342286477246420,2039491461510598528,17709510729525052444,2039491461510598528,17711709414794961375,5393921077573698688,14175675701277794783,2025596030241385909,2192352237649513028,18032175345830131487,7844051035599703957,15783415130315591454,15828704891870436266,183387292449900]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w8,w0,w3,w31,w69,w195]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 66 [6859821226981855101,18215294388422033663,14029473491118185440,13603210394809102835,14506054661430888889,11664107718953530035,15842470505177791694,16080995178981346879,14743652811829136801,3115431198340197787,15403]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11576796461701610299
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [13, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127371__k13

theorem PEqualNP.Outside.V_meta_127371__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11576796461701610299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11576796461701610299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127371__k13.upper, PEqualNP.Outside.V_meta_127371__k13.lower⟩
