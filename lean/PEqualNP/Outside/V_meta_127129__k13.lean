import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127129__k13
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
def w0 : Nat := 10127624197330734220
def w1 : Nat := 17361641481138401520
def w2 : Nat := 9838263505978427528
def w3 : Nat := 14757395258967641292
def w4 : Nat := 4919131752989213764
def w5 : Nat := 12297829382473034410
def w6 : Nat := 17506321826814554866
def w7 : Nat := 12153149036796881064
def w8 : Nat := 2459565876494606882
def w9 : Nat := 18229723555195321596
def w10 : Nat := 868082074056920076
def w11 : Nat := 11574427654092267680
def w12 : Nat := 13889313184910721216
def w13 : Nat := 3472328296227680304
def w14 : Nat := 5787213827046133840
def w15 : Nat := 1012762419733073422
def w16 : Nat := 17216961135462248174
def w17 : Nat := 723401728380766730
def w18 : Nat := 3386758597617659648
def w19 : Nat := 17447774138291909154
def w20 : Nat := 18374966859414961920
def w21 : Nat := 1080880403494997760
def w22 : Nat := 3674993371882992384
def w23 : Nat := 1075813776603614958
def w24 : Nat := 15046755950319947984
def w25 : Nat := 17294086455919964160
def w26 : Nat := 14973571339666640844
def w27 : Nat := 3616445683360346672
def w28 : Nat := 768438411859724970
def w29 : Nat := 14911082941339586286
def w30 : Nat := 15924971278159633664
def w31 : Nat := 17072280789786094828
def w32 : Nat := 6845575888801652480
def w33 : Nat := 14902075604643794638
def w34 : Nat := 17654379923751630080
def w35 : Nat := 17207390840222969548
def w36 : Nat := 18082228416801733360
def w37 : Nat := 5832250510525092080
def w38 : Nat := 12249977906276641280
def w39 : Nat := 18158790778715962368
def w40 : Nat := 216176080698999552
def w41 : Nat := 3458817291183992832
def w42 : Nat := 14916149568230969088
def w43 : Nat := 17577817561837401072
def w44 : Nat := 13902824189954408688
def w45 : Nat := 18062524867779689130
def w46 : Nat := 18216212550151634124
def w47 : Nat := 14699973487531969536
def w48 : Nat := 17330115802703130752
def w49 : Nat := 8138128704647753968
def w50 : Nat := 47851476196393130
def w51 : Nat := 8574984534393648896
def w52 : Nat := 5497853135693827148
def w53 : Nat := 4957412933946328268
def w54 : Nat := 14719114078010526788
def w55 : Nat := 18413248040372076424
def w56 : Nat := 38281180957114504
def w57 : Nat := 18226345803934399728
def w58 : Nat := 3526372316402430192
def w59 : Nat := 67555025218437360
def w60 : Nat := 922126094231669964
def w61 : Nat := 14703351238792891404
def w62 : Nat := 3508357643010846896
def w63 : Nat := 9259542123273814144
def w64 : Nat := 8102099357864587376
def w65 : Nat := 9799982325021313024
def w66 : Nat := 11529390970613309440
def w67 : Nat := 17316604797659443280
def w68 : Nat := 3038287259199220266
def w69 : Nat := 13835269164735971328
def w70 : Nat := 4539697694678990592
def w71 : Nat := 2497847057451721386
def w72 : Nat := 12259548201515919906
def w73 : Nat := 17307597460963651632
def w74 : Nat := 57421771435671756
def w75 : Nat := 12252792698994076170
def w76 : Nat := 18432388630850633676
def w77 : Nat := 229591771828432
def w78 : Nat := 4557361348983324672
def w79 : Nat := 15986934255957377024
def w80 : Nat := 2315115122590281968
def w81 : Nat := 2450238573325123328
def w82 : Nat := 4549250397732220706
def w83 : Nat := 13889366167627297008
def w84 : Nat := 18446462603027742720
def w85 : Nat := 18384294162584445474
def w86 : Nat := 1157654696275529936
def w87 : Nat := 17506092235042726434
def w88 : Nat := 3386987296036290304
def w89 : Nat := 2459795468266435314
def w90 : Nat := 18446500132451983906
def w91 : Nat := 14757170082422194176
def w92 : Nat := 14757170958595522764
def w93 : Nat := 13835321941294116864
def w94 : Nat := 4539644918120845056
def w95 : Nat := 18374686483949813760
def w96 : Nat := 280375465148160
def w97 : Nat := 3689292520605548544
def w98 : Nat := 13889365961468866752
def w99 : Nat := 57646071807790284
def w100 : Nat := 14767002937602273006
def w101 : Nat := 48038393173158570
def w102 : Nat := 17361377598347673840
def w103 : Nat := 15046526358548119552
def w104 : Nat := 17361411889366573088
def w105 : Nat := 14757451334060670924
def w106 : Nat := 3689517697150995660
def w107 : Nat := 18446686903399861248
def w108 : Nat := 3746713415867891712
def w109 : Nat := 18446518678120772352
def w110 : Nat := 14771525306237779968
def w111 : Nat := 2459715994191571626
def w112 : Nat := 3675217672255110912
def w113 : Nat := 18446687779573189836
def w114 : Nat := 18374910784321932288
def w115 : Nat := 12297679264776069666
def w116 : Nat := 18374742559042843392
def w117 : Nat := 225176545447116
def w118 : Nat := 14700029562624999168
def w119 : Nat := 18432332555757604044
def w120 : Nat := 15914838024376868060
def w121 : Nat := 18085043209519168250
def w122 : Nat := 15982393049595305420
def w123 : Nat := 3963228146148325120
def w124 : Nat := 3670489703535096560
def w125 : Nat := 13402917003337972224
def w126 : Nat := 14754017507706719424
def w127 : Nat := 7349986743765984768
def w128 : Nat := 17149969068787297792
def w129 : Nat := 18014673391583296000
def w130 : Nat := 11024980115648977152
def w131 : Nat := 7378697629483820646
def w132 : Nat := 13474975696904305408
def w133 : Nat := 9857404096456984780
def w134 : Nat := 3671052662078583538
def w135 : Nat := 15911460273115946192
def w136 : Nat := 6124988953138320640
def w137 : Nat := 12898506148373639936
def w138 : Nat := 13416990966925146674
def w139 : Nat := 3617008641903833650
def w140 : Nat := 10002084442133138126
def w141 : Nat := 15852912584593300480
def w142 : Nat := 15920467609811737840
def w143 : Nat := 15402545749803718080
def w144 : Nat := 12176793295623334140
def w145 : Nat := 12541590431802895884
def w146 : Nat := 13416428008381659696
def w147 : Nat := 14465782733441386688
def w148 : Nat := 10091594850547567628
def w149 : Nat := 4340410370284600380
def w150 : Nat := 6120485284790424816
def w151 : Nat := 13470472028556409584
def w152 : Nat := 5029471627512661452
def w153 : Nat := 940140767623253260
def w154 : Nat := 17510262536618963712
def w155 : Nat := 15042252281972052160
def w156 : Nat := 3544386989794013488
def w157 : Nat := 8444378152304670000
def w158 : Nat := 10001521483589651148
def w159 : Nat := 17564306556793713600
def w160 : Nat := 9980129058937145984
def w161 : Nat := 14970193588405718976
def w162 : Nat := 4990064529468572992
def w163 : Nat := 12316969972951591662
def w164 : Nat := 18442521884633399280
def w165 : Nat := 13455272147882261178
def w166 : Nat := 7397838219962377898
def w167 : Nat := 8426363478913086704
def w168 : Nat := 13326354641423743216
def w169 : Nat := 4391076639198428400
def w170 : Nat := 13473286821273844474
def w171 : Nat := 9946914504871414282
def w172 : Nat := 3732415143318664140
def w173 : Nat := 3512861311358742720
def w174 : Nat := 219553831959921420
def w175 : Nat := 8391460049216894068
def w176 : Nat := 13310591802206107832
def w177 : Nat := 8594125124872206148
def w178 : Nat := 17348130476094714048
def w179 : Nat := 1084258154755919628
def w180 : Nat := 13513256877861419912
def w181 : Nat := 17908837185407744136
def w182 : Nat := 8606510212828919664
def w183 : Nat := 3688504376926679856
def w184 : Nat := 9869789184413698296
def w185 : Nat := 10342674360942759816
def w186 : Nat := 3327647950551526958
def w187 : Nat := 16348879061405328098
def w188 : Nat := 2516987647930278638
def w189 : Nat := 17159539364026576418
def w190 : Nat := 18370463191067066096
def w191 : Nat := 1220494122279768304
def w192 : Nat := 17213020425657839328
def w193 : Nat := 17153909778591706638
def w194 : Nat := 16208139425533583598
def w195 : Nat := 15983518966682279376
def w196 : Nat := 2518113565017252594
def w197 : Nat := 3396328892856938274
def w198 : Nat := 17601461820663854148
def w199 : Nat := 13524516048731159472
def w200 : Nat := 4968672104816067828
def w201 : Nat := 5711777382218878788
def w202 : Nat := 17005851681654631424
def w203 : Nat := 5476460711041321984
def w204 : Nat := 9280934547926319308
def w205 : Nat := 17050888365133589664
def w206 : Nat := 6866968313454157644
def w207 : Nat := 11595820078744772844
def w208 : Nat := 12943542831852598176
def w209 : Nat := 14468034567615334600
def w210 : Nat := 14411738713266636800
def w211 : Nat := 14772032181098302720
def w212 : Nat := 3673304496252531450
def w213 : Nat := 18070969245931993800
def w214 : Nat := 18028747355170470450
def w215 : Nat := 14482108531202509050
def w216 : Nat := 345656545701004492
def w217 : Nat := 14844090874664635904
def w218 : Nat := 14178673876263027908
def w219 : Nat := 14123503939001304064
def w220 : Nat := 4251462920413657856
def w221 : Nat := 633891319966337228
def w222 : Nat := 14846905667382070794
def w223 : Nat := 17709549861013353924
def w224 : Nat := 778571665642490574
def w225 : Nat := 4254277713131092746
def w226 : Nat := 10088217099286645760
def w227 : Nat := 8286749760128316160
def w228 : Nat := 12610271374108307200
def w229 : Nat := 4669178159680995532
def w230 : Nat := 15875430926332779600
def w231 : Nat := 12649678472152395660
def w232 : Nat := 5826620925090222300
def w233 : Nat := 8309268101867795280
def w234 : Nat := 16915778314696714944
def w235 : Nat := 6123863036051346684
def w236 : Nat := 15923845361072659708
def w237 : Nat := 13892690936171643084
def w238 : Nat := 4551519824092217130
def w239 : Nat := 14738254668489084040
def w240 : Nat := 3684563667122271010
def w241 : Nat := 18206079296368868520
def w242 : Nat := 18422818335611355050
def w243 : Nat := 17555862178641408930
def w244 : Nat := 14954993707731570570
def w245 : Nat := 14766965554206919918
def w246 : Nat := 13901135314323947754
def w247 : Nat := 18182435037542415444
def w248 : Nat := 913681716079365294
def w249 : Nat := 3511172435728281786
def w250 : Nat := 6704836252929907980
def w251 : Nat := 17721934948970067440
def w252 : Nat := 14177547959176053952
def w253 : Nat := 17076784458133990652
def w254 : Nat := 5479838462302243852
def w255 : Nat := 11596945995831746800
def w256 : Nat := 12288259087233755784
def w257 : Nat := 6144129543616877892
def w258 : Nat := 4543075445939912460
def w259 : Nat := 3529750067663352060
def w260 : Nat := 18172301783759649840
def w261 : Nat := 18162168529976884236
def w262 : Nat := 8430867147260982528
def w263 : Nat := 9982943851654580874
def w264 : Nat := 9944099712153979392
def w265 : Nat := 4972049856076989696
def w266 : Nat := 17938111029669066992
def w267 : Nat := 17197820544983690922
def w268 : Nat := 4899991162510656512
def w269 : Nat := 17649876255403734256
def w270 : Nat := 12749885092893077744
def w271 : Nat := 864704322795998208
def w272 : Nat := 9836011671804479616
def w273 : Nat := 17215835218375274218
def w274 : Nat := 2461817710668554794
def w275 : Nat := 4918005835902239808
def w276 : Nat := 13527330841448594362
def w277 : Nat := 9838826464521914506
def w278 : Nat := 13522827173100698538
def w279 : Nat := 9847833801217706154
def w280 : Nat := 12295014589755599520
def w281 : Nat := 6147507294877799760
def w282 : Nat := 12320347724212513530
def w283 : Nat := 14770906264011328764
def w284 : Nat := 17940362863843014904
def w285 : Nat := 6075448601311466576
def w286 : Nat := 4991190446555546948
def w287 : Nat := 1224997790627664128
def w288 : Nat := 6076574518398440532
def w289 : Nat := 12587190073825341102
def w290 : Nat := 12658122850304700330
def w291 : Nat := 359167550744691964
def w292 : Nat := 6269106340270987008
def w293 : Nat := 432064089351454720
def w294 : Nat := 69806859392385272
def w295 : Nat := 70644695842880250
def w296 : Nat := 6293594663250515712
def w297 : Nat := 504410854964332288
def w298 : Nat := 6196671613727866880
def w299 : Nat := 12105949545226107128
def w300 : Nat := 18446649520004508160
def w301 : Nat := 18374950366740541440
def w302 : Nat := 18442505391958978800
def w303 : Nat := 18446742978492890880
def w304 : Nat := 17940089119807373312
def w305 : Nat := 71776119077928960
def w306 : Nat := 18446650250148948650
def w307 : Nat := 18374873400926579200
def w308 : Nat := 6293501213352067586
def w309 : Nat := 18442516430024932090
def w310 : Nat := 18442516387075259120
def w311 : Nat := 6291619184452325968
def w312 : Nat := 70079538276137208
def w313 : Nat := 12610265876550167040
def w314 : Nat := 17870556004450629632
def w315 : Nat := 72056494543077120
def w316 : Nat := 144680345676153346
def w317 : Nat := 12249978636421081770
def w318 : Nat := 70369817935872250
def w319 : Nat := 18081952508102574080
def w320 : Nat := 275908699159280
def w321 : Nat := 18229722472863562752
def w322 : Nat := 1085086035472220160
def w323 : Nat := 506375682243625472
def w324 : Nat := 1085097030588500480
def w325 : Nat := 17726151576063570160
def w326 : Nat := 18446727516610621680
def w327 : Nat := 6196765072216249600
def w328 : Nat := 1085102528146640640
def w329 : Nat := 6196760605450260720
def w330 : Nat := 12614488001201809920
def w331 : Nat := 12153149045386815658
def w332 : Nat := 17866889064451666160
def w333 : Nat := 18422255377067868072
def w334 : Nat := 18421974280048214016
def w335 : Nat := 12177451920268394496
def w336 : Nat := 18374874131071019690
def w337 : Nat := 18374779942438196480
def w338 : Nat := 18442334280461866320
def w339 : Nat := 1081057055499923370
def w340 : Nat := 12153241756550888700
def w341 : Nat := 17866047938056221680
def w342 : Nat := 18444757191773188336
def w343 : Nat := 17866044639521337584
def w344 : Nat := 18399455182394490624
def w345 : Nat := 6293499005738876928
def w346 : Nat := 18442514188052003056
def w347 : Nat := 1082850728332431104
def w348 : Nat := 18422159719556229288
def w349 : Nat := 18444766022225950968
def w350 : Nat := 18422724877122972330
def w351 : Nat := 67818908009165040
def w352 : Nat := 6291616985429069904
def w353 : Nat := 12177637359776409768
def w354 : Nat := 18082228459751406330
def w355 : Nat := 18205986937392113832
def w356 : Nat := 18158791861047721212
def w357 : Nat := 12154279351930367148
def w358 : Nat := 18398611856975790080
def w359 : Nat := 18374967589559402410
def w360 : Nat := 12297828652328593920
def w361 : Nat := 6172840429334713770
def w362 : Nat := 187647121205930
def w363 : Nat := 18442240478376099840
def w364 : Nat := 15986948549608541440
def w365 : Nat := 15987177248027172096
def w366 : Nat := 6148909172203540560
def w367 : Nat := 18374951397532692720
def w368 : Nat := 940422191060421888
def w369 : Nat := 12250066940948708090
def w370 : Nat := 5835065303242526970
def w371 : Nat := 18014674465325120250
def w372 : Nat := 18360329937284300492
def w373 : Nat := 3602934678316659200
def w374 : Nat := 18302062641406672128
def w375 : Nat := 17726156042829559040
def w376 : Nat := 792363054741260800
def w377 : Nat := 6148820867675914240
def w378 : Nat := 1083695196212432650
def w379 : Nat := 363108260549100810
def w380 : Nat := 17723336826295808240
def w381 : Nat := 18443923761959140080
def w382 : Nat := 17724749741687502330
def w383 : Nat := 1082282280820738560
def w384 : Nat := 408144944028059050
def w385 : Nat := 18398887078480181840
def w386 : Nat := 47862471312673450
def w387 : Nat := 723401685431093760
def w388 : Nat := 217020505629328128
def w389 : Nat := 17364456273855836410
def w390 : Nat := 12176607495338065920
def w391 : Nat := 6269855107689676800
def w392 : Nat := 17364467268972116730
def w393 : Nat := 18206078574814362624
def w394 : Nat := 1080874905936857600
def w395 : Nat := 1085097073538173450
def w396 : Nat := 1080874948886530570
def w397 : Nat := 17365863605790044400
def w398 : Nat := 17361652519204354810
def w399 : Nat := 18442510889517118960
def w400 : Nat := 1082287778378878720
def w401 : Nat := 12250071364765024000
def w402 : Nat := 18446479095702163200
def w403 : Nat := 12105952878120729600
def w404 : Nat := 6269013981294232320
def w405 : Nat := 24488322979528704
def w406 : Nat := 6269010682759348224
def w407 : Nat := 18446648042535757992
def w408 : Nat := 18374871201903323136
def w409 : Nat := 71776840632434856
def w410 : Nat := 12105956176655613696
def w411 : Nat := 12153244694308519848
def w412 : Nat := 12321754755499010730
def w413 : Nat := 12295003594639319200
def w414 : Nat := 6147501797319659600
def w415 : Nat := 12176792934846081192
def w416 : Nat := 11937535914641368490
def w417 : Nat := 17725892160038831360
def w418 : Nat := 11577258939484123050
def w419 : Nat := 11577242446809702570
def w420 : Nat := 17365615184881585920
def w421 : Nat := 8608356911327676160
def w422 : Nat := 17365598692207165440
def w423 : Nat := 2459565730465718784
def w424 : Nat := 12249983403834781440
def w425 : Nat := 6196759918255493200
def w426 : Nat := 6845564893685372160
def w427 : Nat := 17506321818224620272
def w428 : Nat := 12297641735351828480
def w429 : Nat := 71776849222369450
def w430 : Nat := 18398892232440938240
def w431 : Nat := 4222124651642880
def w432 : Nat := 1080863910820577280
def w433 : Nat := 12297818344407081120
def w434 : Nat := 71777149870080240
def w435 : Nat := 18379188984066604800
def w436 : Nat := 17294102948594384640
def w437 : Nat := 6148914326164296960
def w438 : Nat := 17361657973812822000
def w439 : Nat := 18014398513676288000
def w440 : Nat := 18446737480934750720
def w441 : Nat := 18445055228143861760
def w442 : Nat := 17725886662480691200
def w443 : Nat := 720586935663331840
def w444 : Nat := 18377512271783528970
def w445 : Nat := 2825787833715210
def w446 : Nat := 792363097690933770
def w447 : Nat := 720586978613004810
def w448 : Nat := 18082217421685453040
def w449 : Nat := 18085032171453214960
def w450 : Nat := 18398798773952555520
def w451 : Nat := 18422537230001766400
def w452 : Nat := 17364456230906163440
def w453 : Nat := 18443912766842859760
def w454 : Nat := 18398876083363901520
def w455 : Nat := 17721929451411927280
def w456 : Nat := 12321567108377804800
def w457 : Nat := 18014662396467015680
def w458 : Nat := 18422817605466914560
def w459 : Nat := 1083695153262759680
def w460 : Nat := 6125175870115086080
def w461 : Nat := 6149008514797120170
def w462 : Nat := 18229630835441313960
def w463 : Nat := 18442428082547632800
def w464 : Nat := 17365775344212091050
def w465 : Nat := 17365863648739717370
def w466 : Nat := 1080869408378717440
def w467 : Nat := 1080880446444670730
def w468 : Nat := 720592433221472000
def w469 : Nat := 6869413300897386240
def w470 : Nat := 18446473598144023040
def w471 : Nat := 360293467831665920
def w472 : Nat := 16492674420480
def w473 : Nat := 11577253441925982890
def w474 : Nat := 12297652730468108800
def w475 : Nat := 12297818387356754090
def w476 : Nat := 720763587668257450
def w477 : Nat := 12249966911160360960
def w478 : Nat := 12659524727630441130
def w479 : Nat := 12252792656044403200
def w480 : Nat := 6126396328022201600
def w481 : Nat := 1083689698654292490
def w482 : Nat := 15987178124200500684
def w483 : Nat := 724809103264647690
def w484 : Nat := 18445336677350834170
def w485 : Nat := 18084767257870336000
def w486 : Nat := 361695345157406720
def w487 : Nat := 18377781652132396810
def w488 : Nat := 2814792717434890
def w489 : Nat := 723390690314813440
def w490 : Nat := 17723071912712929280
def w491 : Nat := 12249790989299875840
def w492 : Nat := 23925373025976320
def w493 : Nat := 47850746051952640
def w494 : Nat := 6124895494649937920
def w495 : Nat := 15987159432502824140
def w496 : Nat := 11574438692158220970
def w497 : Nat := 12297922840961417130
def w498 : Nat := 12297642465496268970
def w499 : Nat := 18446744069414584320

def s0_T : Nat := 8970181431921507452
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,16,32,64]
def s0_QM : List Nat := [1,2,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,3,1]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w3,w1],[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6365935209750747224
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,64]
def s1_QM : List Nat := [1,2,4,32,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w5,w6],[w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w5,w1],[w8,w5,w1],[w5,w1,w9],[w10,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 6944656592455360608
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [32,64]
def s2_QM : List Nat := [2,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,2]]
def s2_d_1 : List (List Nat) := [[w11,w12],[w13,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w11,w3,w1],[w13,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4896]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 14033993530586874562
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,64,128]
def s3_QM : List Nat := [1,4,8,16,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,2,1]]
def s3_d_1 : List (List Nat) := [[w15,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w3,w16,w1],[w17,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 15336116641672254676
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16,128]
def s4_QM : List Nat := [1,8,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8391460049216894068
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32,64]
def s5_QM : List Nat := [1,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 4 2 4 85 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 4400083975894220048
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],true),(3689348814741910323,4,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[(1,0,1)]),(2,[]),(0,[]),(3,[]),(1,[]),(0,[(0,0,2)]),(1,[(2,0,1)]),(0,[(3,1,2)]),(1,[(2,0,2)]),(0,[(0,1,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,8,10,11,12,13],[0,1,2,3,5,6,9,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,256,1024,2048,4096,8192]
def s6_QM : List Nat := [1,2,4,8,32,64,512,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 11 11 511 6 9 512 35253226045953 18014398509481983 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,3,4,5,11,12,1,13,18,19,21,23,15,16,7,17],[24,32,49,0,14,20,22,8,36,37,6,25,31,33,34,39],[40,41,44,10,9,26,27,28,29,30,35,38,42,43,45,46],[47,48,50]]
def s6_d_2 : List (List Nat) := [[w8,w18,w13],[w13,w19,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w21,w22,w16,w1],[w23,w3,w1,w20],[w13,w5,w6,w20],[w18,w5,w3,w1],[w8,w13,w6,w20],[w8,w13,w24,w20],[w8,w18,w3,w1],[w8,w13,w25,w20],[w21,w8,w13,w20],[w3,w1,w19,w20],[w8,w26,w1,w20],[w27,w5,w1,w20],[w21,w13,w22,w5],[w28,w21,w3,w1],[w3,w29,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [21828]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 15 = s6_d_3.length := rfl
def s6_d_4_0 : List (List Nat) := [[w22,w16,w1,w20],[w3,w16,w25,w1,w20],[w21,w3,w16,w1,w20],[w5,w3,w1,w6,w20],[w5,w3,w24,w1,w20],[w5,w3,w30,w1,w20],[w8,w13,w5,w1,w20],[w8,w3,w1,w6,w20],[w8,w3,w24,w1,w20],[w8,w3,w30,w1,w20],[w8,w13,w1,w20],[w8,w3,w25,w1,w20],[w21,w8,w3,w1,w20],[w5,w3,w31,w1,w20],[w32,w5,w3,w1,w20],[w5,w3,w33,w1,w20],[w5,w3,w1,w34,w20],[w5,w3,w35,w1,w20],[w5,w3,w1,w36,w20],[w37,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 15) (nx := s6_x_3) (decHints s6_P 60 [1658539925625112203,1160546695318713120,1950392566783586562,2317395039599722539,7432503840]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w21,w38,w5,w3,w1],[w13,w5,w1,w9,w20],[w5,w3,w25,w9,w20],[w21,w5,w3,w9,w20],[w5,w3,w1,w39,w20],[w40,w5,w3,w1,w20],[w41,w5,w3,w1,w20],[w5,w3,w42,w1,w20],[w13,w22,w5,w1,w20],[w13,w5,w3,w25,w20],[w21,w13,w5,w3,w20],[w5,w3,w1,w43,w20],[w5,w44,w3,w1,w20],[w21,w22,w5,w3,w1],[w3,w25,w1,w45,w20],[w28,w3,w25,w1,w20],[w28,w3,w1,w20],[w5,w3,w1,w46,w20],[w21,w5,w3,w25,w1],[w5,w3,w26,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 15) (nx := s6_x_3) (decHints s6_P 37 [9439741773837503665,14245203053819011257,46637028474626592]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4 : List (List Nat) := (s6_d_4_0 ++ s6_d_4_1)
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append s6_l_4_0 s6_l_4_1)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 40 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w3,w16,w1,w20],[w8,w5,w3,w1,w20],[w8,w3,w1,w20],[w11,w5,w3,w1,w20],[w17,w5,w3,w1,w20],[w38,w5,w3,w1,w20],[w5,w3,w1,w9,w20],[w13,w5,w3,w1,w20],[w22,w5,w3,w1,w20],[w5,w3,w25,w1,w20],[w21,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 40) (nx := s6_x_4) (decHints s6_P 240 [33325501995942144,72817571776803329,1174033369661513729,733535549920978976,2715690414752119582,1302122075899765008,2430874115971399698,3297200952405270034,126966178536034796,13836940878750490912,482466998060565442,12727255010542611200,225481712959488006,18167231395077611,15072340122911573184,491046892672963091,2860317356639137003,13202217855082103313,13241546335188729008,13111]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 11 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 11) (nx := s6_x_5) (decHints s6_P 26 [3542944986364859408,735119799968877313]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 8680820740569200760
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64]
def s7_QM : List Nat := [2,4,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,1,2,5]]
def s7_d_1 : List (List Nat) := [[w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w2,w5,w1],[w2,w1],[w8,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 3 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 3) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8394837800477815936
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[1,3,2],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(0,0,2)]),(2,[]),(2,[(3,0,2)]),(0,[]),(3,[]),(0,[(3,0,1)]),(1,[(2,1,2)]),(2,[(0,1,2)]),(1,[(0,0,1)]),(2,[(3,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[7,10,12,13,14],[1,2,3,4,5,6,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [128,1024,4096,8192,16384]
def s8_QM : List Nat := [2,4,8,16,32,64,256,512,2048,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 12 12 1023 5 10 1024 1100586419201 1125899906842623 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,3,5,6,0,8,12,2,14,16,15,18,28,30,13,17],[19,20,21,22,24,25,26,27,23,7,9,29,33,42,4,31],[35,36,44,45,51,52,55,32,34,10,37,38,39,40,41,43],[46,47,48,49,50,53,54,56,57,58,59,11]]
def s8_d_2 : List (List Nat) := [[w2,w47,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w49,w5,w3,w20],[w50,w51,w3,w1],[w52,w2,w1,w20],[w53,w2,w1,w20],[w2,w54,w1,w20],[w49,w2,w3,w20],[w2,w47,w1,w55],[w2,w3,w48,w20],[w56,w51,w3,w1],[w51,w2,w47,w1],[w2,w47,w57,w20],[w58,w2,w47,w20],[w2,w47,w25,w1],[w59,w2,w47,w1],[w60,w2,w1,w20],[w2,w61,w1,w20],[w4,w12,w25,w20],[w62,w5,w3,w20],[w5,w12,w47,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 6 [4212324]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 19 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w63,w5,w3,w1,w20],[w64,w5,w3,w1,w20],[w65,w5,w3,w1,w20],[w51,w5,w3,w1,w20],[w2,w11,w3,w1,w20],[w2,w38,w3,w1,w20],[w50,w2,w3,w1,w20],[w2,w5,w47,w1,w20],[w63,w2,w3,w1,w20],[w64,w2,w3,w1,w20],[w65,w2,w3,w1,w20],[w2,w3,w1,w20,w55],[w56,w2,w3,w1,w20],[w51,w2,w3,w1,w20],[w2,w47,w1,w20],[w2,w3,w25,w1,w20],[w59,w2,w3,w1,w20],[w4,w12,w1,w20],[w4,w3,w25,w1,w20],[w59,w4,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 19) (nx := s8_x_3) (decHints s8_P 72 [11549481497897713927,4328037874484361472,1637416562022724772,4920384562415515312,12725848394230857947,5890340732151507788]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w52,w5,w3,w1,w20],[w66,w5,w3,w1,w20],[w32,w5,w3,w1,w20],[w11,w38,w3,w1,w20],[w11,w5,w3,w25,w20],[w53,w5,w3,w1,w20],[w37,w5,w3,w1,w20],[w5,w54,w3,w1,w20],[w5,w3,w67,w1,w20],[w68,w5,w3,w1,w20],[w5,w69,w3,w1,w20],[w70,w5,w3,w1,w20],[w5,w12,w47,w1,w20],[w5,w12,w3,w25,w20],[w71,w5,w3,w1,w20],[w5,w47,w3,w57,w20],[w58,w5,w47,w3,w20],[w58,w5,w3,w1,w20],[w58,w5,w3,w20],[w5,w47,w3,w25,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 19) (nx := s8_x_3) (decHints s8_P 28 [5912145603008210961,6186579792775721650,176283]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_2 : List (List Nat) := [[w59,w5,w47,w3,w1],[w72,w5,w3,w1,w20],[w5,w3,w73,w1,w20],[w74,w5,w3,w25,w1],[w28,w5,w3,w1,w20],[w60,w5,w3,w1,w20],[w75,w5,w3,w1,w20],[w5,w61,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_2 : LevelN true s8_T 4 s8_d_4_2 := levelStep_fast (nl := 19) (nx := s8_x_3) (decHints s8_P 8 [6370169606827]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ (s8_d_4_1 ++ s8_d_4_2))
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 (LevelN_append s8_l_4_1 s8_l_4_2))
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 48 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w5,w3,w1,w20],[w2,w3,w1,w20],[w4,w3,w1,w20],[w11,w5,w3,w1,w20],[w38,w5,w3,w1,w20],[w50,w5,w3,w1,w20],[w5,w12,w3,w1,w20],[w5,w47,w3,w1,w20],[w74,w5,w3,w1,w20],[w5,w3,w25,w1,w20],[w59,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 48) (nx := s8_x_4) (decHints s8_P 247 [79432584154976528,12970660585304854801,13670878653791146245,14636148689611918009,6773625487233204660,2071662506917292843,1567570504846619073,2436377064344309442,3544633468899102930,1202763269226168369,2360009355364274451,558481558889218048,3462054643818922636,44347139926971072,12470813481352822908,13546831106712675075,18097365239145348275,4308188425339546875,4598179536275911394,4234826274293527074,8739]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 11 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 11) (nx := s8_x_5) (decHints s8_P 26 [1491132525375919030,10027177069067116555,2]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 8629028554568398784
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [64,128,512,1024,4096,16384]
def s9_QM : List Nat := [2,4,8,16,2048,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 6 6 64 1090785345 68719476735 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1504]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 17672394597143213376
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[6,8,10,12,13,15],[2,4,7,9,11])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,256,1024,4096,8192,32768]
def s10_QM : List Nat := [4,16,128,512,2048]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 6 5 32 34636833 1073741823 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [992]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 4598245383201636304
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],true)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,2)]),(2,[]),(0,[(3,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,7,8,11,12,13],[0,2,3,5,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,128,256,2048,4096,8192]
def s11_QM : List Nat := [1,4,8,32,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 63 6 6 64 1090785345 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s11_d_3 : List (List Nat) := [[w5,w44,w3,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [4]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w5,w47,w3,w1,w20],[w5,w3,w1,w20,w76],[w74,w5,w3,w1,w20],[w22,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 12 [108920909604098]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 20 [4472074567457571328,31561843]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 15625477333024561368
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,16,128]
def s12_QM : List Nat := [2,4,32]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 4548019898191564800
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,7,[0,1,4,3],false) := mkSlice (w := 4) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (12297829382473034410,7,[2,1,3,4],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (12297641735351828480,3,[2,1,3],false) := mkSlice (w := 17) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (71776119077928960,3,[1,2,0],true) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(6124988953138320640,4,[1,2,4],false),(9838263505978427528,4,[2,3,4],false),(17361641481138401520,7,[0,1,4,3],false),(12297829382473034410,7,[2,1,3,4],false),(5787213827046133840,3,[1,4,3],false),(6148914691236517205,5,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(4919131752989213764,4,[2,3,4],false),(12297641735351828480,3,[2,1,3],false),(71776119077928960,3,[1,2,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,1,2)]),(2,[(0,1,2),(2,0,1)]),(1,[]),(3,[]),(3,[(0,1,3),(1,4,2)]),(3,[(0,1,3),(0,0,1)]),(2,[(2,0,1)]),(4,[]),(5,[]),(6,[(3,0,1)]),(0,[(0,0,2)]),(6,[]),(3,[(3,0,3),(3,4,1)]),(3,[(3,0,1),(0,4,3)]),(7,[(2,0,1),(0,1,2)]),(7,[(2,0,1)]),(7,[(2,0,1),(3,1,3)]),(0,[(3,0,2),(3,3,1)]),(6,[(2,1,3)]),(2,[(2,0,1),(3,1,2)]),(8,[]),(3,[(0,2,3)]),(9,[]),(3,[(0,1,3)]),(3,[(2,1,3)]),(2,[(0,2,3),(1,0,1)]),(2,[(2,0,1),(0,2,3)]),(2,[(2,0,1),(3,2,3)]),(2,[(3,2,3),(1,0,1)]),(2,[(0,1,3),(3,4,0)]),(7,[]),(2,[(0,1,3),(1,4,2)]),(2,[]),(7,[(1,1,3)]),(2,[(0,1,3),(3,4,2)]),(7,[(3,1,3)]),(2,[(3,1,2),(0,1,3)]),(2,[(3,1,3),(1,4,2)]),(7,[(2,1,3)]),(2,[(3,1,3),(3,4,2)]),(7,[(0,1,3)]),(10,[]),(2,[(0,1,2),(3,1,3)]),(2,[(3,1,3),(3,2,3)]),(2,[(0,1,2),(3,4,0)]),(2,[(0,1,2),(3,4,3)]),(3,[(0,1,3),(3,4,2)]),(2,[(0,1,2),(1,1,2)]),(2,[(1,1,2),(0,4,3)]),(2,[(2,1,2),(3,4,0)]),(2,[(2,1,2),(3,4,3)]),(2,[(3,1,2),(2,1,2)]),(7,[(3,1,3),(3,4,2)]),(2,[(3,1,2)]),(2,[(3,1,2),(3,4,3)]),(2,[(0,2,3),(3,4,0)]),(3,[(0,2,3),(3,4,1)]),(2,[(0,2,3),(3,2,3)]),(2,[(0,1,3)]),(2,[(3,1,3)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(3,[(2,2,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[12,14,15,16,18,19,20,24,25,27,28,29],[0,2,3,4,6,7,8,9,11,13,17,21,22,23,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4096,16384,32768,65536,262144,524288,1048576,16777216,33554432,134217728,268435456,536870912]
def s13_QM : List Nat := [1,4,8,16,64,128,256,512,2048,8192,131072,2097152,4194304,8388608,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 67 67 65535 12 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,12,31,0,9,4,42,33,23,7,16,1,21,2,8,20],[41,28,22,71,72,24,26,67,73,89,70,83,85,25,36,54],[64,68,69,6,10,11,82,84,86,60,65,75,80,17,81,27],[34,39,46,100,59,61,74,76,77,78,18,87,88,90,91,40],[47,53,95,99,79,19,92,94,96,98,56,63,30,35,45,48],[93,97,62,66,5,13,14,15,29,32,37,38,43,44,49,50],[51,52,55,57,58,101,102]]
def s13_d_3 : List (List Nat) := [[w77,w8,w78,w20],[w78,w24,w79,w20],[w80,w8,w78,w20],[w81,w8,w78,w1],[w82,w83,w20,w84],[w83,w20,w85,w84],[w78,w1,w20,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 7 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w81,w3,w24,w79,w84],[w86,w8,w24,w20,w84],[w3,w24,w87,w20,w84],[w8,w88,w3,w24,w84],[w89,w3,w24,w20,w84],[w77,w8,w12,w20,w84],[w8,w78,w1,w20,w90],[w8,w78,w79,w1,w20],[w80,w8,w12,w20,w84],[w81,w8,w12,w1,w84],[w8,w88,w3,w1,w84],[w81,w8,w91,w1,w84],[w81,w8,w92,w1,w84],[w91,w1,w20,w85,w84],[w8,w93,w83,w20,w84],[w8,w94,w83,w20,w84],[w8,w83,w95,w20,w84],[w96,w8,w83,w20,w84],[w97,w1,w20,w85,w84],[w12,w1,w20,w85,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 7) (nx := s13_x_3) (decHints s13_P 21 [8965765030977122483,698211401419179515,56219]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w13,w1,w20,w85,w84],[w96,w8,w98,w20,w84],[w99,w100,w1,w20,w84],[w101,w3,w102,w1,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 7) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 24 = s13_d_4.length := rfl
def s13_d_5_0 : List (List Nat) := [[w3,w24,w79,w20,w84],[w8,w91,w24,w20,w84],[w8,w3,w103,w24,w20,w84],[w77,w8,w3,w24,w20,w84],[w3,w79,w1,w20,w84,w90],[w8,w12,w1,w20,w84,w90],[w8,w91,w1,w20,w84,w90],[w8,w3,w104,w1,w20,w84],[w77,w8,w3,w1,w20,w84],[w3,w24,w79,w1,w20,w84],[w8,w12,w79,w1,w20,w84],[w8,w3,w103,w1,w20,w84],[w80,w8,w3,w1,w20,w84],[w81,w8,w3,w79,w1,w84],[w81,w8,w3,w1,w84],[w8,w91,w1,w95,w20,w84],[w96,w8,w91,w1,w20,w84],[w8,w83,w20,w84],[w8,w97,w1,w95,w20,w84],[w96,w8,w97,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 24) (nx := s13_x_4) (decHints s13_P 116 [13371715660540330124,702617912428344243,11285014185903172651,13384852003513728000,5808405602857463817,14092811070982526209,2079571271248191256,16194624001712119205,13749697277603320048,14978923826969903568,18288270415066013947,54941237276]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w3,w1,w95,w20,w85,w84],[w3,w1,w20,w85,w84],[w96,w8,w3,w1,w95,w84],[w96,w8,w105,w1,w20,w84],[w96,w8,w92,w1,w20,w84],[w106,w5,w1,w20,w84],[w5,w93,w83,w3,w20,w84],[w94,w5,w83,w3,w20,w84],[w5,w83,w3,w95,w20,w84],[w96,w5,w83,w3,w20,w84],[w3,w100,w1,w95,w20,w84],[w101,w99,w3,w1,w20,w84],[w96,w101,w3,w1,w84],[w96,w5,w98,w3,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 24) (nx := s13_x_4) (decHints s13_P 39 [17380829249212054980,57355680918786064,827359069992972315,1094571737041777787,1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 34 = s13_d_5.length := rfl
def s13_d_6_0 : List (List Nat) := [[w8,w3,w24,w20,w84],[w8,w3,w1,w20,w84,w90],[w8,w3,w79,w1,w20,w84],[w8,w91,w1,w20,w84],[w8,w97,w1,w20,w84],[w8,w3,w1,w95,w20,w84],[w96,w8,w3,w1,w20,w84],[w71,w3,w1,w20,w84],[w5,w3,w1,w20,w84,w107],[w108,w5,w3,w1,w20,w84],[w97,w5,w47,w1,w20,w84],[w5,w3,w1,w20,w84,w109],[w5,w3,w110,w1,w20,w84],[w22,w5,w91,w1,w20,w84],[w96,w22,w5,w3,w1,w84],[w111,w3,w1,w20,w84],[w112,w5,w3,w1,w20,w84],[w112,w5,w3,w1,w84],[w5,w91,w1,w20,w84,w113],[w5,w91,w3,w1,w95,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 546 [16846662474116206660,13971043483375251457,4847003626721227703,1288270328227990302,3715709099700212187,14791027014194471843,5859652693793191115,1124190295289814352,1383805559524467513,12395809086278140204,16225112774703516352,48427632028429061,2165321782660190213,15114894756101271825,17298102090542013890,93816049659819024,13424549725283859457,148359523259330222,12589453865227849472,7740337160608412586,4991301954517909690,11651622707642084933,1290909191484022558,9304754761579709761,4688812396997279263,152971900032722005,2449976048184332322,108120609358152161,9295438771997907776,2415855225000821266,17294405401621684257,78287818099488576,1153028044291522800,1234585604886434544,797331822334401376,1011940144286201366,12557519294543474870,2242284507421061857,1465149697985475507,1225577308089704738,7328964208860967094,16235741298434991542,4473875089512103265,6968492539702719759,1153229189216067851,1226672482664058897,1180508393535423355]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w96,w5,w91,w3,w1,w20,w84],[w5,w3,w1,w114,w20,w84],[w115,w3,w1,w20,w84],[w5,w3,w1,w116,w20,w84],[w117,w97,w5,w1,w20,w84],[w5,w83,w3,w20,w84],[w5,w118,w3,w1,w20,w84],[w97,w5,w3,w1,w95,w20,w84],[w96,w97,w5,w3,w1,w20,w84],[w101,w3,w1,w95,w20,w84],[w101,w3,w1,w20,w84],[w5,w3,w1,w95,w20,w119,w84],[w99,w5,w3,w1,w95,w20,w84],[w96,w5,w3,w1,w95,w84],[w96,w5,w3,w105,w1,w20,w84],[w96,w5,w92,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 274 [378309386880680252,432347771846269765,9372307508979511158,1288907019206808648,3726793850361158446,6994408123315523870,9367523606901632886,7129509376509931544,12541619927003431265,13407146778757756191,1108157153707082948,7061681463088144637,4350478485849321335,1946054359607873467,15861885761516296976,13695195114127105803,9291879736253823841,12948338091176976867,16424895151649730995,4039480598224171249,17309498353728860592,2473084429470142338,2453067070547967672,50220799375765768,438674864257]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (s13_d_6_0 ++ s13_d_6_1)
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append s13_l_6_0 s13_l_6_1)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 36 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w8,w3,w1,w20,w84],[w5,w47,w3,w1,w20,w84],[w22,w5,w3,w1,w20,w84],[w5,w91,w3,w1,w20,w84],[w5,w3,w1,w20,w84,w113],[w117,w5,w3,w1,w20,w84],[w97,w5,w3,w1,w20,w84],[w5,w3,w1,w95,w20,w84],[w96,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 36) (nx := s13_x_6) (decHints s13_P 555 [5099258560478352725,12686916199294167420,5859539003624873624,3472577752305750339,1662129674765147680,15064836595499834647,15123893757354843676,2468905326382817769,583754892902402,220729173615837421,2386925464220459523,13970988616256704814,1519142517874762222,12824873719454350356,12324857578917997322,1306573500447145488,1932854584988975378,12878836849188085038,17707523417545822901,361605189918087936,1279321430324942084,17908316965501808129,15602281106260488257,1449615921302802181,8175126149133047121,1234251422490493425,198206773929983504,15480614627502637100,493291502219304806,31656374350185732,1521937406688431948,1174342053114667038,17370384931016790272,5497571656153648176,13236990185596260171,8882078386449259319,16309330840079521717,1611369180076652081,7908850936440622607,13500767469350338806,15184848996995849255,4852725643857452584,13819325345398664984,3594590689084009334,2245104559048589816,18188750252348218920,2172722422035501794,812045821307900]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 9 = s13_d_7.length := rfl
def s13_d_8 : List (List Nat) := [[w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 9) (nx := s13_x_7) (decHints s13_P 21 [13990082493279941093,15185397412642996151,32]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 8536140394893047414
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,32,64]
def s14_QM : List Nat := [1,8,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,1,3]]
def s14_d_1 : List (List Nat) := [[w5,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w5,w3,w121],[w13,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12321]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16782920098433788136
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64]
def s15_QM : List Nat := [2,4,16]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 7 3 3 8 73 511 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 8556969861002065600
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,3,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,1,2)]),(1,[(1,1,2),(0,3,0)]),(2,[(0,0,2)]),(3,[(1,0,2)]),(0,[(0,0,2)]),(3,[(3,0,2),(1,3,1)]),(3,[(1,1,2)]),(3,[(3,1,2)]),(3,[(3,1,2),(1,3,0)]),(3,[]),(0,[(3,0,2),(3,1,2)]),(2,[(3,0,2),(3,3,1)]),(2,[(3,0,1),(3,3,2)]),(1,[(2,1,2)]),(0,[(3,0,2)]),(4,[]),(1,[(1,1,2)]),(5,[]),(1,[(0,0,1)]),(2,[(0,0,1)]),(0,[(0,1,2)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(2,[(3,0,2)]),(3,[(3,0,2)]),(0,[(3,1,2)]),(1,[]),(2,[]),(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,9,10,12,13,14],[0,1,2,3,4,5,8,11,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,512,1024,4096,8192,16384]
def s16_QM : List Nat := [1,2,4,8,16,32,256,2048,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 29 29 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[15,9,2,4,16,27,26,17,28,14,23,7,20,6,3,24],[21,8,18,29,25,19,0,32,30,40,41,43,48,31,33,37],[61,64,65,86,88,98,13,34,36,38,22,45,46,47,51,53],[54,58,62,63,70,108,122,132,35,39,42,44,49,50,52,66],[67,74,82,84,105,112,123,124,128,129,159,177,202,206,207,208],[209,68,71,72,73,75,79,83,87,89,93,95,96,97,99,100],[104,106,107,109,118,119,127,131,203,204,205,223,224,225,1,55],[57,59,69,76,78,80,81,85,90,91,101,102,103,110,113,114],[115,116,117,121,125,126,130,133,182,189,191,192,194,197,200,201],[218,269,350,361,5,60,77,92,111,120,134,136,139,141,142,144],[147,149,151,154,155,157,158,163,168,169,172,175,176,179,180,181],[187,188,190,193,198,199,226,227,249,250,251,252,306,418,420,425],[10,11,12,56,94,135,138,140,143,145,146,148,150,152,160,161],[162,164,165,166,167,170,171,174,178,184,185,186,195,196,210,211],[213,216,217,219,220,221,222,228,230,233,234,235,236,238,239,240],[241,242,244,245,247,248,254,255,258,259,263,264,270,271,297,330],[331,332,333,339,340,344,345,351,356,359,363]]
def s16_d_2 : List (List Nat) := [[w38,w122,w57],[w123,w53,w36],[w124,w53,w20],[w125,w126,w3],[w125,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [187]) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 5 = s16_d_2.length := rfl
def s16_d_3_0 : List (List Nat) := [[w127,w3,w1,w20],[w74,w51,w16,w1],[w51,w3,w128,w1],[w59,w51,w3,w121],[w51,w3,w1,w129],[w58,w51,w5,w3],[w60,w51,w5,w1],[w130,w3,w1,w20],[w131,w12,w1,w20],[w132,w3,w6,w20],[w133,w3,w6,w20],[w134,w5,w3,w20],[w5,w3,w135,w20],[w132,w3,w30,w1],[w132,w3,w36,w20],[w132,w3,w1,w34],[w5,w132,w3,w57],[w5,w132,w126,w1],[w136,w137,w3,w1],[w138,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 1 [831]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w139,w53,w1,w20],[w123,w38,w3,w1],[w5,w12,w47,w129],[w133,w33,w1,w20],[w140,w3,w1,w20],[w38,w3,w141,w1],[w5,w126,w120,w20],[w5,w126,w135,w20],[w133,w35,w1,w20],[w22,w53,w136,w1],[w133,w3,w36,w20],[w124,w5,w3,w20],[w22,w37,w136,w3],[w5,w3,w142,w20],[w38,w47,w122,w1],[w136,w38,w3,w57],[w58,w136,w38,w3],[w38,w3,w143,w1],[w144,w38,w3,w1],[w136,w145,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 6 [9602351215538]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_2 : List (List Nat) := [[w27,w53,w1,w20],[w146,w3,w36,w20],[w53,w147,w36,w20],[w27,w53,w36,w20],[w53,w47,w36,w20],[w22,w53,w36,w20],[w148,w3,w36,w20],[w70,w38,w3,w36],[w123,w38,w3,w36],[w124,w38,w3,w20],[w37,w38,w3,w39],[w37,w38,w3,w141],[w38,w3,w142,w20],[w149,w38,w3,w20],[w38,w12,w3,w39],[w21,w22,w38,w12],[w10,w146,w3,w20],[w146,w47,w1,w20],[w22,w146,w1,w20],[w22,w38,w3,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_2 : LevelN true s16_T 3 s16_d_3_2 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 13 [10807428285071568091,1807420203]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_3 : List (List Nat) := [[w150,w38,w3,w20],[w151,w47,w3,w20],[w38,w151,w3,w20],[w151,w3,w20],[w38,w47,w1,w46],[w152,w3,w1,w20],[w5,w122,w57,w20],[w133,w5,w57,w20],[w153,w133,w3,w20],[w136,w122,w1,w154],[w136,w122,w57,w20],[w136,w47,w155,w20],[w22,w136,w155,w20],[w156,w133,w1,w20],[w136,w133,w1,w154],[w136,w133,w57,w20],[w149,w136,w3,w20],[w157,w47,w1,w20],[w22,w157,w1,w20],[w58,w22,w136,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_3 : LevelN true s16_T 3 s16_d_3_3 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 10 [10806586934176559467,1761173435]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_4 : List (List Nat) := [[w60,w22,w136,w1],[w158,w3,w1,w20],[w70,w72,w3,w1],[w5,w47,w1,w159],[w160,w3,w161,w20],[w162,w3,w161,w20],[w163,w3,w1,w154],[w10,w125,w3,w20],[w125,w3,w36,w20],[w125,w47,w3,w1],[w74,w125,w3,w1],[w125,w3,w164],[w165,w126,w3,w20],[w165,w126,w20],[w166,w3,w1,w20],[w167,w5,w3,w20],[w5,w168,w3,w20],[w169,w5,w3,w20],[w170,w3,w57,w20],[w171,w3,w57,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_4 : LevelN true s16_T 3 s16_d_3_4 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 22 [11224865518323676851,12916265918542932939,118167279416262]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_5 : List (List Nat) := [[w172,w5,w3,w57],[w58,w125,w47,w3],[w58,w172,w5,w3],[w173,w172,w5,w3],[w174,w172,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_5 : LevelN true s16_T 3 s16_d_3_5 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 2 [767887]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3 : List (List Nat) := ((s16_d_3_0 ++ (s16_d_3_1 ++ s16_d_3_2)) ++ (s16_d_3_3 ++ (s16_d_3_4 ++ s16_d_3_5)))
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append (LevelN_append s16_l_3_0 (LevelN_append s16_l_3_1 s16_l_3_2)) (LevelN_append s16_l_3_3 (LevelN_append s16_l_3_4 s16_l_3_5)))
def s16_x_3 := toC16 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3 : 105 = s16_d_3.length := by decide +kernel
def s16_d_4_0 : List (List Nat) := [[w136,w51,w3,w1,w20],[w51,w3,w16,w1,w20],[w51,w3,w1,w121,w20],[w51,w5,w47,w3,w1],[w74,w51,w5,w3,w1],[w51,w5,w3,w25,w1],[w59,w51,w5,w3,w1],[w131,w3,w1,w20],[w2,w12,w16,w1,w20],[w74,w2,w16,w1,w20],[w2,w3,w128,w1,w20],[w2,w12,w3,w121,w20],[w59,w2,w3,w121,w20],[w2,w3,w1,w129,w20],[w2,w5,w12,w9,w20],[w175,w5,w3,w1,w20],[w5,w176,w3,w1,w20],[w2,w5,w3,w57,w20],[w58,w2,w5,w3,w20],[w2,w5,w47,w1,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 40 [918801167312194368,14361095804742914267,8911339624309934004,13885450574519061680,12]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w177,w5,w3,w1,w20],[w2,w5,w3,w178,w20],[w179,w2,w5,w3,w20],[w5,w180,w3,w1,w20],[w5,w3,w1,w181,w20],[w2,w5,w1,w46,w20],[w60,w2,w5,w1,w20],[w182,w5,w3,w1,w20],[w2,w5,w126,w1,w20],[w183,w2,w5,w1,w20],[w184,w5,w3,w1,w20],[w185,w5,w3,w1,w20],[w53,w3,w16,w1,w20],[w38,w3,w128,w1,w20],[w186,w5,w3,w1,w20],[w5,w3,w187,w1,w20],[w188,w5,w3,w1,w20],[w5,w3,w16,w57,w20],[w58,w5,w3,w16,w20],[w5,w3,w189,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 23 [120219643903029361,214765154880]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w5,w3,w128,w190,w20],[w191,w5,w3,w128,w20],[w5,w3,w128,w25,w1],[w59,w5,w3,w128,w1],[w23,w5,w3,w1,w20],[w5,w126,w16,w1,w20],[w5,w3,w192,w1,w20],[w5,w3,w193,w1,w20],[w5,w3,w194,w1,w20],[w4,w3,w6,w20],[w136,w3,w6,w20],[w5,w47,w3,w6,w20],[w74,w5,w3,w6,w20],[w136,w3,w24,w20],[w5,w47,w3,w24,w20],[w74,w5,w3,w24,w20],[w4,w3,w30,w1,w20],[w136,w3,w30,w1,w20],[w8,w132,w3,w1,w20],[w8,w4,w12,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 50 [1160558998998627394,15399425395664093954,25753527377371150,17067534132918828976,16534781]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w8,w133,w3,w1,w20],[w8,w5,w3,w57,w20],[w8,w58,w5,w3,w20],[w5,w3,w1,w19,w20],[w60,w8,w5,w1,w20],[w5,w3,w195,w1,w20],[w8,w5,w126,w1,w20],[w196,w5,w3,w1,w20],[w197,w5,w3,w1,w20],[w38,w132,w3,w1,w20],[w17,w132,w3,w1,w20],[w5,w132,w47,w3,w1],[w74,w5,w132,w3,w1],[w5,w132,w3,w1,w164],[w21,w5,w132,w3,w1],[w4,w3,w1,w34,w20],[w4,w3,w36,w20],[w4,w5,w3,w57,w20],[w58,w4,w5,w3,w20],[w4,w5,w3,w178,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 39 [2310681129880055105,4903575634787172635,887142056398635476,220986620]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w179,w4,w5,w3,w20],[w74,w22,w4,w5,w1],[w5,w3,w1,w198,w20],[w5,w199,w3,w1,w20],[w4,w5,w126,w1,w20],[w183,w4,w5,w1,w20],[w200,w5,w3,w1,w20],[w201,w5,w3,w1,w20],[w136,w3,w31,w1,w20],[w5,w3,w202,w1,w20],[w203,w5,w3,w1,w20],[w5,w137,w3,w1,w20],[w52,w136,w3,w1,w20],[w136,w32,w3,w1,w20],[w204,w5,w3,w1,w20],[w5,w3,w205,w1,w20],[w206,w5,w3,w1,w20],[w207,w5,w3,w1,w20],[w5,w208,w3,w1,w20],[w53,w3,w1,w121,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 26 [5458419862061391888,14056035772686742066,4337]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w38,w12,w3,w121,w20],[w38,w209,w3,w1,w20],[w139,w38,w3,w1,w20],[w38,w3,w1,w129,w20],[w5,w12,w47,w121,w20],[w22,w5,w12,w121,w20],[w5,w12,w3,w129,w20],[w5,w210,w3,w1,w20],[w123,w5,w3,w1,w20],[w5,w209,w47,w1,w20],[w22,w5,w209,w1,w20],[w5,w3,w211,w1,w20],[w139,w5,w47,w1,w20],[w59,w139,w5,w3,w20],[w212,w5,w3,w1,w20],[w5,w47,w3,w1,w129],[w5,w3,w1,w213,w20],[w5,w3,w1,w214,w20],[w74,w5,w3,w1,w129],[w5,w215,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 41 [2324720456103424947,17511072544981242802,4844681238859227424,154619886882]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w5,w61,w3,w121,w20],[w216,w5,w3,w1,w20],[w136,w3,w33,w1,w20],[w5,w47,w33,w1,w20],[w5,w3,w217,w1,w20],[w136,w218,w3,w1,w20],[w5,w219,w3,w1,w20],[w220,w5,w3,w1,w20],[w5,w218,w47,w1,w20],[w22,w5,w218,w1,w20],[w136,w3,w1,w34,w20],[w221,w5,w3,w1,w20],[w5,w3,w1,w34,w76],[w22,w5,w3,w1,w34],[w17,w133,w3,w1,w20],[w5,w3,w222,w1,w20],[w5,w3,w1,w223,w20],[w224,w5,w3,w1,w20],[w225,w5,w3,w1,w20],[w38,w3,w120,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 30 [3616955670476033712,1369955535071219728,6095633]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_7 : List (List Nat) := [[w74,w5,w120,w1,w20],[w5,w3,w141,w1,w20],[w5,w3,w120,w20,w164],[w226,w5,w3,w1,w20],[w227,w5,w3,w1,w20],[w0,w38,w3,w1,w20],[w0,w5,w1,w20,w76],[w74,w0,w5,w1,w20],[w38,w228,w3,w1,w20],[w229,w5,w3,w1,w20],[w10,w5,w228,w3,w20],[w5,w228,w3,w1,w76],[w22,w5,w228,w3,w1],[w10,w14,w38,w3,w20],[w5,w3,w230,w1,w20],[w5,w231,w3,w1,w20],[w232,w5,w3,w1,w20],[w233,w5,w3,w1,w20],[w14,w5,w126,w3,w20],[w14,w5,w126,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_7 : LevelN true s16_T 4 s16_d_4_7 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 41 [3472192020967284020,3772691782452851883,12988375828049017267,33307933340193]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_8 : List (List Nat) := [[w136,w3,w35,w1,w20],[w5,w47,w35,w1,w20],[w53,w136,w3,w1,w20],[w53,w5,w47,w1,w20],[w22,w53,w5,w1,w20],[w136,w3,w36,w20],[w5,w47,w3,w36,w20],[w22,w5,w3,w36,w20],[w37,w136,w3,w20],[w37,w5,w47,w3,w20],[w22,w37,w5,w3,w20],[w38,w3,w122,w1,w20],[w133,w38,w3,w1,w20],[w136,w38,w47,w3,w1],[w22,w136,w38,w3,w1],[w136,w38,w3,w25,w1],[w21,w136,w38,w3,w1],[w136,w38,w12,w3,w1],[w136,w38,w3,w1,w9],[w10,w136,w38,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_8 : LevelN true s16_T 4 s16_d_4_8 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 64 [4559560840420005183,13429492212165524278,15403630179475828803,17671844571879922743,6660050327087665251,7058564776795046944,0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_9 : List (List Nat) := [[w13,w136,w38,w3,w1],[w5,w3,w234,w1,w20],[w70,w38,w5,w3,w1],[w235,w5,w3,w1,w20],[w38,w5,w3,w1,w39],[w5,w145,w3,w1,w20],[w5,w146,w3,w1,w20],[w38,w5,w3,w57,w20],[w58,w38,w5,w3,w20],[w53,w3,w35,w1,w20],[w38,w47,w35,w1,w20],[w22,w38,w35,w1,w20],[w53,w3,w1,w36,w20],[w53,w3,w36,w20],[w53,w38,w47,w1,w20],[w22,w53,w38,w1,w20],[w37,w3,w36,w20],[w38,w12,w3,w36,w20],[w13,w38,w3,w36,w20],[w38,w147,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_9 : LevelN true s16_T 4 s16_d_4_9 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 64 [441106756348948528,1153058069211258928,17349164494143566592,10516193268830052209,3617006270763423247,9586710767222587]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_10 : List (List Nat) := [[w27,w38,w3,w1,w20],[w38,w3,w25,w36,w20],[w38,w147,w3,w36,w20],[w27,w38,w3,w36,w20],[w38,w47,w3,w36,w20],[w22,w38,w3,w36,w20],[w38,w3,w129,w36,w20],[w38,w3,w236,w1,w20],[w148,w38,w3,w1,w20],[w37,w38,w3,w9,w20],[w10,w37,w38,w3,w20],[w21,w37,w38,w3,w20],[w37,w38,w3,w236,w20],[w37,w148,w38,w3,w20],[w37,w38,w228,w3,w20],[w37,w38,w47,w3,w20],[w22,w37,w38,w3,w20],[w38,w3,w234,w1,w20],[w70,w38,w3,w1,w20],[w70,w38,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_10 : LevelN true s16_T 4 s16_d_4_10 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 55 [6862203745740472067,4551203260352994603,15002127208183546809,11813826633631133717,6650474418963881803,241579540739]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_11 : List (List Nat) := [[w38,w12,w3,w9,w20],[w38,w12,w47,w1,w20],[w22,w38,w12,w1,w20],[w21,w38,w12,w3,w20],[w235,w38,w3,w1,w20],[w38,w3,w1,w39,w20],[w38,w3,w1,w39],[w38,w145,w3,w1,w20],[w38,w3,w1,w154,w20],[w10,w13,w38,w3,w20],[w10,w38,w3,w25,w20],[w38,w146,w3,w1,w20],[w146,w3,w1,w20],[w38,w3,w42,w1,w20],[w13,w38,w47,w1,w20],[w13,w22,w38,w1,w20],[w38,w47,w3,w57,w20],[w38,w3,w57,w20],[w58,w38,w47,w3,w20],[w58,w38,w3,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_11 : LevelN true s16_T 4 s16_d_4_11 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 80 [9291413191184791311,17450078707388576011,7057750974632247985,15004253619463065504,3944343538089804601,3511997488231400256,14029322436348095388,14266910147947524649,621619]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_12 : List (List Nat) := [[w22,w38,w47,w3,w1],[w38,w47,w3,w25,w1],[w21,w22,w38,w3,w1],[w38,w3,w1,w46,w20],[w60,w38,w3,w1,w20],[w38,w3,w26,w1,w20],[w38,w237,w3,w1,w20],[w238,w5,w3,w1,w20],[w5,w12,w239,w1,w20],[w240,w5,w12,w1,w20],[w5,w3,w1,w241,w20],[w5,w3,w1,w154,w242],[w5,w3,w1,w243,w20],[w5,w3,w244,w1,w20],[w13,w5,w239,w1,w20],[w5,w12,w245,w1,w20],[w5,w12,w54,w1,w20],[w13,w5,w54,w1,w20],[w5,w246,w3,w1,w20],[w50,w70,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_12 : LevelN true s16_T 4 s16_d_4_12 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 26 [17874571138103942160,4657058022611399153,196868]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_13 : List (List Nat) := [[w5,w3,w1,w247,w20],[w50,w5,w3,w1,w39],[w248,w5,w3,w1,w20],[w249,w5,w3,w1,w20],[w10,w5,w122,w1,w20],[w5,w47,w122,w1,w20],[w133,w5,w1,w9,w20],[w10,w133,w5,w1,w20],[w133,w5,w47,w1,w20],[w22,w133,w5,w1,w20],[w5,w3,w143,w1,w20],[w144,w5,w3,w1,w20],[w250,w5,w3,w1,w20],[w136,w5,w3,w1,w154],[w157,w5,w3,w1,w20],[w136,w5,w3,w57,w20],[w58,w136,w5,w3,w20],[w133,w3,w122,w1,w20],[w136,w122,w1,w9,w20],[w10,w136,w122,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_13 : LevelN true s16_T 4 s16_d_4_13 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 37 [6576172105858887730,1517452769093562176,560347611311116290,41544852212]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_14 : List (List Nat) := [[w136,w47,w122,w1,w20],[w22,w136,w122,w1,w20],[w136,w3,w155,w122,w20],[w136,w3,w155,w20],[w153,w136,w3,w122,w20],[w153,w136,w3,w20],[w133,w3,w1,w251,w20],[w136,w133,w1,w9,w20],[w10,w136,w133,w1,w20],[w136,w133,w47,w1,w20],[w22,w136,w133,w1,w20],[w13,w136,w3,w251,w20],[w136,w252,w3,w1,w20],[w156,w136,w3,w1,w20],[w136,w3,w25,w251,w20],[w136,w3,w253,w1,w20],[w254,w136,w3,w1,w20],[w136,w255,w3,w9,w20],[w21,w136,w255,w3,w20],[w136,w3,w143,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_14 : LevelN true s16_T 4 s16_d_4_14 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 49 [8908669751156486029,13448363798289381779,10305632943826739957,1464497010967004230,12885154440750385076,9703237]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_15 : List (List Nat) := [[w70,w136,w3,w1,w20],[w136,w12,w3,w9,w20],[w136,w12,w47,w1,w20],[w22,w136,w12,w1,w20],[w21,w136,w12,w3,w20],[w136,w144,w3,w1,w20],[w136,w3,w1,w39,w20],[w136,w250,w3,w1,w20],[w136,w3,w1,w154,w20],[w136,w3,w1,w154],[w10,w13,w136,w3,w20],[w10,w136,w3,w25,w20],[w136,w157,w3,w1,w20],[w157,w3,w1,w20],[w136,w3,w42,w1,w20],[w13,w136,w47,w1,w20],[w13,w22,w136,w1,w20],[w136,w47,w3,w57,w20],[w136,w3,w57,w20],[w58,w136,w47,w3,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_15 : LevelN true s16_T 4 s16_d_4_15 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 48 [2670365580683481331,10446838213131370922,3414565864390482699,10426240994540228679,48882785549742895]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_16 : List (List Nat) := [[w58,w136,w3,w20],[w22,w136,w47,w3,w1],[w22,w136,w3,w25,w1],[w136,w3,w1,w46,w20],[w60,w136,w3,w1,w20],[w136,w3,w26,w1,w20],[w136,w237,w3,w1,w20],[w70,w5,w47,w3,w1],[w74,w70,w5,w3,w1],[w149,w5,w3,w20],[w5,w12,w47,w9,w20],[w5,w12,w3,w39,w20],[w22,w5,w12,w47,w1],[w5,w12,w47,w57,w20],[w21,w5,w12,w47,w20],[w256,w12,w3,w1,w20],[w257,w12,w3,w1,w20],[w258,w5,w3,w1,w20],[w163,w12,w3,w1,w20],[w72,w12,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_16 : LevelN true s16_T 4 s16_d_4_16 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 35 [3434787510204726425,17298976290138839288,3153068062886268885,6853934042591590187,13]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_17 : List (List Nat) := [[w5,w3,w1,w159,w20],[w22,w5,w1,w159,w20],[w21,w22,w5,w12,w20],[w5,w3,w161,w20],[w259,w5,w3,w1,w20],[w163,w3,w1,w9,w20],[w72,w3,w1,w9,w20],[w5,w3,w1,w260,w20],[w5,w61,w3,w9,w20],[w5,w3,w261,w20],[w5,w47,w3,w1,w154],[w74,w5,w3,w1,w154],[w10,w165,w3,w20],[w10,w5,w3,w42,w20],[w10,w5,w47,w1,w76],[w10,w256,w3,w1,w20],[w10,w257,w3,w1,w20],[w10,w163,w3,w1,w20],[w10,w72,w3,w1,w20],[w125,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_17 : LevelN true s16_T 4 s16_d_4_17 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 47 [3816817224552749583,2523153833658463311,17777593620631827123,5699885162092518244,3428073086422054133,13931342650]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_18 : List (List Nat) := [[w165,w47,w3,w1,w20],[w74,w165,w3,w1,w20],[w165,w3,w20,w164],[w262,w3,w1,w20],[w263,w47,w3,w1,w20],[w74,w263,w3,w1,w20],[w264,w3,w42,w1,w20],[w265,w3,w42,w1,w20],[w5,w47,w1,w260,w20],[w13,w5,w47,w57,w20],[w13,w163,w3,w1,w20],[w13,w72,w3,w1,w20],[w13,w5,w126,w3,w20],[w13,w5,w126,w20],[w5,w47,w3,w266,w20],[w49,w5,w47,w3,w20],[w65,w3,w267,w1,w20],[w65,w5,w3,w57,w20],[w58,w65,w5,w3,w20],[w5,w3,w267,w57,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_18 : LevelN true s16_T 4 s16_d_4_18 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 61 [3416879460631169327,13280911566361815882,5564953817419004886,127459904388610368,1953362894191208527,13905724982700149538,837967]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_19 : List (List Nat) := [[w58,w5,w3,w267,w20],[w71,w268,w3,w1,w20],[w71,w5,w3,w57,w20],[w71,w58,w5,w3,w20],[w5,w47,w3,w269,w20],[w5,w270,w47,w3,w20],[w268,w5,w3,w57,w20],[w58,w268,w5,w3,w20],[w60,w5,w47,w1,w20],[w58,w5,w47,w3,w20],[w5,w69,w3,w57,w20],[w58,w5,w3,w57,w20],[w22,w5,w47,w3,w57],[w22,w5,w3,w57,w20],[w5,w47,w126,w57,w20],[w5,w47,w3,w57,w76],[w5,w47,w3,w57,w20],[w5,w237,w47,w1,w20],[w271,w58,w5,w3,w20],[w170,w47,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_19 : LevelN true s16_T 4 s16_d_4_19 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 28 [17354989581856090895,805317169747271872,18036639297321351618,456863634]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_20 : List (List Nat) := [[w171,w47,w3,w1,w20],[w58,w170,w47,w3,w20],[w58,w171,w47,w3,w20],[w58,w22,w5,w47,w3],[w58,w22,w5,w3,w20],[w58,w5,w47,w3,w76],[w172,w5,w47,w3,w1],[w172,w5,w3,w1],[w5,w47,w1,w46,w20],[w5,w47,w26,w1,w20],[w60,w22,w5,w1,w20],[w22,w5,w237,w1,w20],[w272,w5,w126,w1,w20],[w5,w126,w273,w1,w20],[w274,w5,w126,w1,w20],[w275,w5,w126,w1,w20],[w183,w5,w276,w1,w20],[w183,w277,w5,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_20 : LevelN true s16_T 4 s16_d_4_20 := levelStep_fast (nl := 105) (nx := s16_x_3) (decHints s16_P 30 [4399934332759653647,14194462223761158061,12874413819172044575,913819013618465]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := ((((s16_d_4_0 ++ s16_d_4_1) ++ (s16_d_4_2 ++ (s16_d_4_3 ++ s16_d_4_4))) ++ ((s16_d_4_5 ++ s16_d_4_6) ++ (s16_d_4_7 ++ (s16_d_4_8 ++ s16_d_4_9)))) ++ (((s16_d_4_10 ++ s16_d_4_11) ++ (s16_d_4_12 ++ (s16_d_4_13 ++ s16_d_4_14))) ++ ((s16_d_4_15 ++ (s16_d_4_16 ++ s16_d_4_17)) ++ (s16_d_4_18 ++ (s16_d_4_19 ++ s16_d_4_20)))))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_4_0 s16_l_4_1) (LevelN_append s16_l_4_2 (LevelN_append s16_l_4_3 s16_l_4_4))) (LevelN_append (LevelN_append s16_l_4_5 s16_l_4_6) (LevelN_append s16_l_4_7 (LevelN_append s16_l_4_8 s16_l_4_9)))) (LevelN_append (LevelN_append (LevelN_append s16_l_4_10 s16_l_4_11) (LevelN_append s16_l_4_12 (LevelN_append s16_l_4_13 s16_l_4_14))) (LevelN_append (LevelN_append s16_l_4_15 (LevelN_append s16_l_4_16 s16_l_4_17)) (LevelN_append s16_l_4_18 (LevelN_append s16_l_4_19 s16_l_4_20)))))
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 418 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w51,w5,w3,w1,w20],[w2,w3,w16,w1,w20],[w2,w3,w1,w121,w20],[w136,w2,w3,w1,w20],[w2,w5,w12,w3,w1,w20],[w2,w5,w3,w1,w9,w20],[w10,w2,w5,w3,w1,w20],[w13,w2,w5,w3,w1,w20],[w2,w5,w47,w3,w1,w20],[w2,w5,w3,w1,w20,w76],[w74,w2,w5,w3,w1,w20],[w22,w2,w5,w3,w1,w20],[w2,w5,w3,w25,w1,w20],[w2,w5,w3,w1,w20,w164],[w59,w2,w5,w3,w1,w20],[w21,w2,w5,w3,w1,w20],[w38,w3,w16,w1,w20],[w5,w12,w3,w16,w1,w20],[w10,w5,w3,w16,w1,w20],[w5,w47,w3,w16,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 208 [3612838064625856512,4380748092278889216,13838911690533559756,1133517760022388,12321979061242693123,4611803350229777915,7157070867205230752,6920913328471454912,74034574656669186,8146761231022607124,1179967308035988576,13920711136418720828,9867404935240732780,6923790775708770475,6918274432030806864,15213775284949353920,6568152041985433879,347692039232]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w74,w5,w3,w16,w1,w20],[w5,w3,w128,w1,w20],[w5,w3,w16,w25,w1,w20],[w5,w3,w16,w1,w20,w164],[w59,w5,w3,w16,w1,w20],[w21,w5,w3,w16,w1,w20],[w5,w3,w6,w20],[w5,w3,w24,w20],[w5,w3,w30,w1,w20],[w8,w4,w3,w1,w20],[w8,w136,w3,w1,w20],[w8,w5,w12,w3,w1,w20],[w10,w8,w5,w3,w1,w20],[w8,w5,w47,w3,w1,w20],[w74,w8,w5,w3,w1,w20],[w8,w5,w3,w25,w1,w20],[w8,w5,w3,w1,w20,w164],[w59,w8,w5,w3,w1,w20],[w21,w8,w5,w3,w1,w20],[w5,w132,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 246 [4646878007620148996,3994710557835384384,17807026783714092863,4618194385192829825,4684941092821562895,13110614136599184369,2716223494696394792,16151356849910333266,8651269882735980794,16147870734552695683,882046496282817,4539638594805173702,18120474758176780,7548051052872905210,9407309076527844895,4599290176406287903,14263041836464897150,11020326442766906672,3820742514725367648,7206897125630812912,1181707458611433974,5761216832181773057,5360]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w17,w4,w3,w1,w20],[w4,w38,w3,w1,w20],[w4,w5,w12,w3,w1,w20],[w4,w5,w3,w1,w9,w20],[w10,w4,w5,w3,w1,w20],[w13,w4,w5,w3,w1,w20],[w4,w5,w47,w3,w1,w20],[w4,w5,w3,w1,w20,w76],[w74,w4,w5,w3,w1,w20],[w22,w4,w5,w3,w1,w20],[w4,w5,w3,w25,w1,w20],[w4,w5,w3,w1,w20,w164],[w59,w4,w5,w3,w1,w20],[w21,w4,w5,w3,w1,w20],[w5,w3,w31,w1,w20],[w52,w5,w3,w1,w20],[w32,w5,w3,w1,w20],[w136,w11,w3,w1,w20],[w11,w5,w47,w3,w1,w20],[w11,w5,w3,w1,w20,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 213 [17740523713360562016,8845375547723744818,5773671897045662720,4827894263410442307,1157503186755762208,4625468600204936239,18392437287449800621,3807216400049704740,333531440709992964,5783771250837894388,94316125253217219,10588844752122629966,17373250404921247505,14501390147649765,1418905986768374736,2451703934764056625,14992554099230437376,5692835089844277003,341513]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w74,w11,w5,w3,w1,w20],[w22,w11,w5,w3,w1,w20],[w38,w3,w1,w121,w20],[w5,w12,w3,w121,w20],[w5,w209,w3,w1,w20],[w139,w5,w3,w1,w20],[w5,w47,w3,w1,w121,w20],[w5,w3,w1,w121,w20,w76],[w74,w5,w3,w1,w121,w20],[w22,w5,w3,w1,w121,w20],[w59,w5,w3,w121,w20],[w5,w3,w1,w129,w20],[w5,w3,w33,w1,w20],[w5,w218,w3,w1,w20],[w5,w3,w1,w34,w20],[w17,w136,w3,w1,w20],[w17,w5,w47,w3,w1,w20],[w17,w5,w3,w1,w20,w76],[w74,w17,w5,w3,w1,w20],[w17,w22,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 333 [17295989637902345456,17501256441525174480,1282746477699867316,8926401882196476674,18180881834415994914,13039120505733025781,9286159678205604390,519679778991174185,8975411769870668578,8245850293987665476,15632592919855118069,9511961895053622351,17375208077301770482,716678730073075704,4251463172945805151,4265961058848716399,231650861694514491,12175028923766161613,1544531224317855477,2460009087022862416,2450088972397867488,8149704288996913823,1832738699277170400,17345326370095959537,1089310294248820818,1558045322271758079,8000485334607602194,233183803500200968,751865814080462592,9657862752640636966,8577561789264862978,1704926063]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w5,w3,w120,w1,w20],[w0,w5,w3,w1,w20],[w5,w228,w3,w1,w20],[w14,w38,w3,w1,w20],[w10,w14,w5,w3,w20],[w14,w5,w47,w3,w1,w20],[w14,w5,w3,w1,w20,w76],[w74,w14,w5,w3,w1,w20],[w22,w14,w5,w3,w1,w20],[w14,w5,w3,w20,w164],[w5,w3,w35,w1,w20],[w53,w5,w3,w1,w20],[w5,w3,w36,w20],[w37,w5,w3,w20],[w136,w38,w3,w1,w20],[w136,w38,w3,w1],[w38,w5,w12,w3,w1,w20],[w38,w5,w3,w1,w9,w20],[w10,w38,w5,w3,w1,w20],[w13,w38,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 367 [8662730428358074436,1918254654941982579,153178472096440177,11494950802237235055,4612231479013880684,8644367445217189408,9188240475973946783,3473598348194166770,8744622345895279,6580686858504634450,17705258867996963584,8014068534654881575,1239474031291380575,3477658105376149151,3834545646925147979,4950665037239502833,5429076157914172235,4469574154306500223,7143332947231133447,1243875532582159377,6914415266797476870,16164228925740845040,17560574738603251186,4048736614799320362,13366443961317804856,2541708276352414900,1583579270987706418,3446081720731171072,5063812072000909598,5905379310765571590,4471846144769538800,15050750713693934111,1004326559105286660,2293724750437941869,17532572723917676292,81]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w38,w5,w47,w3,w1,w20],[w22,w38,w5,w3,w1,w20],[w38,w5,w3,w25,w1,w20],[w21,w38,w5,w3,w1,w20],[w38,w3,w35,w1,w20],[w53,w38,w3,w1,w20],[w38,w3,w1,w36,w20],[w38,w3,w36,w20],[w37,w38,w3,w1,w20],[w37,w38,w3,w20],[w136,w3,w1,w20],[w38,w12,w3,w1,w20],[w38,w3,w1,w9,w20],[w10,w38,w3,w1,w20],[w13,w38,w3,w1,w20],[w38,w47,w3,w1,w20],[w22,w38,w3,w1,w20],[w38,w3,w25,w1,w20],[w21,w38,w3,w1,w20],[w5,w12,w3,w1,w20,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 418 [10948724609276395616,6924195825952186464,12101928147197779972,16353421283259977007,16209290825820022273,64440178922509809,17731090862233548975,17342255382569943125,5692562778111344725,17446393753236341759,12666358745641525283,4264256838302560812,4539833976694578386,1004909513625956354,2359880654365044622,1000044522030244411,632356626960688,5472800655606464313,5419729439148745712,13240343158862056947,41768678899578036,3490023562257476240,1230013910868769663,16713740953122216947,16069409440319618943,16299128312418139632,148937422665622193,16073666079320179167,15848776501420826881,134897011219688434,134845425426367285,17499847105080182774,10013199412256362491,3535626938236989503,134872701371744735,13828286601186369339,480760484125941279,1439374066542846737,936607010844835759,12623815167467984479,1287749246595772221,3319734643525940017,16078433269680447234,17434266209236357905,17371387690482602504,6008116316292989213]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w5,w3,w1,w9,w20,w242],[w10,w5,w3,w1,w20,w242],[w13,w5,w3,w1,w20,w242],[w5,w239,w3,w1,w20],[w240,w5,w3,w1,w20],[w38,w3,w1,w20],[w5,w3,w245,w1,w20],[w5,w54,w3,w1,w20],[w50,w5,w12,w3,w1,w20],[w50,w5,w3,w1,w9,w20],[w50,w10,w5,w3,w1,w20],[w50,w13,w5,w3,w1,w20],[w5,w3,w122,w1,w20],[w133,w5,w3,w1,w20],[w136,w5,w12,w3,w1,w20],[w136,w5,w3,w1,w9,w20],[w10,w136,w5,w3,w1,w20],[w13,w136,w5,w3,w1,w20],[w136,w5,w47,w3,w1,w20],[w22,w136,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 278 [2887334104816229882,17371232760379858705,4901050751779447069,1287765615773425172,2526805539152797173,8507826436328915250,5622147315295445009,1378718414022766593,17429267158807142430,2157278226729128221,3877913722611511537,17375414037088706033,9377060818148991517,7931366104600026608,7160466190903952496,3996418962377013060,17370770795427866408,7367907695534555361,2440779885580799519,17555627230439284215,10931366626652893725,16078492952575308319,15140523818650700833,2440918141283614786,3755821367128366581,5905151789472096735,4629767444764754948,18350707385954591,131442362536707076]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w136,w5,w3,w25,w1,w20],[w21,w136,w5,w3,w1,w20],[w136,w3,w122,w1,w20],[w136,w133,w3,w1,w20],[w136,w3,w1,w251,w20],[w136,w255,w3,w1,w20],[w136,w12,w3,w1,w20],[w136,w3,w1,w9,w20],[w10,w136,w3,w1,w20],[w13,w136,w3,w1,w20],[w136,w47,w3,w1,w20],[w22,w136,w3,w1,w20],[w136,w3,w25,w1,w20],[w21,w136,w3,w1,w20],[w70,w5,w3,w1,w20],[w5,w12,w3,w9,w20],[w5,w12,w47,w3,w1,w20],[w5,w12,w47,w1,w20],[w5,w12,w3,w1,w20,w76],[w74,w5,w12,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 407 [12999801930318339,1798173145935397891,17524033109131401462,16096742432093192989,12191771579752879921,4724100162624565727,5041334694833439119,14059667051092027716,8012431378622525919,16114558523765633503,4774343001564377153,5287245689220505076,4746675542916557129,17984634591156175941,17850461893218825245,17960882055614731041,17856656864909564236,5062573386805228317,12199391787172880202,11610070791150545305,1230022117341601268,4836288008314756602,14963530955258409439,2158721617107734424,2157533844249811301,14959046046968307573,327717187655225240,1229799233569501663,2160238111641378297,17712401559836293573,10453990206199632300,3593700007921187242,16246168099113521919,3755421886645914865,1593694146312397561,10511842558179135385,7052534082733083604,17434268969801453843,3823873035062057596,16117250291466973969,6205394929571459105,2652576164483632179,14930324655060153730,15920542524702318462,17418884895467294517,1228949577157431271,13285367261396070833,15428765395741110713,16138119253801722335,7052376783103266929,5]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w22,w5,w12,w3,w1,w20],[w22,w5,w12,w1,w20],[w21,w5,w12,w3,w20],[w5,w47,w3,w1,w9,w20],[w74,w5,w3,w1,w9,w20],[w59,w5,w3,w9,w20],[w5,w3,w1,w39,w20],[w5,w3,w1,w154,w20],[w10,w13,w5,w3,w20],[w10,w5,w47,w3,w1,w20],[w10,w5,w3,w1,w20,w76],[w74,w10,w5,w3,w1,w20],[w10,w22,w5,w3,w1,w20],[w10,w5,w3,w25,w20],[w165,w3,w1,w20],[w263,w3,w1,w20],[w5,w3,w42,w1,w20],[w13,w5,w47,w3,w1,w20],[w13,w5,w47,w1,w20],[w74,w13,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 296 [8205424343961924063,13789770846143936946,2159952210636568569,2820504471471881015,18226369129131602741,13749303973614154207,17450172151749533553,5960920784630941469,3687088807765242335,13815906414935157547,9664161033788464636,3104477778810508629,2158354528627010338,5899682655222488848,8205303517404274161,16106330362195942907,8205377654370809441,18284587128050582973,9419030067049206412,17330378131478901215,17444713563919685661,8205303586874140701,16106335891867704828,8777493639316183665,9358307832726053416,17570545424483632708,2159536941643028509,9815738185551479672,4050891236504509939,14419949880120303368,9373423839848963574,4051006604693107167,9358295436314741555,17357355766352649721,12465892373774981149,795860717632651743,12723196679045870047,47320740665428785]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w13,w22,w5,w1,w20],[w13,w5,w3,w20,w164],[w65,w5,w47,w3,w1,w20],[w5,w47,w3,w267,w1,w20],[w71,w5,w47,w3,w1,w20],[w268,w5,w47,w3,w1,w20],[w5,w69,w47,w3,w1,w20],[w5,w47,w3,w1,w57,w20],[w5,w47,w3,w57,w20],[w5,w3,w57,w20],[w271,w5,w47,w3,w1,w20],[w58,w5,w47,w3,w1,w20],[w58,w5,w47,w3,w20],[w58,w5,w3,w20],[w22,w5,w47,w3,w1,w20],[w22,w5,w47,w3,w1],[w22,w5,w3,w1,w20],[w5,w47,w3,w1,w76],[w5,w47,w3,w25,w1,w20],[w21,w5,w47,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 268 [2842078796338827541,9273118130705643378,13261705770601815540,12795253473906466288,429023987031940592,10511343570201579999,10511253224903794437,17314530631666757701,17350432005742897437,4913402033502019388,2351406741506920927,4187782294711411167,11969990810528259571,2159073458789450207,135100421014413193,4103499626066550265,8799460422049209848,16080994766665187807,2693993975235335585,16080994861153955666,10328199071950303281,3615024263594160820,16081072098272518623,12767038501205965729,16076473781009485617,13062958518890266273,2159917885296603568,5899627679516319689,17415946472858366140,9813539159561415453,1093674368731986051,13547354873333277685,2953606949165199536,8500085876311657227,1161385209563323889,8673663630641848094,11173737654587032640,9952376702137078135,5412747563377013215,2680150925585620471,2427899654807876435,17882283251374879528,508]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w256,w3,w1,w20],[w257,w3,w1,w20],[w5,w3,w178,w20],[w179,w5,w3,w20],[w163,w3,w1,w20],[w72,w3,w1,w20],[w5,w47,w3,w1,w20],[w74,w22,w5,w3,w1],[w22,w5,w278,w3,w1,w20],[w22,w279,w5,w3,w1,w20],[w22,w5,w3,w1,w43,w20],[w22,w5,w44,w3,w1,w20],[w22,w5,w3,w25,w1,w20],[w21,w22,w5,w3,w1,w20],[w5,w3,w1,w46,w20],[w60,w5,w3,w1,w20],[w280,w3,w1,w20],[w281,w3,w1,w20],[w5,w126,w3,w1,w20],[w5,w126,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 284 [8107006529554553568,17306794909113927137,1107347950729156125,4072166741683918706,4403980734896089057,5063812099601870711,17758221053855916289,2080766517261051933,17546551325908562399,17518461608028866845,1953180715490366024,1662132491666944273,13200744316914519921,17533398692868338201,17812443080500836300,6716870297947114269,9250920305486201863,1303817772235699059,3676133706674416498,16136947492625453601,17411443044898435345,5035360984766642973,1811168527820932678,17307158499452534878,16079298940760487220,10511160897523757457,17992407444014358353,2723303366533819165,16092014938765653285,8262289]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w183,w5,w3,w1,w20],[w183,w5,w1,w20],[w282,w3,w1,w20],[w75,w3,w1,w20],[w5,w3,w283,w1,w20],[w5,w61,w3,w1,w20],[w5,w3,w26,w1,w20],[w5,w237,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 418) (nx := s16_x_4) (decHints s16_P 157 [8561871972060955712,16100897885751690487,2167676585755246001,1397299390235890213,3588812417970413072,1383134226653516578,9687031967623881265,16249974994998604257,4643244285078134577,2460687171923699520,1247839554688197927,2158354522428346755,1239353229496672049,2447374003597864]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ (s16_d_5_3 ++ (s16_d_5_4 ++ s16_d_5_5))) ++ ((s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8)) ++ (s16_d_5_9 ++ (s16_d_5_10 ++ s16_d_5_11))))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append s16_l_5_3 (LevelN_append s16_l_5_4 s16_l_5_5))) (LevelN_append (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8)) (LevelN_append s16_l_5_9 (LevelN_append s16_l_5_10 s16_l_5_11))))
def s16_x_5 := toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5 : 228 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w2,w5,w3,w1,w20],[w5,w3,w16,w1,w20],[w8,w5,w3,w1,w20],[w4,w5,w3,w1,w20],[w11,w5,w3,w1,w20],[w5,w3,w1,w121,w20],[w17,w5,w3,w1,w20],[w14,w5,w3,w1,w20],[w38,w5,w3,w1,w20],[w38,w3,w1,w20],[w5,w3,w1,w20,w242],[w50,w5,w3,w1,w20],[w136,w5,w3,w1,w20],[w136,w3,w1,w20],[w5,w12,w3,w1,w20],[w5,w3,w1,w9,w20],[w10,w5,w3,w1,w20],[w13,w5,w3,w1,w20],[w5,w47,w3,w1,w20],[w5,w3,w1,w20,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 911 [1153062243437404896,16153354191979982848,16052181255911099573,15780614128585916094,291893966182573056,1112889580934135908,1450429990819890801,3316290703587107862,616854474185842182,16171650029210042624,10193853073766441974,28786379441292999,7007994956304705088,17321977557301593631,9364988464574825587,18113341336598935839,16172702512640106387,1689403642659315,10119031176799649793,4413494622850856275,4613093822877664565,14264417366932743750,11022105315141637410,2666142808533037103,7067856744011214677,432350993082217440,522186664953512192,10445292660014843198,3919298419473184303,7133704349795495782,7205830051004551958,17678939986991187200,3985515200005862196,2866693194093301,13655442406816747103,2761973427078656,17428948193311198783,1131241676132323248,14776806236998459645,31429475286697200,8052712178684887263,5115402217921169649,289759874017824529,17393201927847937028,16246438372714782486,9430987379878996466,10876193679716930273,9223460001158131712,17364595551068094720,17754396953599153055,5526445085573932121,5976387258084114182,17365899683684089956,1268318133911199686,7755034314787978607,12753243538005651311,17302574615079877647,17371649540919295961,6853700603968226260,17964721871363731962,6127143374533205960,8867016002261714997,17343355534469097973,6005611125540290391,383410158413074255,17757454712260854370,16511860847702089654,2690099817342170497,5914653592612069205,5932692429758162178,2259731540964872725,17541435831708963417,6135398163483135769,5040477583007765087,15201487140083077621,9477884058797115491,3895463993551622936,17554880703925121877,2256971183423332233,12633531502109864434,12638456110583339059,2269000901732654853,16209668442736808442,16073648884314870895,12634274238131308496,17311761069818621784,9152986456303746835,4544443731589145081,8641504921931158512,16236873238619736127,17393184409985609988,16264734087698546650,16248439836550177779,1174909350226]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w74,w5,w3,w1,w20],[w22,w5,w3,w1,w20],[w5,w3,w25,w1,w20],[w5,w3,w1,w20,w164],[w59,w5,w3,w1,w20],[w21,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 293 [2283045605921394945,15064964139905518577,17451415550840082686,6883741581822021490,17326158226602934771,9732578050728975885,1436718120509592511,15766327775238992063,18261834706357023994,5906266365492088631,6625107249026297919,266265174123921169,17941266921615984744,4543560841818959633,9165141168814783480,1247872378430288156,5934125261644617041,1231944574836485970,12633250438089479696,9164291699818573331,1165892709922012957,17370675065135267681,1231753996986867469,5994101661412314380,7933149112037532035,14696743142072582677,1118389215929693522,18218505624911672784,2518908386693550422,5841544113771294549,1]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (s16_d_6_0 ++ s16_d_6_1)
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append s16_l_6_0 s16_l_6_1)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 26 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 26) (nx := s16_x_6) (decHints s16_P 26 [15915101219676019595,1084520868726303820,15136335503157219536,1565339891]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 6871349540874350592
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,8,[0,2,3,4],false) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,8,[0,2,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[12,13,16,17,19,20,22,24,26,28],[1,3,4,5,8,18,21,29])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4096,8192,65536,131072,524288,1048576,4194304,16777216,67108864,268435456]
def s17_QM : List Nat := [2,8,16,32,256,262144,2097152,536870912]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_8 : List (List Nat) := [[w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [135136]) s17_cfg (LevelN_nil true s17_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 6221254864074593878
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,4,16]
def s18_QM : List Nat := [1,8,32]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 3 3 8 73 511 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,1,2,5]]
def s18_d_1 : List (List Nat) := [[w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 1 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w5,w3,w9],[w5,w9],[w10,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 1) (nx := s18_x_1) (decHints s18_P 1 [0]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 3 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 3) (nx := s18_x_2) (decHints s18_P 5 [274960]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 3761688987579986996
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [4,16,32]
def s19_QM : List Nat := [1,2,8,64,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3]]
def s19_d_1 : List (List Nat) := [[w3,w284],[w218,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 2 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w2,w3,w1],[w4,w3,w1],[w3,w1,w121],[w17,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 2) (nx := s19_x_1) (decHints s19_P 2 [16]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 4 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 4) (nx := s19_x_2) (decHints s19_P 4 [12816]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 2166264475337891344
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,4,[2,0,1],false) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,4,[2,0,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,9,10,12],[0,1,2,5,6,8,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,512,1024,4096]
def s20_QM : List Nat := [1,2,4,32,64,256,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 4 8 256 16843009 4294967295 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1248]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 8520940514218899008
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s14_B s14_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(17361641481138401520,3,[0,1,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(2,[(3,0,2)]),(3,[(1,1,2)]),(2,[(3,1,2)]),(2,[(0,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[6,9,10,12,13,14],[0,1,2,4,5,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,512,1024,4096,8192,16384]
def s21_QM : List Nat := [1,2,4,16,32,128,256,2048,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 11 11 511 6 9 512 35253226045953 18014398509481983 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,1,3,11,12,15,16,21,13,14,20,6,5,18,19],[23,45,17,22,9,4,7,24,25,28,29,31,32,33,36,10],[47,8,26,27,30,34,35,37,38,39,40,41,42,43,44,46],[48,49,50]]
def s21_d_2 : List (List Nat) := [[w123,w4,w121],[w212,w4,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 2 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w139,w4,w1,w20],[w4,w209,w121,w20],[w139,w4,w121,w20],[w4,w47,w121,w20],[w22,w4,w121,w20],[w22,w4,w136,w1],[w123,w5,w3,w1],[w123,w5,w3,w121],[w212,w5,w3,w20],[w278,w3,w121,w20],[w22,w14,w136,w3],[w5,w3,w230,w20],[w22,w5,w3,w57],[w285,w5,w3,w20],[w286,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 2) (nx := s21_x_2) (decHints s21_P 4 [21588]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 15 = s21_d_3.length := rfl
def s21_d_4_0 : List (List Nat) := [[w4,w3,w16,w1,w20],[w5,w47,w16,w1,w20],[w22,w5,w16,w1,w20],[w5,w3,w128,w1,w20],[w287,w5,w3,w1,w20],[w268,w5,w3,w1,w20],[w5,w132,w3,w1,w20],[w4,w3,w1,w121,w20],[w4,w3,w121,w20],[w4,w136,w3,w1,w20],[w4,w5,w47,w1,w20],[w22,w4,w5,w1,w20],[w5,w209,w3,w1,w20],[w139,w5,w3,w1,w20],[w5,w3,w1,w129,w20],[w5,w209,w3,w121,w20],[w139,w5,w3,w121,w20],[w5,w47,w3,w121,w20],[w22,w5,w3,w121,w20],[w5,w3,w129,w121,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 15) (nx := s21_x_3) (decHints s21_P 52 [10741366865715601408,83231962557346666,10381425148271135412,2935074016042]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_1 : List (List Nat) := [[w14,w136,w3,w20],[w14,w5,w47,w3,w20],[w22,w14,w5,w3,w20],[w5,w3,w122,w1,w20],[w133,w5,w3,w1,w20],[w22,w136,w5,w3,w1],[w288,w5,w3,w1,w20],[w5,w3,w1,w39,w20],[w5,w289,w3,w1,w20],[w5,w3,w1,w154,w20],[w5,w3,w267,w1,w20],[w5,w47,w3,w57,w20],[w5,w3,w57,w20],[w58,w5,w47,w3,w20],[w22,w5,w47,w3,w1],[w5,w278,w3,w1,w20],[w21,w22,w5,w3,w1],[w5,w290,w3,w1,w20],[w5,w3,w26,w1,w20],[w5,w237,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 15) (nx := s21_x_3) (decHints s21_P 45 [9334697245765906971,12759263039487738387,818250348977376037,85278599601]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4 : List (List Nat) := (s21_d_4_0 ++ s21_d_4_1)
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append s21_l_4_0 s21_l_4_1)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 40 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w5,w3,w16,w1,w20],[w4,w5,w3,w1,w20],[w5,w3,w1,w121,w20],[w5,w3,w121,w20],[w14,w5,w3,w20],[w136,w5,w3,w1,w20],[w5,w3,w1,w9,w20],[w10,w5,w3,w1,w20],[w5,w47,w3,w1,w20],[w22,w5,w3,w1,w20],[w21,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 40) (nx := s21_x_4) (decHints s21_P 236 [11610870628759912448,8877563681588659763,13261693547917082688,12763782990213954312,2539381555555250725,13990363935535313632,156264584107441848,1953185703106306305,5103642709787436,14051283668631027888,2458422314237296931,2387207070461148609,58583152608869427,2509099910676002903,7724575805567340861,13346049305667986640,16387362760149880760,1404321342234101185,302459165676049]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 11 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 11) (nx := s21_x_5) (decHints s21_P 26 [12785772535452028992,36364196170634167]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 6292187640553953106
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,16,64,256,512,1024]
def s22_QM : List Nat := [1,4,8,32,2048,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 6 6 64 1090785345 68719476735 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 6879353401410871160
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[2,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[3,5,6,9,10,12],[1,2,7,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,32,64,512,1024,4096]
def s23_QM : List Nat := [2,4,128,8192]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 15 6 4 16 1118481 16777215 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,3,1]]
def s23_d_5 : List (List Nat) := [[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 14 [2305900047957504480,30]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 6338906636953342464
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,8,12),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297641735351828480,4,[3,1,2],false) := mkSlice (w := 17) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (1085102592571150095,7,[1,0,4,3],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (14757170082422194176,4,[0,3,2],false) := mkSlice (w := 18) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (14757395258967641292,7,[0,3,2,4],false) := mkSlice (w := 2) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (3689348814741910323,8,[0,2,4,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_15 : SliceProp true s24_R s24_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_16 : SliceProp true s24_R s24_T (18446462603027742720,6,[0,1,3,2],false) := mkSlice (w := 16) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_17 : SliceProp true s24_R s24_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_18 : SliceProp true s24_R s24_T (1080880403494997760,3,[1,0,4],false) := mkSlice (w := 8) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_19 : SliceProp true s24_R s24_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_20 : SliceProp true s24_R s24_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(3674993371882992384,4,[0,2,4],false),(12297641735351828480,4,[3,1,2],false),(280375465148160,4,[1,0,2],false),(1085102592571150095,7,[1,0,4,3],false),(56294136361779,4,[0,2,3],false),(12297829382473034410,5,[1,2,3,4],false),(723401728380766730,4,[1,4,3],false),(14757170082422194176,4,[0,3,2],false),(4919131752989213764,4,[2,3,4],false),(13889313184910721216,3,[0,3,4],false),(1085086035472220160,4,[0,1,3],false),(14757395258967641292,7,[0,3,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(3689348814741910323,8,[0,2,4,3],false),(2459565876494606882,4,[2,4,3],false),(1229782938247303441,4,[2,3,4],false),(18446462603027742720,6,[0,1,3,2],false),(3689292520605548544,4,[0,2,3],false),(1080880403494997760,3,[1,0,4],false),(3472328296227680304,3,[0,3,4],false),(868082074056920076,4,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_20
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(1,1,2)]),(2,[(0,0,1),(1,3,2)]),(3,[]),(4,[(0,0,2)]),(4,[]),(5,[(1,0,1)]),(6,[]),(7,[(3,1,2)]),(8,[]),(3,[(0,0,1),(0,1,3)]),(9,[]),(10,[(0,0,1)]),(6,[(2,1,2)]),(6,[(1,1,2)]),(7,[]),(11,[]),(0,[]),(7,[(1,1,2)]),(1,[(2,1,2)]),(12,[(0,0,1),(1,4,2)]),(13,[(0,0,3),(0,2,3)]),(11,[(1,0,2),(3,0,1)]),(3,[(3,0,1),(0,4,3)]),(11,[(1,0,2)]),(3,[(3,0,3),(3,4,1)]),(14,[(1,1,2)]),(13,[]),(6,[(1,1,2),(0,3,0)]),(2,[(1,0,2)]),(3,[(0,1,3)]),(4,[(3,0,2)]),(1,[]),(15,[]),(16,[(1,1,3),(0,4,0)]),(0,[(3,0,2)]),(13,[(0,0,3),(1,0,1)]),(16,[(1,1,3),(1,2,3)]),(2,[]),(17,[(0,0,2)]),(2,[(3,0,1)]),(11,[(0,1,3),(1,4,0)]),(11,[(3,0,1),(0,4,3)]),(11,[(3,0,1),(3,0,3)]),(11,[(3,1,3),(3,0,3)]),(10,[]),(11,[(0,1,2),(1,4,0)]),(11,[(3,0,1),(0,4,2)]),(11,[(3,0,3),(3,0,2)]),(18,[]),(19,[]),(4,[(3,1,2)]),(20,[]),(13,[(1,0,1)]),(3,[(3,0,1),(0,2,3)]),(11,[(1,0,2),(0,1,3)]),(20,[(0,1,2)]),(11,[(3,1,3)]),(3,[(3,0,1),(1,2,3)]),(14,[]),(11,[(0,1,3)]),(3,[(2,2,3),(3,0,1)]),(11,[(1,0,2),(3,1,3)]),(20,[(3,1,2)]),(14,[(2,1,2)]),(13,[(1,0,1),(0,4,3)]),(13,[(1,0,1),(0,1,3)]),(13,[(1,0,1),(2,1,3)]),(13,[(1,0,1),(2,4,3)]),(13,[(0,0,3),(3,0,3)]),(13,[(0,0,3),(1,0,2)]),(10,[(2,0,1)]),(11,[(3,0,3),(1,4,1)]),(11,[(3,0,3),(3,4,1)]),(13,[(2,2,3),(1,0,2)]),(3,[(0,0,1)]),(11,[(1,1,2),(0,4,3)]),(11,[(2,1,2),(3,4,3)]),(3,[(0,1,2),(3,0,1)]),(3,[(0,0,1),(0,2,3)]),(11,[(0,1,3),(1,4,2)]),(11,[(0,1,3),(3,1,3)]),(3,[(0,1,3),(3,4,2)]),(3,[(2,1,3)]),(3,[(0,1,3),(1,4,2)]),(13,[(3,0,3)]),(11,[(3,0,2)]),(16,[(1,1,3)]),(3,[(0,1,3),(0,2,3)]),(3,[(2,2,3),(0,1,3)]),(3,[(0,2,3),(3,4,1)]),(3,[(2,2,3),(3,4,1)]),(3,[(0,0,1),(2,2,3)]),(0,[(1,0,2)]),(11,[(1,0,1)]),(3,[(2,1,3),(3,4,2)]),(3,[(2,1,3),(0,2,3)]),(11,[(3,0,1)]),(13,[(3,0,3),(0,0,1)]),(3,[(2,1,2),(3,4,3)]),(3,[(0,1,2),(0,4,3)]),(13,[(1,0,2),(0,0,1)]),(11,[(3,0,3)]),(16,[]),(13,[(0,0,1),(1,1,3)]),(13,[(0,0,1),(3,1,3)]),(13,[(0,0,1),(3,4,3)]),(13,[(0,0,1),(1,1,2)]),(13,[(0,0,1),(3,1,2)]),(13,[(0,2,3),(0,0,1)]),(13,[(2,2,3),(0,0,1)]),(3,[(0,2,3)]),(3,[(3,0,1)]),(13,[(1,0,3)]),(11,[(1,0,3)]),(13,[(3,0,2)]),(13,[(1,0,2)]),(11,[(1,1,2)]),(11,[(2,1,2)]),(11,[(3,2,3)]),(3,[(0,1,2)]),(3,[(2,2,3)]),(13,[(0,2,3),(2,0,1)]),(13,[(1,2,3),(2,0,1)]),(13,[(3,2,3),(2,0,1)]),(13,[(3,2,3)]),(13,[(2,2,3),(2,0,1)]),(13,[(0,0,3),(1,4,1)]),(13,[(0,0,3),(3,4,2)]),(13,[(0,0,3),(1,4,2)]),(13,[(3,0,2),(0,0,3)]),(13,[(3,1,3),(0,0,3)]),(13,[(0,0,3),(1,1,2)]),(13,[(3,1,2),(0,0,3)]),(13,[(3,2,3),(0,0,3)]),(13,[(2,0,3),(1,4,1)]),(13,[(3,0,3),(0,0,2)]),(13,[(3,1,3),(3,0,3)]),(13,[(3,1,2),(3,0,3)]),(13,[(3,0,3),(0,2,3)]),(13,[(0,0,2),(3,4,3)]),(3,[(2,1,2)]),(13,[(3,1,3),(0,0,2)]),(13,[(1,0,2),(0,4,3)]),(13,[(2,0,2),(1,4,1)]),(13,[(2,0,2),(3,4,3)]),(13,[(2,0,2),(1,1,3)]),(13,[(2,0,2),(3,1,3)]),(13,[(3,0,2),(3,4,3)]),(13,[(3,0,2),(1,2,3)]),(13,[(0,0,1)]),(13,[(1,1,3),(0,4,0)]),(13,[(1,1,3),(2,4,0)]),(11,[(2,1,2),(1,4,0)]),(13,[(3,1,3),(3,1,2)]),(13,[(3,1,3),(0,2,3)]),(13,[(3,2,3),(3,1,3)]),(13,[(2,2,3),(1,1,2)]),(13,[(1,1,2),(0,4,3)]),(13,[(3,1,2),(1,4,0)]),(13,[(3,1,2),(3,4,0)]),(13,[(3,1,2),(3,4,3)]),(13,[(3,1,2),(1,2,3)]),(13,[(0,2,3),(1,4,1)]),(13,[(1,2,3),(0,4,0)]),(13,[(1,2,3),(2,4,0)]),(13,[(1,2,3),(2,4,1)]),(13,[(3,2,3),(1,4,1)]),(13,[(2,2,3),(1,4,0)]),(13,[(2,2,3),(3,4,0)]),(13,[(2,2,3),(1,4,1)]),(13,[(2,0,1)]),(13,[(2,0,3)]),(13,[(0,0,3)]),(13,[(0,0,2)]),(13,[(2,0,2)]),(13,[(1,1,3)]),(13,[(3,1,3)]),(13,[(1,1,2)]),(13,[(3,1,2)]),(13,[(0,2,3)]),(13,[(2,2,3)]),(13,[(1,2,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[9,12,14,19,20,21,22,23,24,25,26,28,30],[0,1,3,4,5,6,7,8,10,11,13,15,16,17,18,27,29,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [512,4096,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,1073741824]
def s24_QM : List Nat := [1,2,8,16,32,64,128,256,1024,2048,8192,32768,65536,131072,262144,134217728,536870912,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 183 183 262143 13 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,68719738881]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[9,7,5,1,17,6,11,3,32,16,38,15,29,87,27,13],[45,30,12,49,103,83,23,4,24,85,36,8,21,79,59,111],[92,82,14,33,121,84,34,10,40,62,55,53,57,65,68,141],[60,99,112,50,120,94,71,105,118,52,75,195,22,191,198,61],[183,184,192,236,80,97,114,201,202,225,66,67,102,0,185,194],[199,19,223,227,248,250,257,278,54,90,188,190,196,197,200,20],[224,226,237,261,58,107,186,189,204,216,218,222,230,235,262,268],[271,73,101,187,193,205,206,207,214,217,228,232,252,255,256,258],[273,275,276,279,280,281,282,309,318,367,117,128,26,203,211,213],[219,220,37,229,39,240,243,244,245,246,254,259,260,265,267,274],[89,297,310,317,319,320,325,330,349,357,359,209,210,212,231,234],[239,249,251,253,263,264,266,270,272,277,283,285,74,88,91,315],[316,323,328,332,340,345,347,348,351,356,362,380,405,208,215,233],[238,242,247,269,284,286,287,81,93,291,295,300,303,307,308,312],[313,314,322,326,329,335,339,346,352,360,363,364,419,113,115,116],[119,125,18,221,241,44,288,64,290,292,296,298,299,301,311,324],[333,336,337,338,342,355,358,365,368,369,371]]
def s24_d_3 : List (List Nat) := [[w291,w292,w121,w84],[w293,w292,w121,w9],[w292,w284,w129,w84],[w294,w292,w121,w84],[w295,w292,w9,w84],[w296,w36,w20,w84],[w297,w136,w298,w284],[w299,w284,w20,w300],[w298,w38,w284,w301],[w7,w38,w302,w303],[w38,w304,w284,w301],[w305,w292,w284,w306],[w292,w284,w307,w84],[w305,w292,w308,w1],[w305,w7,w20,w309],[w305,w7,w20,w310],[w311,w7,w20,w84],[w312,w292,w5,w84],[w313,w314,w284,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 3 [8604561951]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 19 = s24_d_3.length := rfl
def s24_d_4_0 : List (List Nat) := [[w315,w5,w1,w6,w20],[w305,w316,w5,w20,w302],[w295,w38,w9,w20,w84],[w292,w129,w121,w9,w84],[w291,w7,w121,w20,w84],[w293,w7,w121,w9,w20],[w293,w38,w121,w9,w20],[w293,w5,w284,w129,w20],[w293,w317,w121,w9,w20],[w294,w7,w121,w20,w84],[w318,w292,w121,w9,w84],[w295,w7,w9,w20,w84],[w17,w38,w3,w302,w303],[w7,w319,w36,w20,w84],[w320,w7,w36,w20,w84],[w7,w36,w95,w20,w84],[w7,w36,w20,w84,w303],[w96,w7,w36,w20,w84],[w305,w7,w36,w20,w84],[w5,w36,w321,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 19) (nx := s24_x_3) (decHints s24_P 23 [6986507384057296143,18099882193362566323,119636834173315]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := [[w136,w298,w284,w20],[w298,w1,w284,w20,w300],[w298,w284,w20,w300],[w322,w38,w284,w20,w300],[w323,w38,w1,w20,w84],[w324,w38,w284,w20,w84],[w38,w284,w95,w20,w300],[w38,w284,w307,w20,w84],[w21,w38,w284,w20,w300],[w323,w38,w1,w20,w300],[w324,w38,w284,w20,w300],[w38,w284,w307,w20,w300],[w21,w5,w284,w20,w300],[w38,w325,w284,w20,w84],[w298,w38,w284,w20,w326],[w298,w2,w38,w1,w301],[w298,w38,w325,w284,w20],[w21,w298,w38,w284,w20],[w21,w298,w5,w284,w20],[w7,w38,w20,w302,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 19) (nx := s24_x_3) (decHints s24_P 44 [17438183167318163679,4372998743671950274,12912043689832577915,1090135075237083063,7763070608562]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_2 : List (List Nat) := [[w7,w38,w1,w95,w303],[w296,w38,w1,w20,w84],[w327,w7,w1,w20,w84],[w328,w7,w38,w20,w84],[w38,w5,w9,w302,w303],[w38,w5,w1,w321,w95],[w96,w21,w38,w284,w84],[w329,w38,w284,w20,w84],[w38,w284,w301,w20,w84],[w38,w1,w284,w301,w84],[w38,w284,w301,w84],[w38,w330,w284,w20,w84],[w38,w284,w20,w302,w84],[w2,w38,w25,w302,w84],[w328,w331,w38,w20,w84],[w144,w5,w332,w20,w84],[w144,w5,w20,w302,w84],[w136,w7,w20,w302,w84],[w21,w136,w284,w95,w84],[w136,w284,w20,w302,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_2 : LevelN true s24_T 4 s24_d_4_2 := levelStep_fast (nl := 19) (nx := s24_x_3) (decHints s24_P 41 [17537921018645385011,6134451567921410928,14662350340355989747,980030841823024]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_3 : List (List Nat) := [[w305,w7,w1,w333,w306],[w7,w1,w307,w333,w84],[w7,w1,w20,w334,w306],[w7,w335,w1,w20,w306],[w292,w284,w20,w84,w306],[w305,w292,w7,w1,w306],[w292,w7,w1,w307,w84],[w305,w7,w1,w336,w20],[w305,w7,w284,w20,w306],[w305,w7,w1,w307,w20],[w7,w284,w307,w20,w84],[w7,w307,w20,w310,w84],[w7,w20,w310,w84],[w305,w5,w9,w20,w309],[w305,w5,w9,w20,w310],[w5,w284,w337,w164,w84],[w21,w5,w284,w337,w84],[w5,w284,w20,w338,w84],[w339,w5,w284,w20,w84],[w340,w5,w341,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_3 : LevelN true s24_T 4 s24_d_4_3 := levelStep_fast (nl := 19) (nx := s24_x_3) (decHints s24_P 34 [17515330314794442496,17514270535626978048,5906043411587335680,5765468590745549585,5]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_4 : List (List Nat) := [[w7,w1,w129,w333,w84],[w7,w5,w20,w342,w84],[w7,w5,w343,w20,w84],[w292,w5,w1,w344,w84],[w305,w292,w345,w5,w1],[w292,w7,w1,w129,w84],[w292,w5,w284,w95,w84],[w305,w292,w5,w284,w84],[w7,w5,w20,w346,w84],[w347,w7,w5,w20,w84],[w5,w284,w20,w348,w84],[w7,w5,w20,w349,w84],[w7,w20,w350,w302,w84],[w101,w7,w20,w302,w84],[w101,w351,w7,w20,w84],[w305,w7,w5,w20,w302],[w352,w7,w5,w20,w84],[w7,w5,w20,w302,w303],[w315,w7,w5,w1,w20],[w353,w5,w284,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_4 : LevelN true s24_T 4 s24_d_4_4 := levelStep_fast (nl := 19) (nx := s24_x_3) (decHints s24_P 12 [17524666148539539302,21360]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_5 : List (List Nat) := [[w305,w7,w354,w20,w84],[w5,w355,w20,w302,w84],[w5,w356,w9,w20,w302],[w357,w5,w20,w302,w84],[w5,w321,w20,w302],[w313,w284,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_5 : LevelN true s24_T 4 s24_d_4_5 := levelStep_fast (nl := 19) (nx := s24_x_3) (decHints s24_P 12 [12826497758717498675,13315644]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := ((s24_d_4_0 ++ (s24_d_4_1 ++ s24_d_4_2)) ++ (s24_d_4_3 ++ (s24_d_4_4 ++ s24_d_4_5)))
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append (LevelN_append s24_l_4_0 (LevelN_append s24_l_4_1 s24_l_4_2)) (LevelN_append s24_l_4_3 (LevelN_append s24_l_4_4 s24_l_4_5)))
def s24_x_4 := toC16 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4 : 106 = s24_d_4.length := by decide +kernel
def s24_d_5_0 : List (List Nat) := [[w17,w5,w6,w95,w20,w84],[w305,w17,w5,w6,w20,w84],[w5,w1,w6,w20,w300],[w298,w5,w1,w6,w20,w84],[w298,w5,w1,w6,w20],[w5,w1,w6,w20,w358,w84],[w5,w1,w6,w20,w359,w84],[w5,w1,w6,w337,w20,w84],[w305,w5,w1,w6,w95,w20],[w5,w1,w6,w95,w20,w303],[w360,w1,w6,w20,w84],[w328,w5,w6,w20,w84],[w96,w305,w5,w1,w6,w20],[w293,w8,w5,w1,w129,w20],[w293,w8,w5,w1,w20],[w8,w5,w1,w20,w164,w300],[w21,w8,w5,w1,w20,w300],[w8,w298,w5,w1,w325,w20],[w21,w8,w298,w5,w1,w20],[w8,w361,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 39 [16144854341381799425,1109176968458604435,1324569177301557,1114113]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := [[w305,w8,w5,w1,w336,w20],[w305,w8,w5,w1,w307,w20],[w21,w8,w5,w1,w359,w84],[w8,w5,w1,w337,w164,w84],[w21,w8,w5,w1,w337,w84],[w8,w5,w1,w20,w338,w84],[w362,w8,w5,w1,w20,w363],[w339,w8,w5,w1,w20,w84],[w21,w5,w364,w1,w20,w84],[w21,w5,w365,w1,w20,w84],[w21,w8,w360,w1,w20,w84],[w305,w8,w366,w1,w20],[w305,w8,w5,w1,w367,w20],[w305,w8,w5,w1,w301,w20],[w305,w8,w5,w1,w20,w302],[w8,w5,w1,w20,w302,w303],[w315,w8,w5,w1,w20],[w368,w328,w5,w20,w84],[w298,w369,w5,w3,w1,w20],[w370,w298,w3,w1,w121,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 25 [6985943162454999811,17745930803930605503,97]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := [[w318,w38,w121,w9,w20,w84],[w38,w121,w9,w95,w20,w84],[w305,w38,w121,w9,w20,w84],[w318,w139,w38,w1,w20,w84],[w295,w38,w3,w1,w20,w84],[w144,w121,w20,w84],[w7,w129,w121,w9,w20,w84],[w318,w5,w129,w9,w20,w84],[w293,w5,w129,w121,w9,w20],[w293,w5,w121,w9,w20],[w318,w7,w121,w9,w20,w84],[w295,w5,w9,w95,w20,w84],[w295,w5,w9,w20,w84],[w305,w5,w121,w9,w95,w20],[w305,w317,w121,w9,w20,w84],[w293,w139,w5,w1,w129,w20],[w293,w139,w5,w1,w20],[w293,w5,w209,w1,w129,w20],[w293,w317,w3,w1,w121,w20],[w293,w5,w3,w1,w371,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 90 [4824255835452747607,1220773467714166613,13488205025781895651,3698992192047776765,3689027756537101359,16083236299979570975,2843341457661561104,3760350872248524594,5461516923804271349,35713071]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_3 : List (List Nat) := [[w293,w5,w3,w1,w129,w95],[w305,w293,w5,w3,w1,w129],[w293,w2,w5,w1,w129,w20],[w293,w5,w3,w1,w372,w20],[w293,w373,w5,w3,w1,w20],[w305,w5,w3,w1,w129,w95],[w295,w5,w3,w9,w20,w84],[w5,w3,w1,w371,w95,w20],[w17,w5,w1,w374,w20,w84],[w5,w3,w1,w375,w20,w84],[w376,w5,w3,w1,w20,w84],[w5,w3,w34,w20,w302,w84],[w328,w5,w3,w34,w20,w84],[w17,w38,w3,w20,w302,w84],[w17,w38,w3,w1,w95,w303],[w17,w327,w3,w1,w20,w84],[w17,w328,w38,w3,w20,w84],[w17,w136,w3,w20,w302,w84],[w305,w17,w5,w3,w20,w302],[w17,w5,w3,w20,w302,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_3 : LevelN true s24_T 5 s24_d_5_3 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 44 [6902694189175354187,1215743455258719409,17385625232597276172,1965738447827094272,65359783439]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_4 : List (List Nat) := [[w315,w17,w5,w3,w1,w20],[w377,w3,w1,w36,w20,w300],[w21,w5,w3,w36,w20,w300],[w324,w5,w3,w36,w20,w300],[w298,w5,w3,w325,w36,w20],[w21,w298,w5,w3,w36,w20],[w361,w3,w1,w36,w20,w84],[w378,w38,w3,w36,w20,w84],[w379,w38,w3,w1,w20,w84],[w38,w3,w380,w36,w20,w84],[w38,w3,w1,w20,w381,w84],[w21,w2,w38,w36,w20,w84],[w7,w36,w20,w84],[w5,w319,w36,w9,w20,w84],[w320,w5,w36,w9,w20,w84],[w5,w36,w9,w95,w20,w84],[w5,w36,w9,w20,w84,w303],[w96,w5,w36,w9,w20,w84],[w305,w5,w36,w9,w20,w84],[w136,w298,w2,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_4 : LevelN true s24_T 5 s24_d_5_4 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 47 [1219570467192307890,3409773640293507375,870055795762381043,17523239034920437023,12898314507135279040,21193215514200836]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_5 : List (List Nat) := [[w5,w3,w1,w325,w20,w300],[w298,w2,w1,w20,w300],[w324,w298,w5,w3,w1,w20],[w38,w3,w1,w380,w20,w300],[w322,w2,w38,w1,w20,w300],[w324,w2,w38,w1,w20,w84],[w2,w38,w1,w95,w20,w300],[w2,w38,w1,w307,w20,w84],[w361,w3,w1,w20,w300],[w378,w38,w3,w1,w20,w300],[w21,w2,w38,w1,w20,w300],[w324,w2,w38,w1,w20,w300],[w2,w38,w1,w307,w20,w300],[w7,w1,w20,w300],[w21,w2,w5,w1,w20,w300],[w2,w38,w1,w325,w20,w84],[w298,w2,w38,w1,w20,w326],[w366,w298,w38,w3,w1,w20],[w298,w38,w5,w3,w1,w301],[w298,w2,w38,w1,w325,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_5 : LevelN true s24_T 5 s24_d_5_5 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 95 [3386715955532922931,13844148592016663549,917677741611399367,13049176291192320671,556406247558789132,12997115512831325023,8988285493488899063,3728061521947491451,16424700284025897916,17506815336795471663,214982505823]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_6 : List (List Nat) := [[w298,w38,w290,w3,w1,w20],[w21,w298,w2,w38,w1,w20],[w21,w298,w2,w5,w1,w20],[w38,w3,w1,w382,w20,w84],[w361,w3,w1,w382,w20,w84],[w379,w361,w3,w1,w20,w84],[w361,w1,w9,w20,w84],[w38,w1,w241,w20,w84],[w383,w38,w3,w1,w20,w84],[w340,w38,w1,w20,w84],[w7,w38,w1,w95,w20,w84],[w7,w38,w1,w20,w84,w303],[w96,w7,w38,w1,w20,w84],[w305,w7,w38,w1,w20,w84],[w38,w5,w9,w20,w302,w84],[w38,w5,w1,w9,w95,w303],[w327,w5,w1,w9,w20,w84],[w328,w38,w5,w9,w20,w84],[w38,w5,w1,w321,w20,w84],[w384,w38,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_6 : LevelN true s24_T 5 s24_d_5_6 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 85 [13596731814486368203,545014255845761,13547162968974410501,5905678178210070591,17532638651531190515,6850464045123711794,2265859509913141031,8884442024308503544,1961244036525306710,255793923]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_7 : List (List Nat) := [[w21,w327,w5,w3,w1,w84],[w96,w21,w2,w38,w1,w84],[w329,w2,w38,w1,w20,w84],[w305,w329,w5,w3,w1,w20],[w38,w3,w1,w20,w385,w84],[w305,w366,w38,w3,w1,w20],[w305,w38,w5,w3,w1,w301],[w2,w38,w1,w301,w20,w84],[w2,w38,w1,w301,w84],[w386,w38,w3,w1,w301,w84],[w2,w38,w330,w1,w20,w84],[w2,w38,w1,w20,w302,w84],[w38,w5,w3,w1,w302,w303],[w327,w38,w5,w3,w1,w95],[w387,w328,w38,w3,w20,w84],[w388,w328,w38,w5,w20,w84],[w136,w389,w9,w20,w84],[w361,w122,w1,w20,w84],[w390,w144,w5,w1,w20,w84],[w391,w144,w5,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_7 : LevelN true s24_T 5 s24_d_5_7 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 67 [9313167332036289716,12835132234308646067,2203936556488154976,18284651838457444433,2272082659046554439,5166837693951189490,16145434571720568603,229142188820]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_8 : List (List Nat) := [[w144,w5,w1,w95,w20,w84],[w305,w144,w5,w1,w20,w84],[w136,w7,w1,w20,w333,w84],[w136,w345,w7,w1,w20,w84],[w136,w7,w1,w95,w20,w84],[w305,w136,w7,w1,w20,w84],[w136,w5,w9,w20,w302,w84],[w21,w136,w2,w1,w95,w84],[w136,w3,w1,w392,w20,w84],[w136,w2,w1,w20,w302,w84],[w5,w1,w393,w20,w84],[w7,w1,w20,w333,w84,w306],[w292,w7,w1,w20,w84,w306],[w305,w7,w1,w20,w306],[w7,w1,w307,w20,w84],[w305,w5,w1,w9,w336,w20],[w305,w5,w1,w9,w307,w20],[w5,w9,w307,w20,w310,w84],[w5,w9,w20,w310,w84],[w305,w394,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_8 : LevelN true s24_T 5 s24_d_5_8 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 122 [6612462449236373587,14848115492790797244,17535432721828410939,4268005290377080987,6422378523323136863,1006448251188012531,14564415796776869810,13595233814739908603,1005859607136926652,6851804371372531602,5692562871106479359,5738134671560817601,8500533280592163587,7300636603091122975,14636546992300602294,7]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_9 : List (List Nat) := [[w305,w21,w395,w5,w3,w20],[w305,w396,w5,w3,w1,w20],[w305,w395,w5,w3,w397,w20],[w305,w5,w3,w1,w20,w309],[w305,w5,w3,w1,w20,w310],[w7,w398,w20,w84],[w7,w1,w337,w20,w84],[w21,w5,w3,w337,w399,w84],[w2,w5,w1,w337,w164,w84],[w21,w2,w5,w1,w337,w84],[w2,w5,w1,w20,w338,w84],[w339,w2,w5,w1,w20,w84],[w400,w5,w9,w20,w84],[w21,w401,w5,w3,w1,w402],[w403,w340,w5,w1,w20,w84],[w404,w340,w5,w1,w20,w84],[w377,w5,w1,w321,w20],[w292,w5,w1,w20,w333,w84],[w7,w1,w121,w20,w333,w84],[w7,w5,w1,w95,w333,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_9 : LevelN true s24_T 5 s24_d_5_9 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 80 [21306287791754108,13561207622219653339,556113619091993532,1652943110192444720,221821227744199413,3580893159575212863,17681132758538235907,18759081879]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_10 : List (List Nat) := [[w305,w7,w5,w1,w333,w84],[w7,w5,w1,w20,w334,w84],[w405,w7,w5,w1,w20,w84],[w406,w7,w5,w1,w20,w84],[w7,w335,w5,w1,w20,w84],[w292,w345,w5,w1,w20,w84],[w292,w7,w1,w121,w20,w84],[w292,w7,w5,w1,w95,w84],[w305,w292,w7,w5,w1,w84],[w305,w7,w5,w1,w20,w407],[w7,w5,w1,w408,w20,w84],[w409,w7,w5,w1,w20,w84],[w7,w5,w1,w20,w344,w84],[w410,w7,w5,w1,w20,w84],[w345,w7,w1,w121,w20,w84],[w345,w7,w5,w1,w20,w303],[w305,w345,w7,w5,w1,w20],[w7,w5,w1,w20,w348,w84],[w7,w1,w95,w20,w350,w84],[w101,w7,w1,w95,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_10 : LevelN true s24_T 5 s24_d_5_10 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 89 [18257317098223235072,2473161832244269991,6212417408804478725,9939519080230756575,13560498952751018464,17595335392743387219,3828148571853882295,13970222926701394885,5716316514206052139,255049373888534]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_11 : List (List Nat) := [[w7,w5,w95,w20,w302,w84],[w7,w5,w20,w302,w84],[w305,w7,w5,w1,w95,w20],[w7,w5,w1,w95,w20,w303],[w296,w7,w5,w1,w20,w84],[w296,w5,w1,w20,w84],[w328,w7,w5,w20,w84],[w7,w411,w5,w1,w20,w84],[w96,w305,w7,w5,w1,w20],[w7,w353,w5,w1,w20,w84],[w305,w7,w412,w1,w20,w84],[w305,w7,w317,w1,w20,w84],[w5,w9,w20,w350,w302,w84],[w5,w1,w355,w95,w20,w84],[w5,w392,w9,w95,w20,w84],[w101,w5,w9,w20,w302,w84],[w305,w5,w9,w20,w302],[w413,w5,w9,w20,w302,w84],[w414,w5,w9,w20,w302,w84],[w5,w9,w20,w302,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_11 : LevelN true s24_T 5 s24_d_5_11 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 118 [5113393310755780175,13237599218052626511,13975993660213269751,14075325877008670515,4013520234757538608,3914567188873098543,5709379394768614959,13616620482618132827,5879998474117666383,2241421038694232915,17964677078174621948,8931114919243816827,122074522701242139]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_12 : List (List Nat) := [[w5,w1,w321,w95,w20],[w315,w5,w1,w9,w20],[w305,w415,w5,w1,w20,w84],[w305,w5,w354,w9,w20,w84],[w416,w3,w1,w20,w84],[w5,w3,w1,w417,w20,w84],[w418,w5,w3,w1,w20,w84],[w419,w5,w3,w20,w302,w84],[w21,w419,w5,w284,w20,w84],[w5,w3,w1,w420,w20],[w21,w5,w284,w20,w84,w402],[w21,w421,w5,w1,w20,w84],[w21,w5,w422,w284,w20,w84],[w21,w423,w360,w1,w20,w84],[w298,w424,w5,w3,w1,w20],[w305,w424,w5,w3,w1,w20],[w305,w425,w5,w3,w1,w20],[w305,w366,w317,w3,w1,w20],[w317,w5,w3,w1,w367,w20],[w2,w313,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_12 : LevelN true s24_T 5 s24_d_5_12 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 59 [13398693450794398179,13425005205728205595,16612940102821163552,5419558123437158961,13065484285087116466,3575041517231287]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_13 : List (List Nat) := [[w426,w2,w1,w20,w84],[w413,w3,w1,w20,w350,w84],[w360,w1,w427,w20,w84],[w328,w331,w5,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_13 : LevelN true s24_T 5 s24_d_5_13 := levelStep_fast (nl := 106) (nx := s24_x_4) (decHints s24_P 18 [3690170164068201184,859254582]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (((s24_d_5_0 ++ (s24_d_5_1 ++ s24_d_5_2)) ++ ((s24_d_5_3 ++ s24_d_5_4) ++ (s24_d_5_5 ++ s24_d_5_6))) ++ ((s24_d_5_7 ++ (s24_d_5_8 ++ s24_d_5_9)) ++ ((s24_d_5_10 ++ s24_d_5_11) ++ (s24_d_5_12 ++ s24_d_5_13))))
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append (LevelN_append (LevelN_append s24_l_5_0 (LevelN_append s24_l_5_1 s24_l_5_2)) (LevelN_append (LevelN_append s24_l_5_3 s24_l_5_4) (LevelN_append s24_l_5_5 s24_l_5_6))) (LevelN_append (LevelN_append s24_l_5_7 (LevelN_append s24_l_5_8 s24_l_5_9)) (LevelN_append (LevelN_append s24_l_5_10 s24_l_5_11) (LevelN_append s24_l_5_12 s24_l_5_13))))
def s24_x_5 := toC16 s24_d_5
set_option maxHeartbeats 0 in
theorem s24_n_5 : 264 = s24_d_5.length := by decide +kernel
def s24_d_6_0 : List (List Nat) := [[w17,w5,w6,w20,w84],[w38,w5,w1,w6,w20,w84],[w50,w5,w1,w6,w20,w84],[w428,w5,w1,w6,w20,w84],[w362,w5,w1,w6,w20,w84],[w5,w1,w6,w95,w20,w84],[w5,w1,w6,w20,w84,w303],[w96,w5,w1,w6,w20,w84],[w305,w5,w1,w6,w20,w84],[w8,w38,w1,w121,w20,w84],[w8,w5,w1,w129,w20,w84],[w318,w8,w5,w1,w20,w84],[w17,w8,w5,w1,w95,w20,w84],[w305,w17,w8,w5,w1,w20,w84],[w8,w5,w1,w36,w20,w84],[w8,w5,w1,w20,w300],[w8,w298,w5,w1,w20,w84],[w8,w298,w5,w1,w20],[w8,w38,w1,w20,w242,w84],[w8,w377,w38,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 500 [3317951024139899360,7986832049496202753,1153028114811581711,17343363328135465904,2166144026689863729,12687449459581378811,17433446256670149899,14991651585445074144,80502969141174030,15040616815069823262,16145407897209203968,1160833938124374036,15487153126179142672,795873855182790510,17442172025596662287,4542733203672538977,13343896367912390681,811194075522511035,13886299071619977567,1156874373698384115,859455304472378113,12737060343869279069,7402511580929257648,15136329018471017915,14899232144484155637,3521800674881782014,12686370911633263615,3602832795828224,16343989735016894651,6147501513436809488,12934994611266326287,10681580101119848240,17361376696730367248,6069797927199650389,1089888826501373461,2644435420293675877,2164270991549662735,2666689199894290651,16144171025484874291,4018652860755984570,17293981520258707635,16146026691991888050,9509034127826139171,991498127199381728,16145417923959999326,58811799021084433,7209683567288254945,1152943567870624000,15152645353552]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := [[w8,w38,w5,w1,w20,w164,w84],[w21,w8,w38,w5,w1,w20,w84],[w322,w8,w38,w5,w1,w20,w84],[w8,w38,w5,w1,w95,w20,w84],[w305,w8,w38,w5,w1,w20,w84],[w8,w5,w1,w389,w20,w84],[w8,w5,w1,w20,w358,w84],[w50,w8,w136,w1,w20,w84],[w50,w21,w8,w5,w1,w20,w84],[w21,w8,w428,w5,w1,w20,w84],[w305,w8,w5,w1,w20,w306],[w8,w5,w1,w307,w20,w84],[w429,w8,w5,w1,w20,w84],[w8,w5,w1,w398,w20,w84],[w8,w5,w1,w20,w359,w84],[w8,w5,w1,w337,w20,w84],[w362,w8,w5,w1,w20,w164,w84],[w362,w21,w8,w5,w1,w20,w84],[w8,w5,w1,w20,w430,w84],[w8,w401,w5,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 367 [412924898335322572,13622279817678736385,13042707928774807554,991367834753302816,61676044054167808,13492044578329853968,9225915272194433842,163590958531093472,76702274781507886,3458817509443506478,12889947869557761523,833466146254681268,12757384172885707561,195461026790171,836876991969570095,168246245922787474,3679815877363057088,986816704866684928,159075447105347870,4560141534208508656,2545029875479833530,13478004887107153664,5988662446229777334,572694950936789810,14121669655676419843,1006916823212626210,13483237446688003204,7203792584225135537,5792744296459428857,15867167017855466245,3146098234624]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_2 : List (List Nat) := [[w305,w8,w377,w5,w1,w20],[w8,w280,w5,w1,w20,w164,w84],[w21,w8,w5,w20,w164,w84],[w8,w5,w1,w20,w363,w84],[w431,w8,w5,w1,w20,w84],[w21,w8,w419,w5,w1,w20,w84],[w432,w8,w5,w1,w20,w84],[w21,w8,w5,w1,w20,w84,w402],[w21,w8,w5,w1,w422,w20,w84],[w8,w5,w1,w422,w20,w84],[w21,w322,w8,w5,w20,w84],[w21,w8,w5,w1,w95,w20,w84],[w21,w8,w5,w1,w20,w84,w303],[w96,w21,w8,w5,w1,w20,w84],[w305,w21,w8,w5,w1,w20,w84],[w8,w433,w1,w20,w84],[w8,w366,w1,w20,w84],[w305,w8,w5,w1,w20,w326],[w8,w5,w1,w301,w20,w84],[w434,w8,w5,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_2 : LevelN true s24_T 6 s24_d_6_2 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 353 [17486337366250618882,16306209522795094552,98169611223350721,7911623603013754555,1005028161877778210,15911763387349271236,2460130582989251426,7053272955179012713,7063140180358616646,17736128456260725714,17448752236316046901,3260851498419228480,2531693925178757200,13526052090937483963,18260895506146669419,14678955985338555612,13673286851495202621,10591837108219655019,4251462923115505339,7016896283138907904,5625190596244890417,5859553389541286070,3508641857684066641,11471719091231830795,5425463209780977843,3173643431766212363,362083167929154847,12733472757014132869,12890133068789170992,17317758115724325680,4907853920401827329,904230309245967]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_3 : List (List Nat) := [[w8,w5,w1,w20,w435,w84],[w8,w5,w436,w1,w20,w84],[w322,w8,w5,w1,w20,w303],[w305,w322,w8,w5,w1,w20],[w101,w8,w5,w1,w95,w20,w84],[w8,w5,w1,w95,w20,w302,w84],[w8,w5,w1,w20,w302,w84],[w305,w8,w5,w1,w95,w20],[w8,w5,w1,w95,w20,w303],[w5,w365,w1,w20,w84],[w8,w360,w1,w20,w84],[w8,w437,w1,w20,w84],[w328,w8,w5,w1,w20,w84],[w328,w8,w5,w20,w84],[w8,w5,w1,w438,w20,w84],[w96,w305,w8,w5,w1,w20],[w305,w8,w317,w5,w1,w20,w84],[w305,w8,w5,w1,w397,w20,w84],[w8,w5,w1,w397,w20,w84],[w298,w5,w3,w1,w121,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_3 : LevelN true s24_T 6 s24_d_6_3 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 480 [4884515851207257890,1100677197348225084,2536338078210061135,5787334141633874210,15220990409132175119,795780112592583467,10588561665121173987,13524516104792124939,804933645287432379,3297235308403961023,2490756700916564210,10851721400296554427,2172654720534368758,3667055098971011851,11466430888316879395,2468586394485967356,17601337504120747791,2474152796900089074,14068131652635411380,12731888021125938227,3678328467905102784,12732574114704047372,1037954814329648,12997182628321691967,14186692058029273904,1519133862692326464,798037501816411413,382968448660628531,8890724891593325363,7175067685175293542,6968866534270079731,10589729352233412086,3702159306607604534,8891287687449032716,3944365268685908326,13885216822291839955,14174148200245444797,363385234906030269,7071226647220996898,17448178767477773974,5413409366646408176,337852455605799922,5434804622084557568,19227]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_4 : List (List Nat) := [[w370,w38,w3,w1,w121,w20,w84],[w370,w38,w3,w1,w20,w84],[w38,w3,w1,w121,w20,w300],[w298,w38,w3,w1,w121,w20,w84],[w298,w38,w3,w1,w121,w20],[w38,w121,w9,w20,w84],[w139,w38,w1,w121,w20,w84],[w318,w38,w3,w1,w121,w20,w84],[w38,w3,w1,w121,w95,w20,w84],[w305,w38,w3,w1,w121,w20,w84],[w50,w5,w3,w1,w129,w20,w84],[w136,w121,w9,w20,w84],[w7,w5,w121,w20,w84],[w5,w129,w121,w9,w20,w84],[w318,w5,w121,w9,w20,w84],[w5,w121,w9,w95,w20,w84],[w305,w5,w121,w9,w20,w84],[w139,w5,w1,w129,w20,w84],[w318,w139,w5,w1,w20,w84],[w318,w5,w3,w1,w129,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_4 : LevelN true s24_T 6 s24_d_6_4 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 427 [1360275106303065989,626809657628605620,48413730404829120,9847273142492334280,14684839869600549835,486389081882690736,12321878383767636160,12889578178412041696,5977930728889327446,1134821210963447603,8180277526989377723,1280481420777910773,13695389065548613663,6149473667187723084,68663467493885271,1129928580546903632,17127720459941515009,5766153463509504000,8102093385494320608,17430455947871212917,3841605511295333651,16513905231586885422,2267409594042356722,1142747731921727495,2257792106240030047,2184596929583590999,3698287645902750691,4559880686939610140,4597541685021500242,6148266777315381043,14825215294530651951,16209368486303036222,3257008593638138339,361347628162453774,9606477080681313621,15674875227235617592,2235526335962321104,1026120568093601792,13295155331823027137,30258379179382]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_5 : List (List Nat) := [[w293,w5,w3,w1,w129,w121,w20],[w293,w5,w3,w1,w121,w20],[w5,w3,w1,w439,w129,w20,w84],[w5,w3,w1,w129,w20,w440],[w293,w5,w3,w1,w129,w20,w84],[w293,w5,w3,w1,w129,w20],[w293,w5,w3,w1,w20],[w5,w3,w1,w129,w95,w20,w84],[w5,w3,w1,w129,w95,w84],[w305,w5,w3,w1,w129,w20,w84],[w305,w5,w3,w1,w129,w84],[w5,w3,w1,w20,w441],[w295,w5,w3,w1,w95,w20,w84],[w295,w5,w3,w1,w20,w84],[w305,w5,w3,w1,w121,w95,w20],[w305,w317,w3,w1,w121,w20,w84],[w317,w3,w1,w121,w20,w84],[w305,w5,w3,w1,w371,w20,w84],[w5,w3,w1,w371,w20,w84],[w316,w17,w5,w1,w95,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_5 : LevelN true s24_T 6 s24_d_6_5 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 338 [6483599307486574275,7634246961017539355,357117800259280459,5461725377668991819,3797014657927263615,9814249838093698755,9803234612659334316,9710666925934947452,10115003367043709058,13920580253132729260,6856386014491030710,12747092084582227758,2182876029700154548,13034099166108404588,17880052693322741444,12782949614589675665,12936906270928556818,9840914075735367458,9615050442706039992,1519140593448465075,16290123712543413269,5923115537929413429,11041427090253722179,2545144754257004347,16282341725426294664,1115238140691477055,17448432729426009896,14042312196196811378,11670271685357109256,17632919681897745208,9255030531034419000,7634538918201176975,1167856360504303394,767504]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_6 : List (List Nat) := [[w316,w17,w5,w1,w20,w84,w303],[w96,w316,w17,w5,w1,w20,w84],[w305,w316,w17,w5,w1,w20,w84],[w5,w3,w1,w442,w20],[w443,w5,w3,w1,w95,w20,w84],[w443,w5,w3,w1,w20,w84,w303],[w96,w443,w5,w3,w1,w20,w84],[w305,w443,w5,w3,w1,w20,w84],[w5,w3,w1,w34,w95,w20,w84],[w5,w3,w1,w34,w20,w84,w303],[w96,w5,w3,w1,w34,w20,w84],[w305,w5,w3,w1,w34,w20,w84],[w17,w38,w3,w1,w95,w20,w84],[w17,w38,w3,w1,w20,w84,w303],[w96,w17,w38,w3,w1,w20,w84],[w305,w17,w38,w3,w1,w20,w84],[w17,w136,w3,w1,w95,w20,w84],[w305,w17,w136,w3,w1,w20,w84],[w5,w3,w1,w95,w20,w444,w84],[w445,w5,w3,w1,w95,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_6 : LevelN true s24_T 6 s24_d_6_6 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 154 [3493724001159739314,2268442232249585680,12925601144142630966,12817928444402599092,7073782893312887652,462473011779281771,17424358975539916850,13982568684249424373,13979235362311303432,2036948845359735584,1965745505987523585,12821870644623068944,5527266156194593537,2038798362677964545,1356028]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_7 : List (List Nat) := [[w17,w5,w3,w95,w20,w302,w84],[w17,w5,w3,w20,w302,w84],[w305,w17,w5,w3,w1,w95,w20],[w17,w5,w3,w1,w95,w20,w303],[w17,w328,w5,w3,w20,w84],[w96,w305,w17,w5,w3,w1,w20],[w305,w446,w5,w3,w1,w20,w84],[w305,w447,w5,w3,w1,w20,w84],[w305,w17,w412,w3,w1,w20,w84],[w305,w17,w317,w3,w1,w20,w84],[w38,w3,w1,w389,w20,w84],[w5,w3,w1,w36,w20,w84,w300],[w5,w3,w1,w36,w20,w300],[w298,w5,w3,w1,w36,w20,w84],[w298,w5,w3,w1,w36,w20],[w38,w3,w1,w36,w20,w242,w84],[w377,w38,w3,w1,w36,w20,w84],[w21,w38,w5,w3,w36,w20,w84],[w5,w36,w9,w20,w84],[w21,w5,w3,w36,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_7 : LevelN true s24_T 6 s24_d_6_7 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 253 [2189530634649741583,7553066630694005007,9435955348739912527,8938282068391796519,5986997596512563698,7234482385816288099,7373916630750224975,12847445478077822598,2315453501666148864,301179522196312578,9208677343577195566,3943521213569613834,3317675184562298919,14663628195157246092,3993402264759290570,2893214692820518578,14141140437343854700,14409478706520438470,9208547310832473073,19971800443596298,269055326886588423,16714675645710023424,11887620124005326342,15471751140371990112,6715025615720]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_8 : List (List Nat) := [[w5,w3,w1,w319,w36,w20,w84],[w320,w5,w3,w1,w36,w20,w84],[w5,w3,w1,w36,w95,w20,w84],[w5,w3,w1,w36,w20,w84,w303],[w96,w5,w3,w1,w36,w20,w84],[w305,w5,w3,w1,w36,w20,w84],[w136,w298,w5,w3,w1,w20],[w5,w3,w1,w448,w20,w84],[w298,w5,w3,w1,w20,w300],[w377,w38,w3,w1,w20,w300],[w322,w38,w5,w3,w1,w20,w300],[w324,w38,w5,w3,w1,w20,w84],[w38,w5,w3,w1,w95,w20,w300],[w305,w38,w5,w3,w1,w20,w300],[w38,w5,w3,w1,w307,w20,w84],[w38,w3,w1,w20,w242,w300],[w38,w5,w3,w1,w20,w164,w300],[w21,w38,w5,w3,w1,w20,w300],[w324,w38,w5,w3,w1,w20,w300],[w38,w5,w3,w1,w307,w20,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_8 : LevelN true s24_T 6 s24_d_6_8 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 280 [3179369709798045519,7399568690377152433,7588313932762409763,11683103402005509995,2182873951926268491,12685319638099472384,5425430498220748804,4292968521307026144,177649706496073737,12645962815735122688,9226080262980055932,180297971313679104,9388644066137754414,5622929582748368896,615881199910128255,837432038992694043,8897811109507003003,2157840132852150415,6682672396911249426,17871136542928380597,576615236036047081,10204994562758339576,14610362221355338432,632756467863264758,3712692184625429375,134806010]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_9 : List (List Nat) := [[w5,w1,w9,w20,w300],[w5,w3,w1,w20,w164,w300],[w21,w5,w3,w1,w20,w300],[w38,w5,w3,w1,w325,w20,w84],[w298,w38,w5,w3,w1,w20,w326],[w298,w38,w5,w3,w1,w325,w20],[w21,w298,w38,w5,w3,w1,w20],[w5,w3,w1,w325,w20,w84],[w298,w5,w3,w1,w20,w306],[w298,w5,w1,w9,w20,w84],[w298,w5,w3,w1,w20,w326],[w298,w5,w3,w1,w325,w20],[w298,w5,w1,w9,w20],[w21,w298,w5,w3,w1,w20],[w361,w5,w3,w1,w20,w84],[w361,w5,w3,w1,w84],[w361,w38,w3,w1,w20,w84],[w361,w3,w1,w20,w84],[w38,w1,w9,w20,w242,w84],[w378,w38,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_9 : LevelN true s24_T 6 s24_d_6_9 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 511 [13883474757233145568,3316816702788324039,1142210831978717227,1583801152300057347,12090695801600218608,3676541714115840684,8970234366898738672,6582945399204164443,14611870151484353708,17507733381850097082,2087067134130720780,7797700728495999728,5407399156567687296,4898438766651993098,7279231108059712364,2747877891503788978,2306582389712884785,21115777249575472,5449888481010647554,5807681056171629387,16151235108039164195,587757372904774433,13412284848526372939,17449842327179893633,2314888056978845746,2441128782647968178,16148537937758564972,11681781925395345454,7789855173508378666,17379918358696971083,5412002306261208000,4294528590877360236,18016817211535639,281479288508656,3711495086912110849,71503661399891460,3593591032281902593,11470119305536885746,11650828314217611528,1230519722173269056,309709340557187840,12790576164204971012,1156386135807630913,17370860815371010320,14627711359966490963,1446129091011706827,433]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_10 : List (List Nat) := [[w38,w3,w1,w449,w20,w84],[w305,w38,w5,w3,w1,w20,w306],[w5,w3,w1,w20,w450,w84],[w38,w3,w1,w20,w450,w84],[w38,w3,w1,w380,w20,w84],[w377,w38,w1,w9,w20,w84],[w7,w38,w1,w20,w84],[w38,w5,w1,w9,w95,w20,w84],[w38,w5,w1,w9,w20,w84,w303],[w96,w38,w5,w1,w9,w20,w84],[w305,w38,w5,w1,w9,w20,w84],[w38,w290,w3,w1,w20,w84],[w21,w38,w5,w3,w1,w84,w303],[w96,w21,w38,w5,w3,w1,w84],[w329,w38,w5,w3,w1,w20,w84],[w329,w5,w3,w1,w20,w84],[w366,w38,w3,w1,w20,w84],[w305,w38,w5,w3,w1,w20,w326],[w38,w5,w3,w1,w301,w20,w84],[w38,w5,w3,w1,w301,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_10 : LevelN true s24_T 6 s24_d_6_10 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 362 [14684881625135722496,16198280116894944068,4256124848938606610,16188282461192950713,39418363734962197,9159770428992714063,18091428778287124253,13596679312122781617,1153220686123176988,12156556503436016,648676683291820235,16169326527634995968,17060164236321226771,13976234562153306869,1562558795783082028,12933076978418550512,8028528470662551281,73483475668442618,17366804797041654095,17416985330223635620,18157125768227918202,18028222380073099185,3561058272358758998,13183944880038300922,3851183768282531152,16629682862840376340,13205080879543923889,5987713224257823,1228061215366123878,8715062910553127160,9231376080814803375,1346891198432773818,4746677425410357331,17907870093427050635,10649514184488]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_11 : List (List Nat) := [[w434,w38,w5,w3,w1,w84],[w38,w5,w330,w3,w1,w20,w84],[w38,w3,w1,w20,w350,w84],[w38,w5,w3,w1,w20,w302,w84],[w38,w5,w3,w1,w95,w303],[w327,w38,w5,w3,w1,w20,w84],[w327,w5,w3,w1,w20,w84],[w437,w38,w3,w1,w20,w84],[w328,w38,w5,w3,w1,w20,w84],[w328,w38,w5,w3,w20,w84],[w38,w5,w3,w1,w397,w20,w84],[w5,w1,w241,w20,w84],[w5,w1,w9,w20,w451,w84],[w136,w3,w1,w389,w20,w84],[w5,w389,w9,w20,w84],[w5,w3,w1,w452,w20,w84],[w5,w1,w9,w20,w358,w84],[w5,w3,w1,w20,w453,w84],[w136,w361,w3,w1,w20,w84],[w50,w136,w122,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_11 : LevelN true s24_T 6 s24_d_6_11 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 527 [3653406548716442675,8006022822927811658,70752459519668805,12824863204414921557,3227897480357158847,3818561960722628870,13277925584211046145,14665069781371269810,4921677122243899896,12123691310523919023,11041420373064601508,5417841356245985083,12804934748837528581,12135217792192459956,4977036118978150724,6133361784502881461,5196619726036088859,8891929821614401456,7473242472386677371,5072254452514672507,4920775930474404659,249323174111757128,382899444267506524,360657781621362777,15074443039853490453,4841846457590876890,8225073774477390677,14062834134505714483,17365884429471515393,5886508182140551610,12650056101790855601,12329364498379648523,1964050887944313771,4251961015488949764,8247277437965079481,2839240555420114983,2306482036392628368,2971130773589265062,2093644910767134,1153450662036041745,1945648574484912920,360305603430584603,1171480]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_12 : List (List Nat) := [[w50,w136,w1,w9,w20,w84],[w5,w3,w1,w20,w454,w84],[w50,w5,w3,w1,w301,w84],[w21,w5,w3,w251,w20,w84],[w5,w3,w1,w251,w95,w20,w84],[w305,w5,w3,w1,w251,w20,w84],[w5,w3,w455,w20,w84],[w5,w456,w1,w9,w20,w84],[w136,w428,w1,w9,w20,w84],[w144,w5,w1,w20,w84],[w136,w7,w1,w20,w84],[w136,w5,w1,w9,w95,w20,w84],[w305,w136,w5,w1,w9,w20,w84],[w136,w419,w3,w1,w20,w84],[w21,w136,w5,w3,w1,w95,w84],[w305,w21,w136,w5,w3,w1,w84],[w101,w136,w3,w1,w20,w84],[w136,w5,w3,w1,w20,w302,w84],[w136,w5,w3,w1,w397,w20,w84],[w5,w449,w9,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_12 : LevelN true s24_T 6 s24_d_6_12 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 395 [12705464592278245136,17655527433971958017,8735738352120100109,10055221933058929266,6163209289726560112,13266226840167538911,1382908213511738648,1594663288075392814,2471113001816977760,6004232137913487653,2536122603683062050,6139344520466282546,2473885976457540151,229739656894427683,1265605572276781854,16114154409068572987,1098620270076441937,3687908256166249809,15066882572450864625,1566185044552520026,6823212830654591235,2066874095723253509,18432264827229516590,6597547139470292253,5899693867752609520,1229484123277708072,15216554949133472224,5423959647564199350,9241391991156120330,17682588313115959808,17316745028375889421,361515396509345494,16657616428531824,33216746369968]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_13 : List (List Nat) := [[w5,w3,w1,w457,w20,w84],[w5,w1,w9,w20,w458,w84],[w459,w5,w3,w1,w20,w84],[w460,w5,w1,w9,w20,w84],[w461,w5,w3,w1,w20],[w7,w1,w20,w84,w306],[w5,w1,w462,w20,w84],[w305,w5,w1,w9,w20,w306],[w5,w1,w9,w307,w20,w84],[w429,w5,w1,w9,w20,w84],[w5,w3,w1,w20,w463,w84],[w21,w5,w3,w1,w422,w20,w306],[w5,w3,w1,w422,w20,w306],[w394,w5,w3,w1,w20,w84],[w5,w3,w1,w464,w20,w84],[w21,w395,w5,w3,w20,w84],[w305,w21,w5,w3,w1,w20,w306],[w21,w5,w3,w1,w307,w20,w84],[w305,w395,w5,w3,w1,w20],[w305,w317,w5,w3,w1,w20,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_13 : LevelN true s24_T 6 s24_d_6_13 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 474 [5047959454254919816,1953267043773167931,16155784202727948851,7052408761348128819,382897103247020177,32426494509953974,12999187614287409959,5764775779291488353,3545986791309706035,16225907611236055089,171663474734395649,16218009522897160911,4306492451261059891,2162032791449931708,361701462600142933,3687906797197268229,3098530148055564465,13533091527793847091,16306210339667882804,17343737424734446769,797466254440927718,1231478956624883479,2041585345405958411,17522154519443537963,5816843607164145910,1243368505061670949,16220581594142028811,1256919984869446577,12855071175510177623,2465268562314534916,7185937065996237387,17704742113448960273,10644604139814785528,1233988983714813719,1593735728063665745,5474397818441109879,13458842744727740335,2866458410865128629,1130225711885444274,482]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_14 : List (List Nat) := [[w305,w5,w3,w1,w397,w20,w306],[w305,w5,w3,w1,w336,w20],[w305,w5,w3,w1,w307,w20],[w5,w3,w1,w307,w20,w310,w84],[w5,w3,w1,w20,w310,w84],[w394,w5,w3,w1,w307,w20,w84],[w5,w3,w1,w465,w20,w84],[w5,w398,w9,w20,w84],[w21,w5,w3,w398,w20,w84],[w466,w5,w3,w1,w20,w84],[w5,w1,w9,w20,w359,w84],[w21,w5,w3,w1,w359,w84],[w467,w5,w3,w1,w20,w84],[w5,w1,w9,w337,w20,w84],[w5,w3,w1,w337,w20,w399,w84],[w5,w3,w1,w20,w399,w84],[w466,w5,w3,w1,w337,w20,w84],[w5,w3,w1,w337,w164,w84],[w21,w5,w3,w1,w337,w20,w84],[w21,w5,w3,w1,w337,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_14 : LevelN true s24_T 6 s24_d_6_14 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 367 [12847400067722951887,3156779410182056740,3110663096922694111,13020519156224680624,16483051374869739252,12762725648177425137,1828988210618834453,1231195810825999281,12786338566051141463,360593357654398626,1231195845761937685,504441857817794326,1050999383916656,13105583979492703035,3679722809396998962,11041424754585233037,7379379244036941371,10376407235877161440,4908363071010046096,10037199362074049403,10642099385241203828,16591880219790828473,3129455073793809217,651059140922601581,8205390103360773150,4280196802148330866,3685922544095695801,12685303131124693874,8910045788950155697,2163656873225892731,17614105029645465306,2818680991161998275,95868631]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_15 : List (List Nat) := [[w362,w7,w1,w20,w84],[w5,w3,w1,w20,w338,w84],[w362,w5,w3,w1,w20,w363],[w339,w5,w3,w1,w20,w84],[w468,w5,w3,w1,w20,w84],[w5,w3,w1,w380,w20,w303],[w305,w5,w3,w1,w380,w20],[w5,w1,w9,w20,w430,w84],[w21,w5,w3,w1,w430,w84],[w400,w5,w3,w1,w20,w84],[w401,w5,w1,w9,w20,w84],[w21,w401,w5,w3,w1,w84],[w340,w5,w1,w20,w84],[w377,w5,w1,w9,w20,w303],[w305,w377,w5,w1,w9,w20],[w469,w5,w3,w1,w20,w84],[w21,w377,w5,w3,w1,w20,w402],[w377,w360,w3,w1,w20],[w7,w5,w1,w20,w333,w84],[w292,w7,w5,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_15 : LevelN true s24_T 6 s24_d_6_15 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 546 [7930222646561147136,1707281101993545423,17686163211075501107,4282198783889002537,2812223598246073273,572561558834700883,11041424755364354901,16078785735757817659,5803885700295685745,3701977680885398277,8970231891774803974,6582906391977828835,13243534386608741171,5425609279228636709,1538625008650298546,1234568284557366593,4674585908766775063,1465080759048311960,122009580150530577,2833451788698628181,1689376621160436275,7203245303162868065,5765086024004082585,12854383504261468437,17442922218511606193,3322151369668462365,6030947797624524827,47039245016723935,1514699245759057955,3612786430876320080,1963061127675654947,2158080960685409027,2315415357481956279,3581454941700700863,382843674308637875,3491740452770257211,3580662630937465091,14088350534774939430,13839526587335408695,4899927922732445192,15500809417951671008,1913758301077173216,14796683090042446303,9358470258894167808,689051426292101936,14757598948475603471,15795529057427200,11457168863215881712,396843452637060608,16098149787567263550,1921]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_16 : List (List Nat) := [[w7,w5,w1,w20,w84,w407],[w345,w7,w5,w1,w20,w84],[w7,w5,w1,w95,w20,w84],[w7,w5,w1,w20,w84,w303],[w96,w7,w5,w1,w20,w84],[w305,w7,w5,w1,w20,w84],[w5,w1,w9,w95,w20,w350,w84],[w101,w5,w1,w9,w95,w20,w84],[w5,w9,w95,w20,w302,w84],[w5,w9,w20,w302,w84],[w305,w5,w1,w9,w95,w20],[w5,w1,w9,w95,w20,w303],[w360,w1,w9,w20,w84],[w437,w1,w9,w20,w84],[w328,w5,w9,w20,w84],[w5,w1,w321,w20,w84],[w96,w305,w5,w1,w9,w20],[w305,w5,w412,w1,w9,w20,w84],[w305,w317,w5,w1,w9,w20,w84],[w21,w5,w3,w1,w20,w470]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_16 : LevelN true s24_T 6 s24_d_6_16 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 630 [847737121878016,14702292435887719171,4143838907868609363,75374833514847731,16126482129041185168,2157648494353838721,324785839276220616,913949307392950275,14952478425874432188,16069703412401176527,16133897117476257937,1809872019247609473,14668042519725596417,10511182856096369611,2096974501026909380,2441808728559096287,10511123366969204531,3940429441860230967,12903745662682905651,11033242372603133127,16069744095894344159,8876618182927858321,2175453288405613763,2158037073925976882,6788370057331641,13839159093284934111,6980326479934899660,16082955590766087885,2159618818117074801,5460884543618008056,1870618668997447612,16091952034981944819,5408753478962192273,17438661095484137951,2958646281185995293,17736074913988448735,13986818212696801936,17946600568206074482,13290000424773241117,16097383089513623985,7570312789587285409,7570307136072934939,1955343324295526239,2505727347466346975,10052302802434312690,13774455320682819999,3678149098033390113,11664071844302179663,5161652116938404278,18303236511287587636,12913993555654673413,5860613941472484871,4689183245744542993,3513023265353446113,7472937663863107779,8892276355441767348,820667910983234358,892944947559507699,3700608123316385331,3760859590670692363,14030889261846440755,13310305665226650544,882917413668203319,12913968436380185356,1966748718857464642,13515829277474693675,2158025894118367776,14601196796824513690,3675756560798131381,10185791502956232800,1878705104598630]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_17 : List (List Nat) := [[w21,w5,w3,w1,w442,w20],[w443,w290,w3,w1,w20,w84],[w443,w5,w3,w1,w20,w84,w402],[w443,w5,w3,w1,w422,w20,w84],[w432,w5,w290,w3,w1,w20,w84],[w21,w322,w5,w290,w3,w20,w84],[w471,w419,w3,w1,w20,w84],[w471,w5,w3,w1,w422,w20,w84],[w432,w419,w5,w3,w1,w20,w84],[w472,w419,w5,w3,w1,w20,w84],[w21,w2,w419,w5,w1,w20,w84],[w21,w322,w419,w5,w3,w20,w84],[w419,w5,w3,w1,w95,w20,w84],[w96,w419,w5,w3,w1,w20,w84],[w21,w473,w5,w3,w1,w20,w84],[w21,w5,w3,w20,w302,w84],[w432,w5,w3,w1,w20,w402],[w21,w2,w5,w1,w20,w84,w402],[w21,w474,w5,w3,w1,w20,w84],[w21,w322,w5,w3,w20,w402]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_17 : LevelN true s24_T 6 s24_d_6_17 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 171 [7091522765599040688,1615699793083272523,3904082533136703967,16079455271856512506,2159671085152742817,17497625781393875386,18348191780533422621,11664059497321585181,12387746653510269119,16098352165218693559,7078294610667531937,3911579370198043942,10163249938142291555,17453931416984794726,345806487726332701,1974747306385223763,122079374791456358]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_18 : List (List Nat) := [[w21,w328,w5,w3,w20,w84],[w21,w475,w5,w3,w1,w20,w84],[w472,w5,w3,w1,w422,w20],[w21,w2,w5,w1,w422,w20,w84],[w476,w21,w5,w3,w1,w20,w84],[w101,w21,w5,w3,w1,w20,w84],[w21,w360,w5,w3,w1,w20,w84],[w21,w360,w3,w1,w20,w84],[w21,w437,w3,w1,w20,w84],[w21,w317,w5,w3,w1,w20,w84],[w424,w5,w3,w1,w20,w84],[w305,w366,w5,w3,w1,w20],[w305,w317,w5,w3,w1,w20,w326],[w305,w5,w3,w1,w367,w20],[w305,w5,w3,w1,w301,w20],[w477,w5,w3,w1,w301,w20,w84],[w386,w5,w3,w1,w301,w20,w84],[w5,w313,w3,w1,w20,w84],[w305,w5,w478,w3,w1,w20],[w426,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_18 : LevelN true s24_T 6 s24_d_6_18 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 336 [12913644420786763366,14925077764400737,13117611293620456291,2159707136524183768,1474454486089255995,3460225135025326262,12696503070061519875,12915399831023562764,5166908216318222156,868144768863024251,1463126390272495940,6956660144035535633,4294528613682015303,410354453356835095,16098994244245855760,5418827737432635313,12746513720437056030,17358200689864201200,12817006709428689693,2504609088440229672,12835975043460231723,17446710947065742008,2355919964299021282,622274458483734706,5787373978846790488,13065255543384177841,2690638491109539004,3869536689561010267,2644934917139673642,10642533842708729419,17294476916084339641,7854754802570410781]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_19 : List (List Nat) := [[w479,w3,w1,w20,w84],[w480,w3,w1,w20,w84],[w5,w3,w1,w20,w350,w302,w84],[w481,w5,w3,w1,w95,w20,w84],[w305,w5,w3,w1,w20,w350],[w5,w3,w1,w392,w95,w20,w84],[w101,w5,w3,w1,w20,w302,w84],[w5,w3,w1,w392,w20,w84],[w413,w5,w3,w1,w95,w20,w84],[w305,w5,w3,w1,w20,w302],[w413,w5,w3,w1,w20,w302,w84],[w414,w5,w3,w1,w20,w302,w84],[w5,w3,w1,w20,w302,w303],[w315,w5,w3,w1,w20],[w423,w360,w1,w20,w84],[w437,w482,w1,w20,w84],[w387,w328,w5,w3,w20,w84],[w388,w328,w5,w20,w84],[w5,w412,w3,w1,w397,w20,w84],[w305,w483,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_19 : LevelN true s24_T 6 s24_d_6_19 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 392 [13005067199734378464,6681010593475311548,6003669187960050961,1383415714289040915,3427766380619842356,85499978472776390,13423860648868360551,17634320312233669156,8876066377907444253,16104920669388942116,3816435045237409,7689187181213596422,14636121843627467602,3426082570646528544,13308736955390145720,16070643520288371240,11664153023644591265,13452027755431404021,11664194924482966328,2464235049527273654,10026211356341603211,6193650300969138715,16087454116619454642,17501039014076229793,2158433480824904477,4689429234525080395,12961699704652240149,3666224985041289408,7234605517425019667,3113784285499624294,9004532278481263459,16941962025644737640,8871587741995939398,4867537646365927350,6656980721861833443,13745573232318109126,2084]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_20 : List (List Nat) := [[w317,w5,w3,w1,w397,w20,w84],[w305,w5,w3,w1,w354,w20,w84],[w5,w3,w1,w354,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_20 : LevelN true s24_T 6 s24_d_6_20 := levelStep_fast (nl := 264) (nx := s24_x_5) (decHints s24_P 47 [10333703006620841414,2645786346890208627,4292968796184933088,3829602739222540297,2]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := ((((s24_d_6_0 ++ s24_d_6_1) ++ (s24_d_6_2 ++ (s24_d_6_3 ++ s24_d_6_4))) ++ ((s24_d_6_5 ++ s24_d_6_6) ++ (s24_d_6_7 ++ (s24_d_6_8 ++ s24_d_6_9)))) ++ (((s24_d_6_10 ++ s24_d_6_11) ++ (s24_d_6_12 ++ (s24_d_6_13 ++ s24_d_6_14))) ++ ((s24_d_6_15 ++ (s24_d_6_16 ++ s24_d_6_17)) ++ (s24_d_6_18 ++ (s24_d_6_19 ++ s24_d_6_20)))))
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s24_l_6_0 s24_l_6_1) (LevelN_append s24_l_6_2 (LevelN_append s24_l_6_3 s24_l_6_4))) (LevelN_append (LevelN_append s24_l_6_5 s24_l_6_6) (LevelN_append s24_l_6_7 (LevelN_append s24_l_6_8 s24_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s24_l_6_10 s24_l_6_11) (LevelN_append s24_l_6_12 (LevelN_append s24_l_6_13 s24_l_6_14))) (LevelN_append (LevelN_append s24_l_6_15 (LevelN_append s24_l_6_16 s24_l_6_17)) (LevelN_append s24_l_6_18 (LevelN_append s24_l_6_19 s24_l_6_20)))))
def s24_x_6 := toC16 s24_d_6
set_option maxHeartbeats 0 in
theorem s24_n_6 : 403 = s24_d_6.length := by decide +kernel
def s24_d_7_0 : List (List Nat) := [[w5,w1,w6,w20,w84],[w8,w5,w1,w121,w20,w84],[w17,w8,w5,w1,w20,w84],[w8,w38,w5,w1,w20,w84],[w8,w5,w1,w20,w242,w84],[w50,w8,w5,w1,w20,w84],[w8,w136,w5,w1,w20,w84],[w8,w428,w5,w1,w20,w84],[w8,w5,w1,w20,w84,w306],[w362,w8,w5,w1,w20,w84],[w8,w377,w5,w1,w20,w84],[w8,w5,w1,w20,w164,w84],[w21,w8,w5,w1,w20,w84],[w8,w5,w1,w20,w84,w326],[w322,w8,w5,w1,w20,w84],[w8,w5,w1,w95,w20,w84],[w8,w5,w1,w20,w84,w303],[w96,w8,w5,w1,w20,w84],[w305,w8,w5,w1,w20,w84],[w17,w5,w3,w121,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_0 : LevelN true s24_T 7 s24_d_7_0 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1283 [4255263179250957755,1377844267820190989,13248386796028369711,15262373525887629275,3454810458812240846,17127433189695881980,427208507741024464,13503214406801034160,12682224855555600624,1554851361281129243,9318144534004449777,4268005325427181619,72058693779382416,16163684311239753984,12806862955774455823,1366983289284442907,1130403760024301712,12682174965397610736,2162588786491305995,1093819520506852639,2102919750724054540,12469411324649684760,16941082389773291777,1080952217999183537,3320565806056689676,337623549023675,648888551408354104,738038741446715,571957199920758971,16147639283534131936,9573768903845155857,1157120551309414164,1081724487276171521,52654860699767130,5837035115972866384,16235573420119561472,649556905994752819,36063846954360891,16145413460350471088,15857702100806066306,8354216007018096625,796867818138112257,5787191430412831747,5626426399398056016,3508616049265938739,1519353482521391883,10392904621984070129,4539641274946483168,9507908122911375374,1612030689668014048,17370930268148009779,80784486832414795,5844464027438350623,284031942290422545,1514846579243422176,2464350671537706240,9037527995696227203,4353132901608175574,1277857289921087126,437136338589999035,13248389099165965329,7763659839025146811,18285982613538322107,7595355271921186402,1098629889938146876,4577335139427541238,14829514591855927473,7914719542437657597,3439362238999025373,13481067067626184477,9059973320650323643,9291558559498070966,9037528021072017199,879152687259300022,9445098501209895830,3472615744880239491,13527524338308739249,3508506239664108299,808887664839275275,7578357177231913139,851498157847331388,17489161634690674870,12836028300537085313,6626726256926162283,13953272808616386738,17778918147257733661,12829554375519875657,18162486121165739504,15409389200538017629,2729117464097103813,3251318524659039243,10216613602903323008,17762075965583831218,15131475858309692369,2243039669724587135,11669405026890068442,795743790562329668,12737036475153040396,796172910548717760,3693940720503181067,3546724391834562739,2590776155983360304,13524517896900883211,803031322532198352,810844794764964687,796172909779399124,12899174730104357043,12734966644295725243,211863556030412240,867800594785176332,15196134168552344627,1011958665776455115,2097993578523439283,31263616747356626,4681526070100818866,2460612598655136955,5675047760132251116,1089078094877302252,12863490270233177988,17601210225737287152,17502661658687877746,537911071217857697,4285017660040731392,16146213985756609504,2308447030023449]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_1 : List (List Nat) := [[w38,w5,w3,w1,w121,w20,w84],[w38,w3,w1,w121,w20,w84],[w50,w5,w3,w1,w121,w20,w84],[w136,w3,w1,w121,w20,w84],[w5,w121,w9,w20,w84],[w139,w5,w1,w121,w20,w84],[w5,w3,w1,w129,w121,w20,w84],[w5,w3,w1,w129,w20,w84],[w5,w3,w1,w20,w484,w84],[w318,w5,w3,w1,w121,w20,w84],[w318,w5,w3,w1,w20,w84],[w471,w5,w3,w1,w20,w84],[w5,w3,w1,w485,w20,w84],[w486,w5,w3,w1,w20,w84],[w5,w3,w1,w121,w95,w20,w84],[w305,w5,w3,w1,w121,w20,w84],[w316,w17,w5,w1,w20,w84],[w443,w5,w3,w1,w20,w84],[w5,w3,w1,w20,w487,w84],[w488,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_1 : LevelN true s24_T 7 s24_d_7_1 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1242 [12323826288601968640,14627904893767851,7712049188467376379,1130403575459020816,9331811832015339440,9194089203346386433,18122206103475395258,1134823815591820086,18125283140367937456,7956486219422699440,6051175551443173185,8132334412572229512,577310703626514603,12321849680176655150,1953068366862237952,5843228192458887553,18091372111566690065,1472414359579866421,13069078791837389041,13911403817477411070,1518015671530746675,8611788576205788177,379410946388721079,4268020307460114165,6007378965926977243,15818035230781922131,958944619806788910,6608188831401171771,94673032294322399,3727603566739719429,6354959844836462353,13164353227385539377,13216781225277025046,7743084907229171942,17383382030550240619,5722785496698369940,10340045084872587963,1736156740217559455,209051078855896456,5697453161109059435,15254487875631284501,8553992489654758802,17370804235883974251,11469412276757299720,16860842664477768699,5842595135971311496,3832867938164101457,10753210187891621397,3701420353270649781,2440706031140055825,8622988495804248406,8132865069465782263,3712468810663424171,14407273256768443352,15761119301479502165,5740870281297073123,12360155641582784859,12956931421799889584,12356386112669586387,4912092665811218446,4749806480652123428,16911440029809291540,1521735396838728659,4268024406079519569,1234853998101967585,6004232137913487637,16240881607737852897,3546623337691616050,3581391340622250801,4259888280032711480,3972794094645916563,11327288712099951517,3683420591358156323,2492066341122549032,4189003109774801723,5862021045268140514,16222869527801967921,14179726515811529505,18196019483633396866,18166537726265663308,14821590125248052252,18012173450812548996,5210277586023899071,17524239711230634122,17660162693458861158,7425833094468136972,17873364505535349366,9640456949953671980,11307495552289017436,10287044156195457103,2161375469701209117,3142152766819173458,265712619446280779,13672049207035362560,281479271743501,1995622481586241025,12673725225437475259,4259843611245616625,16145412017169141904,16150785614403973809,17487299693603369039,1153203050299281210,1256908989331144720,76843837143560560,266152436399408132,1662135361523960089,1346876597499592766,12683175110547021314,14844427333309304842,2181407665705147908]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_2 : List (List Nat) := [[w5,w3,w1,w34,w20,w84],[w489,w5,w3,w1,w20,w84],[w5,w3,w1,w490,w20,w84],[w17,w38,w3,w1,w20,w84],[w17,w136,w3,w1,w20,w84],[w17,w5,w3,w1,w95,w20,w84],[w17,w5,w3,w1,w20,w84,w303],[w96,w17,w5,w3,w1,w20,w84],[w305,w17,w5,w3,w1,w20,w84],[w50,w38,w3,w1,w20,w84],[w38,w5,w3,w1,w36,w20,w84],[w5,w3,w1,w36,w20,w84],[w136,w38,w5,w3,w1,w20,w84],[w136,w38,w5,w3,w1,w84],[w491,w5,w3,w1,w20,w84],[w38,w5,w3,w1,w20,w84,w300],[w38,w5,w3,w1,w20,w300],[w5,w3,w1,w20,w300],[w298,w38,w5,w3,w1,w20,w84],[w298,w38,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_2 : LevelN true s24_T 7 s24_d_7_2 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1109 [8075358821142298640,1157707683018575537,4256941311543414801,8144971633774333072,1346894047609975057,481703692110459409,707069198371666718,16189561188701438976,9110716927107109,11538908419768455169,153406198803075329,2955401747648545714,2819577860673642528,730185938849898002,1978021991555584,288247645694787591,16145412558393576046,6409905805347129015,1062481180258269295,11534845714121011216,8147417518735167745,4324511246724239360,17908967843005465536,2064634336075787430,9351126277729287196,8858599441650688076,12876421304394129936,14179631809489329954,14178679006671470850,5509256293899058179,6596359256379448167,4807326484831891291,4877173136962989836,731768054857485044,13295007700058574939,6559431045588431671,14245947430458298384,8482348869671213832,16553173343653967478,1373909048959023552,8340672763647754673,17849935440132814694,13849095573584660237,3628481058383798448,6595644229219485731,2385129892837035806,1232651349050289953,13215377425099131023,8133321003548210613,9375909566107009582,12877113406993690524,13920599020308574905,5425613782986300549,25747219687612060,3315825828140286896,12818491404976422410,12712428104142523297,48130304908464246,4346227738867407,634776717507092587,17777080379305078528,8133231033988311960,481892513114943503,72340200386229936,7740373971747473073,13874623136860976640,14928987591519800328,8439166359651542713,12173901286522956642,1360157578880416943,4613964303980478384,15490131480982590176,16145686207907553024,12719071474424483857,3824986633628826382,1504294694382723125,86433571432044000,16070817852169403166,428405464426876497,3034049177502896096,218337600752377950,1733305325149812814,4471422994580768768,12406871307173019816,2159115841442806472,4705821707041689382,36040616780168672,16147671788380618127,15778045446672361204,18068970072927945184,7052545253658569974,108331644687546617,12718306824051241200,17928741102454047417,698252057731143693,14758203671368544299,9922189439737705146,17776517660391899824,14946895500844656157,3318466288421989382,13105504605548052575,12019631781277384876,3317497102482337838,14969404317783412588,6845486204002762759,10114533005863112192,16284043887328]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_3 : List (List Nat) := [[w298,w5,w3,w1,w20,w84],[w298,w5,w3,w1,w20],[w38,w5,w3,w1,w20,w242,w84],[w38,w5,w3,w1,w242,w84],[w38,w3,w1,w20,w242,w84],[w38,w428,w3,w1,w20,w84],[w38,w5,w3,w1,w20,w84,w306],[w377,w38,w5,w3,w1,w20,w84],[w377,w38,w3,w1,w20,w84],[w38,w5,w1,w9,w20,w84],[w38,w5,w3,w1,w20,w164,w84],[w21,w38,w5,w3,w1,w20,w84],[w38,w5,w3,w1,w20,w84,w326],[w322,w38,w5,w3,w1,w20,w84],[w38,w5,w3,w1,w95,w20,w84],[w38,w5,w3,w1,w20,w84,w303],[w96,w38,w5,w3,w1,w20,w84],[w305,w38,w5,w3,w1,w20,w84],[w50,w5,w3,w1,w242,w84],[w136,w3,w1,w20,w242,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_3 : LevelN true s24_T 7 s24_d_7_3 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1218 [2956898693386736128,2482083896036061755,369013839970312770,18226631192131059840,144718209520640512,7789938728293638658,11737062486960972330,17446947168290087586,26751298942691101,17338977326574088944,144219811094659798,1504350838306008066,589981935863877648,1156315697068941744,72340172839182352,7716550592244461870,17414858464868663297,6157334101403421,6004163829746982401,13194970893229290208,17301170656037046772,13041087790681741085,1446799248498602255,7626343409717569,16184562688751971904,1112916452680138891,12024765065727968318,12807318941155859227,3111992844388011185,7209682504515383808,74890017059635456,2159500972587356081,9358199651303321352,1635113152260857873,589977053062629908,15055533726332092960,72058762285875456,18143639633016815872,2157729979606806688,1967145168718711608,13668284260710807008,9358212547111225778,12739289921673362612,14634670881944685324,32053704689064907,10376424512283598699,1130169439588835472,12682267521214177054,17645200225723237366,1130482800003176221,9358313028587642475,7253972446960164343,17794200284146612038,6864693214623874907,4630843996026661698,1130679945247005456,5378541963479096939,8102276406190304072,18086609049484204208,12342827953409030912,13166783046629148260,6614932152039577462,17597830904663748303,1459565862845364237,9358375463422946218,7742363043111640571,17502381418819565419,16069690865366357789,1006941057362922881,9261716969804761160,18116692639426809872,2159624146398154672,5206884508331269897,17847767983652937208,914239188165675293,7750607065162304272,2765961255413589066,8869309441665054391,16126079707650882395,12804133326313223552,7748084780038343441,18054697938986510955,12725936588238892074,13380962841771778306,6048839246215389858,4936237668664149135,12752818003334970552,11713764458875546383,2613362744371725448,4013744979191139340,5229206531969071139,4852901587758715359,4684029528900115252,18108891054672089567,7757652796933148592,10511203145196717748,14779517073487948,1878476034191632923,7749124834641772571,10338893381821678024,3040690070219375867,4865849437287478410,7497922191319309108,916628227861519866,17780123435310107408,13998344621343955229,5214173295697211086,14646315304937580786,9530976896658686964,10961192820567826379,595682453737461492,1153306341696319918,6139867762393421280,2212746334556984593,2211582168905626939,5972128471787984363,3761421861535158609,86872]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_4 : List (List Nat) := [[w5,w1,w9,w20,w242,w84],[w240,w5,w1,w20,w242,w84],[w21,w5,w3,w1,w20,w242,w84],[w378,w5,w3,w1,w20,w84],[w5,w3,w1,w20,w451,w84],[w492,w5,w3,w1,w20,w84],[w50,w5,w3,w1,w389,w20,w84],[w5,w3,w1,w389,w20,w84],[w493,w5,w3,w1,w20,w84],[w5,w3,w1,w20,w358,w84],[w50,w136,w5,w3,w1,w20,w84],[w50,w136,w5,w3,w1,w84],[w50,w136,w3,w1,w20,w84],[w50,w5,w3,w1,w20,w84,w306],[w50,w5,w1,w9,w20,w84],[w50,w21,w5,w3,w1,w20,w84],[w50,w5,w3,w1,w20,w84,w326],[w136,w5,w122,w1,w20,w84],[w5,w3,w1,w251,w20,w84],[w494,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_4 : LevelN true s24_T 7 s24_d_7_4 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1164 [16068844570243564880,1514618959873183089,3679748008660835025,16797847910773230289,12817298061526046096,5959130891634819889,12466262908755509505,5813306008405875408,5787144562103550032,4611707123381916641,382829106143179827,3583371801810714628,1282703725727650227,12804040603432246550,1670297875111365146,16229593793141388209,1346876598887977329,7234115939432640018,2631415403331544164,4049926299548090930,17447564063926137136,10537078647421073693,16317530403248350002,2315610259238032177,2466654440844829507,2671326426239767961,1519140592204128882,16290123712543413269,158508014895178549,74215981397859568,4963154805927053834,9347989248803580843,188870225002765195,12684294894869588736,1155769175321145466,13452711543951108880,4632237774366007306,6821628226291384384,13125942387598785210,4259847402684594354,189677880545939600,9080609256675215104,9151350031484481026,1297221430508814336,2431664660299129344,10392945660935668226,5340691307327783426,4747404391387292274,1504368430396867106,12970716577970278416,288260166314012954,77089028234641152,302728403834962177,5854118618797825808,3314931891698880849,12684939901050032945,1441329860997480462,477908233617686558,17298802811315806532,1171006547816643101,94014721440093204,2157507895560766721,1157442765140975640,4691246794463194628,2162187278133261280,12682156206871019639,11664042650863861762,1972020192379350535,13206353369126486452,4616482387521534650,4735687956506559488,1057009914336068447,12370106584565195803,3470929544866898743,1189859084663126176,1949683722444581648,5305767622158785451,12749322301765011528,12904220311885517139,12748283234275045712,2157225664704419086,16933834770235097194,1383415438726074032,13754399056856187704,7190299931995347219,11664145009508337212,12763484405731787034,11664191892860571922,12837890696995476060,2476313349577986995,5859505401562802034,6782740255072145745,2465775922731422259]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_5 : List (List Nat) := [[w5,w456,w3,w1,w20,w84],[w136,w428,w3,w1,w20,w84],[w136,w377,w3,w1,w20,w84],[w136,w5,w1,w9,w20,w84],[w136,w5,w3,w1,w20,w164,w84],[w21,w136,w5,w3,w1,w20,w84],[w322,w136,w5,w3,w1,w20,w84],[w136,w5,w3,w1,w95,w20,w84],[w305,w136,w5,w3,w1,w20,w84],[w5,w3,w1,w449,w20,w84],[w5,w3,w1,w20,w458,w84],[w460,w5,w3,w1,w20,w84],[w377,w428,w5,w3,w1,w20],[w428,w5,w3,w1,w20,w306],[w428,w5,w1,w9,w20,w84],[w21,w428,w5,w3,w1,w20,w84],[w5,w1,w9,w20,w84,w306],[w5,w3,w1,w20,w164,w84,w306],[w21,w5,w3,w1,w20,w84,w306],[w395,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_5 : LevelN true s24_T 7 s24_d_7_5 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1351 [3546623336077529859,4261024355000727601,2824364133602005651,16869905733107459120,2558935268751259106,9493728994703979294,228331951298188051,4828879710218879211,17568438650563277632,216647887164049421,1959940066471711153,1247801752059318613,1375052623346996501,5842835486423457461,4474347193884546321,1995672916756324156,3580699451852906291,8148438295296744248,2160055539392385045,2158091921695703051,17367376617509572842,1513227135730442144,5791525625099575040,17339123767494897329,3687073637378093216,4904970807086920159,1563148653360673047,4900220977789813019,4688544840090194357,8174404147836752193,17333036999322828907,4184148528369191709,1260115168950608291,1563148294100263391,2169121906241696794,2788255226756993300,121967867723873061,5346875571794170202,8223878306267783588,2454843856041744145,1967539228022738417,2036937860717863195,16081259278429970376,13086224125526838177,3142153002844954642,10878524855258743336,5208509390526617680,16985341330645261083,10024434118407360176,4842570486692838049,12688123667600760708,4841732102701363214,6638955395270845512,3108129467001512415,12031445862532721483,2160068981474149448,3761816766778565691,8286676103805272192,3495642095663739648,707816236684149296,2314895304342649632,9377393988275920944,3977303219129528799,216313536818913847,1412793294840348675,16069550491604792064,4270452593370868913,3332716678130938768,158520653866546231,3653337540904296960,649559587798724610,32009232076454697,576601640840475184,157678969724874800,144691885669003743,2459865491527303938,5926176374529204787,71504187540787794,625439464902237697,1288079937736929582,6129774224184710112,16189066244287569409,12817013680860301169,18365696935716651020,1950096984840927773,442252567757662673,229684180200994992,6567147730686910466,1271222867224585293,1564351789954662623,382821477750250909,72070916943581269,16235846104120624385,8436773804220445681,796868900704423697,10384207764702429875,16081002639567982613,16073717965238768321,1274888474335380673,17649995153504600638,12275424000206807313,5862593738575127569,145610613347194129,2158116156061325856,1783952215080039020,1232229136998682901,2148605273630302555,2157531084430709018,1282432961020386220,4256307509682312404,16077309373257453883,1157731941329475777,13117688042708598295,1237101953577836903,15861103632045290929]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_6 : List (List Nat) := [[w305,w5,w3,w1,w20,w306],[w5,w3,w1,w307,w20,w84],[w429,w5,w3,w1,w20,w84],[w5,w3,w1,w398,w20,w84],[w5,w3,w1,w20,w359,w84],[w5,w3,w1,w337,w20,w84],[w362,w377,w5,w3,w1,w20],[w362,w5,w1,w9,w20,w84],[w362,w5,w3,w1,w20,w164,w84],[w362,w21,w5,w3,w1,w20,w84],[w377,w5,w495,w1,w20,w84],[w5,w3,w1,w380,w20,w84],[w5,w3,w1,w20,w430,w84],[w401,w5,w3,w1,w20,w84],[w377,w5,w1,w9,w20,w84],[w21,w377,w5,w3,w1,w20,w84],[w377,w5,w3,w1,w20,w303],[w305,w377,w5,w3,w1,w20],[w7,w5,w1,w20,w84],[w5,w1,w9,w95,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_6 : LevelN true s24_T 7 s24_d_7_6 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1406 [16081827517873408770,15122976558891610049,12845938171007936944,2172065751720915428,802961861900361483,5447960426460422322,5448030962885457082,5412515285636865867,801500954978130763,2380734106711235903,12766325847072251503,17874210518200159001,14486737757679104961,1203220522409902259,2159216338460810743,13969903952729333581,3106528340659481372,2098107536465669019,12876558461876484530,12971529183701048825,6709787787015047491,14124461894900216132,1446010490470011969,4921341426906370481,1950816481672519233,3386716875252740580,8142632371368296462,2158578824400343056,267559812563523181,1288164736320145609,12766404758713275981,15122916554357570402,13237688314341955352,10018258350070039991,1059471898242450432,5319277845886835499,4271949793170818052,8407409008415343760,3110610466694788164,1449108132088250395,17505493473317503668,1060597815332112384,7898047296297238656,10088503930100981232,720730491481526331,18289645263119909040,15123084378880470301,2170161972465608408,1603855524749791,3142151005444709531,12313117487246908190,1519143629579358688,8205591587486437344,33528536868277504,17293995321057120400,279750315429907741,3552518569026661326,1953202362166151091,12989607673629984356,316853253702803365,10439081488476166918,5556053373761902066,1271380777766093389,6927296381176635178,6559686844260857264,13206353584319176182,6582986454670106469,16077320660894686708,5594033825442239201,6585937833643684369,13030270112606542609,2472795413269320277,1153517483435106897,166634630831998208,216737939716112928,16222567853863412193,2157524873809027361,2382985990846406968,7102523043126284603,2383003512433074786,1308262564954902802,2718170724540884759,2166948251145200095,1171239386597298500,3089996294586014529,10681176311969497620,5123937350053007842,4891498726324913940,2166407491678903844,4263048443837751323,2172731604117101425,2332629460499866032,2166798726873780447,17743938994863976730,17445574179200097821,17158145145381708387,1525068507021189506,689333691428706129,16073733968776786201,6133355006286453473,6089393362543117648,16222566947073556816,2242812337221415713,2526270846030443265,3395135274031903199,145610683204099862,4049846430570978080,1715098629500178986,2160058479521567089,1231085655784280558,2534166746146869531,8972171142014140984,808440678931700611,4049215075054222392,17344069164753608576,2428139871034019613,12088144944648389131,145791816702310524,10313955501412581922,2173688488507956769,5412002571240548127,12805058523798827562,12949697070247811492,17320595612777593603,10312663150502113053,1143016901956665296,17366357209723011551,14978058933261831197,11465601550200393692,14767830665059299807,16095104396442072258,2157265822023666161,7502417678022078943,13991324095369648923,16140652526629757153,1958023669669347330,11512839069179726892,15203057212811533661,3310724254551687109,2369652079354125584,66271]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_7 : List (List Nat) := [[w5,w1,w9,w20,w84,w303],[w96,w5,w1,w9,w20,w84],[w305,w5,w1,w9,w20,w84],[w280,w5,w3,w1,w20,w164,w84],[w280,w5,w3,w1,w20,w84],[w281,w5,w3,w1,w20,w164,w84],[w281,w5,w3,w1,w20,w84],[w21,w5,w3,w20,w164,w84],[w5,w3,w1,w20,w363,w84],[w431,w5,w3,w1,w20,w84],[w443,w21,w5,w3,w1,w20,w84],[w21,w5,w290,w3,w1,w20,w84],[w5,w290,w3,w1,w20,w84],[w471,w21,w5,w3,w1,w20,w84],[w21,w419,w5,w3,w1,w20,w84],[w419,w5,w3,w1,w20,w84],[w432,w21,w5,w3,w1,w20,w84],[w432,w5,w3,w1,w20,w84],[w21,w5,w3,w1,w20,w84,w402],[w472,w21,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_7 : LevelN true s24_T 7 s24_d_7_7 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1158 [4247421162786337659,12912738739778947852,206931400020849458,4917981313466642739,8877355158703130548,13238105375984024411,13890240393446814389,6930462242286650160,3310912272834147219,3652934055041903392,8895457069445098283,10633212796284875611,12876551424328796940,14105025477583680311,12890176487975497904,4014316616789570992,3508516047848257459,16080994391202775731,17375309772162774786,6673254689898795053,3117003147758542119,5736561507121885739,17063890437708040648,2158430943560146412,2157834639944888891,11253132848644891167,16051651844905747036,3310905162506039841,7740408367255268208,1971269433931822775,5049738832712496196,289474383818985568,5353209215575133803,12713726658058891744,66154346173628422,545180746038379184,12817426922109692750,7053000174711041542,7743683448019165007,3320350409862743729,2180042503461344532,5842650008259739921,8447410472773816635,5771177236903302417,9875817912333577010,4689677750088323349,4337861739460909109,10045479368669737697,4907631350837572070,13448228313529978726,16462757007018313281,14033888179862783650,2315167049357378756,13106121575149723454,4954737917944342819,5484864435018441924,2603769064239251938,10561569085334822990,9364358299006411698,3009497595661149634,13119291251092767886,6585970307627691626,17396001145241600735,16624580653377241133,7556480383404138336,206908713325694571,1006752154380211484,3742541803749608345,15425335878191669643,1563214898948806429,2167640092478376734,12114103903181689109,10753253480875627797,1680143201676400913,2678288632586965335,14065801328067855329,482319688432561683,2157537402235478497,1518171961995735466,3702259259570052886,1231190335092298463,12684600637285339142,16108022565605914808,13454299808905344018,16116331071505373050,12361127171689018642,2163437420231232270,48139933446082619,193655265014345840,5412752672465748480,1359909702867793376,1597483242186733751,13159850111721876977,3312098656178103733,16094566297595437617,1953223483318496018,4260442773161294006,2716273941498991250,12806597307720556366,7117425250119443105,10030589690838688738,7473636620088953183,2371341687475855195,17578076402874061535,15615259237531373869,10050780357521532012,7461195827191178891,8392661036399823719,4494630769580449380,1359862137317248106,16094566215996624484,13309926196187287842,8]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_8 : List (List Nat) := [[w21,w5,w3,w1,w422,w20,w84],[w5,w3,w1,w422,w20,w84],[w21,w322,w5,w3,w20,w84],[w21,w5,w3,w1,w95,w20,w84],[w21,w5,w3,w1,w20,w84,w303],[w96,w21,w5,w3,w1,w20,w84],[w305,w21,w5,w3,w1,w20,w84],[w433,w5,w3,w1,w20,w84],[w366,w5,w3,w1,w20,w84],[w305,w5,w3,w1,w20,w326],[w5,w3,w1,w301,w20,w84],[w434,w5,w3,w1,w20,w84],[w5,w478,w3,w1,w20,w84],[w496,w5,w3,w1,w20,w84],[w5,w3,w1,w20,w435,w84],[w5,w3,w436,w1,w20,w84],[w322,w5,w3,w1,w20,w303],[w305,w322,w5,w3,w1,w20],[w5,w3,w1,w95,w20,w350,w84],[w5,w3,w1,w20,w350,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_8 : LevelN true s24_T 7 s24_d_7_8 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1403 [12865413241844400863,13310584075461070328,3311753809694672322,3310580273495858962,5064500891795452210,13958278242082691958,7382604449042248117,14539240298529328011,1953333122273650121,2173482573183709738,11252083316980093499,11250708046837195378,7108055091726414306,7233544729889156598,8583410171057803999,1957767031522548583,7231403512762358634,7678883163354280372,6565018666533734902,13140203772555434843,16107171320975565233,2478178055760234258,3183044873594238151,1004910414941829298,16114233706803396537,16115698360765433265,1964348082477627922,12629700515876002587,13237277824259765043,14162451607726991543,16115485544484585289,3311293711331050786,13678668386811546482,5161609751338187591,2181348542481983335,7095200699414623323,7665609553725167026,17526971004576560923,8897780396264161581,14487510629032343730,5167235961303463951,10035625556091974779,8378494667048686683,10049488742323086439,10035643136386803896,5129391734816189218,6649770166931861983,12989685039988061252,505441718137200133,36029071904211101,14988078468156125296,16185178409289670153,9455480260466416918,4256347607493464341,1531528923980068155,1225952660986932721,5841539619321745685,3112360167517724145,3678045873192582677,3312459339422425355,10048342973519921826,14709565189996115394,14025881256400576292,10055140617317108165,12871901228885027720,12829392710018017728,12835975117550652194,16108139101941804537,9925664249530416784,1733361248500468780,2157666083854557919,9417792672050948137,13731720644164061996,16109573498159993011,3110595410732826256,14000691531028573195,13025189421669205186,12809575320159367874,3252407739653518530,2512897602259462988,10706247361325252685,2442204598531212212,6649176852160345204,12818433240219819164,71575751349154481,4805873083542625436,2671021129830834725,2681087985332588881,1420209558302440210,1247553030531912023,1301864992665448788,3611343962050280481,2162065230066823715,21681285635280955,8080352665252397168,16143731138713616400,1648402254905869524,2861951945086914893,8888798874112574530,554359688887796452,4766980706854106132,4270452869330322011,5166159375340611963,13005066943738444612,16319773093756894071,3133176817643927475,8875573479811707506,6582990622001140144,12837431240687729275,2717274314812592563,13221194297379027803,8895139742760809911,1980307694467658843,2461137698046049115,9393236836496399227,2862638664128782971,3030344598480968571,8888798874146114315,6591998111894319546,2428138780510696027,6591962583055839755,13238150199467801371,10243199256149850999,1382026904389234215,3341422615581017826,2495471082515766364,12156835772787647132,16077332396638347906,9375405641858690545,17494281274161754717,8299555909750973229,1247846892747011227,2472847081406272789,1004884500593063203,10753210192952685202,6281978541170561973,1519290951776933713,1523187740155851265,9475]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_9 : List (List Nat) := [[w101,w5,w3,w1,w95,w20,w84],[w101,w5,w3,w1,w20,w84],[w5,w3,w1,w95,w20,w302,w84],[w5,w3,w1,w20,w302,w84],[w305,w5,w3,w1,w95,w20],[w5,w3,w1,w95,w20,w303],[w360,w5,w3,w1,w20,w84],[w360,w3,w1,w20,w84],[w437,w5,w3,w1,w20,w84],[w437,w3,w1,w20,w84],[w328,w5,w3,w1,w20,w84],[w328,w5,w3,w20,w84],[w5,w497,w3,w1,w20,w84],[w498,w5,w3,w1,w20,w84],[w5,w3,w1,w438,w20,w84],[w96,w305,w5,w3,w1,w20],[w305,w5,w412,w3,w1,w20,w84],[w5,w412,w3,w1,w20,w84],[w305,w317,w5,w3,w1,w20,w84],[w317,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_9 : LevelN true s24_T 7 s24_d_7_9 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 1248 [17884602450785213474,3326387998322863226,16078600683342923679,2275212754191265521,266240290331984430,45930931902155017,72068245557870704,157071497549971968,16132451188634323998,2243505247785329698,3665740078508471497,17636808278760677161,13970759925402631965,8269272119641907746,16331225723235917602,5488804374475574773,16116809793846693734,3310252794605074609,5517180170950877667,2748925056655557343,5488795208972932667,2505741000918393542,6568267146473030850,7074085048684589791,16303632847604970183,2935062070211813873,16078446889060740594,16438750186868449538,17909451770728432161,8727400494923942794,3324855130883631076,17522936758805996580,3311452232500945547,40597522007335428,1970359314395289,2164457572980686852,612258671759392770,9223442407125682222,16163170539148587488,13052240154757826753,333511581562680117,9241486525283446256,16070056360498803376,289360693983920898,12877398970426743556,1420060310706435506,5843231072771987857,12908725166458754833,1249081352394912082,1518017712527634609,1550106066026044913,16216111157094732467,2607004403445011250,10511142243469942593,17600117855557331738,1445853577938557453,3119223989467554527,4277118352886313060,7225527976831915579,7113355791530608567,2663429070763031339,13238122057463871412,13238249432710454773,12998799057803240549,13134262607024885237,1359916093113334631,13093700774635354047,6594874329149192117,4918738981571137012,12876554076624458463,17596954285812277061,3334962990037649693,5900089531728704555,1527091195997918481,11029761044033655475,1250337483499443125,14114603574597005904,3319631426347970995,4259853409562243379,504411984485191824,2305890288347906304,7928803611058932960,3580840204893363035,10024843969956467123,1706971325789857403,7357610184912515514,10825362006297917019,3110692647735794538,8875301540965276539,8873911745349400107,13094129842796344423,12875864861433962935,1957698329372208033,3324822136739705530,9850011150918476836,2811054592501528463,9404169003783569988,5630397995248725536,5630821442269345832,5027779561794968872,206917237366632990,16078169687874218024,5859483630397642912,4268025022878274577,5841545933838946709,222123250259415063,2536162391685665317,150908190529364449,17470639372419326592,8035598168745984568,1797758814634526156,2614496869451494626,16080387101877518815,649558347508493090,8070613457276254985,2162042344545730560,17645272724689389042,631031884679405596,2919038642372710254,10306]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_10 : List (List Nat) := [[w305,w5,w3,w1,w397,w20,w84],[w5,w3,w1,w397,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7_10 : LevelN true s24_T 7 s24_d_7_10 := levelStep_fast (nl := 403) (nx := s24_x_6) (decHints s24_P 120 [14403202298972220914,9849776052462115877,5631948129931148399,14018335528830153284,3415604344280858153,12709545775083183144,12869913295251955480,7183920640177612213,7333235005454695209,5077177622423823428,12979980354107635268,37]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7 : List (List Nat) := (((s24_d_7_0 ++ s24_d_7_1) ++ (s24_d_7_2 ++ (s24_d_7_3 ++ s24_d_7_4))) ++ ((s24_d_7_5 ++ (s24_d_7_6 ++ s24_d_7_7)) ++ (s24_d_7_8 ++ (s24_d_7_9 ++ s24_d_7_10))))
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := (LevelN_append (LevelN_append (LevelN_append s24_l_7_0 s24_l_7_1) (LevelN_append s24_l_7_2 (LevelN_append s24_l_7_3 s24_l_7_4))) (LevelN_append (LevelN_append s24_l_7_5 (LevelN_append s24_l_7_6 s24_l_7_7)) (LevelN_append s24_l_7_8 (LevelN_append s24_l_7_9 s24_l_7_10))))
def s24_x_7 := toC16 s24_d_7
set_option maxHeartbeats 0 in
theorem s24_n_7 : 202 = s24_d_7.length := by decide +kernel
def s24_d_8 : List (List Nat) := [[w8,w5,w1,w20,w84],[w5,w3,w1,w121,w20,w84],[w17,w5,w3,w1,w20,w84],[w38,w5,w3,w1,w20,w84],[w5,w3,w1,w20,w242,w84],[w50,w5,w3,w1,w20,w84],[w136,w5,w3,w1,w20,w84],[w428,w5,w3,w1,w20,w84],[w5,w3,w1,w20,w84,w306],[w362,w5,w3,w1,w20,w84],[w377,w5,w3,w1,w20,w84],[w5,w1,w9,w20,w84],[w5,w3,w1,w20,w164,w84],[w21,w5,w3,w1,w20,w84],[w5,w3,w1,w20,w84,w326],[w322,w5,w3,w1,w20,w84],[w5,w3,w1,w95,w20,w84],[w5,w3,w1,w20,w84,w303],[w96,w5,w3,w1,w20,w84],[w305,w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 202) (nx := s24_x_7) (decHints s24_P 1420 [1116205053520711227,18383557318806417910,9048847720666640322,17857106211434386463,991059302585405218,1089432224561617677,17412026472656219773,16700464365187897523,4255230618026356945,15974511629910538715,17719361020296748464,1467935929771589383,3393946770389044543,1004434105045672958,12725296713812360122,17333213010994204531,11171655320448659715,224899305489621233,1159165663215941495,630658147643623455,17897291681662288012,12739009821739810579,5184944375385884931,1060614359395034608,12728854479753574191,16072326405309832185,805863794860342688,17777448312763707643,17455676111596707797,8645256547461623936,18090292162067755259,13294462340158918576,2248693359661807094,15072408957285778683,8790568895181325306,1744017517756646132,12484307971569537304,4258456581088955092,1448704070883211693,1981327733033472623,5209119940549757464,17312947042874636024,12722827530627768068,8840635391440189187,12725946862113096436,17433448042627694505,9436172550956269312,13404769704410019151,289370161139318538,5740895432530920452,12880070570729450168,13743274782760022974,2107432077624587198,13038442149745468407,3404417818599037368,17402456190283071164,17613390071381626659,16999691051794561124,1999347129707838111,1053711316052729624,8087067490195119003,9741012891308452856,2747723011053658591,3386964265368551327,11493337015451156480,214469204974223241,144680399881053807,2494292760876195074,2376509810153878152,13816904521062281953,17409574693406094009,17815981463417507760,8354941742905507760,1806986608934910735,14920618089998126907,17397857358959422226,12653755523479101981,11212583945321183665,16112482785019638239,13187578268812512928,13380322971229560309,11181095344113986297,31789147305739455,9922197096771898632,1006773796353981519,15000083742151196922,12876553110172810484,2648005640591686069,4268271783315698235,17469993960351035963,17462982724863720116,17374627599260639225,17411329550538642067,3007366103991710216,2386662868885369119,2414726484479320351,8953006143153205122,9157209925718243703,8570859607061161977,8860244433751488623,17343607680086636175,5223927577445355508,3887860050402720244,14919012259103441908,4878687278249273251,8966454099630313289,4746693559320037111,6871640425761512267,18248424039077125622,15698877408815402876,11023597058390979516,5899605135385252319,15983751027786849783,17469451898918338813,5713646048362872769,15982674528867008125,12174892009407372749,18027864213618752687,16691168353339517709,9811984078503159025,10342994529870565855,3389982299325939325,10570997461590143674,13220800386315827759,11230563166816745913,17994610296772190687,12463066757947926045,10561569147296932594,16642412022513497010,1004997040500607218,17430938469562433339,8240280141064809012,3346704882649002558,8024050555753560719,6722482200986461631,14933905529746165597,18086332503453806372,3296541133660692671,16076859966010596251,2572058017348764848,2457876630149124553,11020999667883166967,11179281944786815564,15922957728820294158,822766702389497499,5718311453606616843,9903277839690007620,11189672829278338767,10307407428041047288,12982521206303416134,13349712269204470592,13380957260038298521,5311003689005544882,13146534645545694647,16089589722302373113,9922197136269227440,13290649757848924639,8265144050501333938,11202063825420541787,7780454008446050203,4577267125217965759,13270748592911873457,13766215393503670453,6560384746064158902,11194588763982984634,3006840906425510811,17599821739131270463,10561569146802263837,2342399533662020530,18324911286367406223,1089058961806740237,4715159099198643244,12029848094820723188,4764064096292630994,17992679805996360258,13381572124799573210,2611420665]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
def s24_x_8 := toC16 s24_d_8
theorem s24_n_8 : 20 = s24_d_8.length := rfl
def s24_d_9 : List (List Nat) := [[w5,w3,w1,w20,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_9 : LevelN true s24_T 9 s24_d_9 := levelStep_fast (nl := 20) (nx := s24_x_8) (decHints s24_P 33 [3600081941762612795,215099598505489143,4752339640020693519,2519503368619527739,15058927965555339511]) s24_cfg s24_l_8 s24_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 10 := lowSearch s24_B s24_l_9 (by decide +kernel)

def stop_T : Nat := 3978907155908984832
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,16,24),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[3,1,2,5,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,3,0,5,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,10,[1,2,0,4,5],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[3,1,2,5,4],false),(1085102592571150095,9,[1,3,0,5,4],false),(18374966859414961920,10,[1,2,0,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[16,18,20,25,26,29,36,41,46,56,60],[0,4,9,10,14,19,22,24,27,28,30,32,40,44])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [65536,262144,1048576,33554432,67108864,536870912,68719476736,2199023255552,70368744177664,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [1,16,512,1024,16384,524288,4194304,16777216,134217728,268435456,1073741824,4294967296,1099511627776,17592186044416]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 3 3 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,1]]
def stop_d_10 : List (List Nat) := [[w5,w3,w1,w20,w84,w499]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 10 [16185422352394252257,9]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3978907155908984832
def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [13, 4]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 25) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127129__k13

theorem PEqualNP.Outside.V_meta_127129__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978907155908984832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978907155908984832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127129__k13.upper, PEqualNP.Outside.V_meta_127129__k13.lower⟩
