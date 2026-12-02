import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127820__k14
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
def w0:=0xcccccccccccccccc
def w1:=0xffff0000ffff0000
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00
def w4:=0xaaaaaaaaaaaaaaaa
def w5:=0xffffffff00000000
def w6:=0xfff0fff0fff0fff0
def w7:=0xffffff00ffffff00
def w8:=0x8888888888888888
def w9:=0xfffff0f0fffff0f0
def w10:=0xf0f0f000f0f0f00
def w11:=0xff00f000ff00f0
def w12:=0x4444444444444444
def w13:=0xfffffff0fffffff0
def w14:=0xfcfcfcfcfcfcfcfc
def w15:=0xffccffccffccffcc
def w16:=0xff000000ff00
def w17:=0xffffccccffffcccc
def w18:=0xf000f000f000f0
def w19:=0xf000f000f000f00
def w20:=0xf0f00000f0f0000
def w21:=0xff000000ff0000
def w22:=0xf0f0f000f0f0f000
def w23:=0xf0f00000f0f0
def w24:=0xaaaaaa00aaaaaa00
def w25:=0x7777770077777700
def w26:=0x7777707077777070
def w27:=0xaaaaa0a0aaaaa0a0
def w28:=0xfc00fc00fc00fc
def w29:=0xf0c0f0c0f0c0f0c
def w30:=0x5555550055555500
def w31:=0xeeeeeeeeeeeeeeee
def w32:=0x5555505055555050
def w33:=0xaaaa0000aaaa
def w34:=0xcccc0000cccc0000
def w35:=0xff00f000ff00f000
def w36:=0xf000f000f000f000
def w37:=0xfafafafafafafafa
def w38:=0xcccc0000cccc
def w39:=0xaaaa0000aaaa0000
def w40:=0xc0c0c0c0c0c0c0c0
def w41:=0xff0fff00ff0fff00
def w42:=0xffff0f00ffff0f00
def w43:=0xf0f00000f0f00000
def w44:=0xf0fff0f0f0fff0f0
def w45:=0xffff00f0ffff00f0
def w46:=0xfffff000fffff000
def w47:=0xfffcfffcfffcfffc
def w48:=0xff00cc00ff00cc
def w49:=0xa0a0a0a0a0a0a0a0
def w50:=0xbbbbb0b0bbbbb0b0
def w51:=0xbbbbbb00bbbbbb00
def w52:=0xffcc0000ffcc
def w53:=0xaaaaaaa0aaaaaaa0
def w54:=0xa0a0a0a0a0a0a0a
def w55:=0x3300330033003300
def w56:=0xffff8888ffff8888
def w57:=0xfcfc0000fcfc
def w58:=0x5555555055555550
def w59:=0xc0c0c0c0c0c0c0c
def w60:=0x3030303030303030
def w61:=0xf0000000f00
def w62:=0xffff00fcffff00fc
def w63:=0xf0000000f0
def w64:=0xf0f0c0c0f0f0c0c
def w65:=0x2222222222222222
def w66:=0xfc000000fc
def w67:=0xcc00cc00cc00cc
def w68:=0x5050505050505050
def w69:=0xf0f0f0f000000000
def w70:=0xf0f0fff0f0f0fff0
def w71:=0xf8f8f8f8f8f8f8f8
def w72:=0xff000000ff000000
def w73:=0xf0c00000f0c
def w74:=0xf0000000f0000
def w75:=0xf000c000f000c
def w76:=0x3333330033333300
def w77:=0x7777777077777770
def w78:=0xf0fff000f0fff000
def w79:=0xff0ff000ff0ff000
def w80:=0xfff0ff00fff0ff00
def w81:=0xffff3300ffff3300
def w82:=0xffffffccffffffcc
def w83:=0xeaeaeaeaeaeaeaea
def w84:=0xecececececececec
def w85:=0xff33ff00ff33ff00
def w86:=0xfff00000fff0
def w87:=0x5454545454545454
def w88:=0xbbbbbbb0bbbbbbb0
def w89:=0xcfcccfcccfcccfcc
def w90:=0xff00fff0ff00fff0
def w91:=0xfff0f0f0fff0f0f0
def w92:=0xfffffcfcfffffcfc
def w93:=0xfffc0000fffc
def w94:=0xf3f3f0f0f3f3f0f0
def w95:=0xffff0f0cffff0f0c
def w96:=0xff0ff000ff0ff0
def w97:=0xf0f0ff00f0f0ff0
def w98:=0x3333303033333030
def w99:=0x4c4c4c4c4c4c4c4c
def w100:=0xfff3fff0fff3fff0
def w101:=0xf0f0f0c0f0f0f0c
def w102:=0x3333000033330000
def w103:=0x7070707070707070
def w104:=0x7777000077770000
def w105:=0xa8a8a8a8a8a8a8a8
def w106:=0xccfcccfcccfcccfc
def w107:=0xff0fff0cff0fff0c
def w108:=0xff88ff88ff88ff88
def w109:=0xffff00ccffff00cc
def w110:=0xffff3030ffff3030
def w111:=0xaa00aa00aa00aa
def w112:=0xff00ff00ff00ff0
def w113:=0xfff0ff00fff0ff0
def w114:=0x2a2a2a2a2a2a2a2a
def w115:=0x44f444f444f444f4
def w116:=0x4f444f444f444f44
def w117:=0x5544554455445544
def w118:=0x88f888f888f888f8
def w119:=0x8f888f888f888f88
def w120:=0xcfcfcccccfcfcccc
def w121:=0xf0fff0fcf0fff0fc
def w122:=0xff00fffcff00fffc
def w123:=0xfffff0f000000000
def w124:=0xf300f000f300f0
def w125:=0xff00fc00ff00fc
def w126:=0xf030f000f030f00
def w127:=0xccccccfcccccccfc
def w128:=0xcccccfcccccccfcc
def w129:=0xf0f0fffcf0f0fffc
def w130:=0xf0f0ffff00000000
def w131:=0xffaaffaaffaaffaa
def w132:=0xf080f080f080f08
def w133:=0x5550555055505550
def w134:=0x7077707070777070
def w135:=0x7707770077077700
def w136:=0xcccccc00cccccc00
def w137:=0xf0ffc0ccf0ffc0cc
def w138:=0xf3f0f3f0f3f0f3f0
def w139:=0xfc00fc00fc00fc00
def w140:=0xff00cc00ff00cc00
def w141:=0xff003000ff0030
def w142:=0xf0f03000f0f0300
def w143:=0x3330333033303330
def w144:=0x3c3c3c3c3c3c3c3c
def w145:=0x5055505050555050
def w146:=0x5500550055005500
def w147:=0x5505550055055500
def w148:=0x5a5a5a5a5a5a5a5a
def w149:=0x6666666666666666
def w150:=0x7777700077777000
def w151:=0xa0aaa0a0a0aaa0a0
def w152:=0xaa0aaa00aa0aaa00
def w153:=0xccccc0c0ccccc0c0
def w154:=0xf00ff000f00ff000
def w155:=0xfcfcfc00fcfcfc00
def w156:=0xff030000ff030000
def w157:=0xff0fcc0cff0fcc0c
def w158:=0xff30ff30ff30ff30
def w159:=0xff550000ff550000
def w160:=0xffff00aaffff00aa
def w161:=0xfffff3f0fffff3f0
def w162:=0xffffff30ffffff30
def w163:=0xcf00cc00cf00cc
def w164:=0xfc000000fc0000
def w165:=0xf0c00000f0c0000
def w166:=0xffc0ffc0ffc0ffc
def w167:=0x88ff888888ff8888
def w168:=0xa2a2a2a2a2a2a2a2
def w169:=0xaa00aa00aa00aa00
def w170:=0xaa88aa88aa88aa88
def w171:=0xaaa0aaa0aaa0aaa0
def w172:=0xbbbbb000bbbbb000
def w173:=0xc4c4c4c4c4c4c4c4
def w174:=0xc8c8c8c8c8c8c8c8
def w175:=0xcc00cc00cc00cc00
def w176:=0xe0e0e0e0e0e0e0e0
def w177:=0xf0f30000f0f30000
def w178:=0xff00ffaaff00ffaa
def w179:=0xff00ffccff00ffcc
def w180:=0xff00ffff00000000
def w181:=0xffaaff00ffaaff00
def w182:=0xffccf0c0ffccf0c0
def w183:=0xffff0a0affff0a0a
def w184:=0xffff0c0cffff0c0c
def w185:=0xf0f0f000f0f0f0
def w186:=0xff008800ff0088
def w187:=0xffffcc00ffffcc
def w188:=0xf00ff000f00ff00
def w189:=0xf0f08080f0f0808
def w190:=0x3333333033333330
def w191:=0x555555f0555555f0
def w192:=0x55555f5055555f50
def w193:=0x7070700070707000
def w194:=0x7700700077007000
def w195:=0xaa00aaaaaa00aaaa
def w196:=0xaaaa2222aaaa2222
def w197:=0xaaaaaaf0aaaaaaf0
def w198:=0xaaaaafa0aaaaafa0
def w199:=0xb0b0b0b0b0b0b0b0
def w200:=0xcc00cccccc00cccc
def w201:=0xcccc4444cccc4444
def w202:=0xccccffccccccffcc
def w203:=0xf030f000f030f000
def w204:=0xf0f08080f0f08080
def w205:=0xf300f000f300f000
def w206:=0xf3f30000f3f30000
def w207:=0xf3f3f3f0f3f3f3f0
def w208:=0xf8f88888f8f88888
def w209:=0xfcfc00fcfcfc00fc
def w210:=0xff330000ff330000
def w211:=0xff33ff30ff33ff30
def w212:=0xff77ff00ff77ff00
def w213:=0xffccccccffcccccc
def w214:=0xffccff00ffccff00
def w215:=0xffff0ff0ffff0ff0
def w216:=0xffff5500ffff5500
def w217:=0xfffffffcfffffffc
def w218:=0xf0c00000f0c0
def w219:=0xfc000000fc00
def w220:=0xff880000ff88
def w221:=0xffaa0000ffaa
def w222:=0x77007000770070
def w223:=0xbb00b000bb00b0
def w224:=0xc000f000c000f0
def w225:=0xf000c000f000c0
def w226:=0xfcfcfc00fcfcfc
def w227:=0xffff0000ffff00
def w228:=0x707070007070700
def w229:=0x808080808080808
def w230:=0xb0b0b000b0b0b00
def w231:=0xc000f000c000f00
def w232:=0xccc0ccc0ccc0ccc
def w233:=0xe0e0e0e0e0e0e0e
def w234:=0xf000c000f000c00
def w235:=0xf0cffcc0f0cffcc
def w236:=0xf0ff0f00f0ff0f0
def w237:=0x2020202020202020
def w238:=0x2222aaaa2222aaaa
def w239:=0x30f030f030f030f0
def w240:=0x3232323232323232
def w241:=0x3333300033333000
def w242:=0x3f0f33003f0f3300
def w243:=0x3f3f00003f3f0000
def w244:=0x4040404040404040
def w245:=0x404040f0404040f0
def w246:=0x44004f0044004f00
def w247:=0x444444f4444444f4
def w248:=0x44444f4444444f44
def w249:=0x4444cccc4444cccc
def w250:=0x5555500055555000
def w251:=0x555550f0555550f0
def w252:=0x55555f0055555f00
def w253:=0x55f555f055f555f0
def w254:=0x5f555f505f555f50
def w255:=0x5f5f00005f5f0000
def w256:=0x888888f8888888f8
def w257:=0x88888f8888888f88
def w258:=0x8a8a8a8a8a8a8a8a
def w259:=0x8c8c8c8c8c8c8c8c
def w260:=0xa0a0aaaaa0a0aaaa
def w261:=0xaa00ff00aa00ff00
def w262:=0xaaaa0a0aaaaa0a0a
def w263:=0xaaaaa000aaaaa000
def w264:=0xaaaaa0f0aaaaa0f0
def w265:=0xaaaaaf00aaaaaf00
def w266:=0xaafaaaf0aafaaaf0
def w267:=0xafaaafa0afaaafa0
def w268:=0xb0bbb0b0b0bbb0b0
def w269:=0xbb0bbb00bb0bbb00
def w270:=0xc0c0ccccc0c0cccc
def w271:=0xc0c0ffff00000000
def w272:=0xcc44cc44cc44cc44
def w273:=0xcccc0c0ccccc0c0c
def w274:=0xccffc0f0ccffc0f0
def w275:=0xccffccccccffcccc
def w276:=0xccffccfcccffccfc
def w277:=0xcececececececece
def w278:=0xcf00cc00cf00cc00
def w279:=0xcf00cf00cf00cf00
def w280:=0xcfcfcf00cfcfcf00
def w281:=0xcfcfcfcccfcfcfcc
def w282:=0xd0d0d0d0d0d0d0d0
def w283:=0xf000f030f000f030
def w284:=0xf000f300f000f300
def w285:=0xf000ff00f000ff00
def w286:=0xf050f050f050f050
def w287:=0xf0c0f0c0f0c0f0c0
def w288:=0xf0c0ffccf0c0ffcc
def w289:=0xf0f00030f0f00030
def w290:=0xf0f0fafaf0f0fafa
def w291:=0xf0f30f0cf0f30f0c
def w292:=0xf0f7f000f0f7f000
def w293:=0xf0faf0faf0faf0fa
def w294:=0xf2f2f2f2f2f2f2f2
def w295:=0xf333f000f333f000
def w296:=0xf3f3f3f300000000
def w297:=0xf5f50000f5f50000
def w298:=0xf5f5f5f500000000
def w299:=0xf7f7f7f0f7f7f7f0
def w300:=0xfcccfcccfcccfccc
def w301:=0xfcf0fcf0fcf0fcf0
def w302:=0xff000300ff000300
def w303:=0xff0300fcff0300fc
def w304:=0xff55ff00ff55ff00
def w305:=0xff77ff70ff77ff70
def w306:=0xff888888ff888888
def w307:=0xffcc0000ffcc0000
def w308:=0xffcc0f0cffcc0f0c
def w309:=0xfff0fcf0fff0fcf0
def w310:=0xfffcfcfcfffcfcfc
def w311:=0xfffcffccfffcffcc
def w312:=0xffff0088ffff0088
def w313:=0xffffa0a0ffffa0a0
def w314:=0xffffc0c0ffffc0c0
def w315:=0xffffccfcffffccfc
def w316:=0xffffcfccffffcfcc
def w317:=0xfffffcccfffffccc
def w318:=0xaa000000aa
def w319:=0xcc000000cc
def w320:=0xffc00000ffc
def w321:=0x330000003300
def w322:=0x888800008888
def w323:=0xcfcc0000cfcc
def w324:=0xf3f00000f3f0
def w325:=0xff0fc000ff0fc
def w326:=0xfff0c000fff0c
def w327:=0x33003000330030
def w328:=0x77000000770000
def w329:=0x88008800880088
def w330:=0xaa000000aa0000
def w331:=0xaaaaaa00aaaaaa
def w332:=0xcc000000cc0000
def w333:=0xee00ee00ee00ee
def w334:=0xf00ffc00f00ffc
def w335:=0xf0fffc00f0fffc
def w336:=0xfa00fa00fa00fa
def w337:=0xfb00f000fb00f0
def w338:=0xff00c000ff00c0
def w339:=0xff0cfc00ff0cfc
def w340:=0xff0ffc00ff0ffc
def w341:=0xfff0fc00fff0fc
def w342:=0xfffff000fffff0
def w343:=0x202020202020202
def w344:=0x300030003000300
def w345:=0x303030003030300
def w346:=0x404040404040404
def w347:=0xa0aaaaa0a0aaaaa
def w348:=0xa0acece0a0acece
def w349:=0xc0caeae0c0caeae
def w350:=0xc0ccccc0c0ccccc
def w351:=0xcf30ff00cf30ff0
def w352:=0xf000ffc0f000ffc
def w353:=0xf00fffc0f00fffc
def w354:=0xf0a0f000f0a0f00
def w355:=0xf0b0f000f0b0f00
def w356:=0xf0c0f000f0c0f00
def w357:=0xf0f0fcc0f0f0fcc
def w358:=0xf0f0ffc0f0f0ffc
def w359:=0xf0fff000f0fff00
def w360:=0xf0fff0c0f0fff0c
def w361:=0xf0ffff00f0ffff0
def w362:=0xfc30ff00fc30ff0
def w363:=0xff30ff00ff30ff0
def w364:=0xfff00fc0fff00fc
def w365:=0xfff0ccc0fff0ccc
def w366:=0xfff0f0c0fff0f0c
def w367:=0x1010101010101010
def w368:=0x222222aa222222aa
def w369:=0x22aa222222aa2222
def w370:=0x3030f0f03030f0f0
def w371:=0x3033303030333030
def w372:=0x30ff303030ff3030
def w373:=0x3303330033033300
def w374:=0x3333003033330030
def w375:=0x3333030033330300
def w376:=0x333333f0333333f0
def w377:=0x33333f3033333f30
def w378:=0x3333ff003333ff00
def w379:=0x33f300f033f300f0
def w380:=0x33ff33f033ff33f0
def w381:=0x3f330f003f330f00
def w382:=0x3f3f3f303f3f3f30
def w383:=0x3ff30ff03ff30ff0
def w384:=0x444444cc444444cc
def w385:=0x4444554444445544
def w386:=0x44cc444444cc4444
def w387:=0x5005500050055000
def w388:=0x5050555050505550
def w389:=0x5050f0f05050f0f0
def w390:=0x5055500050555000
def w391:=0x5500ff005500ff00
def w392:=0x5505500055055000
def w393:=0x5555000055550000
def w394:=0x5555554455555544
def w395:=0x5555ff005555ff00
def w396:=0x55aa55aa55aa55aa
def w397:=0x5f005f005f005f00
def w398:=0x7007700070077000
def w399:=0x7700770077007700
def w400:=0x777777f0777777f0
def w401:=0x77777f7077777f70
def w402:=0x77f777f077f777f0
def w403:=0x7f777f707f777f70
def w404:=0x8080808080808080
def w405:=0x808080f0808080f0
def w406:=0x88008f0088008f00
def w407:=0x8888000088880000
def w408:=0x888888fc888888fc
def w409:=0x88888f8c88888f8c
def w410:=0x8888aaaa8888aaaa
def w411:=0x8888f8f88888f8f8
def w412:=0x88cc88cc88cc88cc
def w413:=0x8f8f88888f8f8888
def w414:=0x8ff88ff88ff88ff8
def w415:=0xa00aa000a00aa000
def w416:=0xa0a0ececa0a0ecec
def w417:=0xa0aaa000a0aaa000
def w418:=0xa0aaa0aaa0aaa0aa
def w419:=0xa0f0a0f0a0f0a0f0
def w420:=0xaa0aa000aa0aa000
def w421:=0xaa0aaa0aaa0aaa0a
def w422:=0xaa22aa22aa22aa22
def w423:=0xaaaaffaaaaaaffaa
def w424:=0xaafaaafaaafaaafa
def w425:=0xaaff0000aaff0000
def w426:=0xaeae0c0caeae0c0c
def w427:=0xaeaeaeaeaeaeaeae
def w428:=0xafaaafaaafaaafaa
def w429:=0xafafaaaaafafaaaa
def w430:=0xb0b0b000b0b0b000
def w431:=0xb0bb8088b0bb8088
def w432:=0xb0bbb000b0bbb000
def w433:=0xbabababababababa
def w434:=0xbb00b000bb00b000
def w435:=0xbb0b8808bb0b8808
def w436:=0xbb0bb000bb0bb000
def w437:=0xbbbbaaaabbbbaaaa
def w438:=0xbbbbbbf0bbbbbbf0
def w439:=0xbbbbbfb0bbbbbfb0
def w440:=0xbbfbbbf0bbfbbbf0
def w441:=0xbcbcbcbcbcbcbcbc
def w442:=0xbfbbbfb0bfbbbfb0
def w443:=0xc0c0eaeac0c0eaea
def w444:=0xcc00ff00cc00ff00
def w445:=0xccc0ccc0ccc0ccc0
def w446:=0xcccc0088cccc0088
def w447:=0xcccc8080cccc8080
def w448:=0xccccccf0ccccccf0
def w449:=0xcccccfc0cccccfc0
def w450:=0xcccceeeecccceeee
def w451:=0xcceecceecceeccee
def w452:=0xccff0000ccff0000
def w453:=0xcece0a0acece0a0a
def w454:=0xdadadadadadadada
def w455:=0xdcdcdcdcdcdcdcdc
def w456:=0xddccddccddccddcc
def w457:=0xddddccccddddcccc
def w458:=0xe6e6e6e6e6e6e6e6
def w459:=0xeaeac0c0eaeac0c0
def w460:=0xececa0a0ececa0a0
def w461:=0xee00ee00ee00ee00
def w462:=0xeecceecceecceecc
def w463:=0xeeeeeeee00000000
def w464:=0xf00ff00cf00ff00c
def w465:=0xf00ff03cf00ff03c
def w466:=0xf00ff30cf00ff30c
def w467:=0xf080f080f080f080
def w468:=0xf0a0f000f0a0f000
def w469:=0xf0c0f000f0c0f000
def w470:=0xf0f00f3cf0f00f3c
def w471:=0xf0f03030f0f03030
def w472:=0xf0f05050f0f05050
def w473:=0xf0f0f0ccf0f0f0cc
def w474:=0xf0f0fcfcf0f0fcfc
def w475:=0xf0fcf0fcf0fcf0fc
def w476:=0xf0fff0ccf0fff0cc
def w477:=0xf300f300f300f300
def w478:=0xf4f44444f4f44444
def w479:=0xf4f4f4f4f4f4f4f4
def w480:=0xf500f500f500f500
def w481:=0xf5f0f5f0f5f0f5f0
def w482:=0xf8f0fff0f8f0fff0
def w483:=0xf8fb8888f8fb8888
def w484:=0xfa00fa00fa00fa00
def w485:=0xfaf0faf0faf0faf0
def w486:=0xfafaf0f0fafaf0f0
def w487:=0xfbfbfbf0fbfbfbf0
def w488:=0xfc00fcfcfc00fcfc
def w489:=0xfcfcccccfcfccccc
def w490:=0xfcfcf0f0fcfcf0f0
def w491:=0xfcfffcfcfcfffcfc
def w492:=0xfefefefefefefefe
def w493:=0xff0003fcff0003fc
def w494:=0xff005500ff005500
def w495:=0xff00fc0cff00fc0c
def w496:=0xff0aff0aff0aff0a
def w497:=0xff0cff0cff0cff0c
def w498:=0xff0ffc0cff0ffc0c
def w499:=0xff33ffff00000000
def w500:=0xff444444ff444444
def w501:=0xff55ffff00000000
def w502:=0xff770000ff770000
def w503:=0xff77ff7700000000
def w504:=0xff80fff0ff80fff0
def w505:=0xff880000ff880000
def w506:=0xff88ff00ff88ff00
def w507:=0xff8b8888ff8b8888
def w508:=0xffa0ffa0ffa0ffa0
def w509:=0xffaaaaaaffaaaaaa
def w510:=0xffbbffb0ffbbffb0
def w511:=0xffcfffccffcfffcc
def w512:=0xfff0ccc0fff0ccc0
def w513:=0xffff007700000000
def w514:=0xffff0300ffff0300
def w515:=0xffff0ffcffff0ffc
def w516:=0xffff3330ffff3330
def w517:=0xffff40f0ffff40f0
def w518:=0xffff4f00ffff4f00
def w519:=0xffff777700000000
def w520:=0xffffaaaaffffaaaa
def w521:=0xfffffc00fffffc00
def w522:=0xffffff88ffffff88
def w523:=0xffffffaaffffffaa

def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w4,w199],[w83,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w60,w4,w2],[w12,w4,w2],[w4,w40,w2],[w4,w31,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [531]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w99,w2],[w103,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w12,w0,w2],[w68,w0,w2],[w8,w0,w2],[w49,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x1302]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w0,w294],[w277,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w54,w0,w2],[w65,w0,w2],[w0,w31,w2],[w0,w2,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [786]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16782920098433788136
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
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 13744632839234567870
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,128]
def s4_QM : List Nat := [1,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w12,w37],[w68,w31]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w12,w4,w2],[w68,w4,w0],[w4,w0,w37],[w4,w31,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1010]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x1203]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 7668058320836127338
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64]
def s6_QM : List Nat := [1,4,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1:=[[w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2:=[[w59,w4,w0],[w60,w4,w2],[w4,w40],[w4,w40,w0],[w4,w40,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [0x10243]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2170205185142300190
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16]
def s7_QM : List Nat := [1,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1:=[[w31,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2:=[[w65,w0,w2],[w12,w4,w2],[w4,w31,w2],[w0,w31,w2],[w31,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [0x10432]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 1591483802437686806
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,16]
def s8_QM : List Nat := [1,8,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[6,8,7,41,0,5,33,39,2,4,9,35,51,1,3,20],[32,45,22,42,11,13,16,18,24,36,43,46,10,15,19,30],[14,21,25,29,31,37,38,44,52,54,55,56,59,60,61,12],[17,23,28,34,40,47,48,49,50,53,57,58,87,26,27,62],[63,69,70,71,72,81,85,86,89,91,94,64,65,66,67,68],[73,74,75,76,77,78,79,80,82,83,84,88,90,92,93]]
def s8_d_1:=[[w114,w144],[w99,w148],[w149,w103],[w4,w441],[w0,w454],[w458,w2],[w83,w14],[w84,w37],[w31,w71]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 9 = s8_d_1.length := rfl
def s8_d_2:=[[w229,w31,w2],[w54,w0,w282],[w54,w84,w2],[w59,w4,w199],[w59,w83,w2],[w237,w0,w37],[w65,w173,w2],[w65,w0,w71],[w114,w40,w14],[w114,w0,w2],[w60,w259,w4],[w60,w0,w83],[w144,w4,w40],[w144,w4,w0],[w144,w4,w2],[w144,w4,w14],[w244,w4,w14],[w12,w168,w2],[w12,w4,w71],[w99,w49,w37],[w99,w4,w2],[w68,w258,w0],[w68,w4,w84],[w148,w49,w0],[w148,w4,w0],[w148,w0,w2],[w148,w0,w37],[w149,w8,w2],[w149,w4,w2],[w149,w0,w2],[w149,w31,w2],[w103,w8,w31],[w103,w4,w0],[w8,w31,w2],[w8,w31,w71],[w49,w0,w37],[w49,w84,w37],[w105,w0,w37],[w105,w31,w2],[w4,w40,w14],[w4,w174,w14],[w4,w0,w2],[w4,w0,w71],[w4,w176,w14],[w4,w83,w14],[w4,w84,w2],[w4,w84,w37],[w4,w31,w71],[w40,w83,w14],[w174,w31,w2],[w0,w176,w37],[w0,w83,w2],[w0,w83,w14],[w0,w84,w37],[w0,w31,w71],[w83,w2,w14],[w83,w14],[w84,w2,w37],[w84,w37],[w31,w2,w71],[w31,w71],[w31,w37,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 9) (nx := s8_x_1) (decHints s8_P 42 [0x3b40159203b2915,0x8182b292b2153b04,0x120021201001221]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 62 = s8_d_2.length := rfl
def s8_d_3:=[[w343,w4,w0,w2],[w346,w4,w0,w2],[w229,w4,w0,w2],[w54,w65,w0,w2],[w54,w68,w4,w0],[w54,w68,w0,w2],[w54,w49,w0,w2],[w54,w4,w0,w2],[w54,w4,w0,w37],[w54,w0,w31,w2],[w59,w60,w4,w0],[w59,w60,w4,w2],[w59,w12,w4,w2],[w59,w4,w40,w2],[w59,w4,w0,w2],[w59,w4,w0,w14],[w59,w4,w31,w2],[w233,w4,w0,w2],[w367,w4,w0,w2],[w237,w4,w0,w2],[w65,w12,w4,w2],[w65,w12,w0,w2],[w65,w8,w0,w2],[w65,w4,w0,w2],[w65,w4,w31,w2],[w65,w0,w2,w37],[w114,w4,w0,w2],[w114,w40,w0,w2],[w114,w0,w2],[w60,w68,w4,w0],[w60,w4,w40,w0],[w60,w4,w0,w2],[w60,w4,w0,w37],[w60,w4,w2,w14],[w240,w4,w0,w2],[w244,w4,w0,w2],[w12,w8,w4,w2],[w12,w4,w0,w2],[w12,w4,w2,w14],[w12,w0,w31,w2],[w99,w49,w4,w2],[w99,w4,w0,w2],[w99,w4,w2],[w68,w49,w4,w0],[w68,w4,w0,w2],[w68,w4,w0,w14],[w68,w0,w2,w37],[w87,w4,w0,w2],[w103,w8,w4,w0],[w103,w4,w0],[w103,w4,w0,w2],[w404,w4,w0,w2],[w8,w4,w0,w2],[w8,w4,w0,w71],[w8,w4,w31,w2],[w8,w0,w31,w2],[w8,w31,w2],[w258,w4,w0,w2],[w259,w4,w0,w2],[w49,w4,w0,w2],[w49,w4,w0,w37],[w49,w4,w84,w2],[w49,w0,w2,w37],[w49,w0,w37],[w168,w4,w0,w2],[w105,w4,w0,w2],[w4,w427,w0,w2],[w4,w199,w0,w2],[w4,w433,w0,w2],[w4,w40,w0,w2],[w4,w40,w0,w14],[w4,w40,w2,w14],[w4,w40,w14],[w4,w173,w0,w2],[w4,w174,w0,w2],[w4,w0,w277,w2],[w4,w0,w282,w2],[w4,w0,w455,w2],[w4,w0,w176,w2],[w4,w0,w83,w2],[w4,w0,w84,w2],[w4,w0,w31,w2],[w4,w0,w2,w294],[w4,w0,w2,w479],[w4,w0,w2,w71],[w4,w0,w2,w37],[w4,w0,w2,w14],[w4,w0,w2,w492],[w4,w0,w71],[w4,w0,w37,w14],[w4,w84,w2],[w4,w31,w2,w14],[w40,w0,w83,w2],[w0,w83,w2],[w0,w31,w2,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 62) (nx := s8_x_2) (decHints s8_P 177 [0xb80b37cdb2b0a48b,0x9733b5d4b5cab430,0x5362638c7d56b437,0x3759b731c6c5b11b,0x3c6b36bbcb63bb1b,0xba9c8b30bbb7b0b3,0xd8d5bcb265b8b5b4,0x1d8d4c30fec8cad7,0xb6b1c5b6c5b9c42d,0xfdeb7b4b8db0c0b4,0xf6d3c500fedeb7c,0xb4bacbc8b6b5d4b2,0xdcc5cfcabdc7a1b3,0xcd1b0a2c4dbb10db,0xcfb6bdd1b2ba9d8b,0x22decad70b1d6edc,0xffd0c8b9dac3dcb,0x9ba96bfbbc3d7b80,0xdcd3d9b90dfcdcbd,445]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 95 = s8_d_3.length := rfl
def s8_d_4:=[[w54,w4,w0,w2],[w59,w4,w0,w2],[w65,w4,w0,w2],[w60,w4,w0,w2],[w12,w4,w0,w2],[w68,w4,w0,w2],[w8,w4,w0,w2],[w49,w4,w0,w2],[w4,w40,w0,w2],[w4,w0,w31,w2],[w4,w0,w2,w37],[w4,w0,w2,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 95) (nx := s8_x_3) (decHints s8_P 186 [0xab0f151f471f81d0,0xb01f2b21f859103b,0xcab4dbbc0f2c60fa,0x3ca0fdbdc7b9b1c2,0xc6c4bdb7b81f4d1f,0xc0f6fdcb41f3c3b7,0x9b1c64c8c5b60f4c,0xf2be1f0bdceba0f7,0xf0c4dbc6c4b7eb31,0x1dfb00fcb91f0bb0,0xeb6d7b8c6b590cfb,0xdbd802ff1fed1bac,0xb20eb7b0dfceccdd,0x8b39d3c12fc1f3d1,0xbfb050f40f2dccfb,0x30f20f32f22fb1f1,0xf70f9c4c5cab0b7d,0xb0dfcec4cab90f80,0xe0fdb6daf0f7ac7d,0xcf0fcb5d10fa1fbb,0xccc0c150f40f2d7,0x28d2b10f61f5bd0f,0xf11f6bd0fbce0f1,0x62c90f80f70fad41,0x2c5c69c]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := rfl
def s8_d_5:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 12 [0x3b2b9b1541c298a0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 434041037028460038
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4]
def s9_QM : List Nat := [1,8,16,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w54,w59],[w37,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w54,w0,w2],[w59,w4,w2],[w4,w2,w14],[w0,w2,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [0x1100]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x1203]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 2893606913523066920
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32]
def s10_QM : List Nat := [1,2,4,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1:=[[w54,w65],[w8,w49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2:=[[w54,w4,w0],[w65,w4,w2],[w8,w4,w2],[w49,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 4 [0x1100]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3:=[[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [786]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 18368774315436605162
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s11_QM : List Nat := [1,4,16,256]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 12 4 16 18764998447377 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [992]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 1074687859516641002
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 89510408414429502
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,8],[0,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,256]
def s13_QM : List Nat := [1,64,128,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_6:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xafe0]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 4534631067787607790
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s14_QM : List Nat := [1,16,256,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x4e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 462188964202808938
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,6,[0,2,3],false) := mkSlice (w := 2) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,6,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,6,9,10],[0,2,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64,512,1024]
def s15_QM : List Nat := [1,4,16,128,256,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_6:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x6fe0]) s15_cfg (LevelN_nil true s15_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 12158778622231750844
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,64,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 1633142734655723178
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (18374966859414961920,6,[0,1,2],false) := mkSlice (w := 8) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(18374966859414961920,6,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,7,9,10,12],[0,2,4,6,8,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,128,512,1024,4096]
def s17_QM : List Nat := [1,4,16,64,256,2048,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0xafe0]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 12604078830129950442
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,10,11,13,15],[0,2,4,8,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,32768]
def s18_QM : List Nat := [1,4,16,256,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x7e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12171163710188464360
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,6,7,11,13,15],[0,1,2,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,64,128,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [992]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 9870352142957185274
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s20_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 8444378152304670
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16]
def s21_QM : List Nat := [1,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x8e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 623758066183571624
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,32,128,2048]
def s22_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 863015447165537274
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,256,512,2048]
def s23_QM : List Nat := [1,4,1024,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x5e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 12171726668731951338
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,11,13,15],[0,2,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,2048,8192,32768]
def s24_QM : List Nat := [1,4,16,256,512,1024,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,2,16,1,3,4,5,6,7,8,9,10,11,12,13,14],[15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38]]
def s24_d_3:=[[w67,w55,w4,w2],[w333,w4,w0,w2],[w18,w19,w4,w0],[w336,w4,w0,w2],[w232,w4,w2,w3],[w233,w4,w0,w3],[w29,w4,w0,w3],[w239,w4,w0,w3],[w240,w4,w2,w3],[w143,w4,w2,w3],[w99,w4,w2,w3],[w397,w4,w0,w2],[w103,w4,w0,w3],[w399,w4,w0,w2],[w412,w4,w2,w3],[w419,w4,w0,w3],[w4,w40,w14,w3],[w4,w174,w2,w3],[w4,w272,w2,w3],[w4,w445,w2,w3],[w4,w0,w279,w2],[w4,w0,w176,w3],[w4,w0,w461,w2],[w4,w0,w286,w3],[w4,w0,w287,w3],[w4,w0,w2,w477],[w4,w0,w2,w484],[w4,w0,w2,w497],[w4,w0,w2,w158],[w4,w0,w2,w108],[w4,w0,w2,w508],[w4,w0,w293,w3],[w4,w0,w481,w3],[w4,w0,w71,w3],[w4,w0,w301,w3],[w4,w451,w2,w3],[w4,w456,w2,w3],[w4,w84,w2,w3],[w4,w2,w300,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 39 = s24_d_3.length := rfl
def s24_d_4:=[[w111,w4,w0,w2,w3],[w67,w4,w0,w2,w3],[w18,w4,w0,w2,w3],[w54,w4,w0,w2,w3],[w59,w4,w0,w2,w3],[w19,w4,w0,w2,w3],[w65,w4,w0,w2,w3],[w60,w4,w0,w2,w3],[w55,w4,w0,w2,w3],[w12,w4,w0,w2,w3],[w68,w4,w0,w2,w3],[w146,w4,w0,w2,w3],[w8,w4,w0,w2,w3],[w49,w4,w0,w2,w3],[w169,w4,w0,w2,w3],[w4,w40,w0,w2,w3],[w4,w175,w0,w2,w3],[w4,w0,w31,w2,w3],[w4,w0,w36,w2,w3],[w4,w0,w2,w37,w3],[w4,w0,w2,w14,w3],[w4,w0,w2,w3,w131],[w4,w0,w2,w3,w15],[w4,w0,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 39) (nx := s24_x_3) (decHints s24_P 42 [0xc1eb0c10cb4c7b8c,0x2b6c5b5c4b9c09b1,0x87c21b3c0bac3b2c,0x24fb96b5bc3bb6ab,0xa8b7db]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 24 = s24_d_4.length := rfl
def s24_d_5:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 24) (nx := s24_x_4) (decHints s24_P 24 [0xb4b0b48b3ba76b2b,0xb93bb2859b5b1b0a,0x61cb7]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 574217714356717560
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,32,64,128,256,512,1024]
def s25_QM : List Nat := [1,2,4,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x6e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 269657142330262462
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,7,8,9],[0,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,16,32,128,256,512]
def s26_QM : List Nat := [1,64,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x8fe0]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 863578405709024252
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(2,0,2),(1,3,1)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s27_QM : List Nat := [1,2,1024,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s27_d_3:=[[w4,w0,w475,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [6]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4:=[[w67,w4,w0,w2,w3],[w55,w4,w0,w2,w3],[w4,w175,w0,w2,w3],[w4,w0,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 12 [0x204200251302]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 4 = s27_d_4.length := rfl
def s27_d_5:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 4) (nx := s27_x_4) (decHints s27_P 17 [0x983e125e010022e0,0x1e173]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 255583178743088012
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(12297829382473034410,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(1,[(0,1,2)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(1,[(3,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,0,1),(3,3,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,128,256,512]
def s28_QM : List Nat := [1,2,16,32,64,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,12,13,14,15,16,17,18,19,20,2,3,4,5,6],[7,8,9,10,11,21,22,23]]
def s28_d_3:=[[w67,w55,w4,w2],[w232,w4,w2,w3],[w29,w4,w0,w3],[w239,w4,w0,w3],[w4,w0,w279,w2],[w4,w0,w287,w3],[w4,w0,w2,w158],[w4,w0,w301,w3],[w4,w2,w300,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x8b9b]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 9 = s28_d_3.length := rfl
def s28_d_4:=[[w67,w4,w0,w2,w3],[w18,w4,w0,w2,w3],[w59,w4,w0,w2,w3],[w19,w4,w0,w2,w3],[w60,w4,w0,w2,w3],[w55,w4,w0,w2,w3],[w4,w40,w0,w2,w3],[w4,w175,w0,w2,w3],[w4,w0,w36,w2,w3],[w4,w0,w2,w14,w3],[w4,w0,w2,w3,w15],[w4,w0,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 9) (nx := s28_x_3) (decHints s28_P 42 [0x13b7b012b0110210,0x15901102016b680,0x1b4710105b0b3a4b,16]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 12 = s28_d_4.length := rfl
def s28_d_5:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 12) (nx := s28_x_4) (decHints s28_P 23 [0xb80e010012e012e0,0x53cba72bb964a]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 10374762997921517562
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(3,0,1)]),(1,[(3,0,2)]),(0,[(2,0,1),(1,3,2)]),(0,[(2,0,2),(1,3,1)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,32768]
def s29_QM : List Nat := [1,4,4096,8192,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 12 12 31 11 5 32 1162219258676257 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,14,12,13,15,16,17,18,19,20,2,3,4,5,6],[7,8,9,10,11,21,22,23]]
def s29_d_3:=[[w418,w0,w2,w3],[w421,w0,w2,w3],[w4,w0,w36,w6],[w4,w0,w286,w3],[w4,w0,w2,w480],[w4,w0,w2,w496],[w4,w0,w293,w3],[w424,w0,w2,w3],[w428,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x9b8b]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 9 = s29_d_3.length := rfl
def s29_d_4:=[[w111,w4,w0,w2,w3],[w18,w4,w0,w2,w3],[w54,w4,w0,w2,w3],[w19,w4,w0,w2,w3],[w68,w4,w0,w2,w3],[w146,w4,w0,w2,w3],[w49,w4,w0,w2,w3],[w169,w4,w0,w2,w3],[w4,w0,w36,w2,w3],[w4,w0,w2,w37,w3],[w4,w0,w2,w3,w131],[w4,w0,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 9) (nx := s29_x_3) (decHints s29_P 42 [0x2b670101493b5801,0x10107b016b01013a,0x105b1b104b0b210,33]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 12 = s29_d_4.length := rfl
def s29_d_5:=[[w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 12) (nx := s29_x_4) (decHints s29_P 22 [0x73bb962ab8011e0,0x54cba12e012e]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 9870477143685397162
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,8,12),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,4,6,8,10,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s30_QM : List Nat := [1,4,16,64,256,1024,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x1efe0]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 12153244969186426856
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s31_B s19_B s19_L (by decide +kernel)
def s31_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,5,6,7,8,9,10,11,12,13,14,15,19,21,23,27,29,31],[0,1,2,4,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s31_QM : List Nat := [1,2,4,16,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 233216088571940044
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,10,14),(3,6,14),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,7,[1,4,3,2],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s32_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s32_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (6148820867675914240,6,[1,2,3],false) := mkSlice (w := 16) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (14757395258967641292,5,[4,2,3,0],true) := mkSlice (w := 2) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (1229782938247303441,4,[4,3,2],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (2459565876494606882,4,[4,3,2],false) := mkSlice (w := 1) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s32_B s6_B s6_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,7,[1,4,3,2],false),(12297829382473034410,7,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(6148820867675914240,6,[1,2,3],false),(14757395258967641292,5,[4,2,3,0],true),(1229782938247303441,4,[4,3,2],false),(361700864190383365,4,[1,3,4],false),(23925738098196565,4,[1,2,4],false),(2459565876494606882,4,[4,3,2],false),(723401728380766730,4,[1,3,4],false),(47851476196393130,4,[1,2,4],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(6,[]),(3,[]),(0,[]),(7,[]),(1,[]),(4,[]),(8,[]),(4,[(0,1,2)]),(9,[]),(10,[]),(4,[(0,0,1)]),(4,[(0,0,2)]),(4,[(3,0,1)]),(4,[(3,0,2)]),(11,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,6,7,10,11,15,18,19,20,21,24,25],[0,1,4,5,8,9,12,13,14,16,17,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,64,128,1024,2048,32768,262144,524288,1048576,2097152,16777216,33554432]
def s32_QM : List Nat := [1,2,16,32,256,512,4096,8192,16384,65536,131072,4194304,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 17 17 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[2,1,0,3,5,4,7,6,8,9,15,12,13,14,10,11],[16,17,18,19,20,21]]
def s32_d_7:=[[w60,w4,w0,w2,w3,w1],[w55,w4,w0,w2,w3,w1],[w4,w40,w0,w2,w3,w1],[w4,w175,w0,w2,w3,w1],[w4,w0,w36,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 274 [0x1211e2501e1741e1,0x2b0e160e180e130e,0xb404b404403e23e1,0xb5e25e12e2124404,0x3e1501e1771e11e2,0xa0e160e101141212,0x3303305b808803e1,0x1e31e137e1880a80,0x74e050e01e31ea,0x3b003b2e03e20011,0x80e030e0211e20e0,0x1013e20b0e060e0,0x1e0b1e242e210101,0xb4e0110074e050e0,0x2026e03b0032e03,0x101b0e060e00e14,0xb1e31010110030e1,0x4044b2e41e3831e1,0x43e33e270e400e45,0x31e214041401e494,0xe460e41e2321e91e,0x3831e240e232e290,30]) s32_cfg (LevelN_nil true s32_T 6) rfl rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 5 = s32_d_7.length := rfl
def s32_d_8:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 5) (nx := s32_x_7) (decHints s32_P 42 [0x75335575225572e5,0x339b6b228b0e5755,0x362626232ab1e67b,54]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 9836137196518701738
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s33_B s24_B s24_L (by decide +kernel)
def s33_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,23,27,31],[0,2,4,6,8,10,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,8388608,134217728,2147483648]
def s33_QM : List Nat := [1,4,16,64,256,1024,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x1afe0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 40439539462810508
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (6148914691236517205,5,[1,4,3,2],false) := mkSlice (w := 0) s34_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s34_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s34_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (14757395258967641292,4,[3,4,2,0],true) := mkSlice (w := 2) s34_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (71777214294589695,4,[1,0,4,2],false) := mkSlice (w := 0) s34_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (361700864190383365,4,[1,4,3],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (93823560602965,4,[1,3,2],false) := mkSlice (w := 0) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s34_B s5_B s5_L (by decide +kernel)
def s34_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false),(1085102592571150095,6,[0,1,4,3],false),(6148914691236517205,5,[1,4,3,2],false),(12297829382473034410,5,[1,2,3,4],false),(281470681808895,5,[0,1,3,2],false),(14757395258967641292,4,[3,4,2,0],true),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[1,0,4,2],false),(1229782938247303441,4,[3,4,2],false),(2459565876494606882,4,[3,2,4],false),(361700864190383365,4,[1,4,3],false),(723401728380766730,4,[1,3,4],false),(93823560602965,4,[1,3,2],false),(16557098929935,4,[0,1,3],false),(11574427654092267680,3,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(3,[]),(5,[]),(0,[]),(1,[]),(6,[]),(8,[]),(12,[]),(13,[]),(10,[]),(7,[]),(9,[]),(11,[]),(14,[]),(0,[(1,1,2)]),(0,[(2,1,3)]),(0,[(1,1,3)]),(0,[(3,2,3)]),(0,[(2,1,2)]),(8,[(1,0,1)]),(1,[(1,1,3)]),(0,[(3,1,3)]),(13,[(3,0,1)]),(0,[(0,1,3)]),(0,[(1,2,3)]),(1,[(3,1,3)]),(8,[(1,0,2)]),(9,[(1,0,1)]),(0,[(2,1,3),(3,1,3)]),(10,[(1,1,2)]),(13,[(3,0,2)]),(0,[(3,1,2)]),(1,[(1,1,2)]),(10,[(3,1,2)]),(12,[(1,1,2)]),(0,[(0,1,2)]),(0,[(2,2,3)]),(8,[(2,0,1)]),(8,[(3,0,1)]),(9,[(3,0,1)]),(10,[(2,0,1)]),(0,[(1,2,3),(1,1,2)]),(8,[(2,0,2)]),(10,[(1,0,1)]),(11,[(1,0,1)]),(11,[(3,0,1)]),(0,[(0,1,3),(1,2,4)]),(0,[(1,1,2),(2,1,2)]),(0,[(2,2,1),(1,4,3)]),(0,[(2,2,3),(1,1,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,7,8,9,11,13,15,16,17,18,23],[0,1,6,10,12,21,22,25,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,128,256,512,2048,8192,32768,65536,131072,262144,8388608]
def s34_QM : List Nat := [1,2,64,1024,4096,2097152,4194304,33554432,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 51 51 511 11 9 512 (ofL [18049651735527937,1075843080]) (ofL [1152921504606846975,549755813887]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,3,2,8,9,6,4,5,7,10,11,12,13,14,15],[16,17,18,19,20,21,23,64,22,51,80,27,52,59,62,79],[24,25,26,29,55,57,71,74,28,30,31,53,56,58,60,61],[63,66,94,156,168,54,70,72,73,78,85,88,92,108,109,142],[164,166,32,33,65,67,68,69,75,76,77,82,84,86,90,93],[96,105,106,107,127,134,135,162,165,167,169,34,35,40,41,81],[83,87,89,91,95,97,98,100,101,104,110,112,113,114,116,117],[118,119,120,122,123,124,125,126,128,129,133,136,141,143,144,145],[148,149,150,151,154,155,157,158,159,160,163,173,178,179,36,37],[38,39,42,99,102,103,111,115,121,130,131,132,137,138,139,140],[146,147,152,153,161,172,174,184,185,187,192,193,195,43,44,45],[46,47,48,49,50,170,171,175,176,177,180,181,182,183,186,188],[189,190,191,194,196,197,198]]
def s34_d_4:=[[w16,w163,w4,w0,w2],[w16,w163,w4,w120,w2],[w16,w125,w4,w0,w2],[w16,w187,w4,w0,w2],[w16,w101,w4,w0,w3],[w16,w4,w278,w120,w2],[w86,w48,w4,w0,w2],[w48,w187,w4,w0,w2],[w187,w4,w0,w2,w3],[w101,w4,w0,w72,w3],[w87,w0,w2,w3,w62],[w87,w3,w15,w6,w1],[w105,w0,w2,w3,w62],[w4,w0,w2,w3,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [12]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 14 = s34_d_4.length := rfl
def s34_d_5:=[[w66,w4,w0,w2,w3,w1],[w33,w30,w0,w2,w3,w7],[w323,w4,w0,w2,w3,w1],[w324,w4,w0,w2,w3,w1],[w57,w87,w0,w2,w3,w1],[w57,w105,w0,w2,w3,w1],[w57,w4,w0,w3,w6,w1],[w57,w4,w2,w3,w15,w1],[w16,w48,w4,w0,w2],[w16,w48,w4,w0,w2,w3],[w16,w48,w4,w0,w2,w1],[w16,w48,w4,w0,w2,w17],[w16,w64,w4,w0,w2,w3],[w16,w10,w4,w0,w2,w3],[w16,w359,w4,w0,w2,w3],[w16,w76,w4,w0,w2,w3],[w16,w378,w4,w0,w2,w3],[w16,w385,w0,w2,w3,w1],[w16,w388,w0,w2,w3,w1],[w16,w87,w0,w2,w3,w1],[w16,w117,w0,w2,w3,w1],[w16,w133,w0,w2,w3,w1],[w16,w4,w0,w275,w2,w3],[w16,w4,w0,w120,w2,w3],[w16,w4,w0,w2,w140,w17],[w16,w4,w0,w2,w3,w41],[w16,w4,w0,w2,w3,w85],[w16,w4,w0,w2,w3,w92],[w16,w4,w0,w2,w3,w82],[w16,w4,w0,w2,w3,w13],[w16,w4,w0,w70,w3,w9],[w16,w4,w0,w3,w6,w9],[w16,w4,w202,w2,w3,w17],[w16,w4,w120,w2,w3],[w16,w4,w2,w3,w15,w17],[w221,w4,w0,w2,w3,w7],[w52,w21,w4,w0,w2,w3],[w52,w20,w4,w0,w2,w3],[w52,w117,w0,w2,w3,w1],[w52,w170,w0,w2,w3,w1],[w52,w4,w0,w2,w3,w9],[w52,w4,w0,w2,w3,w7],[w86,w133,w0,w2,w3,w1],[w86,w171,w0,w2,w3,w1],[w86,w4,w0,w2,w3,w17],[w86,w4,w0,w2,w3,w7],[w93,w4,w0,w2,w3,w1],[w163,w4,w0,w2,w3,w1],[w163,w4,w120,w2,w3,w1],[w28,w87,w0,w2,w3,w1],[w28,w105,w0,w2,w3,w1],[w28,w4,w0,w2,w3,w156],[w28,w4,w0,w2,w3,w62],[w21,w117,w0,w2,w3,w1],[w48,w19,w4,w0,w2,w1],[w48,w4,w0,w2,w72,w3],[w48,w4,w0,w2,w6,w1],[w48,w4,w0,w2,w1,w7],[w125,w4,w0,w2,w3,w1],[w227,w4,w0,w2,w3],[w227,w4,w0,w2,w3,w7],[w29,w170,w0,w2,w3,w1],[w20,w4,w0,w2,w3,w81],[w64,w4,w2,w3,w15,w1],[w101,w4,w0,w3,w1],[w101,w4,w0,w3,w1,w7],[w55,w4,w0,w2,w41,w1],[w143,w133,w0,w2,w3,w1],[w143,w171,w0,w2,w3,w1],[w76,w4,w0,w2,w72,w3],[w242,w4,w0,w2,w3,w1],[w87,w0,w2,w139,w3,w1],[w87,w0,w2,w3,w1,w7],[w87,w0,w3,w6,w1],[w87,w2,w3,w15,w1],[w117,w0,w2,w72,w3,w1],[w117,w0,w2,w3,w307,w1],[w117,w0,w2,w3,w1,w7],[w133,w0,w2,w3,w1,w7],[w394,w0,w2,w3,w1,w7],[w58,w0,w2,w3,w1,w7],[w395,w4,w0,w2,w3,w7],[w396,w0,w2,w3,w1],[w105,w0,w2,w139,w3,w1],[w4,w0,w89,w3,w6,w1],[w4,w0,w285,w2,w15,w1],[w4,w0,w288,w2,w3,w1],[w4,w0,w2,w137,w3,w1],[w4,w0,w2,w209,w3,w1],[w4,w0,w2,w155,w3,w1],[w4,w0,w2,w14,w3,w62],[w4,w0,w2,w72,w3,w82],[w4,w0,w2,w140,w6,w1],[w4,w0,w2,w140,w1,w7],[w4,w0,w2,w3,w122,w1],[w4,w0,w2,w3,w107,w1],[w4,w0,w2,w3,w512,w1],[w4,w0,w2,w3,w1,w62],[w4,w0,w2,w3,w1,w514],[w4,w0,w2,w3,w1,w95],[w4,w0,w2,w3,w1,w516],[w4,w0,w2,w3,w1,w521],[w4,w0,w2,w3,w62],[w4,w0,w2,w3,w42,w17],[w4,w0,w2,w3,w81,w9],[w4,w0,w2,w3,w216,w7],[w4,w0,w2,w41,w15,w1],[w4,w0,w139,w6,w1],[w4,w0,w3,w15,w91,w1],[w4,w0,w3,w309,w1],[w4,w0,w3,w309,w1,w17],[w4,w0,w3,w6,w1,w42],[w4,w278,w120,w2,w3,w1],[w4,w2,w138,w3,w15,w1],[w4,w2,w139,w15,w1],[w4,w2,w72,w3,w15,w17],[w4,w2,w140,w15,w1],[w4,w2,w3,w15,w1,w81],[w4,w14,w3,w15,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 14) (nx := s34_x_4) (decHints s34_P 241 [0xf0b832f229287cb2,0x692052c2dad32f97,0x8ceb7b7b8c8cbba,0xe45588c9c70dcb0,0x45c1c1d1e4007b7b,0xfafca02255f922c0,0x1c07beb7050ac712,0xb45d6222fbb4da29,0xdcb8c0ac288c70c,0x3d3b3b537f227f29,0x9200ca57f6aa9c9c,0xb662b2ba2b296a62,0xb66dcdc0c3c0c2b2,0x1b21b22bbbb6abbb,0x392bb292a47f3c1b,0x2b21b6a2922b3b92,0x4d5dcb0317486626,0x6827602682c3d87f,0xe0b6600674270b5,0x7b05680b0b663b46,0x225b4920e0b221d2,0x74b781ba3c20e0b]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 119 = s34_d_5.length := by decide +kernel
def s34_d_6:=[[w61,w4,w0,w2,w3,w1],[w321,w4,w0,w2,w3,w1],[w33,w4,w0,w2,w3,w7],[w33,w0,w2,w3,w131,w1],[w57,w4,w0,w2,w14,w3,w1],[w57,w4,w0,w2,w3,w1],[w16,w21,w4,w0,w2,w3],[w16,w20,w4,w0,w2,w3],[w16,w102,w4,w0,w2,w3],[w16,w4,w423,w0,w2,w3,w1],[w16,w4,w0,w202,w2,w3,w1],[w16,w4,w0,w31,w2,w3,w1],[w16,w4,w0,w2,w70,w3,w1],[w16,w4,w0,w2,w37,w3,w1],[w16,w4,w0,w2,w14,w3,w1],[w16,w4,w0,w2,w3,w131,w1],[w16,w4,w0,w2,w3,w15,w1],[w16,w4,w0,w2,w3,w6,w1],[w16,w4,w0,w2,w3,w1],[w16,w4,w0,w2,w3,w1,w17],[w16,w4,w0,w2,w3,w1,w7],[w16,w4,w0,w2,w3,w17],[w16,w4,w0,w2,w3,w9],[w16,w4,w0,w2,w3,w7],[w221,w4,w0,w2,w3,w1],[w52,w4,w0,w2,w3,w15,w1],[w52,w4,w0,w2,w3,w1],[w86,w4,w0,w2,w3,w6,w1],[w86,w4,w0,w2,w3,w1],[w111,w146,w0,w2,w3,w1],[w331,w0,w2,w3,w1],[w28,w4,w0,w2,w14,w3,w1],[w28,w4,w0,w2,w3,w1],[w21,w55,w4,w0,w2,w3,w1],[w21,w4,w0,w2,w3,w15,w1],[w48,w4,w0,w2,w3,w1],[w48,w4,w0,w2,w3,w1,w17],[w344,w4,w0,w2,w3,w1],[w19,w4,w0,w89,w2,w3,w1],[w19,w4,w0,w2,w3,w15,w1],[w19,w4,w0,w2,w3,w1,w42],[w19,w4,w0,w2,w3,w1,w17],[w19,w4,w0,w2,w3,w1,w7],[w19,w4,w0,w3,w6,w1],[w29,w4,w0,w2,w3,w15,w1],[w29,w4,w0,w2,w3,w1],[w20,w55,w4,w0,w2,w3,w1],[w20,w4,w0,w2,w3,w15,w1],[w64,w4,w0,w2,w3,w1],[w64,w4,w0,w2,w3,w1,w17],[w10,w4,w0,w2,w3,w1],[w10,w4,w0,w2,w3,w1,w7],[w55,w4,w0,w452,w2,w3,w1],[w55,w4,w0,w2,w138,w3,w1],[w55,w4,w0,w2,w3,w6,w1],[w55,w4,w0,w2,w3,w1,w81],[w55,w4,w0,w2,w3,w1,w9],[w55,w4,w0,w2,w3,w1,w7],[w55,w4,w2,w3,w15,w1],[w143,w4,w0,w2,w3,w6,w1],[w143,w4,w0,w2,w3,w1],[w76,w4,w0,w2,w3,w1],[w76,w4,w0,w2,w3,w1,w7],[w87,w0,w2,w14,w3,w1],[w87,w0,w2,w3,w1],[w146,w4,w0,w2,w3,w1,w7],[w391,w4,w0,w2,w3,w1],[w117,w0,w2,w3,w15,w1],[w117,w0,w2,w3,w1],[w133,w0,w2,w3,w6,w1],[w133,w0,w2,w3,w1],[w30,w4,w0,w2,w3,w1,w7],[w410,w0,w2,w3,w1],[w260,w0,w2,w3,w1],[w105,w0,w2,w14,w3,w1],[w105,w0,w2,w3,w1],[w169,w0,w2,w3,w131,w1],[w261,w4,w0,w2,w3,w1],[w261,w4,w0,w2,w1],[w170,w0,w2,w3,w15,w1],[w170,w0,w2,w3,w1],[w171,w0,w2,w3,w6,w1],[w171,w0,w2,w3,w1],[w39,w4,w0,w2,w3,w7],[w4,w425,w0,w2,w3],[w4,w444,w0,w2,w3,w1],[w4,w0,w202,w2,w3,w1],[w4,w0,w275,w2,w3,w1],[w4,w0,w89,w2,w3,w1],[w4,w0,w120,w2,w3,w1],[w4,w0,w31,w2,w3,w1,w7],[w4,w0,w285,w2,w3,w1],[w4,w0,w2,w70,w3,w1],[w4,w0,w2,w138,w3,w1],[w4,w0,w2,w37,w3,w1,w7],[w4,w0,w2,w139,w14,w3,w1],[w4,w0,w2,w139,w3,w1],[w4,w0,w2,w14,w3,w1,w7],[w4,w0,w2,w72,w3,w15,w1],[w4,w0,w2,w72,w3,w17],[w4,w0,w2,w72,w3,w7],[w4,w0,w2,w494,w3,w1],[w4,w0,w2,w140,w3,w1],[w4,w0,w2,w140,w3,w1,w17],[w4,w0,w2,w3,w178,w1],[w4,w0,w2,w3,w41,w1],[w4,w0,w2,w3,w85,w1],[w4,w0,w2,w3,w304,w1],[w4,w0,w2,w3,w181,w1],[w4,w0,w2,w3,w131,w1,w7],[w4,w0,w2,w3,w307,w15,w1],[w4,w0,w2,w3,w213,w1],[w4,w0,w2,w3,w15,w6,w1],[w4,w0,w2,w3,w15,w1,w9],[w4,w0,w2,w3,w15,w1,w7],[w4,w0,w2,w3,w6,w1,w17],[w4,w0,w2,w3,w6,w1,w7],[w4,w0,w2,w3,w47,w1],[w4,w0,w2,w3,w1,w42],[w4,w0,w2,w3,w1,w81],[w4,w0,w2,w3,w1,w216],[w4,w0,w2,w3,w1,w17,w7],[w4,w0,w2,w3,w1,w92],[w4,w0,w2,w3,w1,w7],[w4,w0,w2,w3,w1,w7,w523],[w4,w0,w2,w3,w1,w7,w82],[w4,w0,w2,w3,w1,w7,w13],[w4,w0,w2,w3,w1,w82],[w4,w0,w2,w3,w1,w13],[w4,w0,w2,w3,w216],[w4,w0,w2,w304,w1],[w4,w0,w290,w3,w1],[w4,w0,w485,w3,w1],[w4,w0,w37,w3,w6,w1],[w4,w0,w14,w3,w6,w1],[w4,w0,w3,w91,w1],[w4,w0,w3,w6,w1,w9],[w4,w450,w2,w3,w1],[w4,w120,w2,w3,w1],[w4,w457,w2,w3,w1],[w4,w462,w2,w3,w1],[w4,w31,w2,w3,w15,w1],[w4,w2,w14,w3,w15,w1],[w4,w2,w3,w213,w1],[w4,w2,w3,w15,w1,w17],[w429,w0,w2,w3,w1],[w437,w0,w2,w3,w1],[w0,w2,w3,w509,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 119) (nx := s34_x_5) (decHints s34_P 2832 [0xb5650e672271331,0x8260e213310e563b,0xb4e4000b26b20b2,0xb9b9b1c33438d334,0x3931310b2e1003b3,0xc1d07200114a3599,0x52825013310e2559,0x220beb44f0b07700,0x22545f2d5532f45f,0x44f2f00b665ac5,0x558c0b440b0050dd,0xc2e0887b7b44090f,0xf1e40e0f50e011fc,0x55b2e05577990a0,0xb404134551e40f0f,0x97204c52fb0f4720,0xf4586555f0b4933,0xb4a33a860fb42fc,0xd436f220b867202f,0x45c270e4310ed55b,0xcd4556804cfd0bbc,0x8722713310fb01f5,0x505b4400b00866,0x4d0b00722772000b,0x5575b52f7991e0,0x5bfd551e4775b4c7,0xc3c3d4cd0f5ded00,0x8008542f86c6c442,0x501f5ed44885fb,0xd4c442e0440e5fb5,0x872270330e0cbfb6,0x42b41b3e30110866,0x25b72f31f027421f,0x708668022013310e,0x2f10f00f82f1e207,0x6656541f7d058686,0xe850066072271331,0x6592f02f02f66050,0x191f3f310e551f56,0x91e09e133431131a,0xe05003e50e09005e,0x2fd2f514f0b78274,0x72271331226270fc,0x86f54fa5f0228778,0x62222f22f0095feb,0xdbe2f47020726b6,0x286687007133162f,0x5f65f071f0e7db02,0xd20f71f61f81f226,0x223c20b07072c4d3,0xb260e21120e321,0x7260b60b0e20264f,0x2ba35f278b80bb1f,0x2585066c1f8bab0b,0x5688b26f226094f7,0x86b1f62b0e561f0b,0x77f0b66aa6c1f02e,0x28b23b03f8275588,0x77822722713318b2,0x8b8b2263b0674f08,0x291b20d5f06abab6,0xf7291b013f0b43f7,0x7b2b416f02004fb4,0x60e067133100f068,0x60e7600b656f6227,0x3f62263b5563b3b0,0x80f51e6557b557b2,0xb2280f52807705d5,0x800866722713317,0x56653b53b3b56065,0x6bcb55685cb0e56,0x70f4b684b82250f2,0x4f860229d0b4b1b9,0x50f21b6bdb52620a,0x68270e29d0227722,0xc624b653f63f74b8,0x288227260e213317,0x27cdc3b20284f072,0xe213314b24b0e26,0xb6b2026b07002826,0xd73f6b26b26b29b9,0xb12961ba26d6b276,0x1b1b2a1e21b621b1,0xbb2c2f283f2b6262,0x9a262a902fe329c2,0xbb2921b921b9b3f2,0xfbb6a6a62baa3f6a,0x271e1408d4bbbd93,0x112e00b0e0866872,0xb12921b000b00509,0x1b2e21b1b21b21b1,0x272f291f293b222b,0x9292929292900fe3,0xe2fbcd3fc3f5e2b2,0x2b62b2b16aa2b62b,0x2b2b653f661bdcdc,0x641f60efc6a2b2e6,0xa6e1ba61b6a02fe3,0xfccde3ffc6a6a6a6,0xe0de1431c4108d40,0xe53e029292995291,0x2e96691e0be15e01,0x2996295e065651e0,0x1fa6262992e29623,0xfe121d242d2f2a,0x6a6a292929292629,0xf3f3132e11e46464,0x31441130ea30e914,0x1e33e08668722713,0xe31e01e50b1b1b0b,0x31e01e51b0b1b0b1,0x21e925e01e51e05e,0x3f22a92e2992923,0xa2902fe1231f2429,0x1ea2994292929299,0x90c0ca6361ea65e4,0x2f6aa2e6aa663f66,0x6900fe167d6412f1,0x1e464646a6a6e96,0x559b9b3306f00b04,0x1b0b1e59e09e33e0,0x2274431311e50b1b,0xb20055223e086687,0xb5b0e2323131215,0x5b20072026285b22,0xdb22500403131240,0xdd2e02db27262800,0x8b0b260e231313b2,0x272288226278b0e2,0x314224abb1f00d20,0xb27b262500404431,0xb262707b020e027,0xcc050e021e02b2f2,0x13139399b09b9b27,0x86680b04f2727443,0x63131615600663e0,0x665662727563b3b3,0x313b655056008805,0xb4b50f4b27272231,0xd6078877c660b224,0xf3a3aec0ecec680a,0xf68727235f83fa1,0x20b780b273131227,0xb870b7820bd1f0b2,0x6f02260bc4f0b670,0xb246f27593f400b7,0x60f0b72c3f491b2e,0x90044040f5babd4f,0xe05c60f707005590,0xf40fdb05b01e5051,0x73f40f0e040071,0x9100f2fb5f00b055,0x7110b110100b10a1,0x1140ea68681e9272,0x1310e40b040e30b0,0xe1f0b200b700b073,0xf680b8e4f0b6820b,0xb34f0770220b24,0x122d0fdb70596f27,0x868aa27279910101,0x31311e4033044116,0x6866272743fb4f40,0xe0f2e0e0f3e068,0x72722554031311e4,0xf0f1e0686855002,0x31311e300f0f2e,0x8681e527271e1b03,0x8682727003e17e06,0x13021f043145e06,0x224025b2725c91f4,0x25c20b252531314,0xba1e07220b62283e,0xb68ab274bf1f1b92,0x82f0726c2b427274,0x10f0276bd3f42625,0x5865274b51b90720,0x62266f92f081f24f,0x86051f05685e3f4,0x261e2323131213b6,0xc5ecec0a2f20270f,0xc1f2727594f3131e,0x85850b556060665,0xb9d31319b9b66508,0x86813fa4f2020226,0xe34342207070b0b6,0x741b1b430301e341,0x8d4686842b2b4272,0xf34f2733010140b,0x1213b523b27275b2,0x61e2526c22632313,0x530f220bed520e65,0x8682727313140442,0x21f4340b1e00b006,0xc20f33f526be5f41,0xffb5565f5f4710f4,0x2323131219b9b851,0x4c40fc5f26228282,0x1613b53b3b25b2db,0x5fb5566272736313,0xb1b0b1e1bde36565,0xb0b2b2b0b1e1b0b1,0x51e09e3448d0b1e2,0x15e01e51e01e1b1e,0x6a6a6e96695e156e,0x695e1a6e11e46464,0x81e464646a6a6e96,0xc60c0ca661161aa8,0x588a66116166aa6d,0x6aaa3f62b66aa645,0xe4bf1f4b881b61b6,0x66c4f0b655677670,0x66e45588ac667767,0x50b67fd4f0b1e046,0x6aa5e056651e0566,0x5885675f75f56a56,0x60600e6565501f5,0x29299e192e188060,0x226e41ea29292929,0x625041e03e464644,0x507b1e0285f2f4f2,0x1e09e3011f5e0656,0x51e021b21b252503,0x29299e192e15e01e,0x275e41ea29292929,0x2112122992922121,0x1b221b1b24272a92,0xabf1f2722a29b3f2,0x281e2d1f0b0e2828,0xe04226e425272d0e,0x5c220b1e05222e51,0x2251b299224295e0,0xe1f20bfd60f2723f,0x9e327020020200e2,0x1e01e1b5665031e0,0x9031e09e35e06565,0x5e01e51e02929292,0xe01e30b1b1b0b1e5,0x5e01e31e01e31e51]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 148 = s34_d_6.length := by decide +kernel
def s34_d_7:=[[w33,w4,w0,w2,w3,w1],[w16,w4,w0,w2,w3,w1],[w111,w4,w0,w2,w3,w1],[w21,w4,w0,w2,w3,w1],[w54,w4,w0,w2,w3,w1],[w19,w4,w0,w2,w3,w1],[w20,w4,w0,w2,w3,w1],[w65,w4,w0,w2,w3,w1],[w55,w4,w0,w2,w3,w1],[w102,w4,w0,w2,w3,w1],[w146,w4,w0,w2,w3,w1],[w393,w4,w0,w2,w3,w1],[w169,w4,w0,w2,w3,w1],[w39,w4,w0,w2,w3,w1],[w4,w0,w31,w2,w3,w1],[w4,w0,w2,w37,w3,w1],[w4,w0,w2,w14,w3,w1],[w4,w0,w2,w72,w3,w1],[w4,w0,w2,w3,w131,w1],[w4,w0,w2,w3,w15,w1],[w4,w0,w2,w3,w6,w1],[w4,w0,w2,w3,w1,w520],[w4,w0,w2,w3,w1,w17],[w4,w0,w2,w3,w1,w9],[w4,w0,w2,w3,w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 148) (nx := s34_x_6) (decHints s34_P 1569 [0x1771e148f91e10e0,0x4f0e1881e118fa1e,0xe192e131176f0e1a,0x1011000e1ad1152,0xa40a5a5900e905e9,0xb33d144040d40404,0x1c0b16f4d70b1430,0x85eb0b24f5d8575b,0x5b43c4b6fccbc0e0,0x4400b446d4454cb4,0xb5ba0f0b55b90f50,0x5b0f52c05bcdbd00,0xccbc002d05dd500b,0xa0e170e193e10ac0,0x100e1410131180e1,0x3ea9e90e1411fbbe,0x6f0e010e030e07e4,0xf0080e050e070e02,0x1e5041e09e40e0b6,0x3e51e011fdbfddb,0x771e12b94e10ac6e,0x1012b0e12b0e1311,0x91e85e187e100e14,0xa3632b161e45e85e,0x78b00f636f72f761,0xb6f1f82f061e87d8,0x2baa1e82ba2ba05e,0x8b0b1e85a2b50baa,0x58b10f50b8b8b31f,0x50b41f554e87d0e8,0xa3f11e098f31e05,0x800771e058f46f1e,0xe40e040f0e08d0e0,0x8041e01e40e84881,0xb1e0a2f7bb2f7b1e,0x102d2e082e01e807,0x1b0e180e1a0e132e,0x3e100e141011b0e1,0x272727277a279e17,0x231b125e41ea2774,0x34fe2f82730f2193,0xf71f020e787c00f2,0x1b972270a5f1c2a7,0x71b91b90b91b91b9,0xb2721e730f277272,0xf7c81f7c0b7c61f0,0x31e011f0b20f0ba2,0xe070093f11e0a8f,0x4f0e0b4f0e080e05,0x4949497724270e00,0x727277527091e049,0x2e051e01e5072e02,0xb0e370e31b3e302c,0xfb7f33030e180e32,0x33131b1b1f01e3f7,0x1fb11331133132b1,0xb90b91b9a91b9313,0xf44a2b40ba2ba491,0x68f1b1e030040b33,0x1e080e050e0771e0,0xe3fd3f1e008fc4f,0xe03131313131310e,0x1e01b91b95959012,0x1e178f94e15e01e5,0x11881e128fa1e177,0x2e192e100e141013,0x43ea9e95e191f11a,0xe070e090e01007e,0x3f0e0d4f0e080e05,0x5e92e0109e10e04,0x1f2e05001e50e090,0x31312e3117110e0a,0x272770e131313131,0x3427277277f6f27a,0xe390e390e390e38,0x2b42ba2ba0390e30,0x811313143c14f44a,0xb88313131312e311,0x1b91b9a2e3730e81,0x5e8c6f880e1491b9,0x3a0e300e3a0e3a34,0x887a22774cb44f40,0x232c3fb3f190e81b,0x1b91b9c5f23f31b1,0xf27872823e7591b9,0x880e752727727707,0xf9d266f56f4e8d6f,0xc05f20500f252f01,0x5e4590f54f5021d9,0x42f010b8f030e0,0xc1f0e01e51e01e4,0x5c64f0b00707088f,0x38f053e074f000b,0xf2e05003e500808,0x3131312e084f1e0c,0x13312e31191f1131,0x731b91b9a91b93ad,0x2ba2ba491b91b2e3,0x40e14a2b42b2e383,0x3d0f0e30346de4f,0xb91b91b9772f6f27,0x1232f5fe5f191b91,0x71b91b963f53f31b,0x7230f23e727707f2,0xf4fab27717f2730f,0x92f829d28ab31fab,0xe7b2fab50fab51f,0x2096ffda0fd1f64f,0xba2ba02f0fe0f15f,0xbaa2baa0e8c6f882,0x32b1636f3f06f1a2,0xd6f885a2b5d5f73f,0x1f4b4bf4f4b4b0e8,0x5b5ff2f769d674b6,0x87d887d4e854b60f,0x5b0fe1f553e8e6f8,0x341064ced25f600e,0x341331331341331,0x91b9591b92e01101,0x52b542e37309401b,0x44042e38304402b,0x97422770e142e343,0x994901b91b9591b,0x752727731b123219,0x52e07707027717f2,0x80f5580f010f560f,0x85fc2f8205f2850,0x6f94f0cdbda6f74f,0xe721f62f1c215f28,0x2b42b41e82b42b40,0xe8351636140a4450,0xc0e5081f6c50f6c1,0x6f88557605f67506,0xd0e53e0880800e8e,0xe855eb625f6550d,0xf445444f46b414f4,0xd44a1f033f44e4,0x54f5383f143c7f14,0x6f020f6bd1f6b56b,0x76b15fd7f76b06ba,0x5041f5e1f503f13f,0xf95f8525fe7f8505,0xbc2e0ccbc084f0d2,0xccc0f]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 25 = s34_d_7.length := rfl
def s34_d_8:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 25) (nx := s34_x_7) (decHints s34_P 40 [0xf5d89c6d872d90f7,0xf73cebcdcb4d0dc0,0x3d7dd72c7bd787a0,0xfb0fac8cc81d8bc8,0xad1cd0]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 845547308362497228
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s35_B s27_B s27_L (by decide +kernel)
def s35_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,16,17,19,20,21,23,24,25,27],[0,1,4,5,8,9,18,22,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,64,128,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728]
def s35_QM : List Nat := [1,2,16,32,256,512,262144,4194304,67108864,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1ffe0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 6543365497110312
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,7,[3,2,1,4],false) := mkSlice (w := 1) s36_B s13_B s13_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,7,[3,2,1,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,5,8,9,10,11,12,13,16,17,18,20],[0,1,2,4,6,7,14,15,19,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8,32,256,512,1024,2048,4096,8192,65536,131072,262144,1048576]
def s36_QM : List Nat := [1,2,4,16,64,128,16384,32768,524288,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_7:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x18fe0]) s36_cfg (LevelN_nil true s36_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 3254537239105532
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s37_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s37_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (1229782938247303441,6,[2,3,4],false) := mkSlice (w := 0) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (14757395258967641292,6,[4,2,3,0],true) := mkSlice (w := 2) s37_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (281470681808895,6,[1,0,2,3],false) := mkSlice (w := 0) s37_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (2459565876494606882,6,[2,3,4],false) := mkSlice (w := 1) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SliceProp true s37_R s37_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_12 : SliceProp true s37_R s37_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_13 : SliceProp true s37_R s37_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_14 : SliceProp true s37_R s37_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s37_B s4_B s4_L (by decide +kernel)
def s37_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(12297829382473034410,7,[1,2,3,4],false),(1229782938247303441,6,[2,3,4],false),(14757395258967641292,6,[4,2,3,0],true),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(281470681808895,6,[1,0,2,3],false),(2459565876494606882,6,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(723401728380766730,4,[1,3,4],false),(23925738098196565,4,[1,2,4],false),(47851476196393130,4,[1,2,4],false),(4222189076152335,4,[0,1,4],false),(93823560602965,4,[1,2,3],false),(187647121205930,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_14
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(8,[]),(3,[]),(4,[]),(2,[]),(10,[]),(5,[]),(9,[]),(6,[]),(11,[]),(13,[]),(14,[]),(1,[]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(1,0,1)]),(8,[(1,0,1)]),(12,[(0,0,1)]),(3,[(1,1,2)]),(3,[(1,0,1)]),(3,[(1,0,2)]),(7,[]),(2,[(3,0,2)]),(2,[(3,1,2)]),(6,[(1,2,3)]),(10,[(1,0,1)]),(2,[(2,0,2)]),(2,[(2,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(8,[(3,1,2)]),(8,[(1,1,2)]),(4,[(1,1,3)]),(2,[(0,0,1)]),(12,[(3,0,1)]),(10,[(3,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(9,[(1,0,2)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,3),(3,1,4)]),(4,[(3,1,3)]),(1,[(1,1,3)]),(1,[(1,2,3)]),(6,[(2,2,3)]),(6,[(3,2,3)]),(5,[(1,1,3)]),(10,[(1,1,2)]),(2,[(1,0,1),(0,0,1)]),(2,[(1,0,2),(3,1,3)]),(2,[(1,1,2),(3,0,3)]),(6,[(1,0,2)]),(6,[(1,0,3)]),(2,[(0,0,2)]),(2,[(0,1,2)]),(0,[(1,1,3),(1,1,2)]),(0,[(1,2,3),(1,1,2)]),(3,[(3,0,1)]),(3,[(3,0,2)]),(3,[(0,1,2)]),(1,[(1,1,3),(1,1,2)]),(1,[(1,2,3),(1,1,2)]),(12,[(0,0,2)]),(3,[(1,1,0),(3,2,4)]),(3,[(1,2,0),(3,1,4)]),(5,[(3,1,3)]),(3,[(1,1,2),(0,1,2)]),(1,[(1,1,3),(3,2,4)]),(11,[(1,0,2)]),(0,[(1,1,2),(1,4,3)]),(1,[(1,2,3),(3,1,4)]),(2,[(0,0,1),(1,3,2)]),(8,[(2,0,1)]),(2,[(0,0,1),(1,3,2),(1,0,1)]),(1,[(1,1,2)]),(1,[(1,1,2),(1,4,3)]),(4,[(2,1,3)]),(13,[(1,0,1)]),(13,[(1,0,2)]),(2,[(1,0,1),(1,3,2)]),(12,[(3,0,2)]),(2,[(0,0,2),(1,3,1)]),(2,[(0,1,2),(1,0,3)]),(6,[(1,2,3),(0,2,3)]),(7,[(1,0,2)]),(7,[(1,1,2)]),(2,[(3,0,2),(1,3,1)]),(2,[(3,1,2),(1,3,0)]),(5,[(2,1,3)]),(3,[(0,0,1)]),(3,[(0,0,2)]),(6,[(3,0,2)]),(6,[(3,0,3)]),(2,[(1,0,2),(1,0,1)]),(2,[(1,1,2),(1,0,1)]),(0,[(1,1,3),(1,2,4)]),(0,[(1,2,3),(1,1,4)]),(3,[(1,1,0),(3,3,4)]),(3,[(1,2,0),(3,3,4)]),(8,[(3,0,2)]),(10,[(2,0,1)]),(12,[(0,0,1),(3,3,2)]),(6,[(0,2,3)]),(2,[(1,0,2),(2,0,1)]),(2,[(1,1,2),(3,0,1)]),(2,[(2,0,1),(1,3,2)]),(2,[(3,0,1),(1,3,2)]),(2,[(1,0,2),(0,1,3)]),(2,[(1,1,2),(0,0,3)]),(2,[(0,0,1),(1,0,1),(3,3,4)]),(0,[(1,1,2),(2,4,3)]),(2,[(2,0,1),(3,0,1)]),(2,[(2,0,1),(2,3,2)]),(2,[(3,0,1),(2,3,2)]),(3,[(1,1,0),(0,3,4)]),(3,[(1,2,0),(0,3,4)]),(7,[(1,0,2),(3,1,3)]),(7,[(1,1,2),(3,0,3)]),(7,[(3,0,2)]),(7,[(3,1,2)]),(2,[(1,1,2),(1,0,2)]),(3,[(1,1,0),(0,2,4)]),(3,[(1,2,0),(0,1,4)]),(6,[(2,2,3),(1,4,0)]),(7,[(2,0,2)]),(7,[(2,1,2)]),(9,[(2,0,2)]),(1,[(1,1,2),(2,4,3)]),(7,[(1,0,1),(1,3,2)]),(7,[(1,0,2),(1,0,1)]),(7,[(1,1,2),(1,0,1)]),(7,[(3,0,2),(1,3,1)]),(7,[(3,1,2),(1,3,0)]),(6,[(2,0,2)]),(6,[(2,0,3)]),(7,[(2,0,1)]),(7,[(3,0,1)]),(2,[(1,0,2),(2,0,2)]),(2,[(1,0,2),(3,0,2)]),(2,[(1,1,2),(2,1,2)]),(2,[(1,1,2),(3,1,2)]),(2,[(2,0,2),(1,3,1)]),(2,[(2,1,2),(1,3,0)]),(6,[(3,2,3),(1,4,0)]),(7,[(0,0,1),(1,3,2)]),(7,[(1,0,2),(2,0,1)]),(7,[(1,1,2),(3,0,1)]),(7,[(0,0,1),(1,3,2),(1,0,1)]),(8,[(1,0,2)]),(10,[(1,0,2)]),(2,[(0,0,2),(3,3,1)]),(2,[(0,1,2),(2,0,3)]),(2,[(1,0,1),(2,0,1)]),(2,[(1,0,1),(3,0,1)]),(2,[(2,0,1),(3,3,2)]),(2,[(2,0,2),(1,0,1)]),(2,[(2,1,2),(1,0,1)]),(2,[(3,0,1),(3,3,2)]),(4,[(2,1,3),(1,4,2)]),(5,[(2,1,3),(1,4,2)]),(14,[(1,0,1)]),(14,[(1,0,2)]),(2,[(1,0,1),(2,3,2)]),(2,[(1,0,1),(3,3,2)]),(2,[(2,0,2),(3,0,2)]),(2,[(2,0,2),(3,3,1)]),(2,[(2,1,2),(3,1,2)]),(2,[(2,1,2),(3,3,0)]),(3,[(0,1,0),(1,4,2)]),(3,[(0,2,0),(1,1,4)]),(6,[(3,2,0),(1,4,3)]),(6,[(3,3,0),(1,4,2)]),(7,[(1,0,2),(0,1,3)]),(7,[(1,1,2),(0,0,3)]),(7,[(1,1,2),(1,0,2)]),(0,[(1,1,2),(1,1,3),(3,2,5)]),(0,[(1,1,2),(1,2,3),(3,1,5)]),(0,[(1,1,2),(1,4,3),(3,1,5)]),(0,[(1,1,2),(1,4,3),(3,2,5)]),(2,[(1,0,1),(1,0,2),(0,1,4)]),(2,[(1,0,1),(1,1,2),(0,0,4)]),(2,[(1,1,2),(1,0,2),(1,0,1)]),(11,[(2,0,2)]),(2,[(3,0,2),(3,3,1)]),(2,[(3,1,2),(3,3,0)]),(3,[(2,1,2),(1,4,3)]),(3,[(2,1,2),(3,4,3)]),(3,[(3,1,2),(1,4,3)]),(3,[(3,1,2),(3,4,3)]),(7,[(0,0,2),(3,3,1)]),(7,[(0,1,2),(2,0,3)]),(7,[(1,0,2),(2,0,2)]),(7,[(1,0,2),(2,1,3)]),(7,[(1,0,2),(3,0,2)]),(7,[(1,1,2),(2,0,3)]),(7,[(1,1,2),(2,1,2)]),(7,[(1,1,2),(3,1,2)]),(7,[(2,0,1),(1,3,2)]),(7,[(2,0,1),(3,3,2)]),(7,[(3,0,1),(1,3,2)]),(7,[(3,0,1),(3,3,2)]),(0,[(1,1,3),(1,2,3),(3,1,5)]),(0,[(1,1,3),(1,2,3),(3,2,4)]),(2,[(1,0,1),(1,1,2),(3,0,4)]),(2,[(1,0,1),(1,3,2),(3,1,4)]),(2,[(1,0,2),(1,1,2),(3,0,4)]),(2,[(1,1,2),(1,0,2),(3,1,4)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,3,5,6,7,9,10,11,15,16,17,19],[1,13,14,18,21,23,25,27,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [4,8,32,64,128,512,1024,2048,32768,65536,131072,524288]
def s37_QM : List Nat := [2,8192,16384,262144,2097152,8388608,33554432,134217728,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 209 209 511 12 9 512 (ofL [18049651735527937,550831656968]) (ofL [1152921504606846975,281474976710655]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2,5,7,4,10,9,8,11,13,14,3,19,6,17],[15,16,18,20,21,22,24,25,26,34,32,30,31,28,29,33],[36,51,52,35,41,37,42,48,38,39,40,43,53,54,77,50],[71,47,46,49,73,12,57,58,81,62,63,64,65,66,68,27],[75,67,70,60,61,59,690,589,700,44,45,79,80,82,55,56],[69,83,84,88,89,23,72,86,87,85,421,545,95,96,93,94],[106,99,100,108,109,110,211,78,103,212,213,240,256,76,105,130],[209,210,216,219,242,302,307,90,107,215,217,224,239,241,243,247],[248,260,286,683,687,111,114,115,214,223,225,227,231,264,265,266],[267,269,280,291,292,298,299,313,366,377,387,400,415,104,222,232],[235,244,250,251,252,259,261,268,272,283,290,293,296,300,301,310],[312,335,336,369,371,706,724,91,92,112,226,228,237,238,245,246],[257,258,262,263,270,271,273,274,276,277,285,305,306,308,309,314],[315,318,322,323,329,334,337,338,339,353,357,359,360,368,384,398],[510,553,641,721,113,118,119,218,220,221,230,234,249,253,255,279],[284,297,303,304,311,316,317,319,321,324,328,331,332,340,341,352],[356,361,367,374,376,388,389,390,394,395,401]]
def s37_d_3:=[[w74,w166,w8,w1],[w28,w20,w119,w1],[w28,w26,w6,w1],[w21,w29,w118,w1],[w29,w25,w6,w1],[w398,w0,w6,w1],[w150,w6,w47,w1],[w8,w2,w291,w3],[w8,w2,w3,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [0xd2f]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 9 = s37_d_3.length := rfl
def s37_d_4:=[[w66,w8,w2,w3,w156],[w73,w8,w2,w177,w3],[w320,w4,w0,w6,w1],[w23,w25,w0,w6,w1],[w16,w26,w0,w6,w1],[w93,w74,w4,w0,w36],[w93,w11,w4,w0,w2],[w93,w10,w4,w0,w3],[w93,w4,w0,w6,w46],[w74,w166,w4,w0,w1],[w74,w8,w36,w47,w1],[w75,w112,w4,w0,w1],[w325,w4,w0,w3,w1],[w326,w4,w0,w2,w1],[w222,w26,w0,w6,w1],[w223,w246,w0,w2,w1],[w18,w21,w29,w8,w1],[w18,w134,w0,w3,w1],[w18,w26,w3,w15,w1],[w334,w4,w0,w3,w1],[w337,w51,w0,w2,w1],[w164,w8,w2,w3,w62],[w28,w19,w20,w8,w1],[w28,w10,w8,w3,w1],[w28,w26,w2,w3,w1],[w28,w25,w2,w3,w1],[w28,w8,w6,w1,w9],[w28,w408,w2,w3,w1],[w28,w119,w2,w1],[w28,w2,w3,w507,w1],[w21,w118,w2,w15,w1],[w11,w29,w8,w2,w1],[w11,w10,w32,w0,w1],[w11,w10,w30,w0,w1],[w11,w10,w58,w0,w1],[w11,w101,w4,w0,w1],[w11,w248,w0,w2,w1],[w11,w116,w0,w2,w1],[w11,w32,w128,w2,w1],[w11,w32,w89,w2,w1],[w11,w252,w0,w2,w1],[w11,w192,w0,w2,w1],[w11,w254,w0,w2,w1],[w11,w26,w0,w6,w1],[w11,w26,w2,w15,w1],[w11,w25,w0,w2,w1],[w11,w77,w0,w2,w1],[w11,w8,w2,w15,w1],[w11,w8,w2,w47,w1],[w11,w257,w0,w2,w1],[w11,w119,w0,w2,w1],[w11,w27,w0,w2,w42],[w11,w27,w128,w2,w1],[w11,w27,w89,w2,w1],[w11,w265,w0,w2,w1],[w11,w198,w0,w2,w1],[w11,w267,w0,w2,w1],[w11,w51,w0,w2,w1],[w11,w88,w0,w2,w1],[w125,w10,w4,w0,w1],[w96,w12,w0,w2,w1],[w96,w32,w0,w2,w1],[w96,w58,w0,w2,w1],[w96,w8,w0,w2,w1],[w96,w27,w0,w2,w1],[w96,w53,w0,w2,w1],[w340,w4,w0,w2,w1],[w228,w25,w0,w6,w1],[w230,w245,w0,w3,w1],[w351,w4,w0,w2,w1],[w19,w135,w0,w2,w1],[w19,w25,w2,w14,w1],[w352,w4,w0,w2,w1],[w355,w50,w0,w3,w1],[w165,w8,w2,w3,w95],[w29,w26,w2,w3,w1],[w29,w25,w2,w3,w1],[w29,w8,w6,w1,w7],[w29,w409,w2,w3,w1],[w29,w118,w3,w1],[w29,w2,w483,w3,w1],[w20,w119,w14,w3,w1],[w10,w247,w0,w3,w1],[w10,w115,w0,w3,w1],[w10,w251,w0,w3,w1],[w10,w30,w127,w3,w1],[w10,w30,w106,w3,w1],[w10,w191,w0,w3,w1],[w10,w253,w0,w3,w1],[w10,w26,w0,w3,w1],[w10,w25,w0,w6,w1],[w10,w25,w14,w3,w1],[w10,w77,w0,w3,w1],[w10,w8,w14,w3,w1],[w10,w8,w3,w47,w1],[w10,w256,w0,w3,w1],[w10,w118,w0,w3,w1],[w10,w264,w0,w3,w1],[w10,w24,w0,w3,w45],[w10,w24,w127,w3,w1],[w10,w24,w106,w3,w1],[w10,w197,w0,w3,w1],[w10,w266,w0,w3,w1],[w10,w50,w0,w3,w1],[w10,w88,w0,w3,w1],[w97,w12,w0,w3,w1],[w97,w30,w0,w3,w1],[w97,w58,w0,w3,w1],[w97,w8,w0,w3,w1],[w97,w24,w0,w3,w1],[w97,w53,w0,w3,w1],[w358,w4,w0,w3,w1],[w362,w4,w0,w3,w1],[w112,w12,w6,w1,w17],[w112,w4,w0,w100,w1],[w363,w4,w0,w6,w1],[w166,w8,w6,w1],[w113,w12,w0,w6,w1],[w113,w58,w0,w6,w1],[w113,w8,w0,w6,w1],[w113,w53,w0,w6,w1],[w383,w4,w0,w6,w1],[w12,w0,w154,w6,w1],[w12,w0,w6,w1,w215],[w12,w2,w137,w1,w7],[w12,w3,w157,w1,w9],[w12,w6,w1,w17,w46],[w115,w0,w44,w3,w1],[w115,w3,w1,w17,w9],[w116,w0,w2,w41,w1],[w116,w2,w1,w17,w7],[w387,w0,w154,w6,w1],[w193,w25,w0,w6,w1],[w193,w0,w299,w3,w1],[w134,w0,w3,w6,w1],[w134,w2,w14,w3,w1],[w134,w2,w3,w15,w1],[w194,w26,w0,w6,w1],[w194,w0,w2,w305,w1],[w135,w0,w2,w6,w1],[w135,w2,w14,w3,w1],[w135,w2,w3,w15,w1],[w150,w0,w6,w1],[w150,w0,w6,w1,w46],[w26,w0,w70,w3,w1],[w26,w0,w482,w3,w1],[w26,w0,w35,w6,w1],[w26,w0,w3,w79,w1],[w26,w0,w6,w1,w7],[w26,w2,w35,w15,w1],[w26,w14,w3,w6,w1],[w26,w3,w15,w6,w1],[w26,w3,w6,w47,w1],[w25,w0,w22,w6,w1],[w25,w0,w2,w78,w1],[w25,w0,w2,w90,w1],[w25,w0,w2,w504,w1],[w25,w0,w6,w1,w9],[w25,w22,w14,w3,w1],[w25,w2,w14,w6,w1],[w25,w2,w15,w6,w1],[w25,w2,w6,w47,w1],[w77,w0,w36,w6,w1],[w77,w0,w22,w3,w1],[w77,w0,w2,w35,w1],[w77,w0,w2,w3,w1],[w77,w2,w14,w3,w1],[w77,w2,w3,w15,w1],[w77,w2,w3,w47,w1],[w400,w0,w2,w3,w1],[w401,w0,w2,w3,w1],[w402,w0,w2,w3,w1],[w403,w0,w2,w3,w1],[w8,w0,w154,w6,w1],[w8,w0,w6,w1,w215],[w8,w6,w47,w1,w46],[w414,w0,w6,w1],[w415,w0,w154,w6,w1],[w4,w0,w464,w6,w1],[w4,w0,w465,w3,w1],[w4,w0,w466,w2,w1],[w4,w0,w470,w3,w1],[w4,w0,w22,w122,w1],[w4,w0,w2,w291,w3],[w4,w0,w2,w493,w1],[w4,w0,w2,w3,w303],[w4,w0,w129,w35,w1],[w4,w0,w6,w1,w515],[w431,w2,w137,w3,w1],[w432,w0,w2,w1,w7],[w435,w2,w3,w157,w1],[w436,w0,w3,w1,w9],[w172,w0,w6,w1,w46],[w172,w2,w3,w1,w17],[w50,w0,w2,w3,w42],[w50,w0,w2,w3,w518],[w50,w0,w35,w6,w1],[w50,w0,w3,w79,w1],[w51,w0,w22,w6,w1],[w51,w0,w2,w78,w1],[w51,w0,w2,w3,w45],[w51,w0,w2,w3,w517],[w88,w0,w36,w6,w1],[w88,w0,w22,w3,w1],[w88,w0,w2,w35,w1],[w88,w0,w2,w3,w1],[w88,w2,w3,w1,w17],[w438,w0,w2,w3,w1],[w439,w0,w2,w3,w1],[w440,w0,w2,w3,w1],[w442,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 9) (nx := s37_x_3) (decHints s37_P 64 [0xfe2f53f53f73ff3f,0x9af2bb2fb2f63ff3,0x73fe2f63f2b40f2b,0xb7b7b9af7bf2ff2f,0x7b30f0e7b63fe2f2,0x3f0e1350f53f2b7b,0x2f11d2fd2f0e50fe,0xfd4ff2ff2f31b2fb,0xa4f2b2ba4f0e2be3,0x9d50ff3f73fa4f2b]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_4 : 211 = s37_d_4.length := by decide +kernel
def s37_d_5_0:=[[w63,w10,w12,w0,w3,w1],[w63,w10,w30,w0,w3,w1],[w63,w10,w8,w0,w3,w1],[w63,w10,w24,w0,w3,w1],[w63,w101,w4,w0,w3,w1],[w63,w25,w0,w2,w3,w1],[w63,w51,w0,w2,w3,w1],[w66,w28,w8,w2,w3,w1],[w66,w19,w4,w0,w2,w1],[w66,w10,w4,w0,w3,w1],[w66,w4,w0,w22,w3,w1],[w66,w4,w0,w2,w302,w1],[w66,w4,w0,w2,w3,w156],[w66,w4,w0,w2,w3,w62],[w66,w4,w0,w2,w122,w1],[w66,w4,w0,w2,w6,w1],[w61,w11,w12,w0,w2,w1],[w61,w11,w32,w0,w2,w1],[w61,w11,w8,w0,w2,w1],[w61,w11,w27,w0,w2,w1],[w61,w125,w4,w0,w2,w1],[w61,w26,w0,w2,w3,w1],[w61,w50,w0,w2,w3,w1],[w73,w18,w4,w0,w3,w1],[w73,w11,w4,w0,w2,w1],[w73,w29,w8,w2,w3,w1],[w73,w4,w0,w289,w3,w1],[w73,w4,w0,w2,w177,w3],[w73,w4,w0,w2,w35,w1],[w73,w4,w0,w2,w3,w95],[w73,w4,w0,w129,w3,w1],[w73,w4,w0,w3,w6,w1],[w218,w4,w0,w129,w3,w1],[w23,w75,w4,w0,w3,w1],[w23,w10,w12,w0,w3,w1],[w23,w10,w30,w0,w3,w1],[w23,w10,w8,w0,w3,w1],[w23,w10,w24,w0,w3,w1],[w23,w12,w0,w6,w1,w7],[w23,w12,w3,w6,w1,w17],[w23,w30,w0,w6,w1,w7],[w23,w25,w0,w2,w3,w1],[w23,w8,w0,w6,w1,w7],[w23,w24,w0,w6,w1,w7],[w23,w4,w0,w129,w3,w1],[w23,w4,w0,w3,w107,w1],[w23,w51,w0,w2,w3,w1],[w219,w4,w0,w2,w122,w1],[w57,w19,w20,w4,w0,w3],[w57,w10,w4,w0,w3,w1],[w57,w4,w0,w3,w6,w9],[w16,w75,w4,w0,w2,w1],[w16,w11,w12,w0,w2,w1],[w16,w11,w32,w0,w2,w1],[w16,w11,w8,w0,w2,w1],[w16,w11,w27,w0,w2,w1],[w16,w12,w0,w6,w1,w9],[w16,w12,w2,w6,w1,w17],[w16,w32,w0,w6,w1,w9],[w16,w26,w0,w2,w3,w1],[w16,w8,w0,w6,w1,w9],[w16,w27,w0,w6,w1,w9],[w16,w4,w0,w2,w121,w1],[w16,w4,w0,w2,w122,w1],[w16,w50,w0,w2,w3,w1],[w52,w18,w21,w4,w0,w2],[w52,w11,w4,w0,w2,w1],[w52,w4,w0,w2,w6,w7],[w86,w12,w2,w3,w1,w17],[w93,w74,w4,w0,w2,w3],[w93,w4,w0,w36,w6,w1],[w93,w4,w0,w2,w3,w13],[w93,w4,w0,w2,w6,w7],[w93,w4,w0,w3,w6,w9],[w74,w12,w0,w36,w6,w1],[w74,w8,w0,w36,w6,w1],[w74,w8,w2,w3,w47,w1],[w74,w4,w0,w36,w47,w1],[w75,w4,w0,w36,w6,w1],[w75,w4,w0,w283,w3,w1],[w75,w4,w0,w284,w2,w1],[w75,w4,w0,w2,w107,w1],[w75,w4,w0,w2,w1,w7],[w75,w4,w0,w121,w3,w1],[w75,w4,w0,w3,w1,w9],[w222,w26,w0,w2,w3,w1],[w223,w50,w0,w2,w3,w1],[w224,w126,w4,w0,w3,w1],[w225,w4,w0,w121,w3,w1],[w18,w21,w29,w4,w0,w1],[w18,w21,w8,w2,w15,w1],[w18,w126,w4,w0,w3,w1],[w18,w29,w8,w3,w1],[w18,w10,w12,w0,w3,w1],[w18,w10,w30,w0,w3,w1],[w18,w10,w8,w0,w3,w1],[w18,w10,w24,w0,w3,w1],[w18,w12,w0,w44,w3,w1],[w18,w12,w3,w1,w17,w9],[w18,w145,w0,w44,w3,w1],[w18,w26,w0,w3,w1],[w18,w26,w0,w3,w1,w9],[w18,w25,w0,w2,w3,w1],[w18,w8,w0,w44,w3,w1],[w18,w8,w3,w15,w1,w9],[w18,w151,w0,w44,w3,w1],[w18,w4,w0,w121,w3,w1],[w18,w4,w0,w3,w182,w1],[w18,w4,w0,w3,w1,w95],[w18,w50,w0,w3,w1,w9],[w18,w51,w0,w2,w3,w1],[w335,w4,w0,w2,w3,w1],[w124,w231,w4,w0,w2,w1],[w124,w19,w4,w0,w2,w1],[w124,w4,w0,w2,w6,w1],[w124,w4,w0,w2,w100,w1],[w124,w4,w0,w94,w6,w1],[w164,w28,w8,w2,w3,w1],[w164,w4,w0,w2,w3,w62],[w28,w21,w8,w2,w3,w1],[w28,w19,w20,w4,w0,w1],[w28,w19,w8,w2,w1],[w28,w20,w8,w2,w3,w1],[w28,w10,w4,w0,w3,w1],[w28,w8,w2,w3,w156,w1],[w28,w8,w2,w3,w1,w62],[w28,w8,w2,w3,w1,w9],[w28,w8,w2,w3,w1,w7],[w28,w8,w2,w6,w1],[w28,w4,w0,w6,w1,w9],[w226,w8,w2,w3,w1],[w21,w29,w8,w2,w3,w1],[w21,w12,w0,w2,w3,w45],[w21,w115,w0,w2,w3,w1],[w21,w8,w0,w2,w3,w45],[w21,w118,w0,w2,w3,w1],[w21,w4,w0,w2,w3,w62],[w141,w4,w0,w2,w1,w7],[w141,w4,w0,w2,w1,w162],[w141,w4,w0,w2,w110,w7],[w11,w96,w4,w0,w2,w1],[w11,w342,w4,w0,w2,w1],[w11,w19,w12,w0,w2,w1],[w11,w19,w32,w0,w2,w1],[w11,w19,w8,w0,w2,w1],[w11,w19,w27,w0,w2,w1],[w11,w29,w4,w0,w2,w1],[w11,w10,w4,w0,w2,w1],[w11,w10,w4,w0,w3,w1],[w11,w10,w4,w0,w6,w1],[w11,w10,w4,w0,w1,w9],[w11,w10,w4,w0,w1,w7],[w11,w10,w4,w0,w1,w13],[w11,w113,w4,w0,w2,w1],[w11,w76,w4,w0,w2,w1],[w11,w190,w4,w0,w2,w1],[w11,w380,w4,w0,w2,w1],[w11,w12,w0,w2,w3,w1],[w11,w12,w0,w2,w6,w1],[w11,w12,w0,w2,w1,w7],[w11,w12,w0,w2,w1,w13],[w11,w12,w0,w6,w1,w9],[w11,w12,w276,w2,w3,w1],[w11,w12,w2,w3,w1,w17],[w11,w145,w0,w2,w3,w1],[w11,w32,w0,w2,w3,w1],[w11,w32,w0,w2,w6,w1],[w11,w32,w0,w2,w1,w7],[w11,w32,w0,w2,w1,w13],[w11,w32,w0,w6,w1,w9],[w11,w30,w0,w2,w3,w1],[w11,w30,w0,w2,w1,w7],[w11,w30,w0,w2,w1,w13],[w11,w58,w0,w2,w3,w1],[w11,w58,w0,w2,w6,w1],[w11,w58,w0,w2,w1,w7],[w11,w58,w0,w2,w1,w13],[w11,w26,w0,w2,w3,w1],[w11,w8,w0,w2,w3,w1],[w11,w8,w0,w2,w6,w1],[w11,w8,w0,w2,w1,w7],[w11,w8,w0,w2,w1,w13],[w11,w8,w0,w6,w1,w9],[w11,w8,w2,w14,w3,w1],[w11,w8,w2,w3,w15,w1],[w11,w8,w2,w15,w1],[w11,w8,w2,w15,w1,w9],[w11,w151,w0,w2,w3,w1],[w11,w27,w0,w2,w3,w1],[w11,w27,w0,w2,w6,w1],[w11,w27,w0,w2,w1,w7],[w11,w27,w0,w2,w1,w13],[w11,w27,w0,w6,w1,w9],[w11,w24,w0,w2,w3,w1],[w11,w24,w0,w2,w1],[w11,w24,w0,w2,w1,w7],[w11,w24,w0,w2,w1,w13],[w11,w53,w0,w2,w3,w1],[w11,w53,w0,w2,w6,w1],[w11,w53,w0,w2,w1],[w11,w53,w0,w2,w1,w9],[w11,w53,w0,w2,w1,w7],[w11,w53,w0,w2,w1,w13],[w11,w4,w0,w22,w1,w7],[w11,w4,w0,w22,w1,w13],[w11,w4,w0,w2,w211,w1],[w11,w4,w0,w2,w15,w1],[w11,w4,w0,w2,w47,w1],[w11,w4,w0,w2,w1,w42],[w11,w4,w0,w2,w1,w81],[w11,w4,w0,w2,w1,w161],[w11,w4,w0,w2,w1,w82],[w11,w4,w0,w2,w1,w13],[w11,w4,w0,w2,w1,w217],[w11,w4,w0,w2,w45,w7],[w11,w4,w0,w2,w42,w9],[w11,w4,w0,w2,w81,w9],[w11,w4,w0,w70,w1,w9],[w11,w4,w0,w44,w6,w1],[w11,w4,w0,w138,w1,w9],[w11,w4,w0,w3,w79,w1],[w11,w4,w0,w6,w1,w9],[w11,w4,w128,w2,w1],[w11,w4,w128,w2,w1,w9],[w11,w4,w89,w2,w1],[w11,w4,w89,w2,w1,w9],[w11,w50,w0,w2,w3,w1],[w125,w4,w0,w2,w1,w13],[w125,w4,w0,w6,w1,w9],[w339,w4,w0,w2,w3,w1],[w96,w4,w0,w2,w1],[w96,w4,w0,w2,w1,w9],[w96,w4,w0,w2,w1,w13],[w341,w4,w0,w2,w3,w1],[w228,w25,w0,w2,w3,w1],[w230,w51,w0,w2,w3,w1],[w234,w4,w0,w2,w107,w1],[w19,w20,w8,w14,w3,w1],[w19,w12,w0,w2,w41,w1],[w19,w12,w2,w1,w17,w7],[w19,w147,w0,w2,w41,w1],[w19,w26,w0,w2,w3,w1],[w19,w25,w0,w2,w1],[w19,w25,w0,w2,w1,w7],[w19,w8,w0,w2,w41,w1],[w19,w8,w2,w14,w1,w7],[w19,w152,w0,w2,w41,w1],[w19,w4,w0,w2,w155,w1],[w19,w4,w0,w2,w107,w1],[w19,w4,w0,w2,w1,w62],[w19,w50,w0,w2,w3,w1],[w19,w51,w0,w2,w1,w7],[w353,w4,w0,w2,w3,w1],[w126,w4,w0,w3,w6,w1],[w126,w4,w0,w3,w100,w1],[w126,w4,w0,w85,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5_0 : LevelN true s37_T 5 s37_d_5_0 := levelStep_fast (nl := 211) (nx := s37_x_4) (decHints s37_P 508 [0xf17f59f20f85f49f,0x69f20f8bfbbf621d,0x7c041dfb3f29f47f,0xc61df0b72fa71df2,0x91df0b570df0a1df,0x3fec2b5b5bce0df9,0x10ac041df911df5,0x3fdcf981df781df5,0x38f65f0e0781df05,0xfd6f44f76f98f10f,0x4fb6f25fb8f10f68,0x2fb71df26c311df6,0xa470df1a1dfe9fa6,0xfb311df08f391df,0x63f2b6bdc6bf11df,0xecf0363f881dfccf,0xfeafccf00ecf005,0x61df0b72f43fc112,0x81df0e1e2f1e2f3c,0xfc3110f36f2a0df9,0x2f1f2f1e9fa62f71,0xb2f0d4f3a0df313f,0xfe3f73f0d4ff3f4d,0xf83fe71df0cf4d30,0xfd4fcaffb83f4d83,0x4f1e0bcfacfdaff5,0xf7cdbf04fa470dfe,0xf4fcb14f13ff4fac,0x21df7b7b90f7b7c,0xb7b9af7b772b0e7b,0xf6bf20f95ff4f2b7,0x39f9bf20f09f721d,0xd2e1a9fb9f77fb3f,0x71df5cf33f05f61b,0x305ff7fcd0b72f6c,0x92a1df691df06fac,0xdf09991df0b570df,0xffafab1e06c6c611,0x47b90f15f2bfafdc,0x2b18f40f2b9af2b4,0x15fbb15f2b40f2e,0x2b33f5b28f53f46f,0xf5b56f9e0df5bfaf,0xa90df442b46f2b0b,0xa40df2ba40df222b,0xb56fe1f2b56f0e2b,0x225990df52b45c42,0xbcb0dff4fcb2b40f,0xf48ffb0014f177f5,0x5f10fa6f54f86f10,0xf24f003f064f78f3,0x5f0e152fbfb34f93,0x8f0e141f25355f14,0xffb3724f25f124f8,0x34ffb0e493ffb393,0x3f96f2bf6134ffb4,0x3bf1ef0df110f111,0xf10f6c5510f96f3,0xffb112bf6c303f1,0x1fb300f76f11bf10,0xdfb1fbfb9cfb9c9c,0xbfb00f00f1100f18,0xfbfb00f1fbfb13f,0xe3ffb58f5fb13f5,0x6ffb5fb066ffb5fb,0xd0df064ffbe3f6,0x8d10f10f0ec0df0e,0xd10f10f44fb6f08d,0xa470df54f78f08d8,0x8f65fd6f00c6f6c0,0x8f0041a8fc8f98fb,0x3fbcfe8f0b570dfd,0xfd9fc9f15fbbf6fa,0xbda62f6d71dfd41d,0x1df52f75f63cd2e3,0x3a1dffb175f4bfb6,0x4af9391dfa470df9,0x2e0891df]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_1:=[[w165,w29,w8,w2,w3,w1],[w165,w4,w0,w2,w3,w95],[w29,w20,w8,w2,w3,w1],[w29,w8,w2,w177,w3,w1],[w29,w8,w2,w3,w1,w95],[w29,w8,w2,w3,w1,w9],[w29,w8,w2,w3,w1,w7],[w29,w8,w3,w6,w1],[w29,w4,w0,w6,w1,w7],[w235,w8,w2,w3,w1],[w20,w12,w0,w2,w3,w42],[w20,w116,w0,w2,w3,w1],[w20,w8,w0,w2,w3,w42],[w20,w119,w0,w2,w3,w1],[w20,w4,w0,w2,w3,w95],[w142,w4,w0,w3,w1,w9],[w142,w4,w0,w3,w1,w161],[w142,w4,w0,w3,w81,w9],[w10,w97,w4,w0,w3,w1],[w10,w361,w4,w0,w3,w1],[w10,w113,w4,w0,w3,w1],[w10,w98,w4,w0,w3,w1],[w10,w190,w4,w0,w3,w1],[w10,w382,w4,w0,w3,w1],[w10,w12,w0,w2,w3,w1],[w10,w12,w0,w3,w6,w1],[w10,w12,w0,w3,w1,w9],[w10,w12,w0,w3,w1,w13],[w10,w12,w0,w6,w1,w7],[w10,w12,w281,w2,w3,w1],[w10,w12,w2,w3,w1,w17],[w10,w147,w0,w2,w3,w1],[w10,w32,w0,w2,w3,w1],[w10,w32,w0,w3,w1,w9],[w10,w32,w0,w3,w1,w13],[w10,w30,w0,w2,w3,w1],[w10,w30,w0,w3,w6,w1],[w10,w30,w0,w3,w1,w9],[w10,w30,w0,w3,w1,w13],[w10,w30,w0,w6,w1,w7],[w10,w58,w0,w2,w3,w1],[w10,w58,w0,w3,w6,w1],[w10,w58,w0,w3,w1,w9],[w10,w58,w0,w3,w1,w13],[w10,w25,w0,w2,w3,w1],[w10,w8,w0,w2,w3,w1],[w10,w8,w0,w3,w6,w1],[w10,w8,w0,w3,w1,w9],[w10,w8,w0,w3,w1,w13],[w10,w8,w0,w6,w1,w7],[w10,w8,w2,w14,w3,w1],[w10,w8,w2,w3,w15,w1],[w10,w8,w14,w3,w1],[w10,w8,w14,w3,w1,w7],[w10,w152,w0,w2,w3,w1],[w10,w27,w0,w2,w3,w1],[w10,w27,w0,w3,w1],[w10,w27,w0,w3,w1,w9],[w10,w27,w0,w3,w1,w13],[w10,w24,w0,w2,w3,w1],[w10,w24,w0,w3,w6,w1],[w10,w24,w0,w3,w1,w9],[w10,w24,w0,w3,w1,w13],[w10,w24,w0,w6,w1,w7],[w10,w53,w0,w2,w3,w1],[w10,w53,w0,w3,w6,w1],[w10,w53,w0,w3,w1],[w10,w53,w0,w3,w1,w9],[w10,w53,w0,w3,w1,w7],[w10,w53,w0,w3,w1,w13],[w10,w4,w0,w2,w78,w1],[w10,w4,w0,w207,w3,w1],[w10,w4,w0,w14,w3,w1],[w10,w4,w0,w35,w1,w9],[w10,w4,w0,w35,w1,w13],[w10,w4,w0,w3,w47,w1],[w10,w4,w0,w3,w1,w45],[w10,w4,w0,w3,w1,w110],[w10,w4,w0,w3,w1,w92],[w10,w4,w0,w3,w1,w162],[w10,w4,w0,w3,w1,w13],[w10,w4,w0,w3,w1,w217],[w10,w4,w0,w3,w45,w7],[w10,w4,w0,w3,w42,w9],[w10,w4,w0,w3,w110,w7],[w10,w4,w0,w90,w1,w7],[w10,w4,w0,w41,w6,w1],[w10,w4,w0,w158,w1,w7],[w10,w4,w0,w6,w1,w7],[w10,w4,w127,w3,w1],[w10,w4,w127,w3,w1,w7],[w10,w4,w106,w3,w1],[w10,w4,w106,w3,w1,w7],[w10,w51,w0,w2,w3,w1],[w101,w4,w0,w3,w1,w13],[w101,w4,w0,w6,w1,w7],[w357,w4,w0,w2,w3,w1],[w97,w4,w0,w3,w1],[w97,w4,w0,w3,w1,w7],[w97,w4,w0,w3,w1,w13],[w360,w4,w0,w2,w3,w1],[w112,w102,w4,w0,w6,w1],[w112,w12,w0,w6,w1],[w112,w8,w0,w6,w1],[w112,w4,w0,w6,w1,w17],[w166,w4,w0,w6,w1],[w364,w4,w0,w2,w3,w1],[w366,w4,w0,w2,w3,w1],[w113,w4,w0,w6,w1],[w113,w4,w0,w6,w1,w13],[w241,w4,w0,w6,w1,w46],[w98,w4,w0,w35,w6,w1],[w98,w4,w0,w3,w79,w1],[w76,w4,w0,w22,w6,w1],[w76,w4,w0,w2,w78,w1],[w376,w4,w0,w2,w3,w1],[w377,w4,w0,w2,w3,w1],[w245,w51,w0,w2,w3,w1],[w246,w50,w0,w2,w3,w1],[w12,w0,w36,w6,w1,w13],[w12,w0,w22,w3,w1,w13],[w12,w0,w22,w6,w1,w7],[w12,w0,w2,w78,w1,w7],[w12,w0,w2,w35,w1,w13],[w12,w0,w2,w3,w1,w13],[w12,w0,w2,w3,w45,w7],[w12,w0,w2,w3,w42,w9],[w12,w0,w2,w90,w1,w7],[w12,w0,w2,w41,w6,w1],[w12,w0,w70,w3,w1,w9],[w12,w0,w44,w3,w6,w1],[w12,w0,w35,w6,w1,w9],[w12,w0,w3,w79,w1,w9],[w12,w0,w6,w1,w46],[w12,w0,w6,w1,w9,w7],[w12,w36,w6,w1,w17],[w12,w2,w70,w3,w1,w17],[w12,w2,w137,w3,w1],[w12,w2,w3,w90,w1,w17],[w12,w2,w3,w157,w1],[w12,w2,w3,w1,w45,w17],[w12,w2,w3,w1,w45,w315],[w12,w2,w3,w1,w42,w17],[w12,w2,w3,w1,w42,w316],[w12,w2,w3,w1,w17,w46],[w12,w2,w3,w1,w17,w13],[w12,w2,w6,w1,w17,w7],[w12,w3,w6,w1,w17,w9],[w247,w0,w2,w3,w1,w7],[w248,w0,w2,w3,w1,w9],[w115,w0,w2,w3,w1,w7],[w115,w0,w3,w1,w9],[w115,w2,w3,w1,w17],[w116,w0,w2,w3,w1,w9],[w116,w0,w2,w1,w7],[w116,w2,w3,w1,w17],[w390,w0,w2,w78,w1,w7],[w145,w0,w2,w3,w1,w13],[w145,w0,w44,w3,w6,w1],[w392,w0,w3,w79,w1,w9],[w147,w0,w2,w3,w1,w13],[w147,w0,w2,w41,w6,w1],[w250,w0,w6,w1,w46],[w32,w0,w2,w35,w1,w13],[w32,w0,w2,w3,w1,w13],[w32,w0,w2,w3,w42,w9],[w32,w0,w70,w3,w1,w9],[w32,w0,w35,w6,w1,w9],[w32,w0,w3,w79,w1,w9],[w32,w0,w6,w1,w9,w7],[w32,w128,w2,w3,w1,w9],[w32,w89,w2,w3,w1,w9],[w251,w0,w2,w3,w1,w7],[w30,w0,w22,w3,w1,w13],[w30,w0,w22,w6,w1,w7],[w30,w0,w2,w78,w1,w7],[w30,w0,w2,w3,w1,w13],[w30,w0,w2,w3,w45,w7],[w30,w0,w2,w90,w1,w7],[w30,w0,w6,w1,w9,w7],[w30,w127,w2,w3,w1,w7],[w30,w106,w2,w3,w1,w7],[w58,w0,w36,w6,w1,w13],[w58,w0,w22,w3,w1,w13],[w58,w0,w2,w35,w1,w13],[w58,w0,w2,w3,w1,w13],[w191,w0,w2,w3,w1,w7],[w191,w0,w2,w3,w1,w13],[w252,w0,w2,w3,w1,w9],[w192,w0,w2,w3,w1,w9],[w192,w0,w2,w3,w1,w13],[w253,w0,w2,w3,w1,w7],[w254,w0,w2,w3,w1,w9],[w193,w25,w0,w2,w3,w1],[w134,w0,w2,w44,w3,w1],[w134,w0,w2,w3,w1],[w194,w26,w0,w2,w3,w1],[w135,w0,w2,w3,w41,w1],[w135,w0,w2,w3,w1],[w150,w0,w2,w3,w1],[w150,w0,w2,w3,w1,w46],[w26,w406,w0,w2,w3,w1],[w26,w0,w2,w35,w3,w1],[w26,w0,w2,w3,w305,w1],[w26,w0,w2,w3,w6,w1],[w26,w0,w2,w3,w1,w7],[w26,w0,w2,w3,w1,w13],[w26,w0,w3,w6,w1],[w26,w0,w3,w6,w1,w9],[w26,w2,w14,w3,w1],[w26,w2,w14,w3,w1,w9],[w26,w2,w3,w15,w1],[w26,w2,w3,w15,w1,w9],[w25,w405,w0,w2,w3,w1],[w25,w0,w22,w2,w3,w1],[w25,w0,w2,w299,w3,w1],[w25,w0,w2,w3,w6,w1],[w25,w0,w2,w3,w1,w9],[w25,w0,w2,w3,w1,w13],[w25,w0,w2,w6,w1],[w25,w0,w2,w6,w1,w7],[w25,w2,w14,w3,w1],[w25,w2,w14,w3,w1,w7],[w25,w2,w3,w15,w1],[w25,w2,w3,w15,w1,w7],[w77,w0,w2,w3,w6,w1],[w77,w0,w2,w3,w1],[w77,w0,w2,w3,w1,w9],[w77,w0,w2,w3,w1,w7],[w77,w0,w2,w3,w1,w13],[w8,w0,w36,w6,w1,w13],[w8,w0,w22,w3,w1,w13],[w8,w0,w22,w6,w1,w7],[w8,w0,w2,w78,w1,w7],[w8,w0,w2,w35,w1,w13],[w8,w0,w2,w3,w1,w13],[w8,w0,w2,w3,w45,w7],[w8,w0,w2,w3,w42,w9],[w8,w0,w2,w90,w1,w7],[w8,w0,w2,w41,w6,w1],[w8,w0,w70,w3,w1,w9],[w8,w0,w44,w3,w6,w1],[w8,w0,w35,w6,w1,w9],[w8,w0,w3,w79,w1,w9],[w8,w0,w6,w1,w46],[w8,w0,w6,w1,w9,w7],[w8,w36,w6,w47,w1],[w8,w22,w14,w3,w1,w7],[w8,w2,w44,w14,w3,w1],[w8,w2,w44,w3,w15,w1],[w8,w2,w209,w3,w1],[w8,w2,w14,w3,w41,w1],[w8,w2,w14,w3,w1,w42],[w8,w2,w14,w3,w1,w13],[w8,w2,w14,w6,w1,w7],[w8,w2,w35,w15,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5_1 : LevelN true s37_T 5 s37_d_5_1 := levelStep_fast (nl := 211) (nx := s37_x_4) (decHints s37_P 862 [0xf7be6f881dfe6f9b,0x6f7b52f6b121df63,0xf6b03f2b7b5bf6be,0x227bb90df7774ff8,0x7b2b660df2b660df,0x77b74fe1f2b74f7b,0x7b5890df57b2275c,0xf6f3c9f6beb0df7b,0xf157f0e1520eac00,0xc124fac131f251c5,0x7f393f19f0e324fa,0xfac434fac1e493f4,0xf11a3fb5f27f6334,0xfb5f137f1a5f120,0xc146f20f20f7c552,0x10e4cac4c4c327f7,0x100fac1100f14cac,0xf11ac100f17f107f,0x11acac14c4c00f00,0x7bf50eaca3f5000f,0xc0ac0c6fac573fac,0xacb3f73fc6fac5a,0xf0dc0df0e0fc0df,0x21df29f04c4c20f2,0xf39f04c4c20f20f6,0x6f7c00b570df721d,0xf59f69f49fbbf006,0x40a41df0041abfcb,0xcf115c5c45c089f1,0xa4f79fa4f5c115c1,0x112b2b11181df12b,0xa4f2b2b412bf71df,0xe0daf04179fa4f2b,0xf7bb2fc81df030f1,0x7b030f7b541df30,0xcaf0a4f30f030f0,0xe04c4c641dffbf1e,0x50f0140741df99f0,0x1413750f50f590df,0xdf0b570df0140143,0x1dfa470dfe8f7a91,0x41dfb91df404f449,0xf791df449fc91df6,0x565fd91df891df4a,0x391df1991dfe91df,0xf06f591df71133e1,0xf50ffcf2e411691d,0xdf111e5c0e50f67,0x9ffc30f0efc4477b,0x60e70f4d4dfc67f7,0x70fd41df55d81df6,0xfca9ff81df660efc,0xb0df525080df5255,0x6f59d67f291df558,0x4585f175670f6fc1,0x6f41495f19438f3,0x6fcfc6117733fb9f,0x975b5bfcb9f70ffc,0x52fd9f4af73748f3,0xfcfc670f70f63344,0x1144136b6b70fd9f,0xf50f0e10e450f0e4,0xe21f590df590df50,0x71371173398f3111,0xf13154f7344f7344,0x473434113159f107,0x1721df41621df414,0x131a8f3abf1741df,0x111bf31117f117f4,0x116bf41376f176f7,0x1df63360b72f86f7,0x1f851df55613cf65,0x7f751df91f951df9,0xb51df6116a62f66f,0x1fd51df5561a51df,0xbfc51df81fe51df8,0x319d9d331e155664,0xfa62f4cf0e1f51df,0x16661dfa62f1261d,0x12f0afb51df361df,0x1f9f31d2f611a62f,0xfa51dfd2fa5f3a5f,0x1112f6cf12f1afe4,0xdf6d2f6d2ff2ff9f,0xafa1551a6696f361,0x2f9e0df62f01f110,0x5f1af7701f162f6,0xf5aa11f11f5bf62f,0xf0b72f2bf661df11,0xf367cf0b72f3d61d,0xf22f87f651dfa61d,0x3d5f11d2f6330b72,0xcfd2fef0df1ef0df,0xf271df22f2afd8f3,0x2f6d2fe2fd5f3322,0xb4466b5fa61df6d,0x1f0bf72f75f2af0b,0xb01f27f7cf101f0,0xb3f8f72f387f553,0x5f11f572f72f11f3,0xdf55d2fd2f97fdde,0x71df11dd9cfdd771,0xf137f471df133bf5,0xffbf97f1d2f3bf37,0x1dfa61df1bbf471d,0x118cf1d6f571dfb6,0x9f11c51df11c61df,0x361df311751df31e,0xf51df4cf2e1415cf,0x9f111e2b0e50f3af,0xb7b5c2e7b113d5ff,0x7b3af541df30f7b2,0xa3f7cf183f2b4d2b,0x413f951df5851df1,0xfd51df1222b2b554,0xafa3f771df1a3fa3,0x13f661df3112]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_2:=[[w8,w2,w3,w41,w15,w1],[w8,w2,w3,w308,w1],[w8,w2,w3,w15,w1,w45],[w8,w2,w3,w15,w1,w13],[w8,w2,w3,w47,w1,w13],[w8,w2,w15,w80,w1],[w8,w2,w15,w6,w1,w7],[w8,w2,w80,w311,w1],[w8,w2,w6,w47,w1,w7],[w8,w14,w3,w91,w1],[w8,w14,w3,w6,w1,w9],[w8,w3,w15,w6,w1,w9],[w8,w3,w91,w310,w1],[w8,w3,w6,w47,w1,w9],[w256,w0,w2,w3,w1,w7],[w257,w0,w2,w3,w1,w9],[w118,w0,w2,w3,w1,w7],[w118,w2,w3,w15,w1],[w119,w0,w2,w3,w1,w9],[w119,w2,w14,w3,w1],[w417,w0,w2,w78,w1,w7],[w151,w0,w2,w3,w1,w13],[w151,w0,w44,w3,w6,w1],[w420,w0,w3,w79,w1,w9],[w152,w0,w2,w3,w1,w13],[w152,w0,w2,w41,w6,w1],[w263,w0,w6,w1,w46],[w27,w0,w2,w35,w1,w13],[w27,w0,w2,w3,w1,w13],[w27,w0,w2,w3,w42,w9],[w27,w0,w70,w3,w1,w9],[w27,w0,w35,w6,w1,w9],[w27,w0,w3,w79,w1],[w27,w0,w3,w79,w1,w9],[w27,w0,w6,w1,w9,w7],[w27,w128,w2,w3,w1,w9],[w27,w89,w2,w3,w1,w9],[w264,w0,w2,w3,w1,w7],[w24,w0,w22,w3,w1,w13],[w24,w0,w22,w6,w1,w7],[w24,w0,w2,w78,w1],[w24,w0,w2,w78,w1,w7],[w24,w0,w2,w3,w1,w13],[w24,w0,w2,w3,w45,w7],[w24,w0,w2,w90,w1,w7],[w24,w0,w6,w1,w9,w7],[w24,w127,w2,w3,w1,w7],[w24,w106,w2,w3,w1,w7],[w53,w0,w36,w6,w1,w13],[w53,w0,w22,w3,w1,w13],[w53,w0,w2,w35,w1,w13],[w53,w0,w2,w3,w1,w13],[w4,w0,w448,w2,w3,w1],[w4,w0,w449,w2,w3,w1],[w4,w0,w36,w6,w100,w1],[w4,w0,w154,w6,w1],[w4,w0,w203,w3,w100,w1],[w4,w0,w203,w85,w6,w1],[w4,w0,w22,w207,w3,w1],[w4,w0,w22,w6,w1,w82],[w4,w0,w473,w2,w3,w1],[w4,w0,w2,w137,w1,w7],[w4,w0,w2,w78,w1,w82],[w4,w0,w2,w78,w1,w13],[w4,w0,w2,w476,w1,w7],[w4,w0,w2,w121,w1,w7],[w4,w0,w2,w205,w100,w1],[w4,w0,w2,w155,w6,w1],[w4,w0,w2,w35,w211,w1],[w4,w0,w2,w495,w3,w1],[w4,w0,w2,w3,w62,w7],[w4,w0,w2,w3,w95,w9],[w4,w0,w2,w122,w1,w7],[w4,w0,w2,w107,w6,w1],[w4,w0,w2,w6,w1,w62],[w4,w0,w129,w3,w1,w9],[w4,w0,w121,w3,w6,w1],[w4,w0,w205,w94,w6,w1],[w4,w0,w295,w6,w1],[w4,w0,w35,w6,w1,w92],[w4,w0,w3,w157,w1,w9],[w4,w0,w3,w79,w1,w92],[w4,w0,w3,w79,w1,w13],[w4,w0,w3,w498,w1,w9],[w4,w0,w3,w107,w1,w9],[w4,w0,w3,w182,w6,w1],[w4,w0,w3,w6,w1,w95],[w4,w0,w6,w47,w1,w46],[w4,w0,w6,w1,w215],[w4,w0,w6,w1,w17,w46],[w4,w0,w6,w1,w46,w317],[w4,w0,w6,w1,w46,w13],[w197,w0,w2,w3,w1,w7],[w197,w0,w2,w3,w1,w13],[w265,w0,w2,w3,w1,w9],[w198,w0,w2,w3,w1,w9],[w198,w0,w2,w3,w1,w13],[w266,w0,w2,w3,w1,w7],[w267,w0,w2,w3,w1,w9],[w430,w51,w0,w2,w3,w1],[w268,w0,w2,w44,w3,w1],[w268,w0,w2,w3,w1],[w434,w50,w0,w2,w3,w1],[w269,w0,w2,w3,w41,w1],[w269,w0,w2,w3,w1],[w172,w0,w2,w3,w1],[w172,w0,w2,w3,w1,w46],[w50,w0,w2,w35,w3,w1],[w50,w0,w2,w3,w510,w1],[w50,w0,w2,w3,w6,w1],[w50,w0,w2,w3,w1,w7],[w50,w0,w2,w3,w1,w13],[w50,w0,w3,w6,w1,w9],[w50,w2,w3,w1,w17],[w50,w2,w3,w1,w17,w9],[w51,w0,w22,w2,w3,w1],[w51,w0,w2,w487,w3,w1],[w51,w0,w2,w3,w6,w1],[w51,w0,w2,w3,w1,w9],[w51,w0,w2,w3,w1,w13],[w51,w0,w2,w6,w1,w7],[w51,w2,w3,w1,w17],[w51,w2,w3,w1,w17,w7],[w88,w0,w2,w3,w6,w1],[w88,w0,w2,w3,w1],[w88,w0,w2,w3,w1,w9],[w88,w0,w2,w3,w1,w7],[w88,w0,w2,w3,w1,w13],[w2,w208,w3,w15,w1],[w2,w14,w3,w306,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5_2 : LevelN true s37_T 5 s37_d_5_2 := levelStep_fast (nl := 211) (nx := s37_x_4) (decHints s37_P 411 [0x55227b2b77e51df5,0xfe5f4b13f9cf513f,0xf7b7b5c0e7b58f7b,0x74f87f2b57b57b11,0xb7b11f7b7b5c2e7b,0x7b7b74f271df61f2,0x52b50e2b40f5c40f,0xb2b56f0af2b01f2b,0x5c40f2b40f331af2,0xcf71f2b2b01f2b2b,0x118bf1312b2b56f6,0x7b55b309f16168f3,0xfbb0df0e7b37b55b,0x6f36314f35b3021d,0x12b6b156b2b56b1a,0xf2bdb0df2b2bf6f1,0xf0e1fb4411ac4718,0x4b4b50f50f40e150,0xac7b8fac7111e00f,0x4c130e1731164fac,0x9f13178f37b6f371,0x3ffb40e34fb69f41,0x29f1418d130e1fbb,0xfbcbffb99f439f14,0x41041fbac4c8fac,0xdf0cfe71dfebf89f,0xbf3e00efb02cf281,0xf03c3f3d41df541d,0x2e00a0df0050611d,0xd0e30f50f001a0df,0x731e050f0e30f9d9,0x413af0e01c2f1a9f,0x2fe1ff3fe1f0050f,0x3e04c4c1cff71dfb,0xf41590df50f4167f,0x7f347f1310e041c2,0x125f31188f311fb4,0x5f3439bf14125fac,0x1e911542e9115793,0x9d50e9d291df9d11,0x4a11df4591df9fcf,0xf57f757f4a70df74,0x70df470df559591d,0x5e0df7791df95a94,0x45f445f7a70df447,0xdf570df559791df,0x16f11b91df50b957,0xdf5755fd91df54dd,0xb7b55fc5f5c5fc91,0x1f2b31f2b77b7b77,0x40f42b42b2b4]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5 : List (List Nat) := (s37_d_5_0 ++ (s37_d_5_1 ++ s37_d_5_2))
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := (LevelN_append s37_l_5_0 (LevelN_append s37_l_5_1 s37_l_5_2))
def s37_x_5 := toC16 s37_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_5 : 642 = s37_d_5.length := by decide +kernel
def s37_d_6_0:=[[w63,w10,w4,w0,w3,w1],[w63,w10,w4,w0,w3,w1,w7],[w63,w76,w4,w0,w2,w3,w1],[w63,w12,w0,w2,w3,w1,w7],[w63,w30,w0,w2,w3,w1,w7],[w63,w8,w0,w2,w3,w1,w7],[w63,w24,w0,w2,w3,w1,w7],[w63,w4,w0,w2,w3,w1,w82],[w66,w57,w4,w0,w2,w3,w1],[w66,w28,w4,w0,w2,w3,w1],[w66,w4,w0,w2,w3,w1],[w66,w4,w0,w2,w3,w1,w7],[w61,w11,w4,w0,w2,w1],[w61,w11,w4,w0,w2,w1,w9],[w61,w98,w4,w0,w2,w3,w1],[w61,w12,w0,w2,w3,w1,w9],[w61,w32,w0,w2,w3,w1,w9],[w61,w8,w0,w2,w3,w1,w9],[w61,w27,w0,w2,w3,w1,w9],[w61,w4,w0,w2,w3,w1,w92],[w73,w52,w4,w0,w2,w3,w1],[w73,w29,w4,w0,w2,w3,w1],[w73,w4,w0,w2,w3,w1],[w73,w4,w0,w2,w3,w1,w9],[w218,w52,w4,w0,w2,w3,w1],[w23,w52,w4,w0,w2,w3,w1],[w23,w48,w4,w0,w2,w3,w1],[w23,w64,w4,w0,w3,w1],[w23,w10,w4,w0,w3,w1],[w23,w10,w4,w0,w3,w1,w7],[w23,w12,w0,w2,w3,w1,w7],[w23,w12,w0,w3,w6,w1],[w23,w12,w2,w3,w1,w17],[w23,w30,w0,w2,w3,w1,w7],[w23,w8,w0,w2,w3,w1,w7],[w23,w8,w0,w3,w6,w1],[w23,w8,w2,w3,w15,w1],[w23,w24,w0,w2,w3,w1,w7],[w23,w4,w0,w3,w6,w1,w17],[w23,w4,w0,w6,w1,w7],[w219,w57,w4,w0,w2,w3,w1],[w57,w16,w4,w0,w2,w3,w1],[w57,w19,w4,w0,w2,w3,w1],[w57,w20,w4,w0,w2,w3],[w57,w4,w0,w2,w302,w3,w1],[w57,w4,w0,w2,w3,w122,w1],[w57,w4,w0,w2,w3,w6,w1],[w57,w4,w0,w2,w3,w1,w9],[w57,w4,w0,w2,w3,w1,w7],[w57,w4,w0,w2,w3,w9],[w16,w48,w4,w0,w2,w1],[w16,w11,w4,w0,w2,w1],[w16,w11,w4,w0,w2,w1,w9],[w16,w64,w4,w0,w2,w3,w1],[w16,w12,w0,w2,w3,w1,w9],[w16,w12,w0,w2,w6,w1],[w16,w12,w2,w3,w1,w17],[w16,w32,w0,w2,w3,w1,w9],[w16,w8,w0,w2,w3,w1,w9],[w16,w8,w0,w2,w6,w1],[w16,w8,w2,w14,w3,w1],[w16,w27,w0,w2,w3,w1,w9],[w16,w4,w0,w2,w6,w1,w17],[w16,w4,w0,w6,w1,w9],[w52,w18,w4,w0,w2,w3,w1],[w52,w21,w4,w0,w2,w3],[w52,w4,w0,w289,w2,w3,w1],[w52,w4,w0,w2,w129,w3,w1],[w52,w4,w0,w2,w3,w6,w1],[w52,w4,w0,w2,w3,w1,w9],[w52,w4,w0,w2,w3,w1,w7],[w52,w4,w0,w2,w3,w7],[w86,w12,w0,w2,w3,w1],[w86,w8,w0,w2,w3,w1],[w86,w4,w0,w2,w3,w1,w17],[w93,w4,w0,w2,w3,w6,w1],[w74,w12,w0,w2,w3,w6,w1],[w74,w8,w0,w2,w3,w6,w1],[w74,w4,w0,w36,w6,w1],[w74,w4,w0,w2,w3,w47,w1],[w75,w48,w4,w0,w2,w3,w1],[w75,w64,w4,w0,w2,w3,w1],[w75,w4,w0,w2,w3,w6,w1],[w75,w4,w0,w2,w3,w1],[w327,w11,w4,w0,w2,w3,w1],[w224,w4,w0,w2,w3,w85,w1],[w225,w48,w4,w0,w2,w3,w1],[w18,w21,w12,w0,w2,w3,w1],[w18,w21,w8,w0,w2,w3,w1],[w18,w21,w4,w0,w2,w15,w1],[w18,w48,w4,w0,w2,w3,w1],[w18,w11,w4,w0,w3,w1,w9],[w18,w29,w4,w0,w3,w1],[w18,w10,w4,w0,w3,w1],[w18,w10,w4,w0,w3,w1,w7],[w18,w98,w4,w0,w3,w1,w9],[w18,w12,w0,w2,w3,w1,w7],[w18,w12,w0,w3,w1,w9],[w18,w12,w2,w3,w1,w17],[w18,w32,w0,w3,w1,w9],[w18,w30,w0,w2,w3,w1,w7],[w18,w8,w0,w2,w3,w1,w7],[w18,w8,w0,w3,w1,w9],[w18,w8,w2,w3,w15,w1],[w18,w27,w0,w3,w1,w9],[w18,w24,w0,w2,w3,w1,w7],[w18,w4,w0,w2,w3,w85,w1],[w18,w4,w0,w44,w3,w1],[w18,w4,w0,w94,w3,w1],[w18,w4,w0,w3,w15,w1,w9],[w18,w4,w0,w3,w1,w17,w9],[w18,w4,w0,w3,w1,w9,w92],[w18,w4,w0,w3,w1,w9,w7],[w18,w4,w0,w3,w1,w9,w13],[w185,w12,w0,w3,w1],[w185,w8,w0,w3,w1],[w124,w4,w0,w2,w94,w3,w1],[w124,w4,w0,w2,w3,w1],[w164,w28,w4,w0,w2,w3,w1],[w28,w21,w4,w0,w2,w3,w1],[w28,w19,w4,w0,w2,w1],[w28,w20,w4,w0,w2,w3,w1],[w28,w8,w2,w3,w1],[w28,w4,w0,w2,w3,w156,w1],[w28,w4,w0,w2,w3,w1,w62],[w28,w4,w0,w2,w3,w1,w9],[w28,w4,w0,w2,w3,w1,w7],[w28,w4,w0,w2,w6,w1],[w226,w4,w0,w2,w3,w1],[w21,w29,w4,w0,w2,w3,w1],[w21,w12,w0,w2,w3,w6,w1],[w21,w8,w0,w2,w3,w6,w1],[w21,w8,w2,w14,w3,w1],[w21,w8,w2,w3,w15,w1],[w21,w4,w0,w2,w3,w45],[w21,w4,w0,w2,w3,w110],[w21,w4,w106,w2,w3,w1],[w141,w4,w0,w2,w3,w1],[w141,w4,w0,w2,w3,w1,w110],[w48,w4,w0,w283,w2,w3,w1],[w48,w4,w0,w2,w121,w3,w1],[w48,w4,w0,w2,w3,w6,w1],[w48,w4,w0,w2,w3,w1,w9],[w48,w4,w0,w2,w3,w1,w7],[w48,w4,w0,w2,w1,w7],[w11,w19,w4,w0,w2,w1],[w11,w19,w4,w0,w2,w1,w9],[w11,w55,w4,w0,w2,w1],[w11,w55,w4,w0,w2,w1,w9],[w11,w98,w4,w0,w2,w3,w1],[w11,w12,w0,w2,w3,w1],[w11,w12,w0,w2,w3,w1,w9],[w11,w32,w0,w2,w3,w1],[w11,w32,w0,w2,w3,w1,w9],[w11,w8,w0,w2,w3,w1],[w11,w8,w0,w2,w3,w1,w9],[w11,w27,w0,w2,w3,w1],[w11,w27,w0,w2,w3,w1,w9],[w11,w4,w0,w276,w2,w3,w1],[w11,w4,w0,w2,w44,w3,w1],[w11,w4,w0,w2,w14,w3,w1],[w11,w4,w0,w2,w3,w15,w1],[w11,w4,w0,w2,w3,w1],[w11,w4,w0,w2,w3,w1,w45],[w11,w4,w0,w2,w3,w1,w17],[w11,w4,w0,w2,w3,w1,w9],[w11,w4,w0,w2,w3,w1,w92],[w11,w4,w0,w2,w3,w1,w7],[w11,w4,w0,w2,w3,w1,w13],[w11,w4,w0,w2,w15,w1],[w11,w4,w0,w2,w15,w1,w9],[w11,w4,w0,w2,w6,w1],[w11,w4,w0,w2,w6,w1,w9],[w11,w4,w0,w2,w6,w1,w13],[w11,w4,w0,w2,w1,w9,w7],[w11,w4,w0,w2,w1,w9,w13],[w11,w4,w0,w2,w1,w7],[w11,w4,w0,w2,w1,w7,w13],[w11,w4,w0,w2,w1,w13],[w11,w4,w0,w3,w6,w1,w9],[w11,w4,w0,w6,w1,w9],[w125,w4,w0,w2,w3,w1,w9],[w345,w10,w4,w0,w2,w3,w1],[w231,w4,w0,w2,w94,w3,w1],[w234,w64,w4,w0,w2,w3,w1],[w19,w20,w12,w0,w2,w3,w1],[w19,w20,w8,w0,w2,w3,w1],[w19,w20,w4,w0,w14,w3,w1],[w19,w64,w4,w0,w2,w3,w1],[w19,w10,w4,w0,w2,w1,w7],[w19,w76,w4,w0,w2,w1,w7],[w19,w12,w0,w2,w3,w1,w9],[w19,w12,w0,w2,w1,w7],[w19,w12,w2,w3,w1,w17],[w19,w32,w0,w2,w3,w1,w9],[w19,w30,w0,w2,w1,w7],[w19,w8,w0,w2,w3,w1,w9],[w19,w8,w0,w2,w1,w7],[w19,w8,w2,w14,w3,w1],[w19,w27,w0,w2,w3,w1,w9],[w19,w24,w0,w2,w1,w7],[w19,w4,w0,w2,w94,w3,w1],[w19,w4,w0,w2,w14,w1,w7],[w19,w4,w0,w2,w41,w1],[w19,w4,w0,w2,w85,w1],[w19,w4,w0,w2,w1,w17,w7],[w19,w4,w0,w2,w1,w9,w7],[w19,w4,w0,w2,w1,w7,w82],[w19,w4,w0,w2,w1,w7,w13],[w188,w12,w0,w2,w1],[w188,w8,w0,w2,w1],[w126,w4,w0,w2,w3,w85,w1],[w126,w4,w0,w2,w3,w1],[w165,w29,w4,w0,w2,w3,w1],[w29,w20,w4,w0,w2,w3,w1],[w29,w8,w2,w3,w1],[w29,w4,w0,w2,w177,w3,w1],[w29,w4,w0,w2,w3,w1,w95],[w29,w4,w0,w2,w3,w1,w9],[w29,w4,w0,w2,w3,w1,w7],[w29,w4,w0,w3,w6,w1],[w235,w4,w0,w2,w3,w1],[w20,w12,w0,w2,w3,w6,w1],[w20,w8,w0,w2,w3,w6,w1],[w20,w8,w2,w14,w3,w1],[w20,w8,w2,w3,w15,w1],[w20,w4,w0,w2,w3,w42],[w20,w4,w0,w2,w3,w81],[w20,w4,w89,w2,w3,w1],[w142,w4,w0,w2,w3,w1],[w142,w4,w0,w2,w3,w1,w81],[w64,w4,w0,w284,w2,w3,w1],[w64,w4,w0,w2,w3,w107,w1],[w64,w4,w0,w2,w3,w6,w1],[w64,w4,w0,w2,w3,w1,w9],[w64,w4,w0,w2,w3,w1,w7],[w64,w4,w0,w3,w1,w9],[w10,w60,w4,w0,w3,w1],[w10,w60,w4,w0,w3,w1,w7],[w10,w76,w4,w0,w2,w3,w1],[w10,w12,w0,w2,w3,w1],[w10,w12,w0,w2,w3,w1,w7],[w10,w30,w0,w2,w3,w1],[w10,w30,w0,w2,w3,w1,w7],[w10,w8,w0,w2,w3,w1],[w10,w8,w0,w2,w3,w1,w7],[w10,w24,w0,w2,w3,w1],[w10,w24,w0,w2,w3,w1,w7],[w10,w4,w0,w281,w2,w3,w1],[w10,w4,w0,w2,w14,w3,w1],[w10,w4,w0,w2,w3,w41,w1],[w10,w4,w0,w2,w3,w15,w1],[w10,w4,w0,w2,w3,w1],[w10,w4,w0,w2,w3,w1,w42],[w10,w4,w0,w2,w3,w1,w17],[w10,w4,w0,w2,w3,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6_0 : LevelN true s37_T 6 s37_d_6_0 := levelStep_fast (nl := 642) (nx := s37_x_5) (decHints s37_P 3669 [0xac0e0232df3e1df0,0xdf2e0a22df20f0bc,0x2df4c4c53fb2fd12,0xdf622dfb22dfbc33,0x2df63fe2f002f322,0x62df140b20bd1f44,0xe42df052df0bab75,0xb82df53f1e3f4c0f,0x82df382df0b582df,0xb3fd2df63f417af2,0xd0fdb2dffb2df0ba,0x2dfd23dfb2f1d4f1,0xdfcf2dfdf2df0bff,0x20bd1ffbe2f14bf2,0xdf0f2f0410b0200b,0x80fc2f2c2c22ce70,0xb05b980df8dafe4f,0x3feaf36fabec05b5,0x511b4f0e44c0df17,0xe5b4f05b4f0e0ab,0xb80f36fece4f083f,0x37f3f04f1eb4faba,0x4f2713df913df0b0,0xaf83fabb4f4c0dfb,0xb0e07b1dfd51df0c,0xf2e0fa1df10f09cf,0xdf8d8df4f05f1a1d,0xfaa1df0b1df9c8b1,0xdff7f08f0f1f8a1d,0x662df37a2ac1f542,0xff42df252dfa9b4,0xdfe82dff4f315f7c,0xdf672df772dfab72,0x9b10e2dff7f73572,0xf3d0feb2df1c2dfa,0x4f2df033df05f3fa,0xde2dfee2dffe2dfa,0x20a2ac1f08f3ac7,0xcf70df05e0df073a,0xf14fa0fc3f3c3c23,0xbdc6b06ba80df856,0x10bfce0df28f9b06,0x9b511c4f0e42c0df,0xc4f0dc14f5c4f0e0,0xb9ba0f28f018f0e5,0xf01446f03f1ec4f9,0xdfc4f2813dfac13d,0x9e0df18f9bc4f2c0,0x2bf9b020024f9b9b,0x93f0cb0ab1df02d0,0x19beb22bbbbc7feb,0xa0df0eb93fef0df1,0xac04e1df01ea0f06,0x38f1e0116d1e020f,0x2f622df4c4c34f,0xf17052df66f48f08,0x134f144f3bf471c0,0x4f4411ed45c43143,0x5665c44f11d90df5,0xffcb52dffc66599,0xc54f669952259fc7,0xdf2c9a0ffc69fc6f,0xf41bf1747af37382,0xd0f13fb2df0bab66,0x5e138f186f76f131,0x11e2b1141bd12b13,0x7b57b7b5662b86f1,0xb0e27b7b37b2b37b,0x5c7ba7b2d2dfa0f7,0x2df2c2b11f3e7b2b,0x196f431bf2df13df,0xe093f04154feb48f,0x6044f86f3b1e0db0,0xe080e01bf96f4cdb,0xab20013fabab0081,0x2cdc1df01d0d6f0,0x2c22ce70dff3f06b,0xdf01d11ebc7f58f,0xcdc9b1d222c2c06a,0xc2fdcdcc2f2a0dfd,0x2ce70dfdaf0ec58f,0xe4f13f1dd90df2c2,0x6fc2f054b004f0e0,0x22ce70df2c5200aa,0xc0ab200913df1d1d,0xd68fc2f22ce70df2,0x22001db80df0111,0xf2cb80dfc2f9b9b0,0xb80df1c0df2cb80d,0xcc1ddcc2fa6f9b22,0xf33abcc22cbcbd7f,0xf08a0df0cc64fa8,0x10ffb0e51df01e8,0xdb6f88f1e0337d1e,0x5f080f1faa1df8d7,0x4f0bb0532df078f2,0x8f743c0f14252df6,0x5c713413b6f335fb,0x3e90df45f7733fd7,0xdffc5995665c35f3,0x25970f66fc70f952,0x70f670f45f669952,0x772df3c980f80f69,0x8f755f347572df14,0x13d0f111c2dfa9b7,0x112e388f365fc6f3,0x1e2b3373cd32b313,0x12b40f1662b65f33,0xf2b0e22b2b12b2b1,0x40f0b0e2bbc2df80,0x2df01f4e2b3c2b5c,0x398f713de2df11fe,0xe064f07345feb25f,0x6035f65f1b1e0db0,0xe080e055f98f8ddb,0x6f003c041df0e081,0xc8f3c23cf70df5b4,0x8a0df02d33ccd7f,0xdfececab2d223c3c,0xc8fc3fececc3f3a0,0x3c23cf70df56f0dc,0xf0014f24f2de90df,0xdfd8fc3f054b0003,0xf70df3c09b200c13,0xb311dfc3f2d23c,0xd2d23cf70df3c520,0x22002dd80df0332,0xf3cd80dfc3fabab0,0xd80df5c0df3cd80d,0xf52decc3fd8fab22,0x31371522555c180d,0xe8f2be7fc0f5c314,0x12be7f11e5c4a0df,0x131331552b0e22b5,0xfe7f5ce7fd0f2b31,0xfe8f5020525e2be7,0x4f003f0db180dfe7,0xdfa11df4bf054b00,0xf4b8b611df75f911,0x6e6fc0f152df352d,0xf8fd0f0c2dfa7f5c,0xd14412b65bf5a0df,0x3df0e1f4d30f30f4,0xb0e6f5bf0e0e1f80,0x1f00e1f0e074f0ef,0x96f8f4b2254b200e,0xf95f0c0611df874f,0xf121dff6f1c0021d,0x1f11df2a13dfd13d,0xcf6f1c95f0220144,0xf93f07f8b8b05500,0xe91df9c51f564f85,0x17f08b8b0b2696c2,0xbf8bcb2cb970df8b,0xec7651df61d5f106,0xf1119f5b0c63cfcb,0xdfcbec3851df61f5,0xdf16fb5f157f6751,0xfa5ffbb5f5bcb970,0xb2cb970df8b020c8,0x1dfea1df8cc059fc,0x2206b0e090f00da,0xc7b46fbbf09af5e,0xc00c007b00c7b37f,0xe05e1df0a5f09af0,0xe0c22df20f0bcac0,0xca3f8bf2e0d12df1,0x2df6afd22dfbc4c4,0x2df7bf09f0002f32,0x62df33f390df1414,0xf19e42dffd0bab77,0xdf44a3f1cbf491c0,0x552df464ed2e4862,0x3333fb3f69f2e411,0x5b5b962df5bfc511,0xd52df64bfc8cfc55,0xdf0cfc0e20c0c6fc,0x70f0efc0c0e5bc52,0x64ed4e45b5bfcb3f,0xe10e433f4972df4,0xdf1177390df390df,0x2dffd0b682df7092,0xdf7bf41947af4928,0x6db2dfcd0bab31e2,0xe18bf19bf161d0f1,0xe1414c2df161bd2,0x113333fc5f39f47f,0xb3355332e2df37b5,0xdf7b555b0e27b537,0x37b372e311f7b3d2,0x37bc5f37f0c0e7b3,0xdf161bd4e1b5f35b,0x40e133f11f2df2f2,0xdf3233df11335b5b,0xdf16cf2dfcd0b003,0xb269fb09f1461bf2,0x27f060f208b08b0,0x57f80e026f0e060e,0xe00efb029f49f19f,0xd0d0e20c60d0d61,0xc560df888b0d90f,0x7d0c560df560df0e,0x46fabf041c5f1e0,0xf223df41b3f123df,0xdbc2f41390df423d,0x418323df0e041808,0x13141414141410e0,0x7731e434430e1414,0x402fe1737361e963,0xa2691e31e63e35e1,0x1dbfebf541df020c,0xc220c0116c0e4aaf,0x80088bebf0220e06,0x9f7d0c6c6c0e0c6c,0x1dfecab5b0ab79f8,0xdf02ab28641df874,0xe090f0fbf5b28951,0xe0f3fac1df09af2,0x1df1c40f1e02205b,0x1c0040f01c40fa4,0xbb32df599f09af1c,0x5b99f0cf5b2bb085,0xe22b55b50e5b41e,0xd41df73fa9f641df,0xf2b5bb9f2b2bbe5b,0x2b0cf2b67f2ba41d,0xf880fd7ffbf2b77f,0x25b980dfd41dfea,0x836f741df80f033f,0x7f26f5a5b0e02a9f,0xf0c9f25b980df5b6,0xf5b77f2ab288713d,0xdf1e01cf025b980d,0xfb13df0e021e0a90,0x8b8bb9f8ba40df04,0xa90df8b0020e05b0,0xdf411990df0c9f00,0xe0990df8e01440c0,0xfd9fd7f40f82283,0x1d1d0e0d7f00d7f4,0xfcb06b26b8c32df5,0xd4352df4b8ba5f2c,0xd1a7f5c6746c0f1f,0x12b63cbec16d0f1c,0xc101f9c2df11cbcb,0xcb2b2b0b01fec22e,0x1f2bfbfec1ecbec,0xac2df7b533501f2b,0x2e35225311f7b11f,0x1f3cb32cfecb5f37,0xe07d0011ecec331,0x10033fb03cf751df,0x3ecec0e032f00221,0xe0ec22ec14413e03,0x40fecec0e0d70df1,0x5144100d70df040f,0xec2e0b51df1e0522,0xdf1e0a51dffbfbec,0x21df01c0b51dfc51,0xb970dfcb095f6bf0,0xcc08b200d13df2c,0xcb970dfcb05a007f,0xcb970dfcb52000b2,0xb85f213df33cccc2,0xb00223b0cce80df3,0xfcbe80df880dfaba,0xdf6c0dfcbcbe80d,0xa61dfccccab22e8,0x1b1df10f09cfb5e,0xf51dfe9f01a1df1e,0xa1df2b1df9c0fbfb,0xf261df0f1f8a1dfe,0xcfb0e0550d61df4c,0x6c6c02a1df006c09,0xdfca1df9c0e08d8d,0x2aaf6c03a1df9a1,0xf0e91df9c51fa205,0xc0e297f556c6c510,0x147c0f87f1691556,0x6c471df3e6c9c9c3,0x9bb6f2aff51df7cf,0x271df3b1df6c364a,0x2f62fa41a4f4f87f,0x47572dfe5f1691a6,0xe51f9c51f6c6c71,0x4cf771dfaafaaf9c,0xa71df9c76478f9cf,0x522519c9c1f7fe5f,0x9c3113d0fccf1661,0xf6c6c881df9c9c6c,0x9facf6c6cdcf981d,0x81df9c36188fbcfe,0x105fccf781dfecf2,0x6f166156c6c5149c,0x9c6c9c3113de2df0,0x1df4af6c6cfbfb9c,0x6125ff81dffbfb26,0xcfb08f06ffcf51f3,0xf10f51f9c97f526,0xfba1df51f9c08001,0x881df8c225b520f1,0x522552010f051f9c,0x14410051f9c981df,0xf5f2e0f1f1e05225,0x7d0e016f0efb0d5f,0x20250f1f7a1df1e0,0xf51f9c471df41f0,0x8cfd81df080010f1,0x9c613df0f1fea1df,0xf051f9c3e010f51f,0x9fe71df691df00f9,0x56c10f556c10f50f,0x6cfb6c6cdcf6c6c5,0xf1e06c6c10ffb9c,0xdf10f361df10f6c1,0xcaaf6c9cecf0a311,0x1df09e0df10f10f6,0xcfacf2e0f1f1e0ba,0xa1df0e010f0efb07,0x71df4af3e0f1f00e,0xdf791df1e0f1f007,0xdf0080e0661dff71,0xe0f1f0af9c9cff81,0x33000af9ce5f06f0,0xf1f3b007a1df3b88,0xcc0df7d2afbcf0e0,0xc71dffb9c491dffb,0xcff1fc91df10f10f,0x71df591df1e01af5,0xcfd91df3afa91dfd,0xdf87fccf1e01af6,0xdfb91dffb4b0df4b,0xf6a1df181dffb891,0xe080e06cf5cfc61d,0x271df781df1e01b3,0xcf1b0df1b0df9c9c,0x5a007f4e0a71dff,0x1df5b1df26caaf6c,0x2dfbcb1f55e0df4b,0xbf08b8ba2697c281,0xf8bbb2bb870df8bd,0x1df639e1df30db1d,0xb1c6bd1dfbbdc4cd,0x1df635af33fb1df6,0x1df6dd1dfbbdc1ed,0xdf912dfeb1df35c,0x99faceb1df6bbb87,0x2bb870df8b02058f,0xdf6af8eb09c1dfbb,0x490df37342df0712,0xdfeda9b4a62df52f,0xbc1df493c0f39f42,0x2e7b62df77f51df3,0xf2e733b42df767fd,0x331152f0c1dfcc1d,0x56b6bc62df6b70f5,0xf52df68cfc4b70f5,0x1c70f0e21c1c670f,0x70ffc1c0e6ba52df,0xb6b70f0c1df70ffc,0xfedac72df4192df6,0xf7197572df79672d,0x7082df767fd4e74c,0xdf490df0e30e752f,0xa9b13e2df3344490,0xf163d0f36eb2dfbd,0x363cd2e3e9f32c1d,0xf4c1df0e373ab2df,0x331152f6c1df3c1d,0x512b1e14e2df12b1,0x2df2b11556b0e22b,0x6b0e140e101f2bdc,0xc2b2beb1df0e12b1,0xf2b6c1dfa41df2b1,0x2dfbda5f2df1333d,0xf3ac463de2df36ee,0xf2df363cd4e3261d,0x6b70e352f39f2dfa,0x8b08ba26933116b,0xf0736c1df79f00d2,0x6f2e060e0f3f8c1d,0xac0fb1df5c1df802,0xe04c4c1c1df7c1df,0xf0e21c660f60f61,0x2f8890f60f8b60f6,0x6d1c52f52f0e1c5,0xdb730c1dfe03df2e,0x3dff03df0e073808,0x13dfc3f73490df11,0x1737343430e07380,0x1e41441e17373134,0x1e1414161e961441,0x6be14111e31e13e3,0xdf021c0b2691e11e,0x4baf117ffc1df0d1,0xf007c221c0117c0e,0x7c800802208bfc1d,0xc1df6d1c7c7c0e1c,0x1dfdc9b6b09b27fe,0xdf029b281d1df82d,0xe6b03d1df6b28fd1,0xb56b56b6b0e26b71,0xdf0bf5d1df1d1df7,0x8d1df2b7bbe6b4d1,0x7b6d1df7b6b37f7b,0xcf2b7d1df2b3d1df,0x1dfce0df8a0fc7f2,0xf052f026ba80df4d,0x5d1df828f2d1dfa0,0xdf29b288813df002,0xf0026ba80df6b6d1,0xdf26f50b6b00361d,0x1df26ba80df6b7d1,0xe021e0b90df0e09d,0x8b660df03f723df0,0x20e06b08b8b8d1df,0x9d1df00b90df8b00,0x44fb0df411890df0,0xb822800890dfce01,0xe0c7f7bad1dfc7f7,0xfed4b8b2d2d0c7f1,0xd5c6476c0f37152d,0xbdc36d0f330c2dfb,0x5225101f1e12b61b,0x42e12b01fcc2df2b,0xc1101f1eb1df1bb1,0x1f5bbbb5dcdc0cfd,0xdc22dc311f8af3a1,0xd1dfdcdc0ebb7b7b,0x3bbbb11f7b11f7b3,0xbd1dfdd1df2e06d3,0xe042f22330011ac0,0xdc37733e011dcdc2,0xdcdc4e0190dfdc22,0x144100190df07b7b,0xdcdc6e01e1df5225,0xe1df1e00e1dfacac,0xf121df00c01e1df2,0xb870dfbb0f6fdb1d,0xaeb08b200a13df2b,0xeb2bb870dfbb5200,0xdfbb050b085f0eb,0xb07f523df112bb87,0xb00221b0ebc80df1,0xfbbc80df780df9b9,0xdf3c0dfbbbbc80d,0x8e1dfebeb9b22c8,0xdf007c0bcac0e055,0xc0e04c4c7c7c0e12,0x22df522df822dfb,0xb1f0b20502baf7c0,0x7c7c520f0812dfbc,0xdf557c0e2ee1df55,0xbc13741693c0fce1,0x1df7cfe1df3e7cbc,0xbab34fbe1dfa3fae,0xde1dfe22df7c1670,0xf0b430b453fce1df,0x37af7f1df0b72f72,0xeb1f7c7c4374369,0x1dfbafbafbcb1fbc,0x46766f6f1df7bf5f,0x163f7f1df8f1dfbc,0xf102df52251bcbc,0xcbc7cbc13311661d,0xc7c502df302df7cb,0x8bfff1df7c402df7,0x1dfbc16338f002df,0x2df202df602dfdf,0xf57c7c517bc1b2f1,0x3311661bf2dff02d,0xc7c4c4cbcbc7cbc1,0x8fe02df09fd02df7,0x12dfb1f163acac4,0xdf527cace2ff02df,0x2020f20fb1fbcee1,0xb1fbc302df52255,0xdf0f1df702df080e,0xf8c226b52002f722,0x41020f0b1fbc402d,0xf5af6e002f522514,0x912df4c4cac09e1d,0x2f422df1e06d0e0,0xbcfe1df31f020250,0x1fbc3e020f20fb1f,0x5cf0e0b]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_1:=[[w10,w4,w0,w2,w3,w1,w7],[w10,w4,w0,w2,w3,w1,w82],[w10,w4,w0,w2,w3,w1,w13],[w10,w4,w0,w2,w6,w1,w7],[w10,w4,w0,w14,w3,w1],[w10,w4,w0,w14,w3,w1,w7],[w10,w4,w0,w3,w6,w1],[w10,w4,w0,w3,w6,w1,w7],[w10,w4,w0,w3,w6,w1,w13],[w10,w4,w0,w3,w1,w9],[w10,w4,w0,w3,w1,w9,w7],[w10,w4,w0,w3,w1,w9,w13],[w10,w4,w0,w3,w1,w7,w13],[w10,w4,w0,w3,w1,w13],[w10,w4,w0,w6,w1,w7],[w101,w4,w0,w2,w3,w1,w7],[w112,w4,w0,w6,w1],[w365,w4,w0,w2,w3,w1],[w371,w4,w0,w2,w44,w3,w1],[w372,w4,w0,w2,w3,w1],[w373,w4,w0,w2,w3,w41,w1],[w102,w4,w0,w36,w6,w1],[w374,w4,w0,w2,w3,w1,w45],[w375,w4,w0,w2,w3,w1,w42],[w241,w4,w0,w2,w3,w1,w46],[w98,w4,w0,w2,w35,w3,w1],[w98,w4,w0,w2,w3,w1,w13],[w98,w4,w0,w3,w6,w1,w9],[w76,w4,w0,w22,w2,w3,w1],[w76,w4,w0,w2,w3,w1,w13],[w76,w4,w0,w2,w6,w1,w7],[w190,w4,w0,w2,w3,w1,w13],[w379,w4,w0,w2,w3,w1],[w242,w4,w0,w2,w3,w1],[w381,w4,w0,w2,w3,w1],[w12,w0,w36,w6,w1],[w12,w0,w22,w2,w3,w1,w7],[w12,w0,w2,w70,w3,w1],[w12,w0,w2,w44,w3,w1],[w12,w0,w2,w35,w3,w1,w9],[w12,w0,w2,w3,w90,w1],[w12,w0,w2,w3,w41,w1],[w12,w0,w2,w3,w91,w1],[w12,w0,w2,w3,w80,w1],[w12,w0,w2,w3,w6,w1,w9],[w12,w0,w2,w3,w6,w1,w7],[w12,w0,w2,w3,w6,w1,w13],[w12,w0,w2,w3,w1,w45],[w12,w0,w2,w3,w1,w42],[w12,w0,w2,w3,w1,w46],[w12,w0,w2,w3,w1,w9,w7],[w12,w0,w2,w3,w1,w9,w13],[w12,w0,w2,w3,w1,w7,w13],[w12,w0,w2,w3,w1,w13],[w12,w0,w2,w80,w1],[w12,w0,w2,w6,w1,w7],[w12,w0,w3,w91,w1],[w12,w0,w3,w6,w1,w9],[w12,w36,w2,w3,w1,w17],[w12,w2,w3,w6,w1,w17],[w12,w2,w3,w1,w17,w9],[w12,w2,w3,w1,w17,w7],[w115,w0,w2,w3,w1],[w116,w0,w2,w3,w1],[w145,w0,w2,w44,w3,w1],[w147,w0,w2,w3,w41,w1],[w250,w0,w2,w3,w1,w46],[w32,w0,w2,w35,w3,w1,w9],[w32,w0,w2,w3,w6,w1,w9],[w32,w0,w2,w3,w1,w9,w7],[w32,w0,w2,w3,w1,w9,w13],[w32,w0,w2,w3,w1,w13],[w32,w0,w3,w6,w1,w9],[w30,w0,w22,w2,w3,w1,w7],[w30,w0,w2,w3,w6,w1,w7],[w30,w0,w2,w3,w1,w9,w7],[w30,w0,w2,w3,w1,w7,w13],[w30,w0,w2,w3,w1,w13],[w30,w0,w2,w6,w1,w7],[w58,w0,w2,w3,w6,w1,w13],[w58,w0,w2,w3,w1,w9,w13],[w58,w0,w2,w3,w1,w7,w13],[w58,w0,w2,w3,w1,w13],[w26,w0,w2,w3,w1],[w26,w0,w2,w3,w1,w9],[w25,w0,w2,w3,w1],[w25,w0,w2,w3,w1,w7],[w8,w0,w36,w6,w1],[w8,w0,w22,w2,w3,w1,w7],[w8,w0,w2,w70,w3,w1],[w8,w0,w2,w44,w3,w1],[w8,w0,w2,w35,w3,w1,w9],[w8,w0,w2,w3,w90,w1],[w8,w0,w2,w3,w41,w1],[w8,w0,w2,w3,w91,w1],[w8,w0,w2,w3,w80,w1],[w8,w0,w2,w3,w6,w1,w9],[w8,w0,w2,w3,w6,w1,w7],[w8,w0,w2,w3,w6,w1,w13],[w8,w0,w2,w3,w1,w45],[w8,w0,w2,w3,w1,w42],[w8,w0,w2,w3,w1,w46],[w8,w0,w2,w3,w1,w9,w7],[w8,w0,w2,w3,w1,w9,w13],[w8,w0,w2,w3,w1,w7,w13],[w8,w0,w2,w3,w1,w13],[w8,w0,w2,w80,w1],[w8,w0,w2,w6,w1,w7],[w8,w0,w3,w91,w1],[w8,w0,w3,w6,w1,w9],[w8,w43,w2,w3,w15,w1],[w8,w2,w14,w72,w3,w1],[w8,w2,w14,w3,w6,w1],[w8,w2,w14,w3,w1,w9],[w8,w2,w14,w3,w1,w7],[w8,w2,w3,w15,w6,w1],[w8,w2,w3,w15,w1,w9],[w8,w2,w3,w15,w1,w7],[w8,w2,w3,w6,w47,w1],[w118,w0,w2,w3,w1],[w119,w0,w2,w3,w1],[w151,w0,w2,w44,w3,w1],[w152,w0,w2,w3,w41,w1],[w263,w0,w2,w3,w1,w46],[w27,w0,w2,w35,w3,w1,w9],[w27,w0,w2,w3,w6,w1,w9],[w27,w0,w2,w3,w1,w9,w7],[w27,w0,w2,w3,w1,w9,w13],[w27,w0,w2,w3,w1,w13],[w27,w0,w3,w6,w1,w9],[w24,w0,w22,w2,w3,w1,w7],[w24,w0,w2,w3,w6,w1,w7],[w24,w0,w2,w3,w1,w9,w7],[w24,w0,w2,w3,w1,w7,w13],[w24,w0,w2,w3,w1,w13],[w24,w0,w2,w6,w1,w7],[w53,w0,w2,w3,w6,w1,w13],[w53,w0,w2,w3,w1,w9,w13],[w53,w0,w2,w3,w1,w7,w13],[w53,w0,w2,w3,w1,w13],[w4,w0,w274,w2,w3,w1],[w4,w0,w274,w2,w3,w1,w9],[w4,w0,w280,w2,w3,w1],[w4,w0,w280,w2,w3,w1,w7],[w4,w0,w36,w6,w47,w1],[w4,w0,w36,w6,w1,w17],[w4,w0,w36,w6,w1,w13],[w4,w0,w203,w2,w3,w85,w1],[w4,w0,w288,w2,w3,w1],[w4,w0,w22,w2,w3,w1,w82],[w4,w0,w22,w14,w3,w1,w7],[w4,w0,w22,w3,w1,w9,w7],[w4,w0,w22,w3,w1,w7,w13],[w4,w0,w22,w3,w1,w13],[w4,w0,w22,w6,w1,w7],[w4,w0,w2,w70,w3,w1,w17],[w4,w0,w2,w129,w3,w1],[w4,w0,w2,w137,w3,w1],[w4,w0,w2,w78,w1,w7],[w4,w0,w2,w44,w14,w3,w1],[w4,w0,w2,w44,w491,w3,w1],[w4,w0,w2,w44,w3,w15,w1],[w4,w0,w2,w44,w3,w1,w13],[w4,w0,w2,w121,w3,w1],[w4,w0,w2,w205,w94,w3,w1],[w4,w0,w2,w295,w3,w1],[w4,w0,w2,w94,w3,w6,w1],[w4,w0,w2,w94,w3,w100,w1],[w4,w0,w2,w207,w3,w1,w7],[w4,w0,w2,w488,w3,w1],[w4,w0,w2,w209,w3,w1],[w4,w0,w2,w155,w3,w1],[w4,w0,w2,w155,w3,w1,w7],[w4,w0,w2,w14,w3,w41,w1],[w4,w0,w2,w14,w3,w1,w42],[w4,w0,w2,w14,w3,w1,w13],[w4,w0,w2,w14,w6,w1,w7],[w4,w0,w2,w35,w3,w1,w92],[w4,w0,w2,w35,w15,w1,w9],[w4,w0,w2,w35,w1,w9,w7],[w4,w0,w2,w35,w1,w9,w13],[w4,w0,w2,w35,w1,w13],[w4,w0,w2,w3,w90,w1,w17],[w4,w0,w2,w3,w122,w1],[w4,w0,w2,w3,w157,w1],[w4,w0,w2,w3,w41,w15,w1],[w4,w0,w2,w3,w41,w511,w1],[w4,w0,w2,w3,w41,w1,w13],[w4,w0,w2,w3,w107,w1],[w4,w0,w2,w3,w85,w6,w1],[w4,w0,w2,w3,w85,w100,w1],[w4,w0,w2,w3,w211,w1,w9],[w4,w0,w2,w3,w308,w1],[w4,w0,w2,w3,w182,w1],[w4,w0,w2,w3,w182,w1,w9],[w4,w0,w2,w3,w15,w1,w45],[w4,w0,w2,w3,w15,w1,w13],[w4,w0,w2,w3,w6,w100,w1],[w4,w0,w2,w3,w100,w1],[w4,w0,w2,w3,w47,w1,w13],[w4,w0,w2,w3,w1,w45,w17],[w4,w0,w2,w3,w1,w45,w315],[w4,w0,w2,w3,w1,w45,w7],[w4,w0,w2,w3,w1,w45,w13],[w4,w0,w2,w3,w1,w62],[w4,w0,w2,w3,w1,w42,w17],[w4,w0,w2,w3,w1,w42,w316],[w4,w0,w2,w3,w1,w42,w9],[w4,w0,w2,w3,w1,w42,w13],[w4,w0,w2,w3,w1,w95],[w4,w0,w2,w3,w1,w110,w7],[w4,w0,w2,w3,w1,w110,w162],[w4,w0,w2,w3,w1,w81,w9],[w4,w0,w2,w3,w1,w81,w161],[w4,w0,w2,w3,w1,w17,w46],[w4,w0,w2,w3,w1,w17,w13],[w4,w0,w2,w3,w1,w46,w317],[w4,w0,w2,w3,w1,w9,w161],[w4,w0,w2,w3,w1,w9,w13],[w4,w0,w2,w3,w1,w161],[w4,w0,w2,w3,w1,w92,w13],[w4,w0,w2,w3,w1,w7,w162],[w4,w0,w2,w3,w1,w7,w13],[w4,w0,w2,w3,w1,w162],[w4,w0,w2,w3,w1,w82,w13],[w4,w0,w2,w3,w1,w13],[w4,w0,w2,w3,w1,w13,w217],[w4,w0,w2,w3,w45,w7],[w4,w0,w2,w3,w42,w9],[w4,w0,w2,w3,w110,w7],[w4,w0,w2,w3,w81,w9],[w4,w0,w2,w90,w1,w7],[w4,w0,w2,w41,w6,w1],[w4,w0,w2,w158,w1,w7],[w4,w0,w2,w85,w6,w1],[w4,w0,w2,w15,w80,w1],[w4,w0,w2,w15,w6,w1,w7],[w4,w0,w2,w80,w311,w1],[w4,w0,w2,w6,w47,w1,w7],[w4,w0,w2,w6,w1,w17,w7],[w4,w0,w2,w6,w1,w9,w7],[w4,w0,w2,w6,w1,w7],[w4,w0,w2,w6,w1,w7,w82],[w4,w0,w2,w6,w1,w7,w13],[w4,w0,w70,w3,w1,w9],[w4,w0,w44,w3,w6,w1],[w4,w0,w138,w3,w1,w9],[w4,w0,w94,w3,w6,w1],[w4,w0,w14,w3,w91,w1],[w4,w0,w14,w3,w6,w1,w9],[w4,w0,w35,w6,w1,w9],[w4,w0,w3,w79,w1,w9],[w4,w0,w3,w15,w6,w1,w9],[w4,w0,w3,w91,w310,w1],[w4,w0,w3,w6,w47,w1,w9],[w4,w0,w3,w6,w1,w17,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6_1 : LevelN true s37_T 6 s37_d_6_1 := levelStep_fast (nl := 642) (nx := s37_x_5) (decHints s37_P 4661 [0x6af4f1dfc02df080,0xfb1fbcd03df002f,0x5cf9f1df112df02,0x20f557c20f51e080,0xc7c502df7c7c557c,0x7c7c20facbc7cac7,0xf1cf20f7c20f1e0,0x7cbc602df00b68f2,0xf0caf20f20f7cbaf,0x1df2e002f1e0722d,0x20f0eac0ae1dfff,0x2df3e002f006af0e,0xf1e002f005f1dfd0,0xe0661dfaf1df212d,0x1b00422df1b88110,0xbe1df002df0e002f,0xbca02dfacbc0df6d,0x2df20f20f2f1dfac,0x8000aff9f02fa1,0xf1af6f1dfe02dfbc,0xf3f1dfb02df0e002,0xcfb12dfbf1df412d,0xf1dff02df0e00af6,0xdf102df2e01afbc7,0xfac3b0df3b0dfce1,0xcf1dfac312df612d,0x6cff9f7e1df222df,0x1df202df1e03b1e0,0x2b0df2b0dfbcbcde,0x85f4e08f1df012df,0x2df27cbaf7c050b0,0x3dfee0f2ff22df03,0xdf414832df10e092,0xa4f1e041411e0732,0x32dfa4f932dfa4f0,0x220022014411e06,0xeb90f90f05500220,0xf90f690dfcc790df,0x1f2680df91f56990,0xecec9e0522514419,0x1f569032f1e0fbfb,0xe430f181f2580df8,0xd30f0eb30f114d0,0x3df0e00d0df13df,0xf4d8c8c3e4d030f7,0xe1f632df0d4d4d30,0x82f2537d3f25140d,0x29d290df9d59d014,0x3df02a037f32df9d,0x2df32fb70dfa2051,0x2c1fa603df5d3d04,0xf380dfbded6e1dfa,0x20b01432f042df12,0xfc70df0b20b03df0,0x503df5d3d242df42,0xdfdb61df0b2d1f0b,0x2f242df22f480dfc,0xdfdd243fdd55d3d4,0xe47c0df1c61df7e1,0xe00d220c011d3f0,0xdf500500c8b0022,0x560df560df0e0c56,0x522514410d0d7d0c,0x2f1e0acacdcdc9e0,0x1182f0e49c0df104,0x1c8b0e060f221c0,0xf0e1c82f50050220,0x160f60f6d1c82f82,0x4d5c14417e41441e,0xe4d852df4d4d5c4d,0x1652df41732df440,0xf4e6f5c842df5c44,0xa42df9e1df79443d,0x25257575331942df,0x2df1e3090df952df,0x645cc0f131435c25,0xdf533df959595996,0x2df6699252599633,0x73d5fc0f16619f35,0x2df49c33df799314,0x545113c42dfd5f45,0x1f80dfb52df25254,0xf35c052df113140e,0xf959595996675cc0,0x9252599933df833d,0x1c0f1fb1df152df9,0x3313741e6999e1df,0xc71f71f5c75751e7,0x9960e37739925255,0x1e41161467913436,0x255c61f61f5c4545,0x1149314141419925,0xe4e33df463766996,0xf463c0f75c97cf70,0x5c97ae1df477643d,0x42dfc43df461c0f4,0x1165c5c7cfae1df8,0x5d3fd52df45451e4,0x14425d3f52e52df2,0xf33cfe42df4140e,0x75751e73311d5f3c,0x2062df2582ff52df,0x1dff42df772582f5,0x70e39e1df1c0f1bd,0xf4545453e4113371,0x162df9da33dfb33d,0x4652df7425250e9d,0x7117370e34140e14,0xa70df743df4f33df,0x42af7be1df4752df,0x3df4043df3d31c0f,0xc87fc42dfbe1dfe4,0xff43df7843df3d35,0xd15c2afce1df942d,0x3d53d53d53d3d5d5,0xd262dfd43df053df,0xfce1df9e1df2525d,0x41441e15c5c87fd5,0x5c61f61f5c14415e,0x6441941414161e96,0x943df2efdcdcd699,0xf752df7722f362df,0xcde1df14a42df144,0x71e3776149465c65,0x1f71f5c37735e737,0x3973737361e965c7,0xdf2eedbdbd699677,0x2df4412f462df143,0x1df37452df335f75,0x5446379765c65c27,0xfc5bfc90f3e8c58c,0xf22fc6fc162df66b,0xfcfc852df70ffc90,0xfc8b4b4b54b58c8c,0xf6b70ffc852df70f,0xdffc5b54f462df70,0x6e8f262df645f362,0x5661e94b4b8b228b,0xf243df343df95959,0x9b9b6fc69b3f462d,0x1df70f262df70f66,0x661e92525fc9a947,0xa43dfb43df959595,0x62dffc0c1df362df,0xab670f69fe1dffc2,0x4252570f90b966ab,0x14415e41442e1445,0xb962df5b5b75b5b7,0x862df417414410e5,0x7651df7762df7441,0x73473477410e3775,0x6b6b377346b6b41e,0x43447430e6bc62df,0x2df73cd1df4a62df,0x9910e6991f9773b6,0x680dfa1f680dfa1f,0x2df46629ff62df66,0xf0e974474571dfe6,0x80dfa1f9910e6981,0xdf272df580dfa1f5,0x90f1df4172df41c1,0xe12e49d447741e69,0xa1f290dfa1f9d9d1,0xe144372df74290df,0xf493117370e34140,0xe417472df8cf872d,0x72df721f9771df70,0x4a72dff23df43675,0x1572df49cf72f1df,0x2df2f1df033df5d7,0xe3ddd3d721fe5f47,0xf62fa62fa3133df2,0xfe5f8cf3f1df1f1d,0xbd0eed12fed21f21,0xdf44380df380df0e,0xdf77872df755fa72,0x67797621f621fa71,0xff72df4f1df79144,0x975f1df47714e72d,0x16f2df7647af421f,0x71df76f1df4482df,0xdfd23df5d347af4c,0x21fc71df7f1dfe72,0xb1e23df2e3ddd3d4,0xdf4f1df72f0b72f0,0x21fd71dfb71df7f1,0xecd0efd22ffd21f,0x82df77480df480df,0xf1df44f72df41bf4,0x7764494621f621f8,0xf71dfaf1df782df1,0xf1df15d3d921f21f,0xd721f181df982dfb,0xafcf1df882df35d3,0x10e5d3ddd3d421f3,0xf1df43fa1f43fa1f,0x181dfe71dfcf1df9,0x16a150ea5a21f21f,0xf621dfc92df592df,0xa2a2dfa0e1a6a92d,0x6aa60ea4a2dfaa1a,0xf39f10a2dfd92df1,0xe92df0e61a612c1d,0xfa3a2df0e1a46c6f,0x147f1a2df2ea5a2d,0xff92dfb92df1e616,0xe0b50b11281dffa,0xbb1df8a2df292df5,0xb330b6360b36a2df,0xf0b30e0bea2df0b0,0x360b0b630b0b0b2d,0xdf39bfca2df9a2df,0xb63676faa2df63c1,0xf0b94f1330b76630,0x1dfda2df2e0b1b2d,0x1dfd4f84f7a2df4c,0xfe1411331e6363df,0xb4d4d7c2df4d2b02,0xdf11832df111e4d2,0xf2b7b2df2b0e15c2,0xc2df0bab7a2df15b,0x8b2df9b2df5af368,0xb252b2b313133731,0xb1c2df3e3252b522,0x619612bd0f131132,0x66492df392df6161,0xc2df252591f9c2df,0xf16657fa7f6691fa,0x2df36631131f5fd0,0xc2df160d2dfa9bb9,0xb5e1413bb2dff5f3,0x5e1252b522b252b2,0x9632bd0f32bfb2df,0x2df692df61616166,0x81f8af81fcc2df79,0xf15c1df0c2df2525,0x37313313e65af1d0,0x2df2b71f2b31313e,0x25332b71f2b71fad,0x131e63e3252b522b,0xf2b9e14161163613,0x1f2b61f6d2df2b61,0x5e1252b522b252b6,0xd92df16332e60e16,0xf30e1a9b12fbd2df,0xa2df163d0f32b6ac,0x1330bab22f7d2df9,0x161d0f12b63ff1df,0xf7b2dfdd5d2dfb0f,0xe14162b2bacfff1d,0x5e12525d3f3d2df3,0xf3d0f3751dfdb2df,0xfdc2df31317311f5,0xfeb2df3325253382,0x31335af1d0f1dd1d,0xdf992df5e1410e31,0x125259d9d3311892,0xf3113e35e15c2df3,0x16c2dfaa2df1e92d,0xd31d0f1bcf3002df,0x2df4b2df1f92df5,0x4f5d32bccfbb2df0,0x2df8b2df5b2df38,0xd15d13d5d12bbcf1,0xdf3b2df6b2df5d15,0xaf2525ddb7fddec2,0x2b2bccff5f102df5,0x2df61f2b02fe1411,0x3e11e62b61f61f8d,0xf2ecdfdcd1e60e16,0x2ffc2dfca2dfda2d,0x6c2df3322f9d2df2,0x202df119b2df186f,0x371e36116162b62b,0x1fdd2df71f2b02fe,0xe363e31e62b71f7,0x1a2df2ebdedbd1e6,0x2df12fcd2df0a2df,0x365f6c2df1112fed,0xb62b781df333c2df,0xdf7b7b5116336362,0xb7b5c1e7b57b5153,0x37b7b6d2df2b7b37,0x1dfc7f7b0e27b7b3,0xb7b11f0e7bbb7bad,0xb40f15c40f31f2b7,0xb40f2b12b1253df2,0xad2df2b2b141f2b2,0xbd7f22b22b2b12b1,0x1f2bcb2e2b2d9f2,0x1e14b4e140e12b2b,0xb4b2b1bd2df2b12b,0x254b524b25b9f2b8,0xec2df2b2bfc2df11,0xa2df3e140e101f2b,0x1e1bd2dfa12a2df3,0x9b9b67f9b01f101f,0x1df2bec2df2b2525,0xb10b10b1ab0b1188,0x2df0b0bea2df94f0,0xdf18c2df16c1dffc,0xdf602df302df1ec2,0x2b2ab2ab77fab502,0xb2b01fcb01f2b01f,0x2b37b1e353572e32,0x2df338d1df8b2b4b,0x37d2df7b34b32bcd,0xbb7f2b254b524b25,0x2dfa5a5a59ba11f2,0xbc5fcd2df4a2df5a,0x11f7b11f7b6d1df9,0x7f30d2df3aa11fbb,0x29bdcfecf981df3b,0x5353570e37b7b29b,0x7d2df0b2df1b2df3,0xf7bb7f7b7d1dfab3,0x1f311f0e30b3402d,0xb6e4b332525abab1,0x1e2b7b7c2df2b7b8,0x7b2bed2df8d1df8b,0x2b9d2dfb9f8b2b7b,0x8f2b5d2df2b54b4b,0x2df5b300fe154e1f,0xf37e11e5b35b5b2e,0x52e353851df31e2d,0xdf6b11e311331331,0x11e6b3e316b6b4e2,0xd1df13e2df133133,0x1f5490e691f61e3e,0x649f7e2df6691f59,0x1131c81df6e2df16,0x81f5490e681f0e63,0xf17c1dfae2df81f5,0x3313e6702df19e2d,0x9d59d9d440e19d11,0x3e35e1be2df319d5,0x81dfac0f2df16711,0x64af30e143ce2dfd,0x2df1763de2df300f,0xdf3a02df13f2dfd8,0xf3d31de2df14cf81,0x6fce2dfa02dfe82d,0xd4c4cdd5d300f4c0,0xc4cdd5dd57f82df5,0x902dfb02df802df4,0xbd00f00f06fd81df,0x114b4bedbd1e112f,0x330f2df398f3f2df,0x63363600f600ffcf,0xf8f2dfc02df36411,0xd02df1334fb17f2d,0xdf361bf2df100f63,0x3e02df1ef2df4d72,0xd31bf2df18d491df,0xf02df7f2dfb82df3,0xcdd5d100f8d491df,0xd5dd54c82df5d4c4,0xf8d8df02dfc02dfd,0xf391df591df291d,0xfdcd1e322fcd00f0,0xf196fef2df334b4b,0xf600f012df118f2d,0x103df43361161600,0xf00f791df212df,0x303df412df43d5d6,0x5d300f991dfb91df,0x2df612df203df73d,0xcdd5d100fa91df51,0xdfdd5dd543d5d4c4,0x1df312df612df112,0xf00f891dfb91df69,0xaaf41416c19b9b00,0xc41de025250e8d04,0x7c1abab0e080aaf6,0x5250e4c04baf4141,0xe080baf7c73de02,0x7b04d7b7c2df4d7b,0x4d1e0430f41414d1,0xdf30f0e04d30f0e0,0x74f04d00823dfa32,0xfc4d30f4bf30fe1f,0x4d18c8c852df4dfc,0xd30febeb430f4141,0x2dfeb30f0d30f1e4,0xeb0eb0eba23df93,0x2df4d4df11df030f,0x3df10e4c0842df7b,0xf4d4782df414110,0xf00c23df0030f4d3,0xe1f0e0d32dfe32d,0xfa03df1c1c200e1f,0xf2d4141dcdc0903d,0x5009bdc005059b0d,0xf132df2d41022005,0xf8c2df0c70dfc03d,0x12dfc70dfa2f41a2,0xd841a2f83fc70df9,0x2df7f2df00c91df6,0xe1f332df02fa2fe7,0x42df8b2df00c91df,0x82df11203df14c09,0xdf0e0c70dfc70df8,0x1df0e1f0232df432,0xc0a42df9b2df00d9,0x2df41418f2df10e4,0xdfc03df6b0df4f7,0x6af003b00242df6b,0xb0205273952df5e0,0xdf090df4141dcdcb,0xa0df14f9b0505090,0xb02bfc13df1a0df1,0xc70f1c1c022005b4,0x790df790dfa52df1,0x4ac0df4141f90df1,0x1c2020cc0f90df1c,0xb01c01cf90dfcc1c,0xcce03df055002208,0x2df0e3b42dfab2df,0xaf2df0e3d62df35e,0xf03df082df39f2df,0x12df013df88342df,0x596419c2df2e03b7,0xf96680df91f52252,0x75ac2df5780df291,0x2df6b228c16f2596,0xf1f6d96e62df6e,0x4191f191f91f1c1c,0x202091f04680df41,0xf59fd13df95f8b1c,0xca00220da0dfda0d,0x3df0c2a8f213df02,0xe90f9d0313df0ce1,0x209d60f41419d0d0,0xf0d20209d0e90f20,0x502200d0df13df60,0x28b089f00d0d500,0x43fdd0ebf313df1c,0xc5000b812dfb03df,0x5ab0df1d4141ece,0x2200abec0505005,0xf40fbc2df80f40f,0xf8e09a0df041418,0x2ab80f27e09a0df8,0xf4141a2f10eaba2f,0xab05051ea2f4fa0d,0xc1df413df5050a2f,0xdfa2f73200208808,0xf254196cc2df2fa0,0x3dc2df25b28c912d,0xf22c231f912df527,0x12df25413d5dec2d,0xf0fdcdfc2df25259,0x23df1d73004f413d,0xd2df0b70df6b1df0,0x6fb70df92f7392f0,0xf892f7318fb70df1,0x2dfce2df007da12d,0xf1fa12dfe1f92f47,0x42dfbb2df008b1df,0x82df33303df38d0c,0x1f0e0b70dfb70df9,0x1df9b1df0b12df0e,0x205241b52df007b,0xff80df4141ececcb,0xdf0a0df0505f80d,0x3dfe4fab6b04b00a,0xcfc0c0c0220d6f91,0x690df690dfc52df0,0x48c0df4141c90df1,0x20eb0c90df0ceb0c,0xf20200cc90df0c20,0x5508b00c0eb123d,0x81f52252596758af,0x880df281f96580df,0x2f96172df9e2df5,0xf181f81f0c0c007d,0x81f04580df414181,0x9c1dfa13df0c2020,0x8bef0df523df2020,0xb0ca0dfca0dff6f,0xec1df060f60f03c,0xcfc1df903df028b,0xe91df513df43fdd0,0x7b2d2dfa0f7b500a,0x8e041417a0df0a0f,0xba0f27e07a0dfa0f,0x192f92f0e9b92f29,0x92f4ea0df414192f,0x23df92f9b050592f,0x200250508080abf6,0x3d2df2ea0df92f41,0x7f23c241f16f5241,0x252516f25753d5db,0xdd289fec1df703df,0xdb8b202041410e8b,0x5005ebf0cfc1df1c,0x4b43f4b3d5d5d2df,0x75fdb0a1dfc12df2,0x202541d52df2524b,0xc2f2d3f41e52df50,0x7d07d0d12df0415,0xf00f1fd12df410e,0x204141d3fd3f80f8,0xb0a0ac1dfb13df20,0xb2020951df713dfb,0x202573f52df36fa,0x5c3f282f73062df5,0xe01a1df06d06d073,0xa0f001a1df02f730,0x20414182f82fa0f,0xdf813dfbbf723df2,0xf9bcb00b02020fd1,0xf032f0e12df04128,0xe12df0411e0a51d,0xdf042f07300b51df,0xf0731e02a1df00e1,0x62df002a1df01e1d,0x9da23df259d95411,0x5953d5d262df0520,0x9d41290df9d05202,0x143fdd5c2fb23df2,0xd0e03a1df00e1df4,0xb9b00f1f06d413d5,0x43f4141dd10e8d09,0xdf3e01e1df025254,0xf2ac1fa3d5d003a1,0xdd05204b1df0f12d,0x51df0022df07343f,0x7d02f0733d5d00a,0x141dd10e4c0abab0,0x22df3e02525443f4,0xf0b3d5d00b51df00,0x4a1dff22df020bd1,0xf14cdbc0fd0f0520,0x254a82df4141403d,0x3fdd00f1f002f025,0x2df222df2dd3d5d4,0x575f4b1df6a1dff2,0x1334c0e42dfdb2df,0xf2e0282df11cf2df,0x7d07a1df0e0322d,0x18d0f42dfeb2df2e,0xe0672df33ee2df31,0xa1df0e06d0422df2,0xdf1334c0abab2e08,0x221e00b0df11a70,0xc51df0e0522df3e,0x3118d09b9b2e032f,0x21e00b0df33a70df,0x1e042f02e1df2e02,0x2dffb2df2e09a1df,0x2dfdf2df4cdb3005,0x3b0e0622df3e038,0x152df0c2df003b1e,0x4cdb60272dfae2df,0x81e0db00722df1e0,0xf14c4c30abab83e0,0xdf3e022480df1122,0x22f0081e080e0822,0x3df0db8b22660e8b,0xdb60f1c0d1df00a0,0x61f7b880e02002db,0x4161f161f7b6d2df,0xd2d053e04aa0df41,0xd2d80052e02d1e02,0xf043ffdcd7d2df82,0x7b04bd8fdb009d1d,0x1f161f7b8d2df61f,0x1f1e04aa0df41416,0xf002d1e02d2d0e06,0xdcd9d2df82d2d861,0xb911dfdb009d1dff,0xebfdcd362df04fd,0xd0e082e0fdcd885f,0xdb00fdcd0e30fdc,0xf0081e080e06af2e,0xdf0c03dffdcd480d,0xfdcdd8f85f02d032,0x2df1c2df00806af0,0x2dffe2df8ddb1025,0xf1e01b1e01b2e077,0xdf352dfa7f00aa1d,0xe08ddb60f62df7e2,0xdb2e081e0ba1df0,0x2f38d8d109b9b81e,0xe082e022380df331,0xb12f00ca1df1e081,0xe13dfdb8b22660e8,0xc0e020020541df00,0xf71f40f88dbdb0d0,0x7371f371f40fad2d,0xd1d053e07ba0df73,0x1d81d1d80055e01,0xc9f043fedbdbd2df,0xf3c2df004ba6fdb0,0x30f2df30e8d0452d,0xdf5b0df7872df737,0xb00042df5b0df023,0x4c2df5e0ea1df001,0xdf18e2df0e1552df,0x1f2df2f2df0e1072,0x142df223df972df1,0xe01bda1df323df88,0x623df0edbdcd2df2,0xfdd2df71f40f003f,0xdf737371f371f40,0x1d1d0e071f1e07ba,0x81d1d871f001d1e0,0xdb00c9fedbded2df,0xd462df03fdba11df,0x807f0ccedb]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_2:=[[w4,w0,w3,w6,w1,w9],[w4,w0,w3,w6,w1,w9,w92],[w4,w0,w3,w6,w1,w9,w7],[w4,w0,w3,w6,w1,w9,w13],[w4,w0,w6,w1,w46],[w4,w0,w6,w1,w9,w7],[w4,w127,w2,w3,w1,w7],[w4,w128,w2,w3,w1,w9],[w4,w106,w2,w3,w1,w7],[w4,w89,w2,w3,w1,w9],[w50,w0,w2,w3,w1],[w50,w0,w2,w3,w1,w9],[w51,w0,w2,w3,w1],[w51,w0,w2,w3,w1,w7],[w0,w2,w478,w3,w1],[w0,w2,w208,w3,w1],[w0,w2,w3,w500,w1],[w0,w2,w3,w306,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6_2 : LevelN true s37_T 6 s37_d_6_2 := levelStep_fast (nl := 642) (nx := s37_x_5) (decHints s37_P 489 [0xdb00edbd0e10edbd,0x81e080e0ea1df2e0,0x23dfedbd380df00,0xda6f07f01d5b1df0,0xdf0edbd0083e0edb,0x4145c2df10080ea1,0x11411011410652df,0x372df414be2df14,0xf50f50f050f823df,0x50fe1f50f50fa23d,0xf00f32df50fb23df,0xc23df00e1f00c23d,0x2df6c2df0e0e1f00,0x3f2df7b0dfdb6675,0xb482dfef2dfa72df,0x803b8080807b0dfd,0x1b3b1b1e0801b80,0xff2df10e4c0abab0,0x2ab2ab4582df4141,0xe0a22dfb22df5e0,0xb9b00d70df0d70df,0x73734f2df30e8d09,0xf2e029b29b7b72df,0x1df3e0190df0190d,0x4c0abab00fa1df0b,0x4141003df140f40f,0xf5e02ab2ab4682df,0x70df0e0c22dfd22d,0x8d09b9b00d70df0d,0xdf73735f2df37b7b,0xdf2e029b29b7c72,0x2b1df3e0190df019,0x9a450ea1a001b1df,0x721dfd33df733df4,0x1ea4aa0e4a9742df,0xe33df49aa243dfa9,0xf33df994a4bc1df4,0x3df50e4a9aa19b8f,0x49469f143df2ea34,0x15f043dfc33df0e9,0xf50e0b10b443b1df,0xdfcb1df543df433d,0xe0b770b9790b7642,0xba43df0b970b0b71,0xf97cbf643df790b0,0xb3970b793bf743d,0xbb43df50e70b90b,0x43dfcc1df943df2e,0x97e22dfe3f843df4,0xe144541441770e97,0x61e965c31f31f5c1,0x67e4194141414141,0xdf31f2b1158e1699,0xe11e62b31f31f153,0x5c41f41f5c1e602f,0x1e96331377573773,0x737369961e737736,0x53df41f2b3e73973,0xe354e32b41f41f2,0x9e31e65e31e6335]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6 : List (List Nat) := (s37_d_6_0 ++ (s37_d_6_1 ++ s37_d_6_2))
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := (LevelN_append s37_l_6_0 (LevelN_append s37_l_6_1 s37_l_6_2))
def s37_x_6 := toC16 s37_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_6 : 530 = s37_d_6.length := by decide +kernel
def s37_d_7:=[[w63,w4,w0,w2,w3,w1,w7],[w61,w4,w0,w2,w3,w1,w9],[w23,w12,w0,w2,w3,w1],[w23,w8,w0,w2,w3,w1],[w23,w4,w0,w2,w3,w15,w1],[w23,w4,w0,w2,w3,w1,w17],[w23,w4,w0,w2,w3,w1,w7],[w23,w4,w0,w3,w6,w1],[w57,w4,w0,w2,w3,w1],[w16,w12,w0,w2,w3,w1],[w16,w8,w0,w2,w3,w1],[w16,w4,w0,w2,w14,w3,w1],[w16,w4,w0,w2,w3,w1,w17],[w16,w4,w0,w2,w3,w1,w9],[w16,w4,w0,w2,w6,w1],[w52,w4,w0,w2,w3,w1],[w86,w4,w0,w2,w3,w1],[w74,w4,w0,w2,w3,w6,w1],[w18,w21,w4,w0,w2,w3,w1],[w18,w102,w4,w0,w2,w3,w1],[w18,w12,w0,w2,w3,w1],[w18,w8,w0,w2,w3,w1],[w18,w4,w0,w2,w3,w15,w1],[w18,w4,w0,w2,w3,w1,w17],[w18,w4,w0,w2,w3,w1,w7],[w18,w4,w0,w3,w1,w9],[w185,w4,w0,w3,w1],[w28,w4,w0,w2,w3,w1],[w21,w60,w4,w0,w2,w3,w1],[w21,w12,w0,w2,w3,w1],[w21,w8,w0,w2,w3,w1],[w21,w4,w0,w2,w14,w3,w1],[w21,w4,w0,w2,w3,w15,w1],[w21,w4,w0,w2,w3,w6,w1],[w48,w4,w0,w2,w3,w1],[w11,w4,w0,w2,w3,w1],[w11,w4,w0,w2,w3,w1,w9],[w19,w20,w4,w0,w2,w3,w1],[w19,w102,w4,w0,w2,w3,w1],[w19,w12,w0,w2,w3,w1],[w19,w8,w0,w2,w3,w1],[w19,w4,w0,w2,w14,w3,w1],[w19,w4,w0,w2,w3,w1,w17],[w19,w4,w0,w2,w3,w1,w9],[w19,w4,w0,w2,w1,w7],[w188,w4,w0,w2,w1],[w29,w4,w0,w2,w3,w1],[w20,w55,w4,w0,w2,w3,w1],[w20,w12,w0,w2,w3,w1],[w20,w8,w0,w2,w3,w1],[w20,w4,w0,w2,w14,w3,w1],[w20,w4,w0,w2,w3,w15,w1],[w20,w4,w0,w2,w3,w6,w1],[w64,w4,w0,w2,w3,w1],[w10,w4,w0,w2,w3,w1],[w10,w4,w0,w2,w3,w1,w7],[w60,w4,w0,w2,w3,w1,w7],[w55,w4,w0,w2,w3,w1,w9],[w102,w4,w0,w36,w2,w3,w1],[w102,w4,w0,w2,w3,w6,w1],[w98,w4,w0,w2,w3,w1,w9],[w76,w4,w0,w2,w3,w1,w7],[w12,w0,w36,w2,w3,w1],[w12,w0,w43,w2,w3,w1],[w12,w0,w2,w72,w3,w1],[w12,w0,w2,w3,w6,w1],[w12,w0,w2,w3,w1,w9],[w12,w0,w2,w3,w1,w7],[w12,w2,w3,w1,w17],[w32,w0,w2,w3,w1,w9],[w30,w0,w2,w3,w1,w7],[w8,w0,w36,w2,w3,w1],[w8,w0,w43,w2,w3,w1],[w8,w0,w2,w72,w3,w1],[w8,w0,w2,w3,w6,w1],[w8,w0,w2,w3,w1,w9],[w8,w0,w2,w3,w1,w7],[w8,w2,w14,w3,w1],[w8,w2,w3,w15,w1],[w27,w0,w2,w3,w1,w9],[w24,w0,w2,w3,w1,w7],[w4,w0,w36,w2,w3,w1,w17],[w4,w0,w36,w6,w1],[w4,w0,w43,w2,w3,w15,w1],[w4,w0,w22,w2,w3,w1,w7],[w4,w0,w2,w70,w3,w1],[w4,w0,w2,w44,w3,w1],[w4,w0,w2,w138,w3,w1],[w4,w0,w2,w94,w3,w1],[w4,w0,w2,w14,w72,w3,w1],[w4,w0,w2,w14,w3,w6,w1],[w4,w0,w2,w14,w3,w1,w9],[w4,w0,w2,w14,w3,w1,w7],[w4,w0,w2,w35,w3,w1,w9],[w4,w0,w2,w3,w90,w1],[w4,w0,w2,w3,w41,w1],[w4,w0,w2,w3,w158,w1],[w4,w0,w2,w3,w85,w1],[w4,w0,w2,w3,w15,w6,w1],[w4,w0,w2,w3,w15,w1,w9],[w4,w0,w2,w3,w15,w1,w7],[w4,w0,w2,w3,w91,w1],[w4,w0,w2,w3,w80,w1],[w4,w0,w2,w3,w6,w47,w1],[w4,w0,w2,w3,w6,w1],[w4,w0,w2,w3,w6,w1,w17],[w4,w0,w2,w3,w6,w1,w9],[w4,w0,w2,w3,w6,w1,w7],[w4,w0,w2,w3,w6,w1,w13],[w4,w0,w2,w3,w1,w45],[w4,w0,w2,w3,w1,w42],[w4,w0,w2,w3,w1,w110],[w4,w0,w2,w3,w1,w81],[w4,w0,w2,w3,w1,w17,w9],[w4,w0,w2,w3,w1,w17,w7],[w4,w0,w2,w3,w1,w46],[w4,w0,w2,w3,w1,w9],[w4,w0,w2,w3,w1,w9,w92],[w4,w0,w2,w3,w1,w9,w7],[w4,w0,w2,w3,w1,w9,w13],[w4,w0,w2,w3,w1,w7],[w4,w0,w2,w3,w1,w7,w82],[w4,w0,w2,w3,w1,w7,w13],[w4,w0,w2,w3,w1,w13],[w4,w0,w2,w80,w1],[w4,w0,w2,w6,w1,w7],[w4,w0,w3,w91,w1],[w4,w0,w3,w6,w1,w9],[w4,w106,w2,w3,w1],[w4,w89,w2,w3,w1],[w4,w2,w489,w3,w1],[w4,w2,w3,w213,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 530) (nx := s37_x_6) (decHints s37_P 8043 [0xfab000b300f0f700,0x2df1e00b0b007d2d,0x4f04b2dfb92df08b,0x10e4c0e2fd4fb0f9,0x3fb4f4f2f4141e3f,0x53f63f4e0b2fb4f7,0xe0f41e07d07d0e0,0xaa008d2df9b00a10,0xf0a2df0e05c2df00,0x4ff7fb0f84f05b2d,0x4f737305f30e8d00,0xe0e4fc4f08fc4f7f,0xeaf36f2e06d06d2,0x4212451544144510,0x74419f1df4414415,0x4416e410e41e1a44,0x92c2c24f2c91e2c1,0x4f992e4144103f41,0xe1551e1229e195c1,0x411a1130e1d22df3,0x2c2c38f2c2b00fe1,0x6e166f1162c2c62b,0x20e0507062b34f66,0xfa0f1e0227e050e0,0xc7b38f2c7ba0192d,0x4a0f41412c12c02,0xd6e02ca0f0e02c1e,0x599580bfa0f82c02,0xdfeb88552c0e2eb5,0x2eb0508ebcceb782,0x4f2c992c552c0202,0xeb4a0f41412c1662,0x4f0e82c882ca0f2c,0xb0eb0eb088eb8eb4,0x6f0a0f0ce0dfa0fe,0xe00b0ab030702c85,0x1e0803b0e08b2df2,0x34f3b3b1e0b0f94f,0x4148f14c8606014f,0xa0f2ca0f2c493f41,0xf28f3e082e054f00,0x7e01bae08080e018,0x5e003f41466f18af,0xdf44fdb5e0414101,0xc85e054f2e0dbd90,0x202e212c42c42c12,0x1bf01d52c52c02c2,0x3ff3f882dfef0df0,0xfbe2be2c6e202bf8,0x13f1d86fc2f3bfc2,0xf58f1d96f1d2c68f,0x2753577377531d76,0x47736f1df7435723,0xe731e70e30b1e73,0xf3c937731e3c2e73,0x973725f7393c3c35,0x2e31392e7395c88f,0x3135533232233531,0x330b2e310e3a22df,0xb3c3c65f3c2b9e37,0x3c6f3363c3c63e32,0x4063e362b55f60e,0xe0225e050e020e01,0xf0b0e0b72df80f1,0x733c33c40f65f3c4,0x2e03c003c0780f73,0xf80f83e03c03c80f,0x2cc559951d0e0876,0xbccc62dfeb553c0e,0x2022cc0508cc88e,0x36635f3c993c553c,0xc3c80f780f73733c,0xcca8f0e83c883cc,0xcc088cc878f080f,0x403c8a6f80fcc0cc,0x5c2df0e0a09b010,0xf84f1e080e01b0e,0x6088f55f1b1b1e0b,0x45f737398f38d860,0xd6f0080f3c80f3c7,0xb6f3e080e08082e0,0xf3a7f7e01bae064f,0x373035e025f737c6,0xdbe90dfa8fdb5e07,0x43c13c85e0d6f2e0,0xe0df2202e213c43c,0xf5e0dfd62dfd8f09,0x3c53c03c0311df15,0x3fbe2be3c6e202d5,0x11df2dc3fb8fe8fc,0x3c75f4bf2d2d0bf6,0xe010e040e0c8f2d,0xe7fb0f00fe050e02,0xdfe7f180dfa11df,0x80dfdb5e0911df18,0xdfe6fdb5e0dbe7f1,0x8b4b1441de0db4a0,0xf0db6c2df0db4b8b,0xf74f00b0f0db9b2d,0xdf05a0dfdb0690f8,0xf11df0e05a0df021,0xdb1e0db0e0db1e0,0x9700881e097f7d4e,0xb00951dfec006300,0x800751df7d3e0cbc,0x7d05b0c0c5b14418,0xf6bf0e07d1e0abf0,0x7d2e0a5f33fb017,0xf1df0c0d020e07d0,0xb0e90d5220c00c01,0xc0d555b0e20c0e55,0xe40c180d7d84b0d8,0xbf0d0c05b0c115b0,0x5b00c59f0e00c0cb,0xd60f0e0d5b5b0c6e,0xe41f02df0e4510d7,0x1554421224451550,0x441002df4414b1e4,0xb714417e41441e19,0x10e5bb3f5b5b75b5,0x9f744119f4172e4,0x52e1842df2e117f7,0x14b2e1551e1221e1,0xe141160e1432df0e,0x5b35b5b57f5b302f,0xf30e19bf1133e11e,0x5500a1f7006bf347,0x1e0225e055002200,0x7f5b32d0492df055,0xc41415b15b05b35,0x7e05b0c0e05b1e04,0xa5f05b0069f37f0c,0xa1f9eb50cb8f0c7d,0xb555b0e20c0e55b9,0xc08eb992df84b0ee,0x2df0ceb020220c00,0x5b15b5bb3f1e5b98,0xe5b0c5b0c40c4141,0xcbfcc0eeb0c5b0c1,0xbb5f00c0eb00c0eb,0xb300f0f7005b5,0x1e00b0b009d2dfab,0x4b2dfb92df00a7f,0x81e0b0f94f1e0880,0x49f1334c009f47f8,0xc5b0c5b439f4141,0xa3f7bf4e0dbf1e0,0x1b11b0e07d07d0e,0xb01b1b01b1b061b1,0xb1b81b01b1b08af1,0x19f4149bf1cc2df1,0xc5f1411411011410,0x7d033f69f029f414,0x41df33f7d33fcbf,0xf007d0dbf08bf33f,0x1b01011e027f0079,0x4ebf11b01b2e01b0,0x3b04141013089f41,0xb15b3b03b01e803b,0x5b4e03e215b45b45,0xf8741df0e20055b5,0xf83fcafd92dfd41d,0x5b02e20cf25b281c,0x2001e5b01e5b005b,0x25b1e20200e21e02,0xf0a9f099f0077f00,0xf0e0fbf067f0a41d,0x410e08084e1df032,0x72e032f1e0522514,0xdf32f5e0cb063009,0xcb001ecb8800851,0x6579699570032f1e,0xdf94655992622995,0xe60e70b9949967f1,0xecb967992e797970,0xd9f761e967cbcb71,0x397799776996717f,0x1656262656131e61,0xe30b6610e6b22df6,0x6363363363639660,0xcb30ecb3cfcbcb63,0xcf31e63cbcb651df,0x163366331e636bf2,0xdf055cb0e2ec5144,0x2822ec8ec801d072,0xb1da72dfec1d2,0x76cb3cbcb3cfcbcb,0xc2e0cb00ecb9ec73,0xdec80fbfec00ecbe,0x2ec557751d01d081,0xd02d272df055cb0e,0x5cb22822ec5583b2,0xcbcb3651dfcb3005,0x339ec7376cb33b,0x5f3bcbec0e0cb03b,0x2d0cb3bc9f0ec0a,0x8c8f2decec88ec3b,0xdb04b8b8b4b1441,0xe0a7f0db1e06c2df,0x2cf2e0808b0f0db0,0xe0cbec0330370d9f,0x2e0db1e0db1e03b0,0xb4cb4cb1cb80e0db,0x51df0721df04e21c,0xdf95f121df472dfd,0xcb5cb3bcb0e20c51,0xccbe2becb3e20cc5,0xf880dfccb5fe51df,0xcfcc880df56ff51d,0x1f19ccba6fcce9f4,0x27cf56c19c451f45,0x87d82af0056c207f,0xf3b7db0ff5fe5f00,0xb61df9c1e01b471d,0x9c51f00af6c9c6c,0xf9c9c09c9c51f9c0,0x6c87f07d9c9c51,0x5cf06ca71df271df,0x1df007d6c571df7d,0x7d08cf0261df00c7,0x17d64f0181df9cf0,0x81b027fa9b9ba144,0xe01b884f3af0887d,0xd5f4e9c1afc61df2,0x1df51f9c51fd61df,0xf6cf9fb71df6cfa6,0xd71df661df6c771d,0xd0361df27fbcfacf,0xf0b6ff71df0e7d07,0xeaf36f0f5f3afe5,0x881e0dc1df6d3e,0x5b1dfdc00610094,0x3b1df6d3e0bbbb0,0xd6b1c1c6b1441880,0xcf3e0c91df06d006,0xe0c81df11ac0dcfe,0x1c60f02006d006d3,0xf5221c01c03f1df,0x6b0e21c0e56b0e96,0x6d6d88c0d4b60f55,0x6b1c316b4741c18,0xdf60f1c001ca91df,0xb1c6e6b001c1cd91,0xd6d60f0d60f0d6b6,0x57473012df0e7536,0xb775577232277535,0x9773102df7734434,0x47434737447440e3,0xf6b6b377346b6b47,0x474477430e6b291d,0x1773fcf73dcf406f,0x3513133942df0e31,0x14b3355332322335,0x3360e3532df0e30e,0x6b13131331332e17,0xe6b3e316b6b791df,0xf1591df131133111,0xf4000e3691df33ec,0xe0550022005100a1,0xf72df0e0551e0223,0xb06b1791df6b11d0,0x6b0071c41436b16,0x81df2e06b06b1c2e,0xf1c6d099f01c1e0c,0x1f9cc50b91df1c86,0x556b0e21c0e56b9a,0xcce92df8ebeb4bcc,0x1ccc020221c01c08,0x6b291df1e6be62df,0x6b1c71c41436b16b,0xcceb1c6b1c1e6b1c,0x1dfd81df01c0cceb,0x6b6bcc01c0cce9,0xd2df9b00a100e0f4,0x2df1e08af00aa00a,0x4f1e088005b2df0a,0x6f591df881e0b0f8,0x4143891df0e18d00,0xe01c6b1c6b7391df,0x61df4e016f6d06d4,0x303b33b0e0261df3,0x3b03b3b03b3b063b,0x3b3b83b03b3b0a7f,0xcf737691df3f62df,0xdf3733733033730f,0x91df0491df737991,0xd52fe91df6d052fb,0x81df52f0a1df52f6,0x1a1df006d016f0f,0x3b03b01031e04af0,0x143a1df13b03b2e0,0xb0414101102a1df4,0x16b1b01b01e801b1,0x22e03e216b46b46b,0xa1df0056b56b000e,0xffaf2a2dfaa1df86,0xa1df26b289a1df15,0x6b6b001e6b02e28,0x220e0200e2001e6b,0xda1df0026b1e200,0x7a1df0ba1df0037f,0x42f0e0c9f0ca1df0,0x57750e08082f1df0,0x6100946e042f5225,0x4b1df42f5e0bb0,0x42f00bb1e01ebb88,0x2299565496995400,0xf1df976a99559926,0x492e40e60e47996a,0xebb4bbbb49649949,0xdcf4fa1df461e961,0x1e61169969449944,0x636a665626265611,0x19660e130e6e22df,0xbb16161616161161,0xdfbbbb1bbbb1b1df,0xb1df11e60ebb2b1,0x4412e6116611ecf1,0x81b1d55bb0e2dc51,0xdf055bb22822dc55,0x1b1dfbb10e01de72,0xdc4146bb11bbbbb1,0xbbbdc2e0bb01b119,0x1b01d0c81df1bbb1,0xcdc88dc0a41dfdc0,0xe2dc55775896f1dd,0x2da82df0a2d55bb0,0xdc2d22822dc8dc80,0x2b1dfbbbb00562df,0xbb9dc4146bb1bbbb,0xbbdc0e0bb0bb00bb,0xb2d02d07a1df0dc0,0xb4b144182ddc8bbb,0xf0db08af0db4b8b8,0x808b0f0db4e09b2d,0x140fa1df0b1df2e0,0x2e01b0e0bbdc0110,0x80e0db1e0db1e0db,0x4e21bb4bb4bb1bb,0xdf9b1df0981df0e2,0xb08b1df95ff6fd82,0xb3e20eb5bb5bb1bb,0xfebab1dfebbe2beb,0xdb1dfbb1dfebd81d,0xdf780dfbbce0dfeb,0x1f1bc780df78fcb1,0xc1df57c1bc4b1f4b,0x3d1df57c2781df29,0x8bc1df00b0fed1df,0x3bec1df1b6d0086d,0x7cbc7c5c1dfbc1e0,0xbcbcb1fbc01c1df,0xbcb1fbcbc0bcb1f0,0xc5d1dfac1df06dbc,0x7ccc1df0eb1df07,0x1df006d7cfc1df6d,0x1df0d1df00a3f07d,0xd01d1df06d18f0ad,0x1df0babab0b37736,0x886d83b04af94fdd,0xc1df6c1df2e03b80,0xf7c1df8c1df4ebc2,0xc1df4c1dfb1fbcb1,0x1df7cfb1df6d1df3,0xdf4d1df0c1df7c2d,0xdf4af7bffd1df8d1,0xd1df3d1df028fbd1,0x6d053f63f0ed1dfd,0xb300f0f71e00e6d0,0xb0e0ab2df2e00b00,0x8006b2df3a2df003,0xe00b2dfea2df1e08,0xb0bf52df062df1,0x4d1f41410b10e0b,0x1df5e025250e00b0,0x2f032f0e0eb1dffb,0xe0a0a100e0f41e03,0xdf1e01b0e07c2df0,0xf1e088007b2df5a2,0x52df1e0ca2dfaa2d,0x75a50ea0aad52dfe,0x25250a1e07c1f75,0xff9f3e042f042f2e,0xf118c0e490f1005c,0x72df0d90f002eb90,0xd0d0e00d20d26,0xc95953e8c090f60f,0x8c8c90f8c25251e8,0xd80d26f86b0d5b0d,0x8b10d0d6e1df60f0,0xb04b8b4b14b423f4,0x8b8b8c2df772df8,0x8bbb2dfe82df8b0e,0xdf692df8b002008b,0x53e4b008b28b2792,0xd4b4b8b4b2525959,0x6b60f0d6e1df60f0,0x8dbdb0d5bdbdb60f,0xa1a4e0f49b18dbdb,0x9b092df00880a9b,0x1fc1fbea5aa801b8,0xa29b2aa9ba9ba9bc,0xd32f0d8bfce1df0e,0xdfae1df32fdc32f0,0x30d0d661dfe4fbe1,0xbab0b30b7f0f7ab,0x3b808800ab972df0,0x1fd1fbe0b50b0b80,0x20b0bab0bab0babd,0x81dffe1df0e0b2ab,0xdfb2fee1dfde1dff,0xc42f60f42f60f0c1,0xe451e160f80f42fe,0x430e43410e414150,0x731441215424512e,0x10e8cb02df8c8c37,0x441202df44174344,0x14143414f1df7449,0xd2df0e451e173734,0x515e41441415454f,0x5c14412154542424,0x44161e965c31f31f,0x41702dfcf1df0e41,0xe41419442a1df70e,0x1e70e369960e4190,0x7357571e2df0e753,0xc41f41f5c1e73773,0x7732357572727535,0xf7bf1df74361e963,0x37737389f747902d,0xe7397791e736996,0x4b4b547472e40e4b,0xb4b44b44b44b4b54,0x4b24b54b74b4b744,0xe4bc02df4b4b24b5,0xf42e7444f1df7440,0x1df03f4a02dfdf1d,0xf7802df5af70e4fa,0x2dfff1df95cd9f25,0xea9f8f911df5c60,0xa94a94a4a4a44a44,0xfcd2dfaa54aa5a54,0x2dfa91ea4aa4bd2d,0xdf42a5a2a5a9aad0,0x406f19f4a02dfdf1,0x988f302df3e94494,0x602df402df78f1df,0xe0b0e40af1af704f,0x70b770b770b70b70,0xb0b50b570b970b9,0xdd2dfed2df0b0b57,0x2df0b970b0b71e0b,0x50b20b50b90b0be0,0x709f802df5af720b,0x1df914f302df9fcf,0xe2f602df502df45f,0x779771c1df2c1df4,0x2df2529e50e72e9,0xf9291dfb3fc02dfb,0x2df91e2924fd02d,0x4e0fa4252e2935fe,0xf4e0f4a44e0f44aa,0x1f451ea94e0f94e0,0xac1f9c1fac1fa4ac,0x1fc1faac1fc1faa9,0x29f4912df512df4c,0x2df3e944944391df,0x12df7412df945f61,0xfa61df7f4f812df7,0xb0b7f0f0b70e46c,0xb77f0f77f0f7f0f7,0xf0b51e0b97f0f970,0xf970bd1f7d1f0bd1,0xbd1fd1f0b0b90bd1,0xfb12df7d1fd1f0b0,0xdf9491df739ff12d,0x2df4a12df993fc12,0x4c1df4f2fe12dfd1,0xe72e9779773c1df,0x1515121205fe1411,0xe132e11e8c3e35e,0x22df31160e1632df,0x2df2e14111e35e18,0x5121201fe150e10e,0xff32df31f2b5e151,0x2df4e11e62b31f31,0x3a1df31e1b32df03,0x7331e61e163e1611,0x53132e2df0e312e3,0x41f042df41f2b9e3,0x353532323532b41f,0x3f22df3131e63e32,0xe63e3ebf313d32df,0x10e4b1e363362e31,0x14b314b314b114b1,0xb14b14b4b114b4b1,0xb314b4b142df4b14,0x4b54b34b4b442df4,0x24b54b54b2742df2,0xe311822df3111e4b,0x66f1e32df132df12,0xdf232df30e10b1df,0x2df62b2cfc6f3c32,0x4fa11df2ba32df33,0x16161a1a2e10ea67,0xdf522dfaa11aa5a1,0xfaa1aa242dfa1422,0xa2a5a6aa60ea542d,0xf1e32df132df12a5,0xf3e611611591df9b,0xdf3c22df655f732d,0x61df3f7fa32df832,0xb30e0b0e1b61dfc,0xb50b136362e30b3,0x2df722df0b0b130b,0x30e0b342df0b0b62,0xb0b630b0b642df0b,0xf320b50b20b50b60,0x1df347fc32df232d,0x16af634f732df669,0xdf1d4fa32df932df,0x2e6336335c1df6c1,0x15151512521e10e3,0x791df1142df12525,0xf1e21b1df1242df1,0xf342df042df2e20c,0xf31e52525e53cf65,0x8a1df2e2357f442d,0x1df38f542dff32df,0x51df3642df32522b,0x161161aa1aa11e26,0xde0faa611611a1a1,0xea5a6aa61ea1aa1a,0x1252dfe42df1aa50,0x3e611611891dfc5f,0x2df3c0f698ff42df,0xdfd5f305f152df05,0xb0b30b0b30e1d61,0x360e3633630b30b3,0x31e0badf0f0b0b63,0xb50b60b0b630b0b,0x2df452df30b0b50e,0x52df6991df349f85,0x652df1352df648f5,0xdf8c1df1e3f752df,0x8c0e32e6336337c1,0xe8ceb9595b02df1e,0xeb25490f41418c10,0x1e8cccebeb25eb52,0x6beb5beb90f8c90f,0x2eb0eb08eb7a2df8,0xeb2e1df90feb0202,0xb0eb0ebeb262dfcc,0x22df18c8ccc0cc0e,0x41001104f1df4148,0xdf001b1b04141011,0xf4d262df4d04d162,0xf1b01e1df1b06e1d,0x362df01b1b05d2d,0xbf32df31f7bf11df,0xf10505a1f07031f7,0x520204c7f414131,0xe02d2d0e031f2e05,0xe0221e03b0e0d0f2,0xd2e0bb0ea1dfc7f1,0x6af82d2d831f0e02,0x4c0a2f003705f1df,0x12df4141352df10e,0x2f0762df00bab04a,0xe0de1dfa2f662dfa,0x1df0803b03b0e082,0xb62df00dc1df1d,0x62df962df00862df,0xdf30026f026f4e0a,0x44e06f1df737a22,0xe05024e073733e01,0xdb090dfc62dfdb3,0xe0b0fbe05c2df8e,0xdf969b22df61e01b,0xa42df160669607f1,0x90ad112df4916495,0xf072df0891f1e806,0x91f2172df591f091,0x91f272df023e1df5,0xabf06c2df004e80,0xb0f372df00880880,0xe01b83b80097f2af,0x1e031e03e2880882,0x3e020073733e0104,0xc2df8e01e23e0202,0x1e080e0ca2dfbe07,0x649169669663e262,0xe204e21e89696491,0xc2df772df0d1e28b,0xdf3e8a91dfbbf0d8,0xdf792df872df0572,0x580881df641df541,0x41f40f1e858081b8,0x341f341f40f042df,0x501a1f0407d7f737,0x5052021e041f0e0,0x2df0e041f01d1d0e,0xd7f2021e01b009c,0xb0e081d1d84e0b9f,0xb1142df4b1001d0c,0x3f8b4144b4b104b4,0xe0525e04b0e01402,0xf1e01b004b04b8b0,0x1e077f08b2e0ac2d,0x3bf8bdb0e0505202,0xd0082df007af008b,0xaa1a1ba1242dfa11,0x4145a0e1e0f9b414,0xa9b2e0a01ba1fc1f,0xc2dfa1b29b2525a5,0x9b01d1b1d01b01ba,0x8f13f9ba889b0a9f,0xf02825a52a258586,0xdf0b0b0087f0082d,0xb7370b0b30b0b342,0xf41450b11e0bf0fa,0xbab2e00b00ba1fd1,0xf0b0b2ab25250b50,0xf1b762df0b91df7a,0xf6d1dfac1df0082d,0x8fab8067fab05d1d,0xb2c72dfd72dfab85,0xd02ab283fdafab2a,0xfc22df001dcb1d01,0xd92f001408d08f1d,0x412df7373c0f38d8,0xf92f0382df0a9b07,0x80e0ae1df92f282d,0xf2e0bc2df0e01b00,0xcf0801b0e026f026,0x582df00482df97f8,0x14d22df13e0682df,0x41001048e09f1df4,0x82dfdb005028e041,0x2df05fe0dbf80df7,0xdf63b0e0b0f3e08b,0x690af1df969e22,0x6495b42df1606696,0x81f1e8ad212df491,0x82df0081fe72df08,0xf2b82df581f081fa,0xdf001e825e1df581,0x82df00c91df009b2,0xdc1dfbc1df00b0fc,0x1b0e808802e80880,0x15e02212211e03b8,0x23e04141001041e0,0x5fe01e2002023e0,0xe00b2df3e0ab2df,0x96696696963e2628,0x208e21e849164916,0xb2dfe82df60f287e,0x62dfd91df60f59fb,0x21df792dff82df04,0xe21e8f1f4a1df06,0xdf4b358083b854e8,0x144b4b104b4b3442,0xe04b2e057023f8b4,0xe03b004b8b0e0523,0xdc2df00da1df8b5,0x2021e0db2df004b0,0x8be8f8bdb0e0505,0xa542dfaa2d0592df,0x5aae0f9b414aa11e,0xa0a00a1fc1f7575a,0xf29b2525a5a9b0e0,0xba1df09b069fdc2d,0x2df0aa2dbb2d02d0,0xf271df0592df3b38,0x11df9b8a71dfb71d,0xb2292df392df9b86,0x29b215f46f9b29,0x30b3b0b3642df0b3,0xb533f0fab7370b0b,0x3b00a1fd1f75750,0x25250b50bab0e00b,0xdf0ab03bdb2df2ab,0xbcc1df0592df0ca1,0x8ab2d3b2d03b00b3,0x2585875f4bfab0b8,0x2df30028250b520b,0x3070e0bf1df737f2,0xf0e08383001046e0,0x5026e071f09c2d,0x87e080e08be01e8,0x14032df180e01b3e,0x42e01044e0cf1df4,0xf0d0f4e041410010,0xfe01e8005022e061,0x3b0e080e086e0800,0xb4b742df4b4b80e0,0xb4144b4b104b4b04,0x4b8b2e04b4e023f8,0xa1df8b2e0162df00,0xdf77f8b1e0fc2dfd,0xf0892df054b00fb2,0x4b18b5bf8bdb021d,0x141001048e04b414,0xe01e4b005028e04,0xe0a7f5e08af6e01b,0x2df1e4b80e0b0f3,0xf8b4144b4b19595c,0x528b254b8b4b8b23,0xeb8b4b8b0e4b254b,0xfcc6bcceb262dfcc,0xab1df08b044f0d2d,0x8b0a8f0c2dfeb5b,0x8e6f8a2df8e51df,0xf8b85f020228b08b,0xdf1df132df4b4b95,0x2df0e101400bded0,0x23f512df4144be4,0x4b0a9b0012fac2df,0xe01b001b008b4b8b,0x4e01c2df00db0db5,0x84f0e0c71dfd71df,0x1e0b0f84f1e080e0,0xdfd05af232df0088,0x4b452df13303700c,0xb2df023fb12df414,0xb8b4b00bab0022fd,0xdf003b0e03b008b4,0x7d1df8d1df4e03d2,0xe094f0e0db0db4e0,0x881e0b0f94f1e080,0xd3d0ff1df332df00,0x144b952df15d5d05,0xd892df023f022df4,0x62df008b4b8b4b0d,0xdf9d1df00b7f1e03,0x71df004c2df007d1,0x8db0db3e0c71dfe,0x2df414432df10,0x1411411011410011,0xdf001b1b04411441,0x3f992df7d0d3f492,0xd3f2a92df5d3f7dd,0x1b001b0027e1df5,0xb001b1b001b001b0,0xd04b2dfb92df01b1,0xb0fc92df00751df7,0xdf30e097f471df00,0x33730102df737532,0x3471373373303300,0x3b0082ff72df0471,0xf6d82fe92df6d03b,0x1df582f2f92df582,0xa2df003b03b0028e,0x3b1df6d05b2df0,0xfec1df00b0f1a2df,0x3b003b003b00dc1d,0x212210e03b3b003b,0x1411411014001102,0x2001b0e204411441,0x1b001b3e0be20a0e,0x2df01b1b001b1b00,0x851df32f06b2df3a,0xdf000b2df4a2df00,0x703e20e0a51dfb51,0x4713733733033003,0xb0e2000b0e204713,0x2df5a2df2e0be203,0x2df004b1df42f07b,0xdf7b1df00ca2df6a,0xb3b003b003b006b1,0xdfa99a0e03b3b003,0xf9b414aa1a866d02,0x9ba1fc1f9595a5e0,0x2525a50e8a88a9ba,0x8eb88cbf0d2df29b,0xdf9bbb1df0a1b9b0,0xccf51df09b088db1,0xb8a8571dfcc8a2df,0xb0025a52a21b1b5e,0x30b866e02df0b990,0x50b5f0fab7370b0b,0xbab0baba1fd1f959,0xb25250b50e80b880,0xab0e91df0c2df2a,0xdfeb8a2dfebcb1df,0xb3bab08cc88fc1,0xcc80b0e8e9fab4cf,0x100250b520b253b5,0x1b0202df414632df,0x4114110113100311,0xdf4411445c42df11,0x3b3b001b1b0ad312,0x6f9d9d7a2df9d9d0,0x1df59d29a2df59d2,0xb05d2df3b1b0029e,0x1b001b001b001b01,0x3b003b001b1b001b,0x10e03b3b003b3b00,0x14006111b0a414a,0x4411445a11411411,0x80aa001b1b0ade0f,0x8af002a5a2a5a1e,0x1b1b81b001b0e01b,0xf00b0f84f0080808,0x1fc1f9ea0e097f8c,0x21eae0f9b414aa1c,0x41df2d2df9ba29b,0xb1df1ddc1deb1deb,0x2df282dfdb1df9bb,0xcf09b0771df08fda,0x5aa68f9b13febebc,0xdf81e6302df732df,0xdf7370bf42df3a70,0x414a552df1f0f612,0xba70df8e0fc12df,0xc2df9ba9baab0bab,0x6fdbf6d2df3d2df1,0xf1b862df00e80801,0x1dfbd1df0d1df084,0x4f3b482df08080ad,0x8181dff71df9cf09,0x94f84f1b3b1b1e08,0x402df832df3e0b0f,0xdf052df5d1e160df,0xdf712df3d5d3d152,0x2f414aa52df1812,0xe1dfddda2dfdde0f,0xdb079fb7f9ba9bab,0xfcd1df0d1df0edb0,0x682df582df0ad1d,0x3af8cff5f3afe5f,0xb003700b7370b35e,0x50b1383383306333,0xb0b0adf0f471347,0x20b50b1e803b3b00,0x3b00a7f0020b50b,0x1df00b0f94f00808,0x83b003b00dc1df1d,0xfd1f9e0b0e083b3b,0xbf0fab7370b0b3d1,0x3c2dfab0b2ab21e0,0xf1b2df662df0a1df,0xe1df0ab02d1df73,0xb4cf2dec2dcc2dcc,0x75fab4bfcccce9fa,0xf502df932df50b0b,0x2df652df5d1e260d,0x2dfd12df3d5d3d75,0x2df7370bb52df3e1,0xdfdd1b2dfddf0f22,0x4c2dfab0bab0bee1,0xa62df962df01a1df,0xed1dfdd1df3d1df0,0xdb0db0dd1df1d1df,0x181df281df9cf0e,0xf3d5d3da32df5d5e,0x5d3d005d3d0602d,0xf15ddb5d5d3d5ddb,0xdf43d15d43d5c52d,0xf00dd082df0ad322,0xdd8a2dfdb0dd592d,0xdf5dd23b2df5dddb,0x1dfdb084f2e020f1,0x94f0ed1dfdc1df3d,0x10e0f5f97fe5fdb0,0x110702df414b32df,0x1b1b0414101400,0xb2e01e8061feb2df,0x2dfcd80801b1b081,0xfd0802dffdcdfdc3,0xdcddb06cdfd600cd,0xfd852dfcddbcdcdf,0x22f7af0f12dffdcd,0x2dfdb022ffb2df00,0xf3c2df22fdb22f0c,0x2df03b3b0fe1df22,0xf00db54f06d2df1c,0x1df004c2df1bb62d,0x4c2df800fd1df4d,0x4c2df1b8008db0,0xf737d32df30e08db,0x838303700330902d,0x71fec2df003b3b0,0x803b3b083b2e01e8,0xfedbdede32dfbd80,0xbded600bded0a02d,0xbddbbdbdedbddb06,0x912dfedbded252df,0xfc2df0012fdc2df0,0xdb12f0d2dfdb012f,0xce1df12f2d2df12f,0x6d2df3d2df01b1b0,0xf3bbc2df00dbd6f0,0xb7f800bcfacf00b7,0xb00b7f3b8008db00,0x1102212210e08d,0x2022002204141014,0x9d2df01b01b2e01e,0x33003703e2951df0,0x1e20220022073730,0xb05b1df0ad2df2e0,0x4022122101103b03,0x1b2e02020414101,0x37080801e202201b,0x22e083833e203300,0x3b03b02020808020,482]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7 := toC16 s37_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_7 : 132 = s37_d_7.length := by decide +kernel
def s37_d_8:=[[w23,w4,w0,w2,w3,w1],[w16,w4,w0,w2,w3,w1],[w18,w4,w0,w2,w3,w1],[w21,w4,w0,w2,w3,w1],[w19,w4,w0,w2,w3,w1],[w20,w4,w0,w2,w3,w1],[w60,w4,w0,w2,w3,w1],[w55,w4,w0,w2,w3,w1],[w102,w4,w0,w2,w3,w1],[w12,w0,w2,w3,w1],[w8,w0,w2,w3,w1],[w4,w0,w36,w2,w3,w1],[w4,w0,w43,w2,w3,w1],[w4,w0,w2,w14,w3,w1],[w4,w0,w2,w72,w3,w1],[w4,w0,w2,w3,w15,w1],[w4,w0,w2,w3,w6,w1],[w4,w0,w2,w3,w1,w17],[w4,w0,w2,w3,w1,w9],[w4,w0,w2,w3,w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_8 : LevelN true s37_T 8 s37_d_8 := levelStep_fast (nl := 132) (nx := s37_x_7) (decHints s37_P 1331 [0x1b1b0511b0ad11b0,0xf01b01b1b051b202,0x41df1b1b3b01b07b,0x111b0b2f414e2f15,0x1b1b04141014002c,0x82cd4f802cf2f00,0xf082e1b001b073f0,0x50533b0ad35080e3,0x21df01b053b2023b,0x399f1e3b01b03b06,0x3b00370caf73783f,0x3cdaf0837303c33,0xf0083ceaf803b3b0,0xe3b08036f03b00e4,0x11b0adad1b11b082,0xb20b9f20e1b0551b,0xc5f1b01b1b0551b1,0xf181b1b069f1b1b0,0x1001105e0df414fa,0xf001b1b041410114,0x8f5b46f5b05b15,0xbf1b03b1b01b01b,0x805f09e0df01b1b0,0x5828285850e8ad85,0x881b0e8721df81b8,0x8f96914f60e3b99f,0xcb1e83b693b96962,0x24f3b18fcb03fcb8,0xb05f93f3b1e83bcb,0x83b3b883b3b1e83,0x553b33b0adad3b35,0x3b3b20c9f23b3b50,0x3b01b1b0c5f3b055,0x71bf383b3b0cbf3b,0x3033003373054f73,0x3b3b006b76f0737,0x3b01b044f6b86f6b,0x3b048f096f03b1b0,0xe8ad8583b3b02bf,0x541df88582828585,0xe1b3b0e88bf83b8,0x1b691b58f96968f6,0xba6f1b8bb1e89696,0x1e813fbb64fbb1bb,0x881b1b48f1bb6f1b,0x20ad521202e81b1b,0x9f0201b200e25521,0x20041df2203b0200,0x150011022122182,0x50e201b2e205151,0x35f01b01b2e01e2,0x550e20ad50e2018f,0x201b02017f0200e2,0x503e28220dbf2205,0x50e201e5055005,0x3f045f2e01e252e2,0x1e2ad51e23b03b01,0xe21b0e26bf3e255,0x3e2525223b0e219f,0x8fc6f55f5be29e5,0x2525252de55e844f,0xdfc8fa8f255e8f25,0x2f311dfd6f54f5e0,0x28fcafd8fb8f58fb,0x11df2525574f2de5,0xafe6f75f2525255f,0xfe2f5bf911df1bff,0x14f83ff8fa11df68,0xad11b0a8f41475f1,0x131003111b01b051,0x51b21b1b0414101,0xf8c03b3b001b1b02,0xb1b01b1b055f8cf6,0x81b1b0ebf1b1b03,0x1b01b01b085f3b1b,0x4911df13b03b01b0,0x1ad1bad11b0d6f41,0x1014001101b051b5,0x1bd9f1b21b1b0414,0x95f001b1b02051b5,0x1b01b1b01e8031f,0x1b01b0d41df9bf1b,0xb1e081b1bef0df3b,0x25280800e1b081b1,0x52521b551b2e274f,0xe21b225e5ad252e2,0xbb5f1b252255e255,0xb2a6f1b27f1b76f1,0xe280e2ce0df0e23,0x3fdaf37fa5f22f3f,0x370b8f737a11df30,0x53b53ad3bad3500,0x1fa5f0838303303b,0xb53b2cf3b23b5004,0x1b01e803b3b02053,0x6f3b1b067f3b47f0,0x81e3b08082e03b05,0x1df2520e3b083b3b,0x52e252525e52e2f1,0x58e253e2521e5ad2,0xe21b23b15fb3f3b2,0x64ff2f29f95f3bf2,0x28224f3b39f3b252,0xe4be6f4b2204f0e,0x4b23f004b23f0c8f,0x4bad054bad23f500,0x4bb5f023f4b23f,0x54b257f5004bb3f,0x3b1b0c6f4b49f4b2,0xf03b3b03b01b085f,0xb1b0b6f73f077f59,0x93fe4f0a9fabf01,0x28f7ff4f01cfbbf8,0xe252529e5e8f253e,0xe252e251e2ad252,0x86f46f49ff6f4e25,0x8f2e21b28d4f79f8,0xf2e23b28eaf89f87,0x11df0ea5bfa25234,0xae0fa1baae0fa1b3,0x1df5a8aae0fa8e0f,0xfade0f5aade0f502,0xfa1ba27f1bad611d,0xdf5a8a79f845fa29,0xf59f1b265f5a2641,0xb81b1b96f0bf1b77,0xf836f741df3e81b1,0xf3b63f1cffbf3ba3,0xbf8f0b0e1b66f38,0xbf0f0bf0f0bd8f0e,0xf0b83b0b0bf0f0b3,0x5121df50b80b0bf0,0x4bfadf0f50badf0f,0x9f3b35f0b37f0bad,0xf50b80b89f83b0b3,0xbf3b298f50b2a41d,0xf82bf3b9e0dfa9fa,0xcf1b07f8e3f741d,0x3b88f25f1b53f1cf,0xe3b2e83b3b83b]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_x_8 := toC16 s37_d_8
theorem s37_n_8 : 20 = s37_d_8.length := rfl
def s37_d_9:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_9 : LevelN true s37_T 9 s37_d_9 := levelStep_fast (nl := 20) (nx := s37_x_8) (decHints s37_P 41 [0xad5ad5caf0e583f5,0x36f5ad5ad5ad5ad5,0xf7f573f504f5e3f5,0xf2fb2ff4fdaff3f5,0xfe4fd4f53f05feaf,0xe2f63f08]) s37_cfg s37_l_8 s37_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 10 := lowSearch s37_B s37_l_9 (by decide +kernel)

def s38_T : Nat := 269934133361180586
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (6148914691236517205,7,[3,2,1,4],false) := mkSlice (w := 0) s38_B s17_B s17_L (by decide +kernel)
def s38_Z : List SliceD := [(6148914691236517205,7,[3,2,1,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,20,21,23,24,25],[0,2,4,6,16,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,8388608,16777216,33554432]
def s38_QM : List Nat := [1,4,16,64,65536,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_7:=[[w4,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1cfe0]) s38_cfg (LevelN_nil true s38_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def stop_T : Nat := 1157978600712435456
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,11,15),(3,0,8),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,10,[2,3,0,1,4],false) := mkSlice (w := 32) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,9,[2,4,0,1,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,9,[2,3,1,4,5],false) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,9,[2,3,0,4,5],false) := mkSlice (w := 2) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,8,[5,1,0,3,4],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,1,0,4,5],false) := mkSlice (w := 4) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,7,[2,3,1,5,4],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,5,0,1,2],true) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (281470681808895,7,[3,2,5,0,1],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4222189076152335,7,[4,5,0,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (67555025218437360,7,[4,1,0,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1085102592318504960,7,[3,1,0,4],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (17361641477096079360,7,[3,1,0,4],false) := mkSlice (w := 36) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18446462603027742720,6,[5,1,0,3,2],true) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,3,5,4],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4919131752989213764,6,[2,3,5,4],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148914689804861440,6,[2,3,1,4],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348813882916864,6,[2,3,0,4],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (47851476196393130,6,[2,4,1,5],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (57421771435671756,6,[2,4,0,5],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (281470681743360,6,[3,2,1,0],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855136706560,6,[4,1,0,2],true) := mkSlice (w := 40) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4222189075169280,6,[0,1,4],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (67555025202708480,6,[0,1,4],false) := mkSlice (w := 36) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (361700864190383365,5,[1,5,3,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (723401728380766730,5,[3,5,4,1],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,4,1,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (217020518514230019,5,[0,5,3,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3472328296227680304,5,[3,4,0,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (16557098929935,5,[3,5,0,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (264913582878960,5,[3,5,0,1],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (1085086035472220160,5,[3,1,0,5],true) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (71776119077928960,5,[5,1,0,2],true) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2863311530,5,[2,3,4,1],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3435973836,5,[2,3,4,0],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,3,4,5],false) := mkSlice (w := 3) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,5,1,2],true) := mkSlice (w := 9) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (14699973487531969536,4,[4,5,0,2],true) := mkSlice (w := 10) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (187647121205930,4,[3,2,5,1],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (225176545447116,4,[3,2,5,0],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (4222124651642880,4,[0,1,5],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (1407396358717445,4,[4,1,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (844437815230467,4,[4,0,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (64424509455,4,[5,1,0],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (144680345676153346,4,[3,5,4],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (289360691352306692,4,[3,5,4],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (4629771061636907072,4,[3,4,5],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (2814792717434890,4,[4,5,1],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (22518341739479120,4,[4,1,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (45036683478958240,4,[4,1,5],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (3377751260921868,4,[4,5,0],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (13511005043687472,4,[4,0,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (54044020174749888,4,[4,0,5],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (168430090,4,[3,4,1],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (361700864106168320,4,[1,3,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (5787213825698693120,4,[3,1,4],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59 : SliceProp true stop_R stop_T (202116108,4,[3,4,0],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61 : SliceProp true stop_R stop_T (3472328295419215872,4,[3,0,4],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,10,[2,3,0,1,4],false),(71777214294589695,9,[2,4,0,1,5],false),(12297829382473034410,9,[2,3,1,4,5],false),(14757395258967641292,9,[2,3,0,4,5],false),(1085102592571150095,8,[5,1,0,3,4],false),(17361641481138401520,8,[3,1,0,4,5],false),(6148914691236517205,7,[2,3,1,5,4],false),(18374966859414961920,7,[4,5,0,1,2],true),(281470681808895,7,[3,2,5,0,1],false),(4222189076152335,7,[4,5,0,1],false),(67555025218437360,7,[4,1,0,5],false),(1085102592318504960,7,[3,1,0,4],false),(17361641477096079360,7,[3,1,0,4],false),(18446462603027742720,6,[5,1,0,3,2],true),(2459565876494606882,6,[2,3,5,4],false),(4919131752989213764,6,[2,3,5,4],false),(6148914689804861440,6,[2,3,1,4],false),(3689348813882916864,6,[2,3,0,4],false),(47851476196393130,6,[2,4,1,5],false),(57421771435671756,6,[2,4,0,5],false),(281470681743360,6,[3,2,1,0],false),(18374966855136706560,6,[4,1,0,2],true),(4222189075169280,6,[0,1,4],false),(67555025202708480,6,[0,1,4],false),(361700864190383365,5,[1,5,3,4],false),(723401728380766730,5,[3,5,4,1],false),(5787213827046133840,5,[3,4,1,5],false),(217020518514230019,5,[0,5,3,4],false),(3472328296227680304,5,[3,4,0,5],false),(16557098929935,5,[3,5,0,1],false),(264913582878960,5,[3,5,0,1],false),(1085086035472220160,5,[3,1,0,5],true),(71776119077928960,5,[5,1,0,2],true),(2863311530,5,[2,3,4,1],false),(3435973836,5,[2,3,4,0],false),(9838263505978427528,4,[2,3,4,5],false),(12249977906276641280,4,[4,5,1,2],true),(14699973487531969536,4,[4,5,0,2],true),(187647121205930,4,[3,2,5,1],false),(225176545447116,4,[3,2,5,0],false),(4222124651642880,4,[0,1,5],true),(286331153,4,[2,3,4],false),(1407396358717445,4,[4,1,5],false),(844437815230467,4,[4,0,5],false),(64424509455,4,[5,1,0],false),(144680345676153346,4,[3,5,4],false),(289360691352306692,4,[3,5,4],false),(2314885530818453536,4,[3,4,5],false),(4629771061636907072,4,[3,4,5],false),(2814792717434890,4,[4,5,1],false),(22518341739479120,4,[4,1,5],false),(45036683478958240,4,[4,1,5],false),(3377751260921868,4,[4,5,0],false),(13511005043687472,4,[4,0,5],false),(54044020174749888,4,[4,0,5],false),(1145324612,4,[2,3,4],false),(168430090,4,[3,4,1],false),(361700864106168320,4,[1,3,4],false),(5787213825698693120,4,[3,1,4],false),(202116108,4,[3,4,0],false),(217020518463700992,4,[0,3,4],false),(3472328295419215872,4,[3,0,4],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_56
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_57
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_58
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_59
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_60
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_61
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(24,[]),(14,[]),(13,[]),(6,[]),(8,[]),(7,[]),(26,[]),(27,[]),(5,[]),(4,[]),(15,[]),(28,[]),(9,[]),(20,[]),(42,[]),(10,[]),(16,[]),(18,[]),(19,[]),(3,[]),(11,[]),(17,[]),(2,[]),(12,[]),(1,[]),(32,[]),(29,[]),(21,[]),(31,[]),(41,[]),(43,[]),(35,[]),(30,[]),(40,[]),(0,[]),(25,[]),(44,[]),(45,[]),(47,[]),(50,[]),(7,[(0,2,3)]),(33,[]),(46,[]),(36,[]),(37,[]),(58,[]),(48,[]),(57,[]),(56,[]),(39,[]),(22,[]),(21,[(0,1,2)]),(1,[(0,2,3)]),(8,[(0,3,4)]),(38,[]),(16,[(1,1,3)]),(34,[]),(61,[]),(14,[(1,1,3)]),(53,[]),(1,[(3,1,2)]),(1,[(3,1,3)]),(3,[(3,1,3)]),(15,[(1,1,3)]),(1,[(0,1,3)]),(23,[]),(16,[(3,1,3)]),(29,[(0,2,3)]),(1,[(0,1,2)]),(8,[(3,0,4)]),(20,[(0,2,3)]),(0,[(0,2,3)]),(2,[(1,1,3)]),(3,[(1,1,3)]),(52,[]),(54,[]),(0,[(2,2,4)]),(0,[(2,3,4)]),(2,[(2,0,3)]),(17,[(1,1,3)]),(49,[]),(0,[(0,2,4)]),(0,[(0,3,4)]),(0,[(1,1,4)]),(14,[(3,1,3)]),(0,[(3,1,4)]),(2,[(3,1,3)]),(2,[(1,1,3),(0,0,5)]),(51,[]),(60,[]),(3,[(2,0,3)]),(15,[(3,1,3)]),(2,[(1,1,3),(3,0,5)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(2,[(0,0,3)]),(44,[(0,1,2)]),(0,[(0,2,3),(1,5,4)]),(0,[(1,1,4),(0,2,3)]),(2,[(1,0,3)]),(2,[(1,2,3)]),(2,[(3,0,3)]),(0,[(2,2,1),(1,5,4)]),(0,[(2,3,1),(1,5,4)]),(0,[(3,1,4),(0,2,3)]),(3,[(0,0,3)]),(30,[(0,2,3)]),(2,[(3,1,3),(3,5,4)]),(3,[(1,1,3),(0,0,5)]),(2,[(0,0,4)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(3,[(1,0,3)]),(3,[(3,0,3)]),(18,[(3,1,3)]),(3,[(1,1,3),(3,0,5)]),(55,[]),(59,[]),(3,[(1,0,1)]),(17,[(3,1,3)]),(2,[(0,0,3),(1,5,1)]),(2,[(1,0,3),(0,5,4)]),(2,[(1,0,3),(3,1,5)]),(2,[(2,0,3),(3,0,3)]),(3,[(0,0,4)]),(3,[(1,2,3)]),(3,[(2,0,1)]),(32,[(0,1,2)]),(38,[(0,0,1)]),(57,[(3,1,2)]),(0,[(1,1,4),(2,2,4)]),(0,[(1,1,4),(2,3,4)]),(1,[(0,2,3),(1,5,1)]),(2,[(1,0,3),(0,0,3)]),(2,[(1,1,3),(1,0,1)]),(2,[(1,1,3),(3,1,3)]),(2,[(1,1,3),(3,2,5)]),(2,[(1,2,3),(0,0,5)]),(2,[(1,2,3),(3,0,5)]),(2,[(2,0,1),(3,1,3)]),(2,[(3,0,3),(0,0,4)]),(2,[(3,0,3),(3,5,4)]),(0,[(0,2,3),(1,1,4),(3,5,6)]),(2,[(0,0,3),(1,0,3),(3,5,6)]),(2,[(1,1,3),(0,0,5),(3,1,5)]),(2,[(3,1,2)]),(2,[(3,2,3)]),(7,[(0,0,3)]),(0,[(2,2,1),(3,5,4)]),(0,[(2,3,1),(3,5,4)]),(2,[(1,2,3),(3,1,5)]),(2,[(3,1,3),(1,5,2)]),(2,[(3,2,3),(1,5,1)]),(3,[(0,0,3),(1,5,1)]),(3,[(1,0,3),(0,5,4)]),(3,[(1,0,3),(3,1,5)]),(3,[(3,0,3),(3,5,4)]),(3,[(3,1,3),(3,5,4)]),(0,[(0,2,3),(1,5,4),(3,0,6)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(2,0,2)]),(3,[(1,1,2)]),(9,[(2,0,3)]),(15,[(2,1,3)]),(20,[(3,0,2)]),(35,[(2,1,2)]),(1,[(0,2,3),(3,5,1)]),(1,[(3,1,2),(0,1,3)]),(1,[(3,1,3),(0,1,2)]),(2,[(0,0,3),(1,2,5)]),(2,[(1,1,3),(1,1,2)]),(2,[(1,1,3),(1,2,3)]),(2,[(1,1,3),(3,2,3)]),(2,[(1,2,1),(0,0,5)]),(2,[(1,2,1),(1,5,3)]),(2,[(1,2,1),(3,0,5)]),(2,[(1,2,1),(3,5,3)]),(2,[(1,2,3),(1,0,2)]),(2,[(1,2,3),(1,1,2)]),(2,[(1,2,3),(3,1,3)]),(2,[(1,2,3),(3,2,3)]),(2,[(3,1,2),(3,1,3)]),(3,[(1,0,3),(0,0,3)]),(3,[(1,1,3),(1,0,1)]),(3,[(1,1,3),(3,1,3)]),(3,[(1,2,3),(0,0,5)]),(3,[(1,2,3),(3,0,5)]),(3,[(2,0,1),(3,1,3)]),(3,[(2,0,3),(3,0,3)]),(3,[(3,0,3),(0,0,4)]),(29,[(1,2,3),(0,2,3)]),(0,[(0,2,3),(1,5,4),(0,0,6)]),(0,[(0,2,3),(3,1,4),(1,6,5)]),(2,[(1,1,3),(1,2,3),(1,1,2)]),(2,[(1,1,3),(3,1,3),(1,6,2)]),(2,[(1,2,1),(1,2,3),(3,0,5)]),(2,[(1,2,1),(3,0,5),(1,1,3)]),(2,[(1,2,3),(3,2,3),(1,6,1)]),(3,[(0,0,3),(1,0,3),(3,5,6)]),(3,[(1,1,3),(0,0,5),(3,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[14,17,18,23,30,31,37,38,40,42,47,60],[5,6,19,25,26,39,43,56,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16384,131072,262144,8388608,1073741824,2147483648,137438953472,274877906944,1099511627776,4398046511104,140737488355328,1152921504606846976]
def stop_QM : List Nat := [32,64,524288,33554432,67108864,549755813888,8796093022208,72057594037927936,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 201 201 2047 12 11 2048 (ofL [36046397799139329,1126449931223104,2]) (ofL [1152921504606846975,1152921504606846975,4095]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,7,6,4,14,5,11,10,13,12,8,3,9,25],[29,15,18,30,26,16,20,21,27,28,23,17,36,32,31,38],[37,19,45,39,40,42,51,22,47,46,53,35,33,52,57,24],[34,55,60,61,62,67,64,48,69,201,68,43,72,73,58,49],[59,63,71,74,78,84,76,77,80,87,96,202,75,81,82,92],[97,212,83,85,88,90,107,203,44,66,89,91,93,94,95,98],[205,206,207,209,210,86,99,101,102,103,104,204,208,233,241,264],[70,105,108,114,211,213,215,100,109,110,111,112,113,115,127,214],[217,220,225,230,244,245,258,259,260,266,267,287,293,295,298,311],[41,50,65,118,120,121,122,123,125,142,216,218,219,221,222,223],[224,226,227,231,232,239,240,242,243,246,247,248,250,251,256,257],[261,263,271,273,274,275,276,277,292,294,296,301,303,304,308,310],[316,323,328,332,334,340,341,357,358,360,361,54,124,126,128,129],[130,131,132,133,134,135,136,137,138,139,140,141,143,144,228,229],[234,236,237,238,249,252,253,254,255,262,265,269,270,272,278,279],[280,282,283,285,286,297,302,305,306,307,309,314,315,317,318,319],[320,321,322,324,325,326,329,331,333,335,336]]
def stop_d_4:=[[w132,w463,w1,w56,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0x6a0df]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5:=[[w132,w31,w1,w56,w7,w5],[w8,w31,w292,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 23 [0xf00f66ed0ef0f39f,0xfad49f6639f6fb0d,0xf49f00f00fad00,0x49f39f00f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 2 = stop_d_5.length := rfl
def stop_d_6:=[[w132,w4,w0,w1,w56,w7,w5],[w8,w4,w0,w292,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 39 [0x8b1e638b6edad9b6,0x6db69b6ad69b6ad6,0xad6ad0e601f8b6bc,0xebc8bad8bad8bbc6,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 2 = stop_d_6.length := rfl
def stop_d_7:=[[w21,w8,w4,w0,w22,w1,w5],[w186,w104,w4,w0,w2,w3,w1,w5],[w132,w8,w4,w0,w1,w7,w5],[w132,w4,w0,w3,w1,w56,w5],[w236,w8,w4,w0,w3,w1,w5],[w104,w4,w0,w2,w108,w1,w7,w5],[w8,w167,w4,w0,w2,w1,w7,w5],[w8,w4,w271,w2,w3,w1],[w8,w4,w0,w43,w3,w1,w123],[w4,w0,w2,w3,w212,w1,w56,w5],[w4,w0,w2,w3,w1,w513],[w4,w0,w2,w108,w1,w56,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 2) (nx := stop_x_6) (decHints stop_P 370 [0xb9c69c67674b64b7,0xb0e69c9cdc9c1e68,0x6db69b2260b660b8,0xbc6ad2e62af8b6bc,0x50050ebc8bad8b66,0x68b68b6725ba5051,0x6ed68b2e601f9c9e,0x8b6bc6db69c7762c,0x9c6a60df0e65c0df,0xc338b3a60df8bbc6,0x402e4bcbc66bc8b9,0x44c0df80e49b3c5e,0x3c400e403c04060e,0xe833c383638833c4,0x671e6ed63c83c830,0xeb03cfbfb0e7c007,0x30e0ad63ac05c09b,0xa0550022000b060,0xc05c060e01af307c,0x6557b0cac3ac3635,0x3c0df560502c18b0,0xb00fecb5bcbcb68b,0xe5b55f2e5b55f8e5,0x1e5b00e5b05b55f5,0xc11f1efc7eec3ecb,0x6b48c4a4dc480e4f,0x849b4fb4aa40e244,0x4c44c44c44c0e4cd,0x8cdc7c8ec88c8ec8,0x8b2616c0df7c7c44,0x29e60220207662c6,0x5b2e25b25b29e61e,0xe26066061e21e61e,0xdf2db1e20e6db661,0x8c6ed17b0c062c0,0x60566]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 12 = stop_d_7.length := rfl
def stop_d_8:=[[w33,w67,w21,w4,w0,w2,w1,w5],[w33,w11,w4,w0,w2,w1,w5],[w33,w20,w4,w0,w69,w3],[w33,w10,w4,w0,w3,w1,w5],[w33,w4,w153,w2,w3,w1,w5],[w33,w4,w0,w22,w3,w1,w5],[w33,w4,w0,w2,w130,w3],[w33,w4,w0,w2,w3,w210,w5],[w33,w4,w0,w2,w3,w214,w1,w5],[w33,w4,w0,w2,w3,w1,w123],[w33,w4,w0,w2,w3,w109,w5],[w33,w4,w0,w2,w80,w1,w5],[w38,w23,w20,w4,w0,w3,w5],[w38,w11,w4,w0,w2,w1,w5],[w38,w20,w4,w0,w69,w3],[w38,w10,w4,w0,w3,w1,w5],[w38,w4,w0,w22,w3,w1,w5],[w38,w4,w0,w2,w130,w3],[w38,w4,w0,w2,w3,w159,w5],[w38,w4,w0,w2,w3,w181,w1,w5],[w38,w4,w0,w2,w3,w1,w123],[w38,w4,w0,w2,w3,w160,w5],[w38,w4,w0,w2,w3,w123],[w38,w4,w0,w2,w80,w1,w5],[w23,w20,w8,w4,w0,w3,w1,w5],[w23,w104,w4,w0,w2,w3,w5],[w23,w4,w0,w2,w3,w56,w5],[w220,w4,w0,w2,w3,w1,w5],[w220,w4,w0,w2,w3,w5],[w328,w8,w4,w0,w2,w3,w1,w5],[w67,w4,w0,w2,w159,w1,w5],[w67,w4,w0,w2,w159,w5],[w18,w21,w8,w4,w0,w2,w1,w5],[w21,w369,w4,w0,w2,w3,w1,w5],[w21,w386,w4,w0,w2,w3,w1,w5],[w21,w8,w167,w4,w0,w2,w3,w1,w5],[w21,w8,w195,w0,w2,w3,w1,w5],[w21,w8,w4,w200,w2,w3,w1,w5],[w21,w8,w4,w0,w2,w3,w180,w1],[w21,w8,w4,w0,w2,w3,w1,w56,w5],[w21,w8,w4,w0,w2,w1,w7,w5],[w21,w196,w4,w0,w2,w3,w1,w5],[w21,w4,w201,w0,w2,w3,w1,w5],[w21,w4,w136,w0,w2,w1,w5],[w21,w4,w0,w22,w1,w5],[w21,w4,w0,w2,w1,w109,w5],[w186,w8,w4,w0,w2,w3,w1,w56,w5],[w186,w8,w4,w0,w2,w3,w1,w5],[w338,w4,w0,w2,w1,w5],[w11,w8,w4,w0,w2,w1,w5],[w348,w4,w0,w2,w3,w1,w5],[w349,w4,w0,w2,w3,w1,w5],[w132,w8,w4,w0,w3,w1,w5],[w354,w39,w4,w0,w3,w1,w5],[w356,w4,w34,w0,w3,w1,w5],[w20,w114,w4,w0,w3,w1,w5],[w20,w99,w4,w0,w3,w1,w5],[w20,w8,w49,w0,w3,w1,w5],[w20,w8,w4,w40,w3,w1,w5],[w20,w8,w4,w0,w69,w3,w1],[w20,w39,w4,w0,w69,w3],[w20,w262,w4,w0,w3,w1,w5],[w20,w4,w40,w34,w3,w5],[w20,w4,w34,w0,w69,w3],[w20,w4,w273,w0,w3,w1,w5],[w20,w4,w0,w3,w1,w313,w5],[w20,w4,w0,w3,w1,w314,w5],[w189,w8,w4,w0,w3,w1,w56,w5],[w189,w8,w4,w0,w3,w1,w5],[w189,w4,w0,w3,w1,w56,w5],[w10,w8,w4,w0,w3,w1,w7,w5],[w10,w8,w4,w0,w3,w1,w5],[w10,w39,w4,w0,w3,w1,w5],[w10,w24,w4,w0,w3,w1,w5],[w10,w4,w34,w0,w3,w1,w5],[w10,w4,w136,w0,w3,w1,w5],[w236,w4,w0,w3,w1,w5],[w368,w4,w0,w2,w3,w1,w7,w5],[w238,w4,w0,w2,w3,w1,w7,w5],[w243,w8,w4,w2,w3,w1,w5],[w384,w4,w0,w2,w3,w1,w7,w5],[w249,w4,w0,w2,w3,w1,w7,w5],[w255,w8,w0,w2,w3,w1,w5],[w104,w8,w4,w0,w2,w3,w212,w1,w5],[w104,w8,w4,w0,w2,w3,w1,w7,w5],[w104,w4,w0,w2,w3,w108,w1,w5],[w104,w4,w0,w2,w3,w1,w56,w5],[w26,w4,w0,w2,w3,w1,w5],[w25,w8,w4,w0,w2,w3,w1,w7,w5],[w25,w8,w4,w0,w2,w3,w1,w5],[w25,w4,w0,w2,w3,w1,w5],[w8,w167,w4,w0,w2,w3,w1,w5],[w8,w39,w0,w2,w3,w1,w7,w5],[w8,w24,w0,w2,w3,w1,w7,w5],[w8,w4,w34,w2,w3,w1,w7,w5],[w8,w4,w136,w2,w3,w1,w7,w5],[w8,w4,w0,w467,w3,w1,w5],[w8,w4,w0,w43,w3,w1,w9,w5],[w8,w4,w0,w204,w3,w1,w56,w5],[w8,w4,w0,w204,w3,w1,w5],[w8,w4,w0,w22,w3,w1,w7,w5],[w8,w4,w0,w22,w3,w1,w5],[w8,w4,w0,w2,w130,w3,w1],[w8,w4,w0,w2,w3,w180,w1],[w8,w4,w0,w2,w3,w212,w1,w5],[w8,w4,w0,w2,w3,w1,w56,w7,w5],[w8,w4,w0,w2,w3,w1,w123],[w8,w4,w0,w2,w3,w1,w522,w5],[w8,w4,w0,w2,w108,w1,w7,w5],[w8,w4,w0,w2,w80,w1,w5],[w8,w4,w0,w2,w6,w1,w7,w5],[w411,w4,w0,w2,w3,w1,w5],[w167,w4,w0,w2,w3,w1,w5],[w413,w4,w0,w2,w3,w1,w5],[w416,w4,w0,w2,w3,w1,w5],[w168,w4,w0,w43,w3,w1,w5],[w39,w4,w0,w468,w3,w1,w5],[w39,w4,w0,w22,w3,w1,w5],[w39,w4,w0,w2,w130,w3],[w39,w4,w0,w2,w3,w179,w1,w5],[w39,w4,w0,w2,w3,w1,w109,w5],[w39,w4,w0,w2,w3,w109,w5],[w39,w0,w2,w3,w1,w56,w5],[w196,w4,w0,w2,w3,w1,w7,w5],[w27,w4,w0,w43,w3,w1,w5],[w24,w4,w0,w22,w3,w1,w5],[w4,w426,w0,w2,w3,w1,w5],[w4,w40,w0,w130,w3,w1],[w4,w270,w0,w69,w3,w1],[w4,w443,w0,w2,w3,w1,w5],[w4,w271,w0,w2,w3,w1],[w4,w173,w0,w43,w3,w1,w5],[w4,w34,w0,w469,w3,w1,w5],[w4,w34,w0,w22,w3,w1,w5],[w4,w34,w0,w2,w130,w3],[w4,w34,w0,w2,w3,w178,w1,w5],[w4,w34,w0,w2,w3,w1,w160,w5],[w4,w34,w0,w2,w3,w160,w5],[w4,w34,w0,w2,w3,w123],[w4,w34,w2,w3,w179,w1,w5],[w4,w34,w2,w3,w108,w1,w5],[w4,w34,w2,w3,w1,w109,w5],[w4,w34,w2,w3,w1,w56,w5],[w4,w34,w2,w3,w109,w5],[w4,w446,w2,w3,w1,w5],[w4,w201,w0,w2,w3,w1,w7,w5],[w4,w447,w2,w3,w1,w5],[w4,w153,w0,w43,w3,w1,w5],[w4,w153,w43,w3,w1,w5],[w4,w136,w0,w22,w3,w1,w5],[w4,w0,w453,w2,w3,w1,w5],[w4,w0,w459,w2,w3,w1,w5],[w4,w0,w460,w2,w3,w1,w5],[w4,w0,w43,w2,w3,w56,w5],[w4,w0,w43,w296,w3,w1],[w4,w0,w43,w298,w3,w1],[w4,w0,w43,w3,w1,w183,w5],[w4,w0,w43,w3,w1,w184,w5],[w4,w0,w43,w3,w1,w123],[w4,w0,w43,w3,w183,w5],[w4,w0,w43,w3,w184,w5],[w4,w0,w204,w3,w1,w56,w5],[w4,w0,w69,w206,w3,w1],[w4,w0,w2,w208,w3,w1,w5],[w4,w0,w2,w71,w3,w1,w56,w5],[w4,w0,w2,w3,w499,w1],[w4,w0,w2,w3,w501,w1],[w4,w0,w2,w3,w502,w5],[w4,w0,w2,w3,w503,w1],[w4,w0,w2,w3,w505,w5],[w4,w0,w2,w3,w108,w1,w56,w5],[w4,w0,w2,w3,w1,w312,w5],[w4,w0,w2,w3,w1,w519],[w4,w0,w2,w3,w312,w5],[w4,w0,w2,w506,w1,w5],[w4,w0,w2,w6,w1,w109,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 12) (nx := stop_x_7) (decHints stop_P 11340 [0x4b1c4b0e0c77b7b7,0xb0ba0f8b4b0e7b4b,0xf4bdb4b0c0c0b6b6,0x224b1e690e295a0d,0x61d4b4b0e94b99dd,0x4b0c0c4bdd0e4b0e,0xdd4b4b66dd4b0c0c,0x661d4b02fa0fdd4b,0x42270e26b0e24bdd,0xe240e280e2ec0e2,0x4b1e47c0e2fb3e24,0x5e41e4b62e21e41e,0xc4c9b2e25e4242e2,0xe29b24e42e27c4c7,0x1e00b6e035e04001,0x1e6de01e40401e4,0xe242240e240e21e,0x20b0e270e280e2ec,0xe2429e47c0e2fb3e,0xb4b61e4242e2be41,0x27c4c7c4cec2e264,0x1e27c24b64b61e26,0xb41e21b41e26e121,0xe20e16b0e24b0e29,0x9fe12ae15b0e2cb0,0x24b24e4243e21e40,0xc3e01e29b21e4b1e,0xb0b1e0779e030e0a,0xe0dc0e0bb0e02000,0x1e21e65e0e0f200f,0x663e2de0ac5cac5c,0x482e40e51e20e6dc,0xe4ebee46b2e4eb8e,0xeb5e41e5bebaaeb1,0xb85b34b6e151aeba,0xb74b74b7b4b39b84,0x9b09fe15ea0e17b4,0x54554b9b2c4bace1,0x1ea521e51ea9ba0e,0x4b7b38832e15a2e5,0x74b07b07b7b4b0e7,0x11ea117b7b4b0707,0x9b2e150e10105b01,0xc40401d04b2ca6e1,0x54b0e511a9b54b41,0xa51ea5224b20e5aa,0x41e280e25b0e2422,0xe24b0e2bb41e21b,0x29e4bb0e2fb3e26b,0xe29b21e4b5e4242e,0x44243e21e41e9b1,0xe21e4b1e24b24044,0x3e17b121e12129b1,0x1e2771e230e280e2,0xb0e2cb0e28e17b7b,0x4b1e1208fe12ae15,0xb3e2523eeb42e21e,0xe0ac3e01e25b21e4,0xe05000b0e078e030,0x5e05500fe0a0e0a0,0x2e01ea0e5eb551e6,0xa2e51ea561e59e06,0xe252e20d22ac57e2,0x25c2e2522a2e20b2,0xfe5a2e24b2e2834e,0xa5e31ea1e4b1e300,0x4c0e270e26b0e21e,0x280e240e282240e2,0x5e81e4b3d0e2fb3e,0xc9b2e25e82e4b2e2,0xe21e8282e21e81e4,0x3038331e29b24e82,0x382e31e80b9e300e,0xe29e31e8b5e31e8,0x2240e24c0e240e28,0x2fb3e20b0e270e28,0xb7e81e2829e83d0e,0x2e21e82e4c2e21e4,0x21e4b1e24b21e828,0x32200e20d202e23d,0x1e2771e200e23202,0xe3cd0e2bb3e20b0b,0x25e31e5c1e21e4b5,0x2e32e27e373f232e,0xe20e4bf1f4b4b3e2,0x8eb8e80e540e8481,0xe5bebaaeb5e86b2e,0xe909aebaeb02fe81,0x9b44b45b04b0e502,0x59564b74b74b64b0,0xa2e91551559e95ea,0x2c4b1e90e59557e9,0x1ea9ba0e58554b9b,0x990a2e51ea521e5,0x664b0e74b6044055,0x59664b171774b161,0x199a9591212991ea,0xb2c0e5950e91915b,0x9b54b81c83831d34,0x24b2115aa54b2e5a,0x40e25b0e2a51ea12,0x2bb81e21b41e2822,0xe2fb3e26b0e24b0e,0x2e29b21e4b5e8bb0,0x280e282825e82e9b,0x388388283e2825e8,0xe29b22e4b2e24b28,0x92200e29200e29b0,0x60e270e200e24202,0xb0e2ab0e22b5e202,0x3e29e91221229e95,0xeeb82e21e4b2e929,0x2e25b21e4b1e2523,0x828828828821e828,0x4b5b5b4b6e82826b,0xb4b02fe89b5b5b9b,0xe500e30d3039b4b5,0xb37370e302e3030,0x8b5e3a0e3a0e3535,0x55e31ea0e5eb551e,0xe53554b6e31e530e,0x2e51ea5eb1e53e30,0x1e041e020052f40a,0x5407c04060830e04,0x6030e0440044040,0x7c0a0550022000b,0x5c05c0e060e0c5f3,0x7c7c66ac3ac1e363,0xa2e065e018e04500,0xb2e53e00e52553e0,0xa6e33e0aee0a2e50,0xe065e01ce01ea7e0,0xe0201fe05b2e0114,0x28e01e3253e21e35,0x2dc21e61e20b23e0,0x299221202121202e,0x210e200e2420211e,0x93fdb1e2aa4e2520,0xe76e62e2621e75e6,0xedb28b2e28b28b21,0xe2724e62e2621e71,0x60e2db0e2db22e72,0x2772626266266262,0xe75e6db6620e6257,0xe61e71edb1e75e61,0x60e13c04b63c1e73,0x43c0118b0e93c100,0xab3c5b1e63c0060e,0x2e68b0e65b5b3c0e,0x8b63caa6563c5677,0x2e63c63c4e61b0df,0x9c2e63c8b3c8b68b,0x904fe793e7bcbc66,0xe90c2e95b90c0bfe,0xc0c1e9db6e95b5b6,0xcec1cac1c80c0c80,0x71edb5bdbec1cac1,0x5edb0e0ccb0c0c0e,0xe95b01fe9be793e7,0xb1e0c1e9db2e90c2,0x648c41e0c1edb5bd,0x8c0e68c8b3e67674,0xc69c67671d64b766,0x7c7c9c1e6448c8b9,0x60b660b0c0e69c9c,0x9f7b6bc6db69b64b,0xbad8b66bc6ad2e6e,0x117b005bcbc66bc8,0x10060e14b0e06115,0x4b5b1e64b0440199,0xb560c5660e4b0eab,0xb0b60e760b0b660,0x6e1faa655627b265,0xb4bd1f6e1f664b8b,0x1154b40f664b2e64,0x10110110c595990c,0xb4b0440114b0e94b,0xe4b0eab4b5b0e64,0xb6b6b0b6650c0c5,0x58b20c24b50b770b,0x664b4b6602faa8b5,0xb4b4b00f4b8b4b4b,0x4b64b0e68b4b02f8,0xb3c63c063c64b09f,0xb60c534fe1f672f8,0x56560056790df0c7,0x5b9c0e99c5b160c0,0xb9c5b1e69c04405b,0xc660e565b5b9c0ea,0xe67b7b6aa5577660,0xfcfc69c2e6bc67b4,0x5bcbc669c2e6bcbc,0xe19c5b158b58b11,0xc388397b7b5b5b9c,0xc0ecb9c5b0e7b8b9,0xc0e50c7b7b5b5b9,0xc8b0caa55778b8b,0xf40f7b7b8b8b0c8b,0xe68b668b66bcbc40,0xb7b9c7b1e8bbc8b0,0x4b34f4b55b5bcbc8,0x5f9c5b4b5b4b59c5,0xdf9c0e5b9c9cb1f5,0x5b5b9c9c470df830,0xbbc0e9ccd9c34f9c,0xfd1fd1f83ffc9ca,0x774b9b2c2c9b00f0,0xf54b4b54baa4b4b,0xdad00fd1fb1fd1f0,0xd40f40fbcbc9c9ca,0xc9c34f9c770dfada,0xc669cadfcfcbcbc9,0x103c4b0bcbcfc0e9,0xb0df5265bab66190,0x68c67b0c8b60c664,0x9c4b59c54b72f4b5,0x9cbc9c02e68c8c1e,0x6b6b0b0c0c7b7b9c,0xaabc1c221c52250b,0xb8b0c7ba9f7b0cbc,0x6bcbc9c9c40f40f8,0x9c8ba0f9c8bfcfc6,0xc1e69c6ed9c6bcbc,0xe06115117b005bcb,0x44019910060e14b0,0x4b0eab4b5b0e6220,0xb0b660b560c5220e,0x27b2650b0b60e760,0x662268b6e1faa656,0x4b40f4b4b40f6e1f,0x104b40f2624e602f,0xe10c595990c11501,0x220440114b0e94b0,0x50e4b0eab4b5b0e6,0x4b09f4b4b660c50c,0x70b0b6b6b0b22a0f,0xa8b58b20c24b50b7,0xf4b8b4b4b6602fa,0xeb4b02f8b8b224ba,0x74b09f2620e68b4b,0xb0e77b7b2e7800fe,0xf8b8b1c1c8b1e7c,0x1c1ceb8ba0f7b7ba,0xb0e21edb1c221ceb,0x1e28b0beb8b8b0be,0x7b8b7bebeb1edb7b,0xb7bdbdb7b1e28beb,0xbebdbeb22ebdb7bd,0xe70b7e7db2db23ed,0x2afed1e7bb0e70b2,0x229b1e0b2af8c0df,0x9b229b1e0b1edb9b,0x9b9b2e0b220b1edb,0x2720e787e7db29b2,0xb1e7cb0e78d2727b,0xb1e2dd2e21eeb1e7,0x3e2dd27b21e7b1ed,0x2eb21e7b2e20b20b,0x21edbebdb1e20b2e,0xb660190103c4b08e,0x90df01f264b3c5ba,0x2f8b8b6a0f668b6,0x74b64b00763c68c6,0xc10060e19c0e0656,0xe63c0440118b0e99,0xc0eab9c5b0e60e00,0xe73e68b0e65b5b9,0xbc6db601f2264b66,0xf68b5e6690df8b6,0xb02f8b68b2e6bc6a,0xcbc69c669c2e6bc8,0xb1eec3e7272ae7b,0x1e0b1edb9b229b1e,0xb1edb9b9b229b9b,0xdb29b29b9b4e0b22,0x80e44c1e4746b474,0xe60e8c1e40e88c8,0xb42428e482e41e8c,0x5f8447c0e4fb0e49,0xe83e44c2e44cce4b,0x13e7c7e47c2e8ec2,0x2e100e102e102e10,0x9299090b87870e80,0x5b0e8a0e82b2b992,0x31e1901fe1901fe1,0x383388388388380d,0x5b2c8bebeb8b8b83,0x1e1005beb5beb3e,0x70e4001e43e01e10,0xb0e4a0e48e10b474,0x101101012e010105,0x9ce100110010101,0x5b0044044044048c,0x62c66eb66440045b,0x5beb5beb0e5b65b,0xe07e400e40402e4,0x6470744081e407e4,0xfb4402c44003f440,0xe400b0df8447c440,0x404c404406404400,0x8368330e8334c404,0x1f667c83883ec838,0x40402e401e7c4e6c,0x4404407e4003e404,0x44647074408440ec,0x4407c440fb4402c,0xe402c0e4040ec4,0xb2c2c9b1e67c4044,0x2c9b5e6ac4cac4c9,0x38340e8431e82c9b,0xc8437e8330e830e8,0x1e8b34c0e8383484,0x5c4c5c4c9b2c2c9b,0x2c886b8737883883,0x38b8333d883fb883,0xd838830e832c2e83,0xc9b1e8b9b8b8b9b3,0x404014114402c9b2,0x3e40e00b7e401414,0xb404401b40440440,0x4044044204c24400,0x4400b40840440bb,0xb8bb40440440eb4,0xb9b88eb4c9b880b8,0x43ebb7e0bbb8bb89,0x3488441414483488,0x848840e30b848848,0x30b838832e438448,0x4844bb8388382328,0xb49b4eb40b40b434,0xeb8338830b83bb4b,0xb7e0bbb838838833,0x40e06be401e403eb,0x40403440404003e,0x4404404404040404,0x34c4044040408b40,0xb667c2e3ec5e362e,0x3e7c8b68b68b668,0x42e01040e01b042e,0x5b5b4e40e062e40,0x6be0bb009b8e068e,0xe062e04c2e04c5e0,0x4040e03e7c7e67c8,0x4040334e40e041e0,0xb0e068e035e01e,0xe0f9f300a2e0eb2e,0xe362e33e05c5e06c,0x42e04003e65e0ac5,0x35e01e40401e40e0,0x1e69e0ac2e00b6e0,0x6e400e40400e42e0,0x8404402203e40e0,0x44201b24200b4044,0x40ec40440bb40440,0x440442024204400b,0x5c222c9b1e0bbb40,0x3e0b220b0b1ebb9b,0xe834e8bb2bb2bbbb,0x80334c0e837e8390,0xc5c4c8b1c1c8b308,0x88383833838335c4,0x1c8b838383833d83,0x330333b331e81c8b,0xe3033031e8381e38,0x30b9e31e8b2e35c2,0x30e83830e831e8be,0x33488433e80e32e8,0x25c29b1e0b34c0e8,0x838830e21ebb2c9b,0xb838838230e2330b,0x8230e2338830b83b,0xb220b0bbb838838,0xb2e4bb2bb2bbbb3e,0xb223b20b40b49b49,0x4c49bbb4bbbb4123,0x242e2420b40b44c4,0x29b21e0bbb4bb41e,0xb21ebb2e29b282e,0xb1e21e0b1e20b2e2,0x89b89b81e2bb2e2b,0xb23b223b20b80b2e,0x4c4c89bbb8bbbb83,0xb1e242e29b21e0b8,0x1b4e2820b80b81eb,0x20b2bb8bb82e21b2,0xe21e0b2e20b20b2e,0xe06e41e2bb2e2bb1,0x204404b43c482e41,0x843c43c42c3c43c2,0x403c04408b0e4d9f,0x883683c44c3c400e,0x3c8ec3c830e833c3,0x3c0e7c008c63c0e6,0x400e40402e403c7c,0x44081e403e40e0be,0x2c42024406b4408c,0xd9f8447c440fb440,0x404408b404400e40,0x36838834c404404c,0x7c83883ec8330e83,0x7c8c68c68c668c66,0xe24b44b48482e43e,0xb4ebeb43b2eb2eb2,0x424b44b4843c4ebe,0x22c2e2bb0df244e2,0xe2824b84b83c43c4,0x83c822c2e2d9f284,0xe4b2e26b2e24b23c,0x90df2e2e90df1e22,0xeb6beb6b22fb0e2e,0xb00f2e8c0663e8c,0xc222c0b0b8c0e78c,0x1c8c224228c41c42,0xfd1f8cbcdbdb8c1c,0x441f8c8b8b8c8c41,0xbc8c4c9c4c44c48c,0xc89c89c8f0f50f66,0xc68c8c6bcbcec9ce,0xebc0e68c9c9c8c9,0x70e4815fe49c7c9c,0xe42c42420e40b474,0xe441f8447c0e4fb0,0x2e84c2e44c2e48b6,0x68c667c2e8ec2e86,0xfe43e7c8c68c68c6,0x4ec0e40e25e42204,0x2c440b47470e480e,0x4ec2e47c0e4fb0e4,0xc1c67c4e40e2421e,0x7c4c2c9b2ec29b61,0xc61c64b622667c4c,0xfe47c29b22c9b1,0xc0e40e24e42241e7,0x2c41e2445e780e4e,0x7ec2e4db0e4fb0e4,0x1c1e7db3e41e243e,0xb3e722771edb1c22,0x42e8db2db2dbdb7d,0x4c846e822be840e8,0x4b1c1c4b84c3e848,0xe21e4c2c9b24c29b,0xe82c880b87870e80,0x20e81c883d0e8fb0,0xb228b4b3d4e80e28,0x22c9b1c4b1c4b4b8,0x5e840e842e83d29b,0x84c845e82281e787,0x1c221c1e784c3e84,0x81e2885e70e21edb,0x83e7db0e8fb0e82c,0x250f1c77db3e81e2,0xb2db2dbdb7db4e72,0xb9beb9beb9beb9bd,0x1ea52250b9b1e0be,0xb1af7c0df1af52f,0x2251e0b1ea52251e,0x25251e0b52251ea5,0xb666b660b260c266,0x5560e2650b770e0,0xdaa617b102012106,0x611c101060668b66,0x406066d1f6d91916,0xd1f1c61c3e641c40,0x55babab5b6d1c1e6,0x770b0b660b260c25,0x1210600e522650b,0x51e68b61ea17b102,0x6aa11c1010600e56,0x50e6aa9191530f6,0xe560e5a641c40406,0x1018e02ea5665aa0,0xbec3ecb0e03e64e0,0xe0106fe066e013fc,0x6cbbe062e012e015,0xb6620c0c23ecb7e,0x28b50b770b0b6b6b,0x12122910c1558b0e,0xb8b6660faa8b90c9,0xc2e8b00f60f10108,0xe8b6d91c91918b11,0x8b0e681c40438b00,0xe68b00f1c8b1c68b,0x5babab5bf40df1c0,0xb6b6b0b5520c0c2,0xc10e5228b50b770b,0x61ea90c912122910,0x51e8baa1010530f6,0xa91c91918b10e58b,0x81c40438b050e8ba,0xa5665aa0e560e5a6,0x39392e301e2b02e,0xe0668b8b6600440,0xb02b2e032b2b3eab,0x2b02b02b002b002,0x2e395e392e300440,0x4004008b404309,0x6ab68b668b664004,0xc6fc8bfc692f4eab,0xdf653c03c03c3c63,0xc626068b91610890,0x651c62f69c67b0c0,0x8b106da0df3c03c0,0x9191e10110664091,0x650e60e73c604401,0xeab000e6575273c5,0x12b2b0102b2b0111,0xe191e10012b00110,0x49b60e09191e193,0xab1e662f63e02c64,0xeabaa650e63c556,0x4012190e101e102b,0x1eab3e063c92f604,0x12b12b115b0df11,0xb11012b2b0102b2b,0x9193e191e1910012,0x2c3c4049b3c0e0,0xeab0e001f63c0e6,0x414400141400abaa,0x545400141b1b442,0x424410e474740b40,0x44044a0e49b42e0,0x4008b40442e044,0x830044004c404404,0x839b8330e8336838,0x40040040407c838,0x1c69b669b6640040,0xb0c0c627c2e9b1c6,0xb9f63c61c9c09c67,0x263c668c63c8b3c6,0x3c9118b0113c1006,0xb066006600440199,0xc6e68b0e65babab5,0xb9f8b63c63c63c63,0xb3c8b1e63c63c4e6,0xc13c066d6d1e63c8,0x18b73c23c18b0613,0xc51c160643c41c06,0x3c062621c13c0653,0x63c65b1ca3ca1c5b,0x63c2e68b0e68b68b,0x66b9f3c63ce5f63c,0x3c8b68b8b0e68b8b,0xf3c8b3ce5f8b3c8b,0x661c661c61c2e6e5,0x1c61c61c661c661c,0xe68b0e653c6e5f3e,0x13c03c63c63c64b6,0x118b0e93c10060e,0xbab5b60060660044,0x3c4e6790df8b65ba,0xc8b3c8b68b2e63c6,0x6e1fe1f6672f2e63,0x606220e60c660e2,0xc60c4e67b7b66d66,0xfc60ffc1e66d60c0,0x6d960f9191f0f10e,0xe648c4040601e66d,0xdfc1e66d40f640f3,0xc660e265babab5b6,0x2022602260e70e60,0x60c4e67b7b6bc660,0xb60ff0f1e6bc610c,0xbcbc99c95b95b9c5,0x9c3e648c40406066,0xab5bbcbc1e69c9c6,0xb0c0e20c7b7b5bab,0xe8b390df8b8b9b9,0x8b8b121228b18b22,0xb8b0c8b0c8b0c53f,0xf90efc30ffc7b7b8,0x30f53f130f1919f0,0x1e8b53f8b2e7b1e6,0xb8b8b850f83838b3,0x53ffc8bfc7b8b8b7,0xbcb5b53ffc0e7b8b,0xeb0c0e20c7b7b5bc,0x228b1228b0e78beb,0xb0c8b0cbc8b8b121,0xff0f7b7b8b8b0c8,0xbc19c15b15b9c5b3,0xbc8b90e7b8b1e6bc,0x8b89c83838b38b8b,0x9c8b9c7b8b8b7b8b,0xbbcbc0e7b8b9ca0f,0x78e032e05bcbcb5,0xe09b0e0eb0e00b0e,0xea0df300dc0e0bb0,0xe05c2e05c2e06ce0,0xac2e3ac2e362e33,0xe0dc7c7cdc5e69e,0x550022000b062e03,0xf307c0a040e020e0,0x5c041e05c062e089,0xac344343ac36300,0xc004464652f4040e,0x30e04482f7c47c7,0x9b3c03c3e06062e,0xe062e0c9f303c03c,0x3003c05c3c3e03c1,0x3c3ac3c3e33c1e36,0x3c0edc003e6440e0,0xb0e068e032e03c7c,0xbb0e09b0e020e00,0xe06ce0c9f300dc0e,0x362e33e05c2e05c2,0xc5e69e0ac2e3ac2e,0x660b8b0e6dc7c7cd,0x2260b0b60e760b0b,0x1c1c60202260609b,0xf4e6e0f8b6bc6db6,0x6bc65c9c606060e0,0x8b38b38b3f0f8b1e,0xe648c0e6bc8bac9c,0xcbc0e69ced9c69c1,0x9e032e09cdc9ccdb,0xe020e00b0b1e077,0xf300dc0e0bb0e09b,0x5c2e05c2e06ce0e0,0xc2e3ac2e362e33e0,0xe6dc66ed2e6be0a,0xb0e4a8e482e41edc,0x455446b0e48c0e4e,0xbce40af84452e4eb,0x5b4844c5e44c2e45,0x5e88c2e85b2e82e4,0x8c7e5b8e404404ec,0xe5b2c5b9b4e5b3e,0x4b5b75b75b4b5b9b,0x5b4b5ba5ba5b4b5b,0xe5b55b4b5b4b5b5,0x1f2e5bb1f6e5bb1f,0xe5bcd2e5bfc8e5bb,0x9c9ccdfc8e5b83f2,0xfcd5b05b5b05b83f,0xc83ffc1e5bfccd34,0xe63e5b9c83f83f9,0x60601c660e73e68b,0x5692f51c1c607027,0x3e6890df8b6bcaa6,0x6bc6fc619c101060,0xfc8b99c91918b11e,0x63c0e6404066bc8b,0x5b01e600669c9c1e,0x64b61fbcbc5babab,0xc66ca0df3c02052,0x6408c6917b0c8b10,0xc8e482e4606069c6,0xe4a42420e46b0e48,0xe4a5f8449b0e4fb0,0x3e45b2e44c2e44cc,0x45b2e8ec5e88c2e8,0xe8c404402e482f2e,0x6772e68b0e65e5b3,0x3c6db61c3c63c226,0x603c4e6fa0df8b6,0x3c8b1e63c613c101,0x603c8b93c91918b1,0xc0e63c2e643c4040,0xc0e65babab5bbcb,0x62f661f60b3e60c,0xb6bc6db69c070706,0x6030f4e6ba0df7,0x8b160f8b1e6bc69c,0x60c1f1e6bc8b9c11,0xc9c00609c3e68c00,0x32e05b5bbcbc1e69,0xe0eb0e00b0e078e0,0x5f300dc0e0a0e050,0x5c2e05c2e06ce09,0xac2e3ac2e362e33e,0xe63edc7e67e062e0,0x60e760b0b660b0c0,0x61c7769b64b60b0b,0xf4e699f7b6bc6db,0x3f0f8b1e6bc69c6f,0x6066bc8b9c338b,0x8c68c00608c3e68c,0x10e038e0bcbc2e6,0x10e020e00b0e078e,0x5c05fe05b0e0a0e0,0x2c7e6be0acae33e0,0x4b0614b14b06dc2e,0xb44b0614b54b54b1,0x4b1674b24b060644,0xba4b5b4b560614b5,0xb6e68b63c64b4ba4,0xb63c63c64b4b64b4,0xe4b6a0f0e4b668b8,0x1d664b63c8b3c8b3,0x61d661d664b64b66,0xb64b64b4b664b4b6,0x14001e4b1c0df4b4,0x4040145454140014,0xb47470e4001b0e42,0xe4a0e42e01455440,0x400400404040eb0,0x4040eb4000e4004,0x330e833838300e48,0x40040408383eb8,0x6eb66eb664004004,0x1011eeb7ceb1d61d,0x302e100e102e102e,0xb32323030b37370e,0x314fe15b0e3a0e32,0xb0eeb8b9b7e38b2e,0xbeb9beb5b9b1e5b9,0xb6e011e035e0e,0xe011e032e0fb5e02,0xfb32c35c3636302f,0x4006b64e0fbfb3fb,0xac3e01efb5e61e0,0x9b000b0e078e030e,0xac2e0dc0e0bb0e0,0xb1e61e0dc6e09b9e,0xe6de0ac5cac5c1e9,0xe01e9b0e67c669b2,0xb0e078e030e0ac3,0xe0dc0e0bb0e09b00,0x61e0dc6e029e0ac2,0xac5cac5c9b229b1e,0xe6dc669b62266de0,0xe582e545529b29b0,0x5b2e46b2e5a2e542,0xb1ea1e45b2e4a6e4,0x8832e121ea5e41e5,0xb07b7b4b0e75b7b3,0x17b7b4b070775b07,0x104b0115bcbcb5b1,0xb1c4b7e15b122e10,0x1ebeb1d4b4040eb4,0x924b2554b24b24b1,0x32e124b5b5baa4b5,0xcb5b3e17b777b388,0x5b10101223e15bcb,0xeb4beb23e11c24e1,0xd24bebeb4020eb22,0xb5b9290e2524b22d,0x212a25b25b25b114,0xb3eb85b85b3eb6e1,0xe17b4b75b75b7b4,0xe15b5bcb5bcb0e5b,0xb1e11c01fe15b03f,0xb4eb242eb4beb1d4,0xdd54b5bebeb5bebe,0x4b5b4b4a0df4b522,0x102b05b25b20e5b,0x2b02b04e12b02b2e,0x112fc21191910140,0x919122112cc21122,0x2202202002004040,0xb6ab65e262400400,0x53e2ab2e2ab20e0a,0xb770b0b660b560c,0x21020121020262e2,0x1060e28b66daa61,0x12160f230f226d61,0x2402020626692912,0x62266d2622620e64,0x8e035e02ab25b26d,0xac2e0fb5e02000b,0xe61e0fb5e020068e,0x45e01efb9b229b1,0xe02fb2fb2e62261e,0x70e078e030e0ac3,0xe0bb0e09b0e020e,0x22e075e0ac2e0db,0x1c221c1e71e0db5e,0x763e72267be01edb,0x10110011002db2db,0x1101101012e01101,0xe4001e43e02e1010,0xe4a0e48e10b47470,0xc04040be101105b0,0xc664004001e40442,0xb5b9b5b65b69b662,0x5b88bbbb85b5b9b5,0xb5b9b1e6b1efb81e,0x8bb8bb80e1b9b0ee,0xfbfb8bb8bb86b86b,0x86b6b86b6b8fbfb8,0xebb1e6b9b9b8eb9b,0xe6b2e35b5e31e6b1,0x3b0e30be3aebeba1,0xb6ba5e3a5e36b5e3,0x78e010e010ffe0a6,0x2e010e010e00b0e0,0x8e19111e05b2e0a,0xb5b9b7e65b9e062e,0xb13fcb1eaebeb9be,0x5b1ebbcbc90df5b5,0x2ea5eb1e51d5b1d,0x1ebb5a1e51ea00ea,0xbb5cb1e51dcb1dcb,0x3005eb2e5bb1e51e,0x100100300300300,0xb0fbfb02c00d0606,0x30b2e301e31e0fbf,0x3301e30fb3e32323,0x300e3fb332c5e36b,0x301b336b6b3300e,0xefb6b66b66b66b63,0x2e35c3e3030d3031,0x1e31e5c1e9b1e8b,0xb330b37370e302e3,0x8b5e3cd0e3bb0e39,0x9bde3f1f6e39b2e3,0x1e9b0e8b3d8b8b3e,0xb2e35c3e3030d303,0xe5c9b229b4b8b8b4,0x7370e302e3030e21,0xd0e3bb0e39b330b3,0xe30e2320e38b5e3c,0xb4b3e32324e3f1f4,0x4bf1f8b4b9b4b229,0x8541e529b29b8b8b,0x551e5b1ea2e85b1e,0xe86b2e5a2e582e58,0x152e90901ea9e8a8,0xe75b60440229915,0x4b171775b161664b,0xe9eb5babab5b9966,0x221e91914b15b4b1,0x1d4b8383eb4b95b9,0x5b4b24b24b22ebeb,0x5baa4b5114b1554b,0x2199221e90904b5b,0x2992967760440221,0x24b99eb5babab5b9,0xeb95b9291212193e,0x224bebeb8223eb22,0xb25b224b5b12154b,0xee900e9092a25b25,0x5b0eb0e21e919212,0x75b75b64b0eb45b4,0xab5bab0e5b0e964b,0x5b995b5e9eb95b5b,0xb1d4b1e95b2e9292,0xbebeb8eb282eb4be,0xb4b52254b5bebeb5,0x85b25b20e5b4b5b4,0x81e9b1e5b2e85b5e,0x9b5e89b01fe86b9e,0x38331e17b1afe11e,0x3833822383383383,0xb27b0e27b7b0e183,0x27b7bcb7bcb7b4b8,0xcb25ecb4b6c24b0e,0x18b7b7e10c1e1cb2,0x102e1cb7e16c8b4e,0x191164e1664e100e,0x9b8b33833833cb2e,0x83383383838b8338,0x7b390df8b7b7b0e1,0xcb7bcbcb7b0e8b7b,0x8b8b28b8b20e8bcb,0xf2117b216fe19ecb,0x2e2328838831e120,0x27b28338331e2328,0x27b3e2dd27b2e27b,0x20e10e7bcb7b7b6c,0x11e2cb0e2cb0e2cb,0x1fe16c24e1fc2be,0xe23283831e192112,0xb28338332e29b232,0xcb20e11ecb4b6e24,0x17b0cfe11e2cb2e2,0x383382238838831e,0x7bcb1e7b227b7b83,0x314fe17b27b2cb1e,0xc0c8338338223838,0xbcb0e0ccb1e0c220,0x2660c50c5cb2cb2c,0x21012b2030f230f2,0xb770b0b6b6b0b221,0x1210e212128b2e20,0x4b4b6660faa8b929,0xf8b91210e218b0e2,0x2402320eb24beb60,0x4b6d24b228b20e68,0x12ab25b2f40df622,0x9b8229b3838312fe,0x4b8b229b4b833833,0x303303cb2cb23ecb,0x9b1e6b3e35c35c1e,0xb8e30e21efb9b22,0x36b8e3fb3e300e23,0xb0e39b31e2336b0e,0x6b1e31b5e3fb0e3f,0xb9b32fb2fb2e6b22,0x229b1e6b39b9b339,0x236b36b2e31efb9b,0xb39b6b3fb3fb39b2,0x26bfb3fb30e1b6b6,0xd3032fb2fb2e6b2,0x21c1e72e35c3e303,0x2e3030e21edb1c2,0xbb0e39b31e2335e7,0x31e233e73e3db0e3,0xb72e322332e7db3e,0x12db2db7db3e7228,0x3e1009fe100e104e,0x87870e802e10be19,0xe8599092b299590b,0x882c383835b0e8a0,0x2c8b9b8338331e83,0x5b5b9b1e5b9b8b8b,0x100fe015e05b5b9b,0x9116e01012e015e0,0xe078e00e191195e1,0xa0e010e010e00b0,0xb7e63e09b6e05b0e,0xe103e130e15b2e9,0x32e13004fe133e10,0x2e10195e192e1911,0x323530b37370e30,0x9b6e35b0e3a0e353,0xb1e5b9b8b1e9b3e3,0x15e0eb09fe05b2e9,0x3eb532523e3032e0,0x2e0440079f67e01e,0x5e01beb4e062e05b,0xdceb2e60b220b6dc,0xbbb335c5c3eb2eb2,0xac5c2c1e6b1efb3b,0x6b36b3bb3bb2e32c,0xb6b3bb3bb32c3ac3,0xfb1e6b0e1b6b6b3b,0xb2e00d00d01e6b1e,0xb02c00d06060bb0b,0x2c66b6b61efb0bbb,0xbb60bb0bb02c5c5c,0xfb66b6b60e1b6b60,0xe00d00d06b66b61e,0x2002c20022006062,0x60ebeb0fb0fb0200,0x2322c2e22c266b6b,0xb26b60eb601efb1e,0x2fb0fb0121b21b21,0x66b61e20b26b2e26,0xe2fb0e2fb20e06b,0xebeb335c5c31e2fb,0x2022c2e22c21e6b3,0x26b36b2e31efb202,0x3fb32022322c2e23,0x21b26b6b3eb6b3fb,0x26b2fb3fb31b21b2,0xe21e6b1e20b26b2e,0x1e2fb0e2fb0e2fb1,0xb1eacd570dfcd82f,0x6b1ea1efba22a1e6,0xe1b3ea1efba22a1e,0xabb2a1e6ba222ea0,0x206062e00d00d02a,0x600d0d0fb0fb02c0,0x1efb2c222c66b6b,0xb0fb00e1b6b600d6,0xb2fb6b66b66b226f,0x6b35c5c335c5c32f,0xb2e31efb2c222c1e,0x3fb3fb32c2236b36,0xfb30e1b6b6b3ac6b,0xfb2fb2e6b226bfb3,0x22006062e0303c02,0x22ab0df2002200,0xb303303c03c029b2,0x2e2c9f234e232634,0x60603c33c39b29b,0xb0eb01b2eb220020,0x4b64b2e20b2e262e,0xd2e20c0df20e04b6,0xb335b5b322bb0e2c,0xa5caa1e6b1ea3fbf,0x6b36b3a33a02e30e,0x6b3aa3fba3a33a33,0xea0e33ea3fba36b3,0xe034e0aa0df30e01,0xc2e05c2e069e02b5,0xe30e01054e033e05,0xb0e0ac2e3ac2e362,0x10e00b0e0706fe03,0x7e65b0e0a0e050e0,0xdf10dcdc7c7cdcdc,0x2e02b1e02b1e02b0,0x10e01013e010e01,0x93e190e19100111e,0xe04040e0447e091,0x541e0221e040e02,0x3eab003e640e040e,0xe58038031e712fe1,0x2b05a2e571e51e71,0xb02b02b02b2e02b0,0xe91e704402b02b02,0x5040040070701e51,0x105a2e571e51e750,0x101010101012e010,0x5070709e1001100,0x51e7571e54004005,0x101012e01010a2e,0x709ae1011010101,0xab1e740404004007,0x1e51e75e61eab2e7,0xea1e51e7673e63ea,0xe51ea6a1e51e7673,0xdf11a2e51e75572,0xb0102b2b012b113b,0xb2b0102b011012b2,0xe191e10012b11012,0xe091993e190e193,0x4660e003f6404eb6,0x3e661f61e08c3c40,0x22620e6ab673c767,0x653c72262270e63c,0x10103eab00ab6ab,0x100110011001012e,0xbe10110101011001,0x20070701e127e192,0x4004200220042002,0xe72e25272e272400,0x2ab0e2ab20e07ab2,0xe0101022a0e2ab0e,0x101011012b01012,0x2040401e196e1011,0xab64b22640040040,0x10102ab20eab6ab,0x110101010101012e,0x402070701e196e10,0x7ab3e72257400400,0xe01010ab2ab2abab,0x11012b010101012,0x7707709ae100110,0xe7571e5400400505,0x1e738833883a2e51,0x1e7b5ceb4beb4beb,0x30e8331e71e31edb,0x837b8330e8337b83,0x380383383378783,0xe780feb778338338,0xb1e7cbcb8e70b7b4,0x1e7b4bdb4bd]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 176 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w318,w4,w0,w2,w3,w1,w5],[w319,w4,w0,w2,w3,w1,w5],[w322,w4,w0,w2,w3,w1,w5],[w33,w38,w4,w0,w2,w3,w1,w5],[w33,w23,w4,w0,w2,w3,w1,w5],[w33,w67,w4,w0,w2,w3,w1,w5],[w33,w18,w4,w0,w2,w3,w1,w5],[w33,w21,w4,w0,w2,w3,w1,w5],[w33,w59,w4,w0,w2,w3,w1,w5],[w33,w20,w4,w0,w2,w3,w1,w5],[w33,w20,w4,w0,w2,w3,w5],[w33,w39,w0,w2,w3,w1,w5],[w33,w4,w40,w0,w2,w3,w1,w5],[w33,w4,w34,w0,w2,w3,w1,w5],[w33,w4,w0,w43,w2,w3,w1,w5],[w33,w4,w0,w472,w2,w3,w1,w5],[w33,w4,w0,w69,w2,w3,w1],[w33,w4,w0,w2,w290,w3,w1,w5],[w33,w4,w0,w2,w3,w178,w1,w5],[w33,w4,w0,w2,w3,w6,w1,w5],[w33,w4,w0,w2,w3,w1,w9,w5],[w33,w4,w0,w2,w3,w1,w7,w5],[w33,w4,w0,w2,w3,w9,w5],[w38,w23,w4,w0,w2,w3,w1,w5],[w38,w111,w4,w0,w2,w3,w1,w5],[w38,w18,w4,w0,w2,w3,w1,w5],[w38,w21,w4,w0,w2,w3,w1,w5],[w38,w54,w4,w0,w2,w3,w1,w5],[w38,w20,w4,w0,w2,w3,w1,w5],[w38,w20,w4,w0,w2,w3,w5],[w38,w49,w4,w0,w2,w3,w1,w5],[w38,w39,w4,w0,w2,w3,w1,w5],[w38,w4,w34,w2,w3,w1,w5],[w38,w4,w0,w43,w2,w3,w1,w5],[w38,w4,w0,w471,w2,w3,w1,w5],[w38,w4,w0,w69,w2,w3,w1],[w38,w4,w0,w2,w474,w3,w1,w5],[w38,w4,w0,w2,w3,w179,w1,w5],[w38,w4,w0,w2,w3,w6,w1,w5],[w38,w4,w0,w2,w3,w1,w9,w5],[w38,w4,w0,w2,w3,w1,w7,w5],[w38,w4,w0,w2,w3,w9,w5],[w23,w20,w4,w0,w3,w1,w5],[w23,w8,w4,w0,w2,w3,w1,w5],[w23,w39,w4,w0,w2,w3,w1,w5],[w23,w4,w34,w0,w2,w3,w1,w5],[w329,w4,w0,w2,w3,w1,w5],[w330,w4,w0,w2,w3,w1,w5],[w111,w67,w4,w0,w2,w1,w5],[w111,w4,w34,w0,w2,w3,w1,w5],[w332,w4,w0,w2,w3,w1,w5],[w67,w21,w4,w0,w2,w1,w5],[w67,w39,w4,w0,w2,w3,w1,w5],[w67,w4,w34,w2,w3,w1,w5],[w67,w4,w0,w2,w6,w1,w5],[w18,w21,w4,w0,w2,w1,w5],[w18,w8,w4,w0,w2,w3,w1,w5],[w18,w39,w4,w0,w2,w3,w1,w5],[w18,w4,w34,w0,w2,w3,w1,w5],[w21,w8,w4,w0,w2,w3,w1,w5],[w21,w195,w4,w0,w2,w3,w1,w5],[w21,w4,w200,w0,w2,w3,w1,w5],[w21,w4,w0,w2,w3,w180,w1],[w21,w4,w0,w2,w1,w7,w5],[w11,w4,w0,w2,w1,w5],[w54,w4,w34,w0,w2,w3,w1,w5],[w54,w4,w0,w43,w3,w1,w5],[w347,w4,w0,w2,w3,w1,w5],[w59,w39,w4,w0,w2,w3,w1,w5],[w59,w4,w0,w43,w3,w1,w5],[w59,w4,w0,w69,w3,w1],[w350,w4,w0,w2,w3,w1,w5],[w20,w8,w4,w0,w2,w3,w1,w5],[w20,w49,w4,w0,w3,w1,w5],[w20,w39,w4,w0,w2,w3,w5],[w20,w4,w40,w0,w3,w1,w5],[w20,w4,w34,w0,w2,w3,w5],[w20,w4,w0,w69,w3,w1],[w10,w4,w0,w3,w1,w7,w5],[w10,w4,w0,w3,w1,w5],[w238,w4,w0,w2,w3,w1,w5],[w114,w4,w0,w2,w3,w1,w5],[w370,w4,w34,w0,w2,w3,w1,w5],[w243,w4,w0,w2,w3,w1,w5],[w249,w4,w0,w2,w3,w1,w5],[w99,w4,w0,w2,w3,w1,w5],[w389,w39,w4,w0,w2,w3,w1,w5],[w255,w4,w0,w2,w3,w1,w5],[w103,w8,w4,w0,w2,w3,w1,w5],[w104,w8,w4,w0,w2,w3,w1,w5],[w104,w4,w0,w2,w3,w1,w5],[w407,w4,w0,w2,w3,w1,w5],[w8,w49,w0,w2,w3,w1,w5],[w8,w39,w0,w2,w3,w1,w5],[w8,w4,w40,w2,w3,w1,w5],[w8,w4,w34,w2,w3,w1,w5],[w8,w4,w0,w43,w2,w3,w1,w5],[w8,w4,w0,w69,w2,w3,w1],[w8,w4,w0,w2,w71,w3,w1,w5],[w8,w4,w0,w2,w3,w108,w1,w5],[w8,w4,w0,w2,w3,w6,w1,w5],[w8,w4,w0,w2,w3,w1,w56,w5],[w8,w4,w0,w2,w3,w1,w9,w5],[w8,w4,w0,w2,w3,w1,w7,w5],[w49,w4,w34,w0,w2,w3,w1,w5],[w260,w4,w0,w2,w3,w1,w5],[w168,w4,w0,w2,w3,w1,w5],[w195,w4,w0,w2,w3,w1,w5],[w422,w4,w0,w2,w3,w1,w5],[w39,w4,w40,w0,w2,w3,w1,w5],[w39,w4,w0,w69,w2,w3,w1],[w39,w4,w0,w2,w486,w3,w1,w5],[w39,w4,w0,w2,w3,w181,w1,w5],[w39,w4,w0,w2,w3,w6,w1,w5],[w39,w4,w0,w2,w3,w1,w9,w5],[w39,w4,w0,w2,w3,w1,w7,w5],[w39,w4,w0,w2,w3,w9,w5],[w262,w4,w0,w2,w3,w1,w5],[w196,w4,w0,w2,w3,w1,w5],[w27,w4,w0,w2,w3,w1,w5],[w24,w4,w0,w2,w3,w1,w7,w5],[w24,w4,w0,w2,w3,w1,w5],[w4,w40,w34,w2,w3,w1,w5],[w4,w270,w0,w2,w3,w1,w5],[w4,w173,w0,w2,w3,w1,w5],[w4,w200,w0,w2,w3,w1,w5],[w4,w272,w0,w2,w3,w1,w5],[w4,w34,w0,w69,w2,w3,w1],[w4,w34,w0,w2,w490,w3,w1,w5],[w4,w34,w0,w2,w3,w214,w1,w5],[w4,w34,w0,w2,w3,w6,w1,w5],[w4,w34,w0,w2,w3,w1,w9,w5],[w4,w34,w0,w2,w3,w1,w7,w5],[w4,w34,w0,w2,w3,w9,w5],[w4,w273,w0,w2,w3,w1,w5],[w4,w201,w0,w2,w3,w1,w5],[w4,w153,w0,w2,w3,w1,w5],[w4,w153,w2,w3,w1,w5],[w4,w136,w0,w2,w3,w1,w7,w5],[w4,w136,w0,w2,w3,w1,w5],[w4,w0,w43,w3,w1,w9,w5],[w4,w0,w22,w3,w1,w7,w5],[w4,w0,w22,w3,w1,w5],[w4,w0,w2,w130,w3,w1],[w4,w0,w2,w206,w3,w1,w5],[w4,w0,w2,w206,w3,w5],[w4,w0,w2,w296,w3,w1],[w4,w0,w2,w297,w3,w1,w5],[w4,w0,w2,w297,w3,w5],[w4,w0,w2,w298,w3,w1],[w4,w0,w2,w3,w178,w1,w5],[w4,w0,w2,w3,w179,w1,w5],[w4,w0,w2,w3,w180,w1],[w4,w0,w2,w3,w210,w1,w5],[w4,w0,w2,w3,w210,w5],[w4,w0,w2,w3,w159,w1,w5],[w4,w0,w2,w3,w159,w5],[w4,w0,w2,w3,w108,w1,w5],[w4,w0,w2,w3,w181,w1,w5],[w4,w0,w2,w3,w214,w1,w5],[w4,w0,w2,w3,w1,w160,w5],[w4,w0,w2,w3,w1,w109,w5],[w4,w0,w2,w3,w1,w183,w5],[w4,w0,w2,w3,w1,w184,w5],[w4,w0,w2,w3,w1,w56,w5],[w4,w0,w2,w3,w1,w313,w5],[w4,w0,w2,w3,w1,w314,w5],[w4,w0,w2,w3,w1,w123],[w4,w0,w2,w3,w160,w5],[w4,w0,w2,w3,w109,w5],[w4,w0,w2,w3,w183,w5],[w4,w0,w2,w3,w184,w5],[w4,w0,w2,w80,w1,w5],[w4,w0,w2,w6,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 176) (nx := stop_x_8) (decHints stop_P 17527 [0x12b2b092b102b2b0,0x2b02b01b1b2b02b0,0xc0c2b272b2b3b3b,0x2b0ab2b2b0a2b2b0,0x2b0202b02b2e02b0,0x2291e704402b02b0,0x400402070702e9,0x2abab7ab3e722774,0xb1e11b1bce1ab2ab,0xa0e17b7b117113b3,0x1e120f0ffe1cb0e1,0x77833833822382e7,0xcbcb7cb4e7228d8d,0x1b0102e10cb2cb2,0xf110b11071103b01,0xfab0e10bba0e1051,0xb01012e01010571d,0x1011010100e10112,0x44042040401e198e,0xab64b62266400400,0xe101ab2ab20eab6,0x1e122e12b1016c12,0x230e280e23e16c12,0xa0e21e17b0e24b0e,0x1e1cc0e1015b0e2,0xb0e100e14101e12b,0xe1a0e1921160e14,0x1e19206fe12ae15b,0xbebaa0eeb2e21e4b,0x5b24baa4b1e24b2e,0xe01b0e02b0e01e2,0x30e0ac3e010e02b,0xe060e03b2e01b2e,0xdc0e0a0e00d2000b,0xe090e02b2e0cc2e0,0xe0420060e063e010,0x90f200fe05b0e0a0,0xcaa5cac2e21e65e0,0xaa61e2623e027e0a,0x7b190e1011e2dc26,0x7b191e192e12b101,0x771e930e989393e1,0xcb0e90e10b0b9979,0x101e102e1015b0e9,0x193f21e191100e14,0x15b0e1a0e113f51e,0x94e1993e19be19ee,0x4b64c664c6692e19,0x65b665b664c1d64c,0x5b6ed4b664b7d7d6,0x5b4b5b4b1e5b65b,0xe02b0e06b0e02b0e,0x779e030e07b3e070,0xbb0e00c000b0b1e0,0x2b2e0cc2e0dc0e0,0xc21e042e010e090e,0x5b0e0a0e08c51e08,0xb9b1e65e09b00fe0,0xc5cac5cac9b4beb4,0xc669b5e69e063e0a,0xeb4b9b4bdc9b0e67,0x7b4b4b20e50c50c5,0xb26b60b2d6f4b7b2,0xc20b672760b20b66,0x1515050ea20ea250,0xe5450510e5951505,0x5aba1e560e50e200,0x555e60c60c64ba1e,0x662c2c61ea1e50c2,0xea5524b256ed0e4b,0x5524b2569b664b61,0x51ea260e2551ea6a,0xaaf140e100a2525,0x100e101401e12b10,0x3b440401b440400e,0x4400e10b4408c440,0x12e01e1005b440bb,0xc21e160e18c0e141,0x1e1aba1e1ac51e1a,0x101001001010ac5b,0x110010102e14010,0xac044048c09ce101,0x40045b5b001e4044,0xe5b65b62c66eb664,0x32f5455beb5beb0,0x3b4208440ec44055,0x401d440401b42040,0xa440a4405420b4,0xe210e59515001515,0x1e50e060e5eb0e50,0x404040eba1e5aba,0xe54255004040040,0x1d1d600e4eb04040,0xb01ea55eb2eb2556,0x20042420044044,0x562eb25544004eba,0xf0e4a255a2551ea5,0xe04084044055032,0x7c404400b404404,0x54452e4594501514,0x4072f5b4450e4564,0x4ec040404042e040,0xacaa4c64c8c600e,0x4c1f7c0044048c,0xb01b2b2b08caa644,0x22b02b2e092b02b2,0x2b0a2b02b2b052b,0x2b050e2b02b2e02b,0x5529251e904402b0,0x40055042040401e9,0x52551ea562255400,0xe0a41df0e013e0a2,0x1e06c11e010e02b0,0x60e03b2e01b2e011,0xe0bb0e01000b0e0,0x6fe02b0e0cc2e05b,0xe060e063e013e010,0xe0a0e0ec51e0ec21,0x7e19111e090105b0,0xb4e062e00e191199,0xb5b9b7e65b5e0ece,0xd5f191151ebeb9be,0x9928932116c124e1,0x21e17b992fcf9923,0xee100e101a992a99,0x2f0e100e1410be15,0xe1a0e1951160e18,0x96e122e191192e1a,0xa5524c254b9b2c4b,0xa58a0df22551ea9b,0xe0ac3e0a252551e,0xb2e03b0e0c2f0e03,0xd5000b0e062e01,0xe0550afe0a0e0a0e,0xb251e60ac3e01094,0xe061f64e01ea552e,0xa0e0a0e045007d61,0x62255a9e020062e0,0xe093e0a252551ea5,0xb2e02b0e01b0e030,0xdeb000b0e060e02,0xb0afe0ab0e0ab0e0,0x22e9043e01044e09,0x1e040e043e03e929,0x40e040e0451e042,0x226649e0420e042e,0x3e0ab2ab2abab3e6,0x3b2e01bae030e0ac,0xfe0eb000b0e060e0,0xb9b1e605b5e09b04,0x6c1feb06fe09bebe,0x2b0e090e093e03e,0xe060e03b2e02b0e,0xab0e0ab0e0eb006,0x1041e045e0eb0afe,0x45e03e92922e900,0x40e040e049e0420e,0xe042e0451e0111e0,0xab2abab3e6226642,0xb092b2b02b2b0ab2,0x602b0602b092b2,0x62b2b60e2b002b2b,0xb0ab2b2b00c2b20b,0x2b3e02b02b0ab2b2,0xb012b0012b002b00,0x402b02b04b0e2b22,0x2920e910e914e904,0x40044004004003e9,0xe04004004404204,0x6566ab4e6260e266,0xb6a6a0e656626212,0xb440440ab2ab20ea,0x4404040404084407,0x77442b4000b4707,0x4400c440b0e42b70,0x42e040407c440bb,0x2c2e40140014004,0x41464c1e60440404,0xc2c4b1d4b2c9410e,0x7d600ac4cac4ca,0x4004004404402e4,0x2465445e6eb0e60e,0x46a1e46644546244,0x5201d4b2c4b7c2c4,0x1b420208220ec220,0xb2204b2203b42020,0x20012122b2000e20,0x7c220a2203b0e22b,0xe242004042e04040,0xc21200122b200240,0x264b4b604404040c,0xe252f212ac2e24c,0x4040acaa4c92921,0x40025242420020,0x2e27d2624b2e2624,0xc20e04baa601f24b,0xe292f5b1e27c0e27,0xe27b0e251e2aba1,0x20b0e26b0e2a51df,0x201e20b0b1e2771e,0xb0e22b20212122b,0xc60c659f0e2a0e2,0xb20210f20c2e25e6,0x60caa6cc21202122,0xf2e264b4b66ebeb,0xfaa59f9210e2126,0x2eb2e24b66eb666,0x6603f24200e262f2,0x6252e27d262eb6aa,0x2e259f260e24b1ea,0x4044044022a0e25b,0xb40440440040408,0xc404403b44201240,0x12404042e040407,0x8c604404040cc414,0xac4c94942424464c,0x4004001e4040ac4c,0x8c68c60e4227d464,0xe21012424425b44,0xd2023b02212121b,0xe21b3220252200e2,0xe20b0e24b0e23b01,0x10e2cd0e2a0e2ac0,0x111e26c322129212,0xe27b0e24b0e2522,0xe4b5e35b0e2a0e28,0x25e35caa5c5c2e21,0xf232e25e3a1f232e,0xbaa4b1e24b23e3a3,0xc90e10111e2f1f24,0x1e102e1012b03e10,0xb0e170e100e1410,0x1915b0e1ab0e1911,0x9590e130e989396e,0xe916f5992936f29,0xe19ae196e15b0e9a,0xb7b8b8b7b1e1902f,0xb1e5b4c1d4b4c4b8,0xb4b7b7b4b7b7b5b8,0xb5b4b1e5b7b5b5b7,0x13136b0e310135b4,0x1e300e30c3037033,0xb3373771e302e30,0xcd0e3bb0e37b330b,0x36c0e313931310e3,0x50f2335382e3111e,0xb0e3a0e350f53323,0x4b9b7b8b8b7b5e35,0x39bbe32e5c9b4beb,0xb8b9b7b7b9e37b7e,0xb3d8b7b9b4b7b7b4,0x4b9b4bf1f9b8b8b7,0x20c4b4b27b57b5eb,0xb4b0b20e5c6f4b0c,0x4b0b0b220b4b6b26,0xea257b20b7b77227,0x515951510e50ea20,0xe230e580e510e59,0xba1e5cba1e57b0e5,0xb2c2c9b8b7b7b8b4,0x5524b257b4b4b7b9,0xb4b7b7b8b7b9b1ea,0xa1e57b2557b9d7b7,0x4b257b9b0e4b7b1e,0x7b0e2551ea9ba552,0xe1011a252551ea2,0x2e1012b03e127f9,0x13b01e11b41101e1,0xe19110b0e150f0e,0xc0e99e1315b0e1ab,0x9295c299597b0e95,0xc5b1e9cba1e95c59,0x1900fe19de132e15,0x83885c388385c31e,0xebeb8b8b8338331e,0x5beb5beb3e5b2c8b,0x548824c84263f585,0x31b422433b3b220e,0x25820b8821d8823b,0x5951510e5a882a88,0x5eb0e50e210e5951,0xeba1e5cba4e57b0e,0xd1d4b30e8eb33883,0x1ea55eb2eb2554b1,0x5821e58383383383,0x25588384b383830e,0x38eba33a3f232828,0x1ea55eb2eb255883,0x4363f0e8a255a255,0xb38333b830e54838,0x53d838830b838833,0x850e839598581518,0x6f5b8850e857b858,0x5c8b30e84c338830,0x3833835caa4c8b4c,0x883850f383838383,0xaa8b88338b3f3d33,0x3e11cf30e10113d,0xb41101e102e1012b,0xb0e18b0e13b01e11,0x315b0e1ab0e19110,0x38b0e36e16c131e1,0x533234c233537b0e,0x138e15b0e3a0e34c,0x4e38b2e31e190cfe,0xb0eeb8b9b3e34ceb,0xbeb9beb5b9b1e5b9,0xc2e12b011c3f511e,0xe100e14101e101c,0x1a0e1951160e15cf,0x30e580e56e121a0e,0xe51e17b0e564f0e5,0x90e1201fe1a0e5a0,0x9b2c4b1e15500fe1,0x51ea9ba5524c254b,0x52551ea59a0df225,0x8f119b2e11b6e1a2,0x150efe1a2e152e1a,0x383355282583831e,0x52551ea58b225583,0x531e503320d302a2,0x31b322333b02214f,0xac5320b3328b3320,0x510e51e3a332a332,0xb8b8b4b35c1e3159,0x535151ea552eb254,0x1e31e532557e3551,0x7b1e556f8b1e50e2,0xe3a0e5a0e580e58d,0x55a5e3550e2324b2,0x1a252551ea5eb22,0x111b3119b0e102e1,0x110b0e18b4e13110,0xe1cb0e1bb0e1aceb,0x1e3881e34e19b26f,0xe385332282325388,0x28232382e380e380,0xb4beb228b4b87e32,0xe30d303cb2cb23ec,0xb0e30302e301e300,0xb0e38b0e33b01e31,0x8b5b8b5b9e3eb330,0xb02fe35c9b0eeb9b,0xb8b9bb3feb06fe39,0x3b311302fe19b0ee,0xe1eb116b0e18b0e1,0x1eb26fe1cb0e1cb0,0x7e3228232382e34e,0x292325380e380e38,0xb4b82e382e385332,0xb2cb23ecb4beb228,0xb0e18b0e1a8f8e1c,0x7b110b7b117b6e18,0xb24fe1cb0e1cb0e1,0x3388338338331e14,0xe183383388282388,0xb4b8b27b0e27b7b0,0xe27b57b7bcb7bcb7,0xcba0ecb54b6c24b0,0xc843cb2cb21ecba,0xb343433b38834883,0x130b8773370e8333,0x80b0e81713778818,0x8833d883bb8837b8,0x8987b8b8b7b38833,0xc2c4b1d4b2c18981,0x83383e35c4c5c4c5,0x832c2e8398139813,0x8832e8338d7b3383,0x7b7b0e3833833883,0x8b7b4beb7b7beb4b,0x8b288288b5888b7b,0x88cba1e88b5b8858,0xc0e21d4b2c4b3d2c,0xe21b41e252240e24,0x20b0e24b0e23b3b1,0xe212121b0e21211e,0x38833d0e2a0e23b0,0x5c2e24c21e4b3883,0xe35caa4c10e21292,0x212280e282328382,0x8383836c29210e21,0x8332528281e23283,0xd27b24b2e24b2833,0x4baa4b44f24b2e28,0xf5b1e23d0e23d1e2,0xe20c2e2cba1e226,0xb0e26b0e25228cf,0x11e20b0b1e2771e2,0x20b0e2121270e212,0xb7b7b8b69f0e2a0e,0x2e27b4b4b7b1eeb8,0xaa69f10e2129230f,0x2e22e7beb7beb30f,0x9210e2121220f27b,0xbeb4b7b7baa8b6c2,0x54f232eb2e24b7b4,0xebaaebebf5f282e2,0xa7b252e28d27b2eb,0x2e269f27b0e24b1e,0x83482840e2a0e25b,0x828823b832833b28,0x823b3b822923b20b,0xc4b388338833d828,0xc5c4c1821284b4c5,0x98292838382e35c4,0x8331e838383836c8,0x4b0e8228d87b8833,0x88246f5b883d4b3d,0xb23b3b2c7f53b582,0x2faf3b23b3b2eaf3,0x3b251b20b3b23b3b,0x5f74f03fe5a3b23b,0xf251e0bc5fdb0dfc,0x22551e0b1ea552c5,0xb50b22551ea5a3f,0xf0e010e0a252551e,0x2e010e03b0e0831d,0x111e0931e02b2e01,0xab0e040060e063e0,0xe068e032e05b0e0,0x66f51e076f21e00b,0x90f300dc0e0a0e0,0x5c2e05c5c4e06ce,0x2e3acac4e362e33e,0xdc7e63e074f7e0ac,0xb2f0e0dcdc7c7cdc,0x60e063e010e098e0,0xc3e0a0e0a0e04500,0xb0e068e030e0a,0xac2e0a0e0a0e00d5,0xe61e0a6e090f27e0,0x57e01ea552ac251,0x252551ea5622553e,0x204f53593121332a,0x20e5136c32233112,0x33285327b3328b33,0xe355050d505a332a,0x254b8b8b4b2e35c1,0x535050e21ea5525c,0xe50b0e58b0e500e,0x38b5e3a0e5a0e5ac,0x1e3a2e3550e2320e,0x8b22553e31e53255,0x102e10a252551ea5,0xf0e107113b0101b0,0xdf50e10671df471d,0xab0e10bba0e10071,0x2b2e0110110171df,0x11012b010101101,0x2e192e172e100110,0x7400400404070709,0x102b2b03eab7ab7e,0x1b02b012b2b092b,0xc52b2b72b2b3b02b,0xfa0e2b0bba0e2b00,0x2b2e02b02b0f61d,0x2b02b2b02b02b02b,0x1e91e51e7970440a,0xe540040050507070,0x6c1711a2e51e7571,0x771e16c170e172e1,0xe7cb7796f86f7e78,0xfe1ab01fe1cc1e10,0xb92e192e196e1900,0xb0b6b0b0b6b0b6b0,0x90e1011913edb6b0,0x16c198e12b1010c1,0x99590e130e989391,0x9551e9251df151df,0x10c0e1015b0e9a0e,0x5e19ae19ae12b10,0x10b0e170e100e141,0x92e15b0e1ab0e191,0x8b7b96e194e190e1,0x4c1c8b4c1c8b7b8b,0x7b1c7b7b5b8b1e5b,0x5e5b7b5b5b7b1c7b,0x5117113b0e11bbe1,0x61dfa1e1bba1e17b,0x51e7aae19b07fe1e,0x1e7571e58338331e,0xe70b7e76c1e7a2e5,0xe79ae7e6f0e70b2,0xe70b0b2e783e76c9,0x7b9d7b9d1e7cbcb0,0xd0b6b6b0b6b0df9d,0xb0b1edbddeda0fd,0x9d7bdd9d0b0b6b6b,0xdb7bdb7bdbdb9d7b,0xb6b0b0b6b0b6b0b,0xb90e10113edb6b0b,0x1e102e1012b03e17,0x6cf1e191100e1410,0xb0e1a0e1551e17cf,0x9393e17b191e1915,0xb9779972e930e98,0xfe15b0e9cb0e90e1,0x993e196e190e1904,0xc664c6692e1994e1,0x65b664c1c64c1c64,0xd1c661cfdfd665b6,0xb7e15e5b65b5b6d,0x51df0e16c119b6e1,0xbfe1cb6e1851df6,0x2e17b110b0b4e10b,0x38338383883883cb,0x7b7b1cbdbd7b7b83,0x5ecb7bcbcb7bdd1c,0x3b5e73b3b4e783e7,0x84c835e7871df0e7,0xc5c4c1e797388383,0x3e780e3831edb5c4,0x388385f838830b79,0x8338338383787db8,0xdb70b0b8e70b0b77,0xb776bae71b1e73e,0xb3e71b01fe76b0e7,0x23f1e7bbbb0e70b0,0xb1e0be9fcb0dfe9f,0xb1e9b1e0b1edb1e9,0xe0db2e9b7e0b1ed,0xe010e070e06b0e01,0x11e0931e02b2e012,0xc1e08c8c1e042e01,0x2e05b0e0ab0e08c8,0xe00b0b1e0779e03,0xc0e0bb0e09b0e0eb,0x5c2e06ce0f3f300d,0xc2e362e33e05c2e0,0x5e67e063e0ac2e3a,0x7cdcdc0e67c6623f,0x6b0e02b0e0dcdc7c,0xe098e02b0e070e0,0x51e08c9b1e042e01,0x7b3e05b0e0a0e05,0xe03b2e01b2e030e,0xbb0e00c000b0e07,0xe09b7e0ac2e0dc0e,0xbac9b9b1e61e0dc6,0x63e0ac5cac5c0e9,0x9b0e67c669b5e69e,0x1103931310e3dc2e,0x133113373036b0e3,0x335382e3136c2e31,0xe3a0e3551e350f9b,0x35c3e3030c3035b0,0x5c9b9b7b8b8b7b2e,0x2e301e31e5c0e9b,0xe37b330b37370e3,0xb2e38b5e3cd0e3bb,0xb9e37b3e3f1f6e39,0xb9b9b7b7b0e9b7b7,0xf2e9b8b8b7b3d8b7,0xdfd7f4b6af1056f1,0x6104b6584f59c931,0x7af610c11a2f0c0,0x8b97b999d7b18b2b,0xc0648c48c06118af,0xfbc5b9c1e62d33f9,0xba6fbcab9cababf2,0xb60e0c7b7b628f5,0x76760b60b66b66b6,0x5fc4b64bb6f560b6,0xcf2fe1fa6abcf2f6,0xb60c0c7b69d7b0c0,0xc67b0e67b68b0e68,0xc60cf2f6fc0c60cf,0x62d0e68b7b66a2f0,0x7bfc8b669d7b7b2d,0xb8b7bf2f8bfc7b8b,0x68c6623f662d69d7,0x3f9c668c668c668c,0xf2ffc9c69c62d663,0x510c55f2f53fbcbc,0x4b0e594e50c52b05,0x560e575500e54505,0xb60e54ba1e5aba1e,0x6be0df4b7b67b4b4,0xe55e70b66b66b60b,0xa2f0c60c7af65ea5,0xea3e53e762c62c66,0x1e51e74b762c2c63,0xea6a1e51e74b71ea,0xe5a2e51e7572e51,0x5115597b554b5151,0xe575530e584e57b,0x1e4ba1e5cba1e57b,0x8af8b0c4b5af4b0c,0x9b2c2c9b8b9d7b7b,0xb4b0e51ea1e51e7,0x74b70b4b6b4b6b4b,0xc7b9b5ea5e55e70b,0x3e54e74b77b2c8b2,0xa9ba1e51e74b73ea,0xe5a2e51e7572e51e,0xe54b0e54b0e54b0,0x57554b0e54b0e54b,0xb1fa6f65f0e5bba5,0x9b2c2c9bb1fd90df,0xb2c2c9b1e51ea1e7,0x4b71e51ea1e74b79,0xe71e5a0baa0ba1e7,0xe56b8e5a2e572e51,0xf1e5a0e51b7550b3,0xb0ba9f9b0dfa9f33,0x1ea722752250b6b6,0x94f752250b6b6b0b,0xf70b752251ea7722,0xb0ba0b0b0e722a4,0xb72727a25255752a,0x1b71b76b76b76b76,0x6b76b70b0b76b6b7,0x1bb5fb90dfb5f17f,0x1efb9b01fb5f9b1e,0x9b44fb90df9b1e1b,0x11313efb7e1b1efb,0x2b101f51df190e10,0x95c0e96e16c194e1,0x51e95c2c99597b0e,0x1015c5b1e9aa1e95,0xde136e12b101cc0e,0xf0e100e14105e19,0xe1ab0e19110b0e15,0xe192e191192e15b0,0x83882c388385c396,0x8b2c8b9b8338331e,0x9b5b5b9b1e5b9b8b,0xb01b1b03b1b05b5b,0xb01b1b03b1b088f1,0xb0e8fc8f1b1b00b1,0xfbb1b1b00e1b00e1,0x1001000d00d0461d,0xd2c00d0d00b00b0,0x3b3b0bbbb0bbbb0,0x1ebb2c5cac2c1e0b,0x1b6b0b3b3b00e3b0,0x1ebb5e0b3b03b00e,0x12b2b092b102b2b0,0x2b2b03b02b0102b0,0xb010e2b00b2b2b07,0xb2b0a2b2b01b50e2,0x2b02b2b092b0ab2,0xb00b2b02b2b03b0e,0xb02b2b052b2b00e2,0x950e951e90440ab2,0x4504400b4043b02e,0x1e0b51e0b5400400,0xf40e1010aba5aab5,0xe1002b0101e1741d,0x60e18c0e14112e01,0xa1e1551e1ac2c1e1,0x14110140ac5b1e1a,0x401b440402e106c,0xe10b4408c4403b44,0x101105b440bb4400,0x1401e10101001001,0xe101011001101401,0x40442c044048c09c,0xc66440045b5b001e,0xb5b9b5b65b69b662,0xf1b31b1b35b5b9b5,0xb1b33b1b33b1b358,0x8fd8f1b1b30b1b31,0x1b1b30e1b30e1b3f,0x3b335c5c3361dfbb,0xcac5c2c1e0b133b1,0x30b33b339331ebb2,0xbbb3ac2c3acac30b,0x3b3b30e3b3bbbb3b,0x3b33b3b30e1b6b0b,0x1b31b31ebb5e0bbb,0x1b31b33b1b33b1b3,0x5b3b61df1b31b1b3,0xc5b1e0b33b3b335b,0xac30b30b2e35c5b5,0xb3b33b33b33b3ac3,0xe13b0e11bbe11e0,0x1b51e191e10b0e17,0x3b0bfe1bb0e1a0e1,0xb3bb2e154e10b2e1,0xb533b3b50b3b33b3,0xb5bb3b330e3b333,0xbba5abb51e0b51e,0x4054540cf0e4105,0x142b040141144001,0xe48c3e4111e49944,0xb1e4abab1e40e060,0x403b44081e4018f5,0xb4408c440401b440,0x4050e400eb455000,0xe40c2f8447c440a4,0x44040400b4f4400,0x4404c4000e4008b4,0x3000e4c4f0804c40,0x3ec8330e83368388,0x40044048c07c8388,0x4d4f7c0074f004,0x8c68c68c668c6644,0x44141443b1b43e7c,0xb0b1b41b1b41b41b,0x41b1b41b1b43b1b1,0x447f3b43b3b41b1b,0x4e4f3b40b3b43b3b,0xf4bb3b43b3b43b3b,0xb40b4c2f4c44cb4,0x1e0bbb4bb49b4eb4,0x1ebb9b4cebeb4c9b,0x153b0e503ebb7e0b,0x590e5015cc155050,0x504cfa4e562e542e,0xb450050508505504,0x40a505500b505503,0x404404042e0ec404,0xea64c8c600e4ec0a,0x457fa0044048c01,0x1b11b11b1b1ea440,0xb0b7e1b90e1b3b0e,0x3b78fbb4e1b3b1b1,0xf4c4cc4f83b37f1e,0xcebebec9b1e0b814,0xb2e3b0e1b1ebb9be,0xb8bb6e3bf4f0e3b0,0xb67f9b880b0b80b0,0xbbb8bbbb89b9b88e,0xe5151553ebb7e0bb,0x7b2e583e594e53b2,0xe83541e5ecfa4e5,0x4c5c8b30e84c334c,0x2e53b4e58551ea8b,0x383367f883a2e50b,0x850f3a8388383838,0xea8833843fa33883,0x1b3b1b1bbcf6e1b1,0xfeb0dff9fd4f3b3e,0xeb57fa1e0b1e3bf9,0xfa1e0b1e3bac1feb,0xb5e3bab3febeb43,0x226b1e76b75e6b3e,0xf77f3e6b3b70b70b,0xc221c1e741f24f41,0xedb41f7727297f71,0x72b7f71c221c1e71,0x6b6b771edb24f772,0xbdb0b70b276b7e72,0x2fb772db7db2db2d,0x1f2bf8e1b776e1b7,0x87f0b770b41f24f4,0x70b1efb41f03f41f,0xb24ff5f24fa7f0b7,0x70b70b0b70b0b1ef,0x100e101103efb70b,0x12b0102b0102b00e,0x12b00e12b0112b01,0x110112b0112b01e,0x12b011002b010011,0x12b01100e10112b0,0x4040409ce1001100,0x64bf654004004504,0xaba5aab5abaa656,0x1102b00e100e1011,0x12b0112b00e102b0,0x2b01e12b01e12b01,0x2b0110110112b011,0x11012b0110110010,0x1011011012b012b0,0xb00b4043b01e196e,0xe0b40040037f4043,0x34e11b136e13eab7,0xe580e380e32e16c1,0x180e380e33e58530,0xe131100dfe100e10,0xe1ac5110b0e18b4,0x2e18b1135e1a0e1a,0x32e530e51e3a6e15,0x51ea58b1e52e380e,0x95112b51e12b5a2e,0xe53b0e51b0e51155,0xbba1e50e10b0e570,0x14f115bf1ccfa1e5,0x15510b10b13b13b1,0xb13b13b11a1a1ec5,0xa15115110b0b10b0,0x3b53b1e50b2e3ba1,0x2e51e0b50b1e5a5e,0x170e13b0e11bbe1a,0x90e1951e191e190e,0xe193e1903fe190e1,0x83830e191157e192,0xf8b5833833853885,0xcb5cbaacb58b8b6b,0x13b0e11bbe1cba5a,0x51e1991e190e170e,0x3b0bfe190e190e19,0x3b3b395e192e1911,0x47f3b33b3b30b3b3,0xbbbb7e0b3b333b33,0x8e01b0e0bbbbabab,0x1e040e043e010e04,0x40e040e0551e045,0xb2e02b0e030e093e,0xd5000b0e060e02,0x59e092e0a0e0a0e,0xe59551e9041e0a6e,0x40e0557e04001e90,0xba2e51ea561e52e0,0x595152b2b15152b2,0xe53b0e51b51510e,0xe5a0e50e2b0b0e57,0x2bc2f92b97bf2ba0,0x2b0b2b0b2b3b2b3b,0x3ba2ba2b52b2b52b,0x9a54c1e590b90b1e,0x3b53b1e50b2e3b9a,0xa2e51e0b50b1e53e,0xe012e02b0e01b0e0,0xe040e043e012e014,0x40e040e0441e0441,0x60e012e010e012e0,0x9b0e0eb0e00b0e0,0xa0df100ab0e0ab0e,0xe012e017e02b4e01,0x92e192e10013e012,0xf13eab7e6be092e1,0x3e12b02b051f105,0x1e400119194e10,0x684f3ccbfc11df66,0xc0102e105eab0e06,0xc1109bf1109b0102,0x110110005f0e1001,0x10290df0e1ab110a,0x11012b010e02b00e,0x12b0110012b2b00,0x95e192e100110011,0x400400404092e1,0xab6fc668bf664004,0x2b2b1e12b2b4eab6,0xe51b0e511559511,0xe50e10b0e570e53b,0xb12b12b1e1a0e5a0,0xb12b2b12b2b12b12,0x19b9199b1a12b1a2,0xba919a1511511919,0xba566f1e52c9b2c9,0x1ea57a0df1e51ea9,0x101b0102e10a2e5,0xe10771df70e103b,0xa110a1105110b0b,0x1101101012e0101,0x9ce100110011012b,0x4004005504504040,0x2b00a2e51ea561e5,0x32b12b02b01b2b,0xb02b02b02b01b32b,0x2b02b02b02b02b02,0xb01102b12b06c32b,0x2b02b2b07b2b02b2,0x400ab2b02b2b07bf,0x1931331931331001,0x4308b4043093133,0x668b66400400b4f4,0x2b2b004eab6ab68b,0xb2e092b12b02b06c,0xe2b068f2b2b02b02,0x2b2b0ab2b02b2b00,0x30e02b02b12b06c9,0x2b00e17b2b02b2b0,0x961001400ab2b02b,0x9ab11e9199fc1991,0x4004404404040991,0x6ab6fc6615f66400,0xe01b5e01b4e04eab,0xcc4e0bb009b5e063,0x12e012e012e019e0,0xcb2e05bf2e065e0,0xe6cb5e0c4f2e062e,0x19b6e1cc4e13ecb7,0xb6e1751df3e1b8f1,0x18b2e132e1cc1e1c,0xe102e1cb5e1fc2e,0x383cb2e191162e10,0xb8b8338338838838,0xe07ecbfc8b8b25f8,0xe0c61df0e010e032,0x1b2e03b0e050e010,0xdfeb1e00b0e062e0,0xc0e0a0e0551e0261,0x14e02b4e032f300d,0x5c5c4e067e030e0,0x37e01032e05c2e,0xac2e3acac4e362e3,0x4002d61e048f64e0,0x62e05b0e0ab0e0,0xcdcdc7e6dc9e035f,0x1fe032e0dcdc7c7,0x9b0e0eb0e00b0e06,0xc2e0603fe0d3f300,0xac2e362e30039e05,0x12e03e6d4f02fe0,0x60e03b2e010e010e,0xc0e0d61df0e060e0,0xdf100ab0e0ab0e02,0x4e02b5e02b4e0f90,0x3e012e012e012e01,0xe192e11e01014e01,0x40e0402fe092e192,0x42e042e040e040e0,0x100c2e103eab7e6,0x160e100110060106,0xf110371df1100b61,0xf0e1ab110ab1109b,0x10e02b00e100a0d,0x2b2b00110012b2b0,0xb011012b01e10011,0x195e100110011012,0x40092e192e1997e,0xf6440044abf60040,0x60e04004004040ba,0x38f2e6ab7e6fbf0e,0xab0e6ab0e684f2e6,0x4040404081e404e,0x774414000b470744,0x401d4400b0e41700,0x8447c440bb4402c4,0x44040e0400e40e3f,0x141400142b400640,0x4c404404c40440,0x41468330e8330044,0xec83883949410e41,0xe4002d6007c83883,0xe60e040040040402,0x661e466445e645f0,0x3e7c44661e4661e4,0xb010d61df0102e10,0x4b110371df110e,0x505f1105f0e10011,0xc3f0e1ab110ab110,0x12b010e02b00e10,0xb00110012b2b0011,0x1012b01e100112b2,0x195e192e10011001,0x400404092e1997e,0x44c21dfb21df0040,0x4000bfc01df4400,0x3c66b6f66dbf6640,0xb6ab607ff6f6638f,0x4081e40beab0e0a,0xb4408c44040404,0x4140054420024450,0x21df0e412001b24,0xb2f8447c440a440,0x8b4044040e0400e4,0x42b4004c4000e400,0x4c404401414001,0x30e8336838830044,0x949410e41414ec83,0x35f0040407c83883,0x68c664004002e400,0x7f48c2e42d4648c6,0x443e7c0e08c68c61,0xb644abab1e4ebf5b,0x6b66b60b60e0c7b7,0xd67677fbf60b60b6,0x8bf262dbf560b0b2,0x2067238f9c11c065,0x1df1c221df121df1,0x42f6da6abc42f632,0xc0c7b610f7b0c0c,0x7b0e67b68b0e68b6,0x7f0610f0c60c15f6,0x6110f10c0610c2be,0xb7b6610f0c60c42f,0xb25f8b667b7b1e68,0xb1f7f18b20f7b8b7,0x2f8b920f97b18b97,0x645f6620f7b8b7b4,0xbf08f068c68c62d6,0x62bf77f48c0648cb,0xc662d2d668c668c6,0x6d9c633f2d9c33f9,0xbc42f42f1e69c2d6,0xab9c5bbc42f42fbc,0xe1011315b9cabbc,0x38e12b101161df13,0x7b0e38b0e32e16c1,0xe3551e34c9b3353,0x32e100e1015b0e3a,0xe141002fe137e1,0xe19110b0e18b0e1,0xe191132e15b0e1ab,0x9b4e38b2e396e192,0xe5b9b8b1e9b3e34c,0x2b102b2b05b2e9b1,0x2b01b02b012b2b09,0xb2b2b072b2b010,0x2b2b052b2b012b2b,0x2b02b2b0ab2b2b0a,0xb06b2b002b01b009,0xa2b052b02b2b02b2,0x59951e904402b2b0,0x50401b4046b01e9,0xbaa65666b6540040,0xe10110aba5aab56,0x102b00e102b00e10,0x112b0112b0112b01,0x112b0112b0112b0,0x102b00e10011011,0x110010101010101,0x8f01b4046b09ae10,0x6b664004001b4045,0xb03eab6b66b66b66,0xb012b2b092b102b2,0x72b2b03b02b01b02,0xb2b012b2b012b2b0,0xab2b2b0a2b2b052,0x2b0a2f0092b02b2b,0x2b2b02b2b072b00,0x4402b2b0a2b052b,0x701e95995997799,0x6676540040050404,0x110aba5aab57a765,0x102b00b1e101e10,0xb0112b0112b0102b,0x2b0112b0112b0112,0x190df0e100e1011,0x1010101012b0112e,0xe192e192e1001100,0x4004004040407092,0xab7ab6ab76766766,0xe0061df0e013e03e,0x12e012e010e02b0,0xe060e03b2e01b2e,0x5b0e0bb0e01000b,0xe010016e019e01de,0x1e0ec9b1e060e063,0x90105b0e0a0e055,0xe1911997e19111e,0x5b5e0ec9b4e062e0,0xe0ac3e05b2e9b7e6,0xb000b0e0601fe030,0x5b9e09bbe0ac2e09,0xa06fe0a9b9ba1e60,0x90e093e0a1e6a57f,0x3b2e02b0e02b0e0,0xe0a0e050060e060e,0xa6e0502fe092e0a0,0x1e91e01043e041e0,0x7e042e01e90e5955,0xe040e045e040e055,0x42e042e0111e0451,0xb2b0a2e51ea561e5,0x2b092b2b092b2b02,0xb002b2b00602b060,0x52b2b0b62b2b60e2,0xb2b0a2b2b0a2b2b0,0x2b002b3e092b02,0x2b052b2b12b0012b,0x90440a2b02b2b00e,0x90e59559910e914e,0x442cf6004404401e,0x550450caf64400,0x3ea5563e50e04004,0xa2e55ea156564e5,0x4404084407b44044,0x770e403b440401b,0x77442b4000b0b447,0x400c440b0e42b700,0xec404407c440bb4,0x1400142b4004042e,0x404400e402c44cc4,0xe41464c1e604407c,0x2c9b2cac2c9b9410,0x400fd600ac4cac4c,0xe04004004404402e,0x1e455445e62c0e60,0xb44aa1e466445466,0x502207c2c9b2c2c9,0x405040508550ec5,0x90f42e50b5501c55,0xec40440a550a550,0x5542002424042e,0x440a40440140012,0x554c2ac25561c1c6,0x1ea949412429b414,0x4004e5005004040,0x9b46455621c25540,0xe01ea9b49b44242,0xe429ba44a255a255,0xe57b0e50e242aa0,0xe50b0e56b0e56bf,0xe50c0c2e50b0e57,0xf0c60c15f6a0e5a,0x1206550e20c25e61,0xc662c2c63ea10c02,0x211c55260f2561c1,0xc662c661ea91c129,0x23cf1c065521c252,0x1ea6a87f1c4eb024,0x566523ea2e5621e5,0x440a20ea20ea2525,0x44040e040840440,0x7c4044090f0e40b4,0x1404042e0ec40440,0xc604407c40440140,0xacaa4c9493e464c8,0x4644004000e54040,0xe45b448caa62e4fd,0x2b2b092b102b2b02,0xb2b03b02b0102b01,0x1b0e2b00b2b2b072,0xb0a2b2b010e2b01b,0xb092b02b2b0ab2b2,0x2b2b00b2b03b0e02,0x2b00e2b090f2b2b0,0x40be90440ab2b02b,0x400eaf440443b040,0x101103eab7e0b400,0x102b0102b00e100e,0x1e12b0112b0112b0,0x112b0112b00e12b0,0xe101012e0110110,0x11011012b0112b0,0x4044040401e198e1,0x6f668cf664004004,0x102b2b04eab6ab6c,0x1b02b012b2b092b,0xb2b2b072b2b0102b,0xb012b2b03b2b2b00,0x2b2b0ab2b2b0a2b2,0xb2b002b01b0092b0,0xb2b0b2f2b06b2b02,0x90440ab2b02b2b02,0x1b4049cf040409e,0x6b66b666b6640040,0xb1c1c60e23eab6b6,0xb60b6911df1c7b67,0x2567752e70b66b66,0xadbdb6170c750c1e,0xf0c60ce7f6dbdba6,0xe263e7eb0e6eb610,0x60c72b20272720c1,0x761c1c6db0c60cdb,0x772725b71c221c1e,0x7eb2261c2e71edb9,0x697f7470272acf70,0xe72fd1c77db66db6,0x2db2dbdb67627db7,0xb2b072ab772db7db,0x2b012b2b092b102,0xb072b2b03b02b01b,0x2b2b00b2b2b012b2,0xb0ab2b2b0a2b2b01,0x1c0e02b092b02b2,0xb010f2b02b2b072b,0x440ab2b02b2b02b2,0x404040706e97790,0x6ab7676676640040,0xe101104e13eab7ab,0xe11c116c3e11b07f,0x11b1b0e1cb6e19b3,0xe1bb116c2e11c3e,0x883889b31c8389b3,0xb83389bcb3367f9b,0xfe17ecb9b8b1e9bc,0xe170e11b0e11b12,0xe1a0e150e190e10b,0x55e16b2e11b11cb0,0x1b1b31b6b30e1a11,0x331bbcfcb33531b5,0x6baa6b51e6b51b1b,0x9ce13ce1cba5acb5,0xe170e11b0e11b7e1,0xe190e150e190e190,0x1195e192e11b1190,0xf31b1b31b6b30e19,0xb331b331b1b31b88,0xbcbababcbcb7e6b1,0xe13b0e11b12fe1c,0xe150e190e190e17,0xe172e19d11cb0e1a,0x538587730e1a1155,0xb57b7b77b5833833,0x1fe1cba5acb57a77,0x3b0e11b7e196e190,0x50e190e190e170e1,0x38e173e190e190e1,0xc0c8338338383877,0xb70eab70c70c0c70,0xd303cbcbababcbc,0x5b8b5b6e35c3e303,0x1e39ba9b5c9ba8b,0x31b2e33b03302e3,0xe39b330b0e38b0e3,0xfe39b2e38b4e39b6,0xe1a8b0e9ba43fa0a,0xe18b0e13b311322f,0xe1a0e1a0e15116b0,0x52e18b116c37e135,0xe530e51e30e1a6e1,0xe580e385e380e32,0xe582e382e33e5853,0x1efe1a2e51ea58b1,0x7b117b6e18b0e18b,0x2e1a0e1a0e15110b,0xe16c8b6e18b0e19b,0x8b33883883a6e155,0x55daf8b883388dcf,0x3e50e18338330e58,0x57b57b4e53ea557b,0x3480c843a2e55ea5,0x8b7b388334c0e838,0x2c9b189818987b8b,0x5c4c5c4c2c9b2c5c,0xe833b343433b3883,0x818130b0b8873770,0x7b880b0e81713778,0x80e3833d883bb883,0x9818130e8338b833,0x30e832c886c89813,0xe833bd7b333d8388,0xe38338338838832,0x9b8b7b7b2c8b7b7b,0xb1e855888b7b8b7b,0xaa1e88b5b88588b8,0xe53d2c9b2c2c9b88,0x8334c0e8355454c0,0x25c2554b1c1c4b38,0x21ea18921298554c,0x1c0e53b0e540e50e,0xa0e5a1f82e50b0e5,0x831c8380e383a0e5,0x9218135582322828,0x383a838836c89812,0x58338334e5320e58,0x29b87b8558b21c25,0x53521ea9b89b8828,0xe829ba88a255a25,0xb554bf50c0e582aa,0xc9b8b20f7b7b25f8,0xf257b1c1c7b9b2c2,0xa11c921291c55230,0x50b0e56b0e50e21e,0x57b7b2e50b0e570e,0xb8b7b9b9ba0e5a0e,0x27b1c7b1c7b7b9b7,0x26c29218b550e27b,0xb2c8b7b3ea97b121,0xc39b5521c252c7b9,0xa7f1c8eb328298f1,0xa2e57b21e51ea9ba,0xea252557b7b523e,0xe83548845a20ea2,0x88b4c5c8b388334c,0xb58835caa4c18818,0xe80b858853b3533,0x80e3833d85885a1f,0x836c898398838383,0x38330e583833d838,0xdaa8b2e8bd87b883,0xfe12e8351df5b883,0xe170e13b0e11b14,0xe151e11b1b1e10b,0x10b113b2e1bb0e1a,0x3b33b3bb6e1a1f3e,0xb33faf3b3b30e3b3,0xfe13ebb7e0b3b333,0xe13b0e11bde1905,0xe151e1991e190e17,0x3e191192e190e190,0x3883883838396e19,0x8ba51df8b8b83383,0xb0ecbababcbd6f8b,0xe11b14fe1cbcbaba,0xb0e10b0e170e11b0,0xe1cb0e1a0e150e13,0xe16b0e11b0e11b0,0xe19b0e104f0e16b,0xdf31b31b3cb0e1cb,0x331b331b1b31bc51,0x11b1e13ecb7e6b1b,0x152f19b16b16b11b,0x16b11b11b11cb1fb,0x1bcb1cb19b19b16b,0xb7e6b7e1bd51df2e,0xc1c8bfbfbcbcbfbf,0x7f8b0c8b3bf1c0c1,0x1c1ceb8b20f7b7bf,0x125b71c221c1e7eb,0xb0beb0e21edb1772,0x752e70beb6b8b6b8,0xb977b757b1e258b7,0xbebebdbdbadba0ed,0xb1e28b3e7eb7b8b7,0xdbdb7b7121272727,0x2eb1c2e7db7bdb7b,0x77272e51df737eb2,0xc771edbebdbb7f78,0x7db1e794f3e72bd1,0xdb2db2dbdb7b77b2,0xb12fe172cb772db7,0xe190e170e13b0e11,0xcb0e1a0e150e10b0,0xe120f2e17111c2e1,0x8338383887873cb5,0x7b7b7bdbd7b7b833,0xcb7cb7bcb77b94f7,0x89f7b0df89f35f3e,0x9cf1b52251e0b1e5,0x1e0b1e51ea1b1b22,0x1df1bc51df1b5225,0x1b8e51ea0e1b22d5,0xb1b0b1b5222e5c7f,0x51b521e0b0e1b220,0x2761dfa1b1b255a2,0x73fe0f08f1b21b1b,0x1c221c1e71e0be0f,0x1edbe0f77272acf7,0xdf71c221c1e71e0b,0x71edb73f77272e51,0x1b70b70b220b0b2e,0x4f3e720b0b771e0b,0x2dbdb70b270b1e7a,0xf72bb772db7db2db,0xb1e3be0f73fe0fbb,0xf62fe0f3cf0b770,0xf0b770b1e3b1ebbe,0xb1ebb73f54f73f98,0xb70b0b7e3b73b73,0xbb70b0bbb70ba4f7,0xafc90df0af18f1e,0xf51e6bfbaafb1e1b,0xb78f1b572febeb4c,0xcf51e6bfbaafb1e1,0x1b57e1b506febebe,0xfbaabb5a6ba6b51e,0x11b11b1e151e6b55,0x16b16b112b5112b5,0x1b11a1a11ac51155,0x1551195111b1b11b,0xa15511ac5116b16b,0x1b551b51b0e5aa1a,0x551b51b0e51e1b6b,0xe52e1bb61dfa1b1b,0xe5a0e50e10b0e570,0x51ea556b56b0e5a0,0x11b11b1e1a0e5a0e,0x1a1fb16b16b1ac15,0x151ac11b1b11b1b1,0xb5fbcb1afb16b16b,0x6b56b0b55e1b51b1,0x6baa6bfba5afb50b,0xb1cb1fb11b11b1e1,0xb11b11ac1ac16b16,0xac16b16b1cb1bb11,0x1e1b361df8e1bac1,0x3e6bcbfbcbfb1e6b,0x2b1b2b1b2b92b92b,0x2b6b2b152b2b152b,0xb552b2b0d52b2b6b,0x595151e1baa2baa2,0x5c590e596b96b551,0x151b51b0e59a9a55,0x1b51b0e51e1b6b1b,0xb0b0e570e53e1b55,0x6b0e5a0e5a0e50e2,0xa0e5a0e51ea556b5,0x2b1b2b1b2b92b92b,0xb2b6b2b6b2b52b0d,0x5c951e1bfbab2baf,0xb1b59a9fb96b96b5,0xb6b56b0b57e1b51,0x2b6baa6bfba5afb5,0xab2b1b2b1b2b92b9,0xd2b6b2b6b2bab2b,0x6b9ab9fb1e1b0d2b,0xdf8e1b95c95c96b9,0xbfbfb1e6b1e1b461,0x2b92b3e6babfbfba,0x2b2b72b2b62b62b9,0xc2b172b2b172b2b7,0xc96ab2bab2b0c2b0,0xf9710e712e77d798,0x77d79ab9db94b9fc,0x61d64b61b2e73b2e,0x7d3e70e2bdb66ab6,0xcc77170b53e7db77,0xbdb77a0e7db757cc,0xf18b1e1db4bababd,0x12b7112b71717150,0xb11cb1db14b15cf1,0x1177117117117b17,0x7b19d7b17ba8f197,0x1b2e73b2e78d77b1,0xcbcb8bdb1d4b4b8b,0x54e78d3e70e1dbdb,0xe7db7576c6c1e70b,0xdb4bcbcbdbdb77a0,0x1db1fd90dfb1f28f,0x4b4b774b1d75f75f,0xf75f1d54b4b54baa,0x4baa4b4b774b1d75,0x3b4b4b774b54b4b5,0xa74b54b4b54b3baa,0x65f5565f4b765f57,0xb12c19b1e1581faa,0x55112b5112b51717,0xb9b11a1a1113f511,0x195117b1717b7b17,0x1aa155117b511551,0x3b51b0e57b777baa,0xa9ba5580f511f2e5,0x7b572e50b570e51e,0xe5a0e50e17a7a55,0x180f1e1a0e5a0e5a,0xdf17b151717b111f,0xb17b3a0df11a1590,0x1a1517b17b1717b7,0xf57b7b57b777b7b,0x70b511f80faa80f8,0xa5a7b57a77b50b7b,0xb0c2b92b92b590df,0x152b2b0c2b72b0c2,0xb2b0c52b2b152b2b,0x2c99baa2baa2b552,0x59515986f770c0c9,0xc9a9a5516f592e51,0x2e53b51b0e50c770,0x51ea9ba55d0f591f,0x50c570e5150b570e,0xe5a0e50e2b7a7a5,0xb92b92ba0e5a0e5a,0x2b0c2b72b0c2b0c2,0x9d0fab2ba2b52b0c,0x95996f770c0c991f,0xc770c9a9490df50c,0xfaad0fd0f50c0c50,0xc50b0c70b591fd0,0x11490dfa5a0c57a7,0x2b2b12b12b0c110c,0xc72b2b712b2b12d7,0x12b12b7112b2b116,0x691961db12b1db2b,0x7cc711771172d711,0xdf919b8f1797117,0x2e72d7db919db12a,0x8c61b71b2e73b73b,0xe70e1db66ab668c6,0x1df53e7db772d2d3,0xdb7574af3af1e727,0xdbababdbdb77a0e7,0x2b62b62b92b92bdb,0x2b172b2b72b2b72b,0xadb2b52b0c2b172b,0x792e798c96dbab2b,0x9db564f959710e71,0x2e73b73b7fd2e79a,0xb6aa66561c51b71b,0x7550e7fd5750e2bd,0xb0b1e7cc5757a1e,0x5adb577a0e7db715,0x117150f18b1e1dba,0xf15112b7112b7117,0x7b17b1c11a1db182,0x971177117117111c,0xe7db7b1adb1517b1,0xb71b2e73b73b7bd2,0xbdbaa8bdb58b1c51,0xe7550e7bd5750e1d,0x50b0b1e76c5757a1,0xa5adb577a0e7db75,0xc2b0c2b92b92bdb,0xb20c22b2b0c2b72b,0xc2b2122b2b0c0c2,0x991f9ebab2bab2b1,0x2251df151df9770c,0x51df0c10c9936f29,0xb9d2f6c0c9912929,0x1f2d0feb0c770c9a,0xb23b0c91febd0f29,0xababebeb1b0c3b21,0x770c2720c0c91feb,0xeab70c770b21250c,0xab2d2fd2f2b2b270,0xaaba2d2f0cd2f20e,0x17b111f1eb1e10c2,0x1193f2117cf6cf17,0xb1e2f112b2112b7b,0xf117b1717b17b11c,0x7b117b2851df651d,0xb57b11920b7b111e,0x7871df77b7b17b17,0xf211f280feb7b7b,0x3b21b23b7b11feb8,0x1febcbcbebeb1b7b,0xbe6f777b2721e7b1,0xb6c7b770b2727b57,0xfe2f0e177b7bcb77,0xe2f7be2f20ecb2e2,0x2b92b92b7b2a7ba2,0x2b6b2b6b2b1b2b1b,0x2b2b0d2c2b20d22b,0xab2bab2b12c2b212,0x925c2c96b96b1e1b,0xfb99129212c995c2,0xb2e8fc8f3e1b9ab9,0xe1b212c8f53e1b21,0x20b1e6b26b26b6b8,0x2b2b21e6b76b0b27,0xa20efb20eab2fbfb,0xb11b11b1e1fb2aab,0x11ac211ac2c16b16,0xcb1fb112b2112b2c,0x2116b16b11b11b11,0x2c119211ac2c11ac,0x8fd8f3e1bcb1cb15,0x1b2d8f52e1b21b2f,0xe6b26b26b6b8e1b2,0x11e6b76b0b2720b1,0xefb20ecb2fbfb0e,0x2b12b1e1fb2acba2,0x2168f2b2b12b12b1,0x16cd5f2b2bc3f12b,0x112b12bc3f112b21,0x12751df119191919,0x1192ccc3f11d5f91,0xbeb1d4b9191d5f59,0xbeb76f22261dfeb4,0x3b21b23ba61df3be,0xbabebeb1b1bf1beb,0x79f2279f4b51feba,0x4b74b0b2720b4b4b,0x51f51f0e151fabab,0xf2aaba20e51f2ab2,0x3b2b3b2b92b92b51,0x2b222b2b0b2b0b2b,0x2b19b2b2122b2b9b,0x90b90b1e3bab2bab,0xdf9b19b94c224c9b,0x9bb6c9b991292b51,0xe4f3b3b224e3b9ab,0xbe4f53b121b21e3b,0x2721e0b220b0b3e3,0xbb2b2b21e0b70b0b,0x2aaba20ebb2ab2bb,0xb10b13b13b1e1bb,0x112b9b1ec21ec9b1,0xb13b11bb1bb112b2,0x9b1129b110b10b13,0xb59b11921b9b119b,0xb3b224e3bbb1bb19,0x3b3b21b21e3bf4f3,0xb220b0b3e3bf4f5,0xb9af9b70b0b2723e,0xbb2bb2bbbb0e11e0,0xa5febfbb2abba20e,0x1e6b1e1ba5fa90df,0x1b1efb9b92fa5f9b,0xdf351df9b1e6b1e,0x1b1efb9b46f26fa9,0xb7e6b7e1b761df2e,0xc2b92b92bbbbbfbf,0xc2b0c2b72b0c2b0,0x9d0fab2bab2b0c2b,0xc90c0c9770c991f,0xc770c9ab9d2f0c9,0xfd0fababd0fd0f2e,0xb70c70b0c70b0c91,0x10c0cababd2f0c7a,0xb1717b111f180f1e,0x17b11cb1e2f17b17,0xb7b17b7b17b1717b,0xf2e7b777b7b17b17,0xb11f80fcbcb80f80,0x77b7b70b7b77b0b7,0xb92b1e7be2f7b77b,0x2b6b2b1b2b1b2b92,0x2bab2b0d2b0d2b6b,0xd95c96b96b1e1bab,0xbe8f2e1b9ab9fb90,0xe6b0b6b6b0b6b7e1,0x1e1fbfbababfbfb2,0xc1ac16b16b11b11b,0xb11b11b11cb1fb1a,0xcb1cb1ac1ac16b16,0xb0b6b5e1bf8f2e1b,0xbcbfbfb2e6b0b6b6,0x990df95f48ffbfbc,0x5f50b770b1e3b95f,0xb1e3bbbaabb561f9,0xb556f990df50b770,0x50b3b773b3bbbaab,0xb0b70b53e3b53b3b,0xbba5abb570b70b50,0xb99f8b0df99f45f,0x1e72cebeb2c1e71e,0xbeb2c1e71e0b1edb,0x70b71edb1e7872ce,0xe0b2e73b73b71e0b,0x73b0e751e70b5773,0xb70b770b0b3e751e,0x1e73ed]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 174 = stop_d_9.length := by decide +kernel
def stop_d_10:=[[w33,w4,w0,w2,w3,w1,w5],[w38,w4,w0,w2,w3,w1,w5],[w23,w4,w0,w2,w3,w1,w5],[w111,w4,w0,w2,w3,w1,w5],[w67,w4,w0,w2,w3,w1,w5],[w18,w4,w0,w2,w3,w1,w5],[w21,w4,w0,w2,w3,w1,w5],[w54,w4,w0,w2,w3,w1,w5],[w59,w4,w0,w2,w3,w1,w5],[w20,w4,w0,w2,w3,w1,w5],[w8,w4,w0,w2,w3,w1,w5],[w49,w4,w0,w2,w3,w1,w5],[w39,w4,w0,w2,w3,w1,w5],[w4,w40,w0,w2,w3,w1,w5],[w4,w34,w0,w2,w3,w1,w5],[w4,w0,w43,w2,w3,w1,w5],[w4,w0,w69,w2,w3,w1],[w4,w0,w2,w3,w6,w1,w5],[w4,w0,w2,w3,w1,w9,w5],[w4,w0,w2,w3,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 174) (nx := stop_x_9) (decHints stop_P 2086 [0xb6c9c1f2bcc61f2b,0x1b06f3b2bfcf96c2,0x16f0b2b3bf5f1b2b,0xecc0b7ded2bf51df,0xabbb2bbbabb0f2b0,0xc2bcc2b92b92bb0f,0xcc61f2bcc2bcc2bc,0x2f9a3fab2bab2b2e,0x3f9944f962f97d98,0xf64f7d9ab9b0f990,0x52f46f26fb3f7d72,0xabab54fb0f93f92f,0xd7d36f7d7db0fb0f,0xb0eb0fabab7d13f7,0xcc1c1f1b0fb0faba,0x3b16c23f14cf1cc1,0x13bbe0df1b11b7af,0x8d01f1061df8af0b,0xb1bbcbc0f10e6c0b,0x3af186f1e1c0fcbb,0x3f1196f174f18d1,0x16c16c11cb1c0f11,0x6c12e6c23f16c16c,0x5af8d66fa6f8d6c1,0xf84f4af56fc6fb6f,0xdc0fc0fcbcb6afc0,0xb8d76f8d8d33f8d8,0xfc0fcbcb0ec0fcbc,0xb3cf0e3bcc0e3bc0,0x3e3becf0e3b6c0e3,0xe3b0e1b0b0e3b0b,0x1f90f94fbb0e3bbb,0x1e0b3b1b1b3b90fa,0xf90f52f90f90fa4f,0xb3b1b1b3b1ebb90,0x1f56fa1fa1fe6f1e,0x1b3b1b3b1ebba1fa,0xb3b3bd6f1e1b3b3b,0xb3ebb7e0b1b3b3b1,0xc2b6c9f6f2b0b0b2,0xb1b6b3b2b741df96,0x7f2bcccc73b0b1b2,0xd2b171dff8f0c0c0,0xf2bc8f461df0c0ce,0xb12fabbb2bbbab12,0xb2b0b2b6b2b92b92,0xc2bcc0bcc0bcc70,0xcab2bab12f2b0c2b,0x9af774d0b96b90bc,0x9ab912f974f917f9,0xb6b0b6b0b0b770b,0xb70b0b6b0b0b6b0b,0x2f7ab0bab70b70b0,0xf112f12fabab12f1,0xb0b1fbf1cc1cc1f6,0x73b0b1b11b6b3b10,0x61df7b7b27f16c6c,0xdf7b7b01f1271dfa,0xbb7b22f1361df261,0xdf116c1122f7bbb1,0xf714d0b16b10b190,0xb122f162f1baf19a,0x70b10b0b16b0b11c,0x7bcaf16c0b6c0b6c,0x6c7b17b22f16c7b1,0xb6b0b4d0b7daf70b,0xb6b0b0b6b0b0b6b0,0xaaf70b0b74d4d0b0,0x22f22f7cb0bcb70b,0xb3b3b722f22fcbcb,0x76b3b3b76b3b3b76,0x71b1b70e3b6b3b3b,0xb6b0e3b76b6b0e3b,0xf6b3b3b76b3b3b76,0xb1b3bf3f29ff3f47,0xff3fb4f0b770b3b1,0xb1b1b3b1ebbf3f72,0x66f29fc4f0b770b3,0xe1b73b3b1ebb29f,0x1b3b3b1b3b1b3b0b,0x70b0b71e0b1b3b3b,0xebb70b0bbb70b37f,0x57fcc5cca2f07f53,0xaf6c56c9d27f538f,0xb1b51b6b3b5acfe,0x1f50e0b54d43f73b,0x67fabb55dbb81fa8,0xf9d9dd4f161df81f,0xb770b0b6b6b0ba2,0x81faa81f513fa2f5,0xaf774d0b0b6b6b0b,0xdaa81f576f9d50ba,0xb6b50b37f774d0b9,0xb56b0b0ba0b0b50,0x70b70b4d0b0b43f7,0x3b1b2b81fa5a81f5,0xcf1b1b2b6c1b1b2b,0xb2b6b1b1b2b0e1b9,0xb61df0e1b2b0b1b1,0xc51df0e1b2b371df,0xb5dbb0e1b2bd51df,0xb92be51dffb0e1b2,0x6b2b1bcc1e1b2b92,0xfb2bcc2bcc2b0b2b,0xb90b1e1bccab2bab,0x9ab9fb93af9e4f96,0xb7e1bf4f2e1b6b1b,0xb6b0b6b0b0b6b0b0,0x1fbfbababfbfb6b0,0xb1b1ebf11b1cc11b,0xb1b16b1b1b10e1b3,0x1dfc61df0e1b10b1,0x51df951df0e1b147,0xb0e1b15dbb0e1b1a,0x11b111b1e1b51dff,0xb182f10bf16b10b1,0xb11b6c1e1b11bb1f,0x16cfb16c16c10b16,0xb1bf2e1b6b1b6c6c,0xb0b2e1b77ffb3e1,0x6b0b6b0b6b0b0b6b,0xb1b5fbfbbbbbfbfb,0x1b1b5dbf1b1b5cc1,0xb50e1b8cf1b1b56c,0xb1b50b1b1b56b1b1,0xb0e1b55dbb0e1b53,0xf14fc2f87f851dff,0xb6b0b1e1b97f1bc2,0x93f92fc2fa7f50b6,0x1e1bb7f1bfbaafb5,0xf14fc7f50b6b6b0b,0x6b1bfbaafb584f4a,0x1b1bd6f2e1b51e1b,0xb6b0b52e1b3bffb,0xa5afb56b0ba0b50b,0xf3b16ccc16c6c1fb,0x3b121df1b11bb21d,0xdf6f1d8fc21df0b1,0x1d61dfbbfd7f10b2,0xf1321df221dfc1f,0x6c170fabbb1bbab7,0x2b115f2bcc16c10e,0xf2bcc12b12d2bcc1,0x2b170f2bcc12b1e7,0x92d16c91925f1cc1,0xf16c919f7f16c91,0x2d47f08f2d6c9197,0xf70f87f94f18fabf,0x2d2d70f70fabab35,0xabab2dd4f2d2d28f,0xb70f70fabab0e70f,0xb2b6c3b3b2b1b1b2,0x3b3b2b0e3b9bf3b3,0x3b3b2b0b3b3b2b0b,0x21df3b3b2be61df,0xbb3b3b2bbb3b3b2b,0xbcc1bcc92b915f2b,0xb0b2b3b3b1b2bcc1,0xbab2bcc2bcc2b0b2,0xb90b3b1b1b3bab2,0xb9ab9bb986f9cbf9,0xb3b3b0b1b3b1b3b3,0x3b1b3b3b97f1b3b1,0xababbbbb7e0b1b3b,0xd7f2bcc61f2bbbbb,0xf3b2b8bf96c2b6c9,0xb3b05f1b2b1b831d,0xf2b761df931df0b2,0x21f2bcccc50bfd07,0xe7f2b21fabb2bbba,0x2bcc2bcc2bcc92b9,0xcc561f2b1ecc2bcc,0x948fccab2ba21f2b,0x6f9959baf9fd90bf,0x4f0cffd9a921f959,0x7f5a4f2cf1cf5fdb,0x521f21faa45f21fa,0x1faafd5fdfd58ffd,0xc13b121fa5a21f52,0x6c1125f13b16bf1c,0xf10b10b111b113b1,0x1b11bb1bb1a3f148,0x3b10b3b3b10e3b1b,0xb1f61df3b3b10b3b,0x1bb3b3b1c11df3b3,0xb16c1b6c1bbb3b3b,0x10b0b10b0b13b3b1,0x16c6c16c6c16c68f,0xb1b3b1b3b3b6cbb,0xe3bb7f1b3b1b3b3b,0xb7e0bbb1b3b3b1b1,0x911df1cc1d7f13eb,0x1cbf16c11f7f1cc1,0x4f115117f1bd1e4f,0x16c23f11a131f114,0x13b7bf1b11bbcf3b,0xbd27f1e8fa41df0b,0xb1bba31f16c6c50b,0x6c6c16c68f131fab,0x3f11e6ccaf16c6c1,0xbd6c6c1a31f16c52,0xf98f88f5bdc4fccf,0x1faa78f31fc7f5e6,0xd5bdbddcfbd531f3,0x31fa5a31f531faab,0xb3b532f63f32fabf,0xb0e3b5c01df3bcc3,0x32f51e0b3bf4f1b1,0xbbaabb32f5b3f32f,0xe3b52bf3b6c3b3b5,0xf51e0b3b1bf1b1b0,0xaabb63f55af63f63,0x1df0b0e3b50e3bbb,0x1b1b54d0b0e3b557,0x3bbb3b3b5bb3b3b5,0x8f1b1b0b1b3b1b3b,0x3b1b1e3b1b53b3bb,0x1e0b51e0b5bb1b3b,0x9fd3f35fbba5abb5,0xb3b1b1b2e3bd3f1,0x3bd3f54fd3f45f1e,0xf1e0b3b77f1b1b3e,0xb9e3b19f6af19f78,0xf1b3b1b3b3b1b3b1,0xf85fe3f08f3e0b3b,0xb1b0b770b1e1be3,0xe3f0cf0b1b1b71b7,0x1bfbbbbbfbe3f64f,0xb1b0bdaf770b0b1e,0x5fccf0b1b1b71b70,0xbfbbbbbfb85fa6f8,0xb3b7de1b74d0b1b1,0x70e0b671df70b0b1,0xb70b0b1b1b70b70b,0xb0b0e1b70b0b0e1,0xfbfb1b70b0b0e1b7,0x4fb2f18ffbfbbbbb,0xb6b6b0b1e1bb2f0,0xf46f26fb2f2cf1cf,0xbfbcc2e1b5cf1bb2,0xb6b6b0b1e1bfbbbb,0xc6fb6f04f98f88f0,0x51df1b151df1b04f,0xbbbfb6c1b6c2e1b2,0xbae1bb8f3e1bfbb,0x1b0b1b6b0b0b6b0b,0xb0bfaf1b6b2e1b4d,0xbfbfb1b3b1b6b0b6,0x1dffb1b1bfbfbbbb,0x8f1b1b5dbb1e1b07,0x6b6b0b10f20f10f2,0x6f10f58f0b770b0b,0xed7cc77cf6cf10f3,0xb10fdbdb71fcc10f,0xdcf0b770b0b6b6b0,0x8f351df20f33f20f,0x71f6c20f01f76c7a,0x7671df70b20fdbdb,0x3b0b6b0b6b0b4d0b,0x3b71b7751df651df,0x6b0b0b5bf4bf1b6b,0xb4d4d0b0b6b0b0b,0xf70b43f4d743f70b,0x1f71f1e0b74d0b71,0x71fdb71f71fdbdb7,0x71f7bbdbbb7]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 20 = stop_d_10.length := rfl
def stop_d_11:=[[w4,w0,w2,w3,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 20) (nx := stop_x_10) (decHints stop_P 59 [0x3fcc61fcc6c6c93f,0xca3fcc03fcc4dcc1,0x44fcc5dcc5dccedc,0x6c52f6c4d6c82f6c,0x5d6c5d6c01f6cb3f,0xff5f4d62f06f4d6c,0xe5d54f5d92fc1f16,0xd72f4d4d64f4d4d1,0x4e5d4d5d4]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 1157978600712435456
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 9) (p1 := 25) (p2 := 31) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127820__k14

theorem PEqualNP.Outside.V_meta_127820__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157978600712435456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157978600712435456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127820__k14.upper, PEqualNP.Outside.V_meta_127820__k14.lower⟩
