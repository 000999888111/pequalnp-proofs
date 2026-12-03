import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132975__k13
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
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xaaaaaaaaaaaaaaaa
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xff00ff00ff00ff00
def Jd : Nat := 0xcccccccccccccccc
def Je : Nat := 0xffff0000ffff0000
def Jf : Nat := 0xffff000000000000
def Jg : Nat := 0xffffffff00000000
def Jh : Nat := 0xc0c0c0c0c0c0c0c0
def Ji : Nat := 0xf0f00000f0f00000
def Jj : Nat := 0xaa00aa00aa00aa00
def Jk : Nat := 0xf000f000f000f000
def Jl : Nat := 0x0000f0f0f0f0f0f0
def Jm : Nat := 0xff000000ff000000
def Jn : Nat := 0x3333000033330000
def Jo : Nat := 0x0000ff000000ff00
def Jp : Nat := 0xfffff0f0f0f0f0f0
def Jq : Nat := 0xcccc000000000000
def Jr : Nat := 0x0c0c0c0c0c0c0c0c
def Js : Nat := 0xffffaaaaffffaaaa
def Jt : Nat := 0xf0f0a0a0f0f0a0a0
def Ju : Nat := 0xccccc0c0c0c0c0c0
def Jv : Nat := 0xf0f0000000000000
def Jw : Nat := 0xc0c0f0f0c0c0f0f0
def Jx : Nat := 0x8888888888888888
def Jy : Nat := 0xeaeaeaeaeaeaeaea
def Jz : Nat := 0xf0f0f000f0f0f000
def JA : Nat := 0xcccc0000cccc0000
def JB : Nat := 0x3f3f00003f3f0000
def JC : Nat := 0x0000f0f00000f0f0
def JD : Nat := 0xffffff00ffffff00
def JE : Nat := 0x3030303030303030
def JF : Nat := 0x0f0f000000000000
def JG : Nat := 0x0000cccccccccccc
def JH : Nat := 0xf0f0c0c0f0f0c0c0
def JI : Nat := 0x0f0f00000f0f0000
def JJ : Nat := 0xeac0eac0eac0eac0
def JK : Nat := 0x00f000f000f000f0
def JL : Nat := 0x3333222233332222
def JM : Nat := 0xffffccccffffcccc
def JN : Nat := 0x00ff000000ff0000
def JO : Nat := 0x5555000055550000
def JP : Nat := 0x00f0f0f000f0f0f0
def JQ : Nat := 0xfcfcccccfcfccccc
def JR : Nat := 0x3f003f003f003f00
def JS : Nat := 0xfcfcf0f0f0f0f0f0
def JT : Nat := 0x2222222222222222
def JU : Nat := 0x0c0ccccc0c0ccccc
def JV : Nat := 0xcc00cc00cc00cc00
def JW : Nat := 0xf0f0303030303030
def JX : Nat := 0x3030f0f0f0f0f0f0
def JY : Nat := 0xf3f30000f3f30000
def JZ : Nat := 0x0ccc0ccc0ccc0ccc
def J0 : Nat := 0x0f000f000f000f00
def J1 : Nat := 0xaa00faf0faf0faf0
def J2 : Nat := 0xfcfcfcfcfcfcfcfc
def J3 : Nat := 0x3300330033003300
def J4 : Nat := 0xf0000000f0000000
def J5 : Nat := 0xfcfc0000fcfc0000
def J6 : Nat := 0x0fff00000fff0000
def J7 : Nat := 0xcc000000cc000000
def J8 : Nat := 0xf3f3c0c0f3f3c0c0
def J9 : Nat := 0x0aaa0aaa0aaa0aaa
def Ka : Nat := 0x3333ccccffffcccc
def Kb : Nat := 0x0f00ff000f00ff00
def Kc : Nat := 0x2a2a2a2a2a2a2a2a
def Kd : Nat := 0xc0c00000c0c00000
def Ke : Nat := 0xeeccaa00aa00aa00
def Kf : Nat := 0x3f3f2a2a3f3f2a2a
def Kg : Nat := 0xccccf0f0c0c0f0f0
def Kh : Nat := 0xf3f3a2a2f3f3a2a2
def Ki : Nat := 0xf3f3f0f0f3f3f0f0
def Kj : Nat := 0xff000f000f000f00
def Kk : Nat := 0x0a0a0a0a0a0a0a0a
def Kl : Nat := 0x0a0a0aaa0a0a0aaa
def Km : Nat := 0x3333303030303030
def Kn : Nat := 0xcccc0c0c0c0c0c0c
def Ko : Nat := 0xddddccccddddcccc
def Kp : Nat := 0xeeaaaaaaeeaaaaaa
def Kq : Nat := 0x0f0ff0f0f0f0f0f0
def Kr : Nat := 0x3c3c3c3c3c3c3c3c
def Ks : Nat := 0xc0c0ccccc0c0cccc
def Kt : Nat := 0xc0c0cccccccccccc
def Ku : Nat := 0xfcfcfcfc00000000
def Kv : Nat := 0x0c0ccccccccccccc
def Kw : Nat := 0xccccfcfcccccfcfc
def Kx : Nat := 0xf0f000f0f0f000f0
def Ky : Nat := 0x2222aaaaaaaaaaaa
def Kz : Nat := 0x3300ff00ff00ff00
def KA : Nat := 0xf0f0fcfcfcfcfcfc
def KB : Nat := 0xfaaafaaafaaafaaa
def KC : Nat := 0xfcccfcccfcccfccc
def KD : Nat := 0xc0c0d0d0c0c0d0d0
def KE : Nat := 0xffff333300000000
def KF : Nat := 0x0a0aaaaa0a0aaaaa
def KG : Nat := 0x3333000000000000
def KH : Nat := 0xc000c000c000c000
def KI : Nat := 0xeecceac0eac0eac0
def KJ : Nat := 0xf3f3000000000000
def KK : Nat := 0xfafaaaaafafaaaaa
def KL : Nat := 0xfcfc000000000000
def KM : Nat := 0xfff0ff00fff0ff00
def KN : Nat := 0x00ffff0000ffff00
def KO : Nat := 0x0f0faaaaffffaaaa
def KP : Nat := 0x8888aa888888aa88
def KQ : Nat := 0x8888ff888888ff88
def KR : Nat := 0xf000f0f0f000f0f0
def KS : Nat := 0xf000ff00f000ff00
def KT : Nat := 0xff000f00ff000f00
def KU : Nat := 0xff0f0000ff0f0000
def KV : Nat := 0xffff0f0f00000000
def KW : Nat := 0xfffff000fffff000
def KX : Nat := 0x00cccccc00cccccc
def KY : Nat := 0x0c0c4c4c0c0c4c4c
def KZ : Nat := 0x0f0ff0f00000f0f0
def K0 : Nat := 0x22222a2a2a2a2a2a
def K1 : Nat := 0x3030000030300000
def K2 : Nat := 0x33003f003f003f00
def K3 : Nat := 0x3f3f000000000000
def K4 : Nat := 0xa0a0f0f0a0a0f0f0
def K5 : Nat := 0xc0c0f0f0f0f0f0f0
def K6 : Nat := 0xccc0c0c0ccc0c0c0
def K7 : Nat := 0xcccc00cccccc00cc
def K8 : Nat := 0xd0d0c0c0d0d0c0c0
def K9 : Nat := 0xeeeeeeeeeeeeeeee
def Qa : Nat := 0xf0f0ccccfcfccccc
def Qb : Nat := 0xf500f500f500f500
def Qc : Nat := 0xfff0f0f0fff0f0f0
def Qd : Nat := 0x0c0c0ccc0c0c0ccc
def Qe : Nat := 0x5050505050505050
def Qf : Nat := 0xa0a0a0a0a0a0a0a0
def Qg : Nat := 0xccccf0f0f0f0f0f0
def Qh : Nat := 0xccccffccccccffcc
def Qi : Nat := 0xfcfcc0c0f0f0c0c0
def Qj : Nat := 0xfffff0f0fffff0f0
def Qk : Nat := 0x0000aaaa0000aaaa
def Ql : Nat := 0x0f0f0f000f0f0f00
def Qm : Nat := 0x333300003f3f0000
def Qn : Nat := 0x3c3c00003c3c0000
def Qo : Nat := 0xc0c0000000000000
def Qp : Nat := 0xc0f0c0f0c0f0c0f0
def Qq : Nat := 0xeeeaeaeaeeeaeaea
def Qr : Nat := 0xf0f0fafaf0f0fafa
def Qs : Nat := 0xf0f0ff00f0f0ff00
def Qt : Nat := 0xf3f3f0f0f0f0f0f0
def Qu : Nat := 0xf8f88888f8f88888
def Qv : Nat := 0xfafafaaafafafaaa
def Qw : Nat := 0x0000f0000000f000
def Qx : Nat := 0x0000fcfcfcfcfcfc
def Qy : Nat := 0x0c0cfcfc0c0cfcfc
def Qz : Nat := 0x3f3f303030303030
def QA : Nat := 0xc0c0303000003030
def QB : Nat := 0xdcdcdcdcdcdcdcdc
def QC : Nat := 0xeaaaeaaaeaaaeaaa
def QD : Nat := 0xeaeaaaaaeaeaaaaa
def QE : Nat := 0xfcfcfcccfcfcfccc
def QF : Nat := 0xfff00000fff00000
def QG : Nat := 0xfff0fff0fff0fff0
def QH : Nat := 0xffff303030303030
def QI : Nat := 0xffffcccc00000000
def QJ : Nat := 0xfffff0f000000000
def QK : Nat := 0x0000c0c0f0f0f0f0
def QL : Nat := 0x0000cccc0000cccc
def QN : Nat := 0x0000fcfc0000fcfc
def QO : Nat := 0x00aa00aa00aa00aa
def QP : Nat := 0x0c0c000000000000
def QQ : Nat := 0x0fff0f000fff0f00
def QR : Nat := 0x1500150015001500
def QS : Nat := 0x153f002a153f002a
def QT : Nat := 0x3030c0c0f0f0c0c0
def QU : Nat := 0x33330000ffff0000
def QV : Nat := 0x3f000f003f000f00
def QW : Nat := 0xc0c08080c0c08080
def QX : Nat := 0xc0c0f0f00000f0f0
def QY : Nat := 0xcc00ff00cc00ff00
def QZ : Nat := 0xccccc0c0ccccc0c0
def Q0 : Nat := 0xccccf0f00000f0f0
def Q1 : Nat := 0xe0e0e0e0e0e0e0e0
def Q2 : Nat := 0xeac0faf0eac0faf0
def Q3 : Nat := 0xeeeeaaaaaaaaaaaa
def Q4 : Nat := 0xf0f0aaaaffffaaaa
def Q5 : Nat := 0xf0ff0000f0ff0000
def Q6 : Nat := 0xf300f300f300f300
def Q7 : Nat := 0xf3f3e2e2f3f3e2e2
def Q8 : Nat := 0xf8f8f888f8f8f888
def Q9 : Nat := 0xfcfccccc00000000
def Va : Nat := 0xff00fff0ff00fff0
def Vb : Nat := 0xff0fff00ff0fff00
def Vc : Nat := 0xffff0a0affff0a0a
def Vd : Nat := 0xffffaa00ffffaa00
def Ve : Nat := 0xffffc0c0ffffc0c0
def Vf : Nat := 0xffffcccccccccccc
def Vg : Nat := 0x0000c0c0c0c0c0c0
def Vh : Nat := 0x0000fff00000fff0
def Vi : Nat := 0x00f0fff000f0fff0
def Vj : Nat := 0x0c0c00000c0c0000
def Vk : Nat := 0x0ccccccc0ccccccc
def Vl : Nat := 0x0f0000000f000000
def Vm : Nat := 0x0f0f0000ffff0000
def Vn : Nat := 0x0f0ff0f00f0ff0f0
def Vo : Nat := 0x30f0f0f030f0f0f0
def Vp : Nat := 0x33332a2a3f3f2a2a
def Vq : Nat := 0x3333303033333030
def Vr : Nat := 0xcc0c0c0ccc0c0c0c
def Vs : Nat := 0xccccfcfcfcfcfcfc
def Vt : Nat := 0xeac0aa00eac0aa00
def Vu : Nat := 0xf0303030f0303030
def Vv : Nat := 0xf0f05050f0f05050
def Vw : Nat := 0xf0f0c0c0c0c0c0c0
def Vx : Nat := 0xf888f888f888f888
def Vy : Nat := 0xff00f000ff00f000
def Vz : Nat := 0xff00f0f0ff00f0f0
def VA : Nat := 0xffff00f0ffff00f0
def VB : Nat := 0xffffaaaa00000000
def VC : Nat := 0xffffc0c0c0c0c0c0
def VD : Nat := 0x0000a0a0f0f0a0a0
def VE : Nat := 0x0000c0c0f0f0c0c0
def VF : Nat := 0x00aaaaaa00aaaaaa
def VG : Nat := 0x00f0000000f00000
def VH : Nat := 0x03030000ffff0000
def VI : Nat := 0x0aff0a0a0aff0a0a
def VJ : Nat := 0x0c0c3c3c0c0c3c3c
def VK : Nat := 0x0c0caaaaffffaaaa
def VL : Nat := 0x0c0cfcfcfcfcfcfc
def VM : Nat := 0x0cccffcc0cccffcc
def VN : Nat := 0x0f0f0a0a0f0f0a0a
def VO : Nat := 0x0f0fff000f0fff00
def VP : Nat := 0x0ff00ff00ff00ff0
def VQ : Nat := 0x1515000015150000
def VR : Nat := 0x153f0000153f0000
def VS : Nat := 0x2aaa2aaa2aaa2aaa
def VT : Nat := 0x3000300030003000
def VU : Nat := 0x30f030f030f030f0
def VV : Nat := 0x33003f0033003f00
def VW : Nat := 0x3333c0c0f3f3c0c0
def VX : Nat := 0x3333f0f0f3f3f0f0
def VY : Nat := 0x3c3c0c0c3c3c0c0c
def VZ : Nat := 0x3c3ccccc3c3ccccc
def V0 : Nat := 0x3f0000003f000000
def V1 : Nat := 0x3f0033003f003300
def V2 : Nat := 0x3f00ff003f00ff00
def V3 : Nat := 0x3f3f0c0c3f3f0c0c
def V4 : Nat := 0x3f3f222233332222
def V5 : Nat := 0x3f3faaaaffffaaaa
def V6 : Nat := 0x55ff000055ff0000
def V7 : Nat := 0xa888a888a888a888
def V8 : Nat := 0xaa00aaa0faf0aaa0
def V9 : Nat := 0xaa00aaaaaa00aaaa
def Xa : Nat := 0xae0caa00aa00aa00
def Xb : Nat := 0xaeaeaeaeaeaeaeae
def Xc : Nat := 0xc0000000c0000000
def Xd : Nat := 0xc000ff00c000ff00
def Xe : Nat := 0xc0c00000f0f00000
def Xf : Nat := 0xc0c0aaaaffffaaaa
def Xg : Nat := 0xc0ccc0ccc0ccc0cc
def Xh : Nat := 0xc0ccccccc0cccccc
def Xi : Nat := 0xcccc4c4c0c0c4c4c
def Xj : Nat := 0xccccd0d0c0c0d0d0
def Xk : Nat := 0xcfcf000000000000
def Xl : Nat := 0xcfcf0000cfcf0000
def Xm : Nat := 0xcfcfcccccfcfcccc
def Xn : Nat := 0xd1d1c0c0d1d1c0c0
def Xo : Nat := 0xea00ea00ea00ea00
def Xp : Nat := 0xeaaaaaaaeaaaaaaa
def Xq : Nat := 0xeac0aa00aa00aa00
def Xr : Nat := 0xeac0aa80eac0aa80
def Xs : Nat := 0xeac0fad0eac0fad0
def Xt : Nat := 0xeeeeeaeaeaeaeaea
def Xu : Nat := 0xf0f00000ffff0000
def Xv : Nat := 0xf0f0202030302020
def Xw : Nat := 0xf0f0a8a8fcfca8a8
def Xx : Nat := 0xf0f0ccccffffcccc
def Xy : Nat := 0xf0f0ececfcfcecec
def Xz : Nat := 0xf0f0fff0f0f0fff0
def XA : Nat := 0xf2f2f222f2f2f222
def XB : Nat := 0xf3000000f3000000
def XC : Nat := 0xf3003300f3003300
def XD : Nat := 0xf3c0f3c0f3c0f3c0
def XE : Nat := 0xf3f3222233332222
def XF : Nat := 0xf3f3aaaaffffaaaa
def XG : Nat := 0xf5f50000f5f50000
def XH : Nat := 0xf5f5f500f5f5f500
def XI : Nat := 0xf8f8aa88f8f8aa88
def XJ : Nat := 0xfa0afaaafa0afaaa
def XK : Nat := 0xfafafafafafafafa
def XL : Nat := 0xff000a00ff000a00
def XM : Nat := 0xff005500ff005500
def XN : Nat := 0xff0a0a0aff0a0a0a
def XO : Nat := 0xff0aff0aff0aff0a
def XP : Nat := 0xffff0c0c0c0c0c0c
def XQ : Nat := 0xffff0c0cffff0c0c
def XR : Nat := 0xffff0f00ffff0f00
def XS : Nat := 0xffffa0a0f0f0a0a0
def XT : Nat := 0xffffc0c000000000
def XU : Nat := 0xfffff0f0c0c0f0f0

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
def s0_d_2 : List (List Nat) := [[Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x28c828c828c828c8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (41120,3,[1,3],false) := mkSlice (w := 5) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (43520,3,[1,2],false) := mkSlice (w := 9) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(52428,3,[0,2,3],false),(41120,3,[1,3],false),(43520,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,64,128,2048,8192]
def s2_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,12,4,10,13,5,7,9,6,8,11,14,16],[15,17,18,19]]
def s2_d_2 : List (List Nat) := [[V7,Jh,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[JZ,VT,Ja,Jb],[JZ,J3,Ja,Jb],[JZ,Ja,Jh,Jk],[0x2a0a2a0a2a0a2a0a,Jd,Jb,Jc],[Kc,Jh,Jd,Jk],[VS,Jd,Jk,Jb],[VS,Jd,Jb,Jc],[VU,Ja,Jd,Jk],[V7,Jd,Jk,Jb],[Ja,Jh,Jk,KC],[Ja,Qp,Jd,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 4 [13061]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 11 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[JZ,Ja,Jd,Jk,Jb],[JZ,Ja,Jd,Jb,Jc],[Kc,Jh,Jd,Jb,Jc],[Kc,Jd,Jb,Jc],[VT,Ja,Jd,Jk,Jb],[VU,Ja,Jd,Jb,Jc],[J3,Ja,Jd,Jk,Jb],[JR,Ja,Jd,Jb,Jc],[Ja,KH,Jd,Jk,Jb],[Ja,KH,Jd,Jb,Jc],[Ja,Jh,Jd,Jk],[Ja,Jh,Jd,Jk,Jc],[Ja,Qp,Jd,Jb,Jc],[Ja,JV,Jd,Jk,Jb],[Ja,Jd,0xcf00cf00cf00cf00,Jb,Jc],[Ja,Jd,Jk,Jb,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 11) (nx := s2_x_3) (decHints s2_P 28 [0x61b576379583013b,0x0142b670b028419a]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 16 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[JK,Ja,Jd,Jb],[JT,Ja,Jd,Jb,Jc],[JE,Ja,Jd,Jb,Jc],[J3,Ja,Jd,Jb,Jc],[Jx,Ja,Jd,Jb,Jc],[Ja,Jh,Jd,Jb,Jc],[Ja,JV,Jd,Jb,Jc],[Ja,Jd,Jk,Jb],[Ja,Jd,Jk,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 16) (nx := s2_x_4) (decHints s2_P 74 [0xb12020102102018b,0x02a12125b0210206,0x2061420b80101021,0x014b2121b04173b0,0x4b03b52417937b2b,4257]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 9 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 9) (nx := s2_x_5) (decHints s2_P 15 [0x62b0b1a801b15094,3]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 1 = s2_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 0x2efa2efa2efa2efa
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (17476,3,[2,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192]
def s3_QM : List Nat := [1,4,256,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,0,1,3,4,5]]
def s3_d_3 : List (List Nat) := [[Ja,JV,Jk,Jb],[JV,0xeeaaeeaaeeaaeeaa,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[J0,Ja,Jd,Jb,Jc],[Ja,JV,Jb,Jc],[Ja,Jd,Jk,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 6 [131380]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 3 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decHints s3_P 6 [148245]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 1 = s3_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 0x2eea2eea2eea2eea
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (17476,3,[2,3],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(61680,3,[0,1,3],false),(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s4_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,3,0,2,4]]
def s4_d_4 : List (List Nat) := [[Ja,Jd,Jk,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 1 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decHints s4_P 5 [196900]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0x2efe2efe2efe2efe
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s5_QM : List Nat := [1,256,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_3 : List (List Nat) := [[Ja,Jd,Jk,Jb],[Jd,K9,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 5 [8500]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 0x2eeafaea2eeafaea
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (4042260480,3,[0,1,3],false) := mkSlice (w := 20) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (4278190080,3,[0,1,2],false) := mkSlice (w := 24) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (1140868096,3,[2,4],false) := mkSlice (w := 10) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (1145307136,3,[2,3],false) := mkSlice (w := 18) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(1431655765,7,[1,2,3,4],false),(4278255360,6,[0,1,2,4],false),(4294901760,6,[0,1,2,3],false),(4042322160,5,[0,1,3,4],false),(4042260480,3,[0,1,3],false),(4278190080,3,[0,1,2],false),(1140868096,3,[2,4],false),(1145307136,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,s6_s_3,s6_s_4,s6_s_5,s6_s_6,s6_s_7,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(3,[(0,2,3)]),(3,[]),(5,[]),(4,[]),(2,[(0,2,3)]),(2,[]),(1,[]),(0,[(0,0,1)]),(1,[(0,2,3)]),(0,[(0,1,2),(0,2,3)]),(1,[(3,2,3)]),(0,[(0,2,3),(0,4,1)]),(3,[(1,0,1)]),(0,[(0,2,3)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,2,3),(3,4,1)]),(0,[]),(0,[(0,1,2),(3,4,3)]),(0,[(3,1,3),(3,4,2)]),(1,[(0,1,3)]),(0,[(3,1,3),(0,2,3)]),(0,[(0,2,3),(3,1,3),(3,5,2)]),(0,[(0,1,3),(3,4,2)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,1,2)]),(0,[(0,2,3),(2,4,1)]),(0,[(3,1,3)]),(1,[(0,1,3),(0,2,3)]),(0,[(0,2,3),(1,4,1),(0,0,5)]),(0,[(0,2,3),(1,4,1)]),(0,[(0,2,3),(0,1,3),(3,5,2)]),(0,[(0,1,2),(0,2,3),(3,5,1)]),(0,[(2,0,1)]),(0,[(2,2,3)]),(1,[(0,1,3),(1,4,0)]),(0,[(0,1,2),(0,2,3),(1,5,1),(0,0,6)]),(0,[(0,1,2),(0,2,3),(1,5,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,19,21,22,23,25,26,27,29],[0,2,4,8,10,16,18,20,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s6_QM : List Nat := [1,4,16,256,1024,65536,262144,1048576,16777216,268435456,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 41 41 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,4,3,5,6,10,8,7,12,14,41,48,42,50],[43,46,47,49,44,45,55,77,9,51,52,63,65,72,75,80],[95,107,114,54,56,59,61,68,73,76,78,79,82,87,90,93],[101,53,57,58,60,64,66,74,81,86,89,91,92,94,97,98],[99,100,103,104,106,109,70,71,88,96,102,105,108,110,111,113],[153,19,23,62,67,69,83,116,119,121,143,144,150,31,84,85],[112,115,122,123,125,126,127,128,129,130,135,151,155,158,162,11],[13,15,21,24,26,28,29,30,34,35,36,120,124,131,133,134],[137,139,141,142,145,152,157,164,165,167,169,171,172,173,176,177],[180,181,188,189,190,191,192,16,17,18,20,22,25,27,32,33],[37,38,39,40,117,118,132,136,138,140,146,147,148,149,154,156],[159,160,161,163,166,168,170,174,175,178,179,182,183,184,185,186],[187,193,194,195,196]]
def s6_d_3 : List (List Nat) := [[JP,Jh,Kp,Jc],[JP,Jd,Kp,Jk],[J3,Qq,Jb,Jm],[VV,Qq,Jb,Jm],[Jh,Kp,Jk,Jm],[Jh,Kp,Jk,Je],[J7,Jy,Jk,Jm],[J7,Jy,Jk,Je],[K6,Qq,Jk,Jm],[JA,Jy,Jk,Jm],[Jd,Qq,Jk,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 11 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Jo,Jh,JV,Jy,Jb],[Jo,JV,Jy,Jb],[KX,Kb,Ja,Jd,Jb],[JP,J3,Ja,Jh,Jm],[JP,JR,Ja,Jd,Jm],[JP,Ja,Jh,J7,Jc],[JP,Ja,Jh,JA,Jc],[JP,Ja,Qp,Jd,Jm],[JP,Ja,J7,Jd,Jk],[JP,Ja,Jd,Q6,Jm],[JP,Jd,Kp,Jb,Jc],[JZ,Ja,Jh,Jk,Jm],[Vk,J3,Ja,Jb,Jm],[J0,JA,Jy,Jc,Je],[Kb,Ja,J7,Jd,Jb],[QR,JV,Jy,Jb,Je],[QR,Jd,Jy,Jk,Je],[QR,Jd,Jy,Jb,Jm],[VQ,JA,Jy,Jb,Jc],[Vo,Ja,Jd,Jk,Jm],[J3,Ja,Jh,Jm,Qc],[J3,Ja,Xh,Jb,Jm],[J3,Ja,K6,Jb,Jm],[J3,Ja,Vu,Jb,Jm],[J3,Jh,Jy,Jb,Jm],[J3,Jy,Jb,Jm],[VV,Ja,K6,Jb,Jm],[V1,Ja,Jd,Jb,Jm],[JR,Ja,Jd,Jm,Qc],[JR,JV,Jy,Jb,Je],[JR,Jd,Jy,Jk,Je],[JR,Jd,Jy,Jb,Jm],[V2,Ja,Jd,Jb,Jm],[JB,JA,Jy,Jb,Jc],[Ja,Xd,Jd,Jb,Jm],[Ja,Jh,J7,Jk,Jm],[Ja,Jh,J7,Jk,Je],[Ja,Jh,JA,Jk,Jm],[Ja,Jh,Jb,XD,Jm],[Ja,Qp,Jd,Jm,Qc],[Ja,Vr,Jd,Jk,Jm],[Ja,K6,Jd,Jk,Jm],[Ja,K6,Jk,Jm],[Ja,Jd,0xccf0c0f0ccf0c0f0,Jb,Jm],[Ja,Jd,0xf0ccfcccf0ccfccc,Jb,Jm],[Ja,Jd,Jb,XC,Jm],[Jh,JV,Jy,Jk,Je],[Jh,QY,Jy,Jb,Je],[Jh,Jd,Jy,Jk,Jm],[Jh,Kp,Jb,Jm,Jc],[Jh,Kp,Jb,Jc,Je],[J7,Jy,Jb,Jm,Jc],[J7,Jy,Jb,Jc,Je],[JV,Jy,Jk,Jb,Je],[JV,Jy,Jk,Je],[QY,Jy,Jb,Je],[K6,Qq,Jb,Jm,Jc],[JA,Jy,Jk,Jc,Je],[JA,Jy,Ji,Jb,Jc],[JA,Jy,Jb,Jm,Jc],[Jd,Xp,Jb,Jm,Jc],[Jd,Xp,Jb,Jc,Je],[Jd,QC,Jk,Jb,Jm],[Jd,QD,Jb,Jm,Jc],[Jd,Jy,Jk,Jb,Jm],[Jd,Jy,Jk,Jm],[Jd,Jy,Jk,Jm,Je],[Jd,Kp,J4,Jb,Jc],[Jd,Kp,Jk,Jb,Jm],[Jd,Kp,Jk,Jb,Je],[Jd,Kp,Ji,Jb,Jc],[Jd,Qq,Jb,Jm,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 11) (nx := s6_x_3) (decHints s6_P 46 [0xb9b5b3b1b3b1b1fb,0xbeb4b126b2b12ab7,0xb6bab1b10b3276f8,0xb14b2b8b9b02b2b7,0x5b6b3bab4b2b07b4,235]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 72 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jo,Ja,Jh,JV,Jb],[Jo,Jh,Jd,Jy,Jb,Jc],[Jo,Jd,Jy,Jb,Jc],[KX,J3,Ja,Jb,Jm],[KX,Ja,Jd,J4,Jb,Jc],[KX,Ja,Jd,Jk,Jb,Jm],[KX,Ja,Jd,Jk,Jb,Je],[KX,Ja,Jd,Ji,Jb,Jc],[JP,Jr,Ja,Jd,Jm,Jc],[JP,Jr,Ja,Jd,Jc,Je],[JP,J3,Ja,Jd,Jb,Jm],[JP,Ja,Jh,Jd,Jm,Jc],[JP,Ja,Jh,Jd,Jc,Je],[JP,Ja,J7,Jd,Jb,Jc],[JP,Ja,JA,Jd,Jb,Jc],[JP,Ja,Jd,Jk,Jb,Jm],[JP,Ja,Jd,Jk,Jm],[Jr,Ja,Jd,Jk,Jm],[Jr,Ja,Jd,Jk,Jm,Je],[JU,Ja,Jd,Jb,Jm,Jc],[0x0ccc00000ccc0000,Ja,Jd,Jb,Jc,Je],[0x0ccc00cc0ccc00cc,Ja,Jd,Jb,Jc,Je],[JZ,Ja,KH,Jb,Jc,Je],[JZ,Ja,Jh,Jk,Jc,Je],[JZ,Ja,Jh,Jb,Jc,Je],[JZ,Ja,JV,Jk,Jb,Je],[JZ,Ja,JA,Jb,Jc,Je],[JZ,Ja,Jd,Jk,Jb,Jm],[Vk,Ja,Jd,Jb,Jm,Jc],[Vk,Ja,Jd,Jb,Jc,Je],[0x0cff00000cff0000,Ja,Jd,Jb,Jc,Je],[Vl,J3,Ja,Jd,Jb,Jm],[J0,Ja,Jh,JA,Jc,Je],[J0,Jh,Jd,Jy,Jc,Je],[J0,Jd,Jy,Jc,Je],[Kb,Ja,JV,Jd,Jb,Je],[Kb,Ja,JA,Jd,Jb,Jc],[Kb,Ja,Jd,J4,Jb,Jm],[Kb,Ja,Jd,Jb,Jm],[J6,Ja,Jd,J4,Jb,Jc],[J6,Ja,Jd,Jk,Jb,Jm],[J6,Ja,Jd,Ji,Jb,Jc],[QR,Jd,Jy,Jb,Jc,Je],[VQ,Jd,Jy,Jb,Jc,Je],[Vo,Ja,Jd,Jb,Jm,Jc],[Vo,Ja,Jd,Jb,Jc,Je],[J3,Ja,Jh,Jb,Jm],[J3,Ja,Jd,J4,Jb,Jm],[J3,Ja,Jd,Jb,Jm,Qc],[J3,Jh,Jy,Jb,Jc,Je],[J3,Jy,Jb,Jc,Je],[Jn,Jh,Jy,Jb,Jc,Je],[Jn,Jy,Jb,Jc,Je],[V0,Ja,Jd,Jb,Jm,Jc],[V0,Ja,Jd,Jb,Jc,Je],[V1,Ja,Jd,Jb,Jc,Je],[JR,Ja,KH,Jd,Jb,Je],[JR,Ja,Jh,JV,Jb,Je],[JR,Ja,Jh,Jd,Jk,Je],[JR,Ja,Jh,Jd,Jb,Jm],[JR,Ja,Jd,Jk,Jb,Je],[JR,Ja,Jd,Jb,Jm],[JR,Ja,Jd,Jb,Jm,Je],[JR,Jd,Jy,Jb,Jc,Je],[V2,Ja,Jd,Jb,Jc,Je],[0x3f3300003f330000,Ja,Jd,Jb,Jc,Je],[JB,Ja,Kd,Jd,Jb,Jc],[JB,Ja,Jh,JA,Jb,Jc],[JB,Ja,Jd,Ji,Jb,Jc],[JB,Ja,Jd,Jb,Jm,Jc],[JB,Jd,Jy,Jb,Jc,Je],[0x3fff00003fff0000,Ja,Jd,Jb,Jc,Je],[Ja,Xc,Jd,Jb,Jm,Jc],[Ja,Xc,Jd,Jb,Jc,Je],[Ja,KH,Jd,Jk,Jb,Jm],[Ja,0xc000cc00c000cc00,Jd,Jb,Jc,Je],[Ja,0xc000ccccc000cccc,Jd,Jb,Jc,Je],[Ja,Xd,Jd,Jb,Jc,Je],[Ja,Kd,Jd,Jb,Jm,Jc],[Ja,Jh,J7,Jb,Jm,Jc],[Ja,Jh,J7,Jb,Jc,Je],[Ja,Jh,JV,Jk,Jb,Je],[Ja,Jh,JV,Jk,Je],[Ja,Jh,QY,Jb,Je],[Ja,Jh,JA,Jk,Jc,Je],[Ja,Jh,JA,Ji,Jb,Jc],[Ja,Jh,JA,Jb,Jm,Jc],[Ja,Jh,Jd,Jk,Jb,Jm],[Ja,Jh,Jd,Jk,Jm],[Ja,Jh,Jd,Jk,Jm,Je],[Ja,Jh,Jd,Jm,Jc,Qc],[Ja,Jh,Jb,XD,Jc,Je],[Ja,Ks,JV,Jb,Jc,Je],[Ja,Ks,Jd,Jb,Jm,Jc],[Ja,0xc0cc0000c0cc0000,Jd,Jb,Jc,Je],[Ja,0xc0cc00ccc0cc00cc,Jd,Jb,Jc,Je],[Ja,Xg,JA,Jb,Jc,Je],[Ja,Xh,Jd,Jb,Jm,Jc],[Ja,Qp,Jd,Jb,Jm],[Ja,0xc0ff0000c0ff0000,Jd,Jb,Jc,Je],[Ja,J7,Jd,J4,Jb,Jc],[Ja,J7,Jd,Jk,Jb,Jm],[Ja,J7,Jd,Jk,Jb,Je],[Ja,J7,Jd,Ji,Jb,Jc],[Ja,JV,Jd,KS,Jb,Je],[Ja,Vr,Jd,Jb,Jm,Jc],[Ja,Vr,Jd,Jb,Jc,Je],[Ja,K6,Jd,Jb,Jm,Jc],[Ja,K6,Jb,Jm,Jc],[Ja,JA,Jd,J4,Jb,Jc],[Ja,JA,Jd,Jk,Jb,Jm],[Ja,JA,Jd,Jb,Q5,Jc],[Ja,Jd,J4,Jk,Jb,Jm],[Ja,Jd,J4,KS,Jb,Jc],[Ja,Jd,Jk,Ji,Jb,Jm],[Ja,Jd,Jk,Jb,Jm,Vy],[Ja,Jd,Jk,Jm,Qc],[Ja,Jd,KS,Jb,Jm],[Ja,Jd,Vu,Jb,Jm,Jc],[Ja,Jd,Vu,Jb,Jc,Je],[Ja,Jd,Jb,XB,Jm,Jc],[Ja,Jd,Jb,XB,Jc,Je],[Ja,Jd,Jb,XC,Jc,Je],[Ja,Jd,Jb,Q6,Jm],[Ja,Jd,Jb,Q6,Jm,Je],[Ja,Jd,Jb,0xf3330000f3330000,Jc,Je],[Ja,Jd,Jb,JY,Jm,Jc],[KH,Jd,QC,Jb,Jc,Je],[KH,Jd,Jy,Jb,Jc,Je],[Kd,Jd,QD,Jb,Jc,Je],[Kd,Jd,Jy,Jb,Jc,Je],[Jh,JV,Jy,Jb,Jc,Je],[Jh,JA,Jy,Jb,Jc,Je],[Jh,Jd,QC,Jb,Jc,Je],[Jh,Jd,QD,Jb,Jc,Je],[Jh,Jd,Jy,Jk,Jc,Je],[Jh,Jd,Jy,Jb,Jm,Jc],[J7,Jd,Kp,Jb,Jm,Jc],[J7,Jd,Kp,Jb,Jc,Je],[JV,Jy,Jb,Jc,Je],[JA,Jy,Jb,Jc,Je],[Jd,Xo,Jy,Jb,Jc,Je],[Jd,QC,Jk,Jb,Jc,Je],[Jd,QC,Jb,Jc,Je],[Jd,0xeaea0000eaea0000,Jy,Jb,Jc,Je],[Jd,QD,Ji,Jb,Jc,Je],[Jd,QD,Jb,Jc,Je],[Jd,Jy,Jk,Jb,Jc,Je],[Jd,Jy,Jk,Jc,Je],[Jd,Jy,Ji,Jb,Jc,Je],[Jd,Jy,Jb,Jm,Jc],[Jd,Jy,Jb,Jm,Jc,Je],[Jd,Kp,Jb,Jm,Jc],[Jd,Kp,Jb,Jm,Jc,Je],[Jd,Kp,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 72) (nx := s6_x_4) (decHints s6_P 346 [0x33b011b03b1b141f,0x10342f5b6ad3071f,0x9b6bab19b2b34b5b,0x3e3f27b8b36beb7b,0x03020238be3f20dd,0xdedfb030fb2ed052,0xbb8c00b8c181fcc6,0xbbbd3f1d3f322fbb,0x0d9d0ac18d7d9c35,0x6d060ed9bbc3bd1c,0xbd1011c0cbc32f4c,0xfcc3c01e0f0d0f0b,0xaba1f012c0c0f2b0,0x3ccddc2cc0fb0f03,0x0f3c70ff0fdc5dcd,0x4dec6b133d10fdc8,0x5c2d0220f1cb200f,0xf10e0fd0f1cb0202,0x7b1060f50ffccb40,0x30290ffd02001ffc,0xf10fccb36c1ecfb0,0x1fcc1cc0100dbca1,0xbb22f211f2b4c038,0x21f8bec19d210a0f,0xfdd310bb231f1cb2,0x336f30f1d0c31052,0x32523fc1b1f3291f,0x016f3a3b1f21d86f,0x54b2120ed5236ad3,0x0cd11b2db0f01050,0x6f1fd1c2cfd2dc0f,0xd3b15c20f9c04d16,0x0f60f50f8c40fac4,0xc001f0b20f180f07,0x0f90f6c00b7d40f5,0xd190f01f8dbd10f5,0xb11f103d16c060f4,0x31f021f00f10a0fe,1]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 155 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[Jo,Jr,Ja,Jd,Jb,Jc],[Jo,Ja,Jh,Jd,Jb,Jc],[Jo,Ja,JV,Jd,Jb],[KX,Ja,Jd,Jb,Jm,Jc],[KX,Ja,Jd,Jb,Jc,Je],[JP,Ja,Jd,Jb,Jm,Jc],[JP,Ja,Jd,Jb,Jc,Je],[Jr,Ja,Jd,Jk,Jc,Je],[Jr,Ja,Jd,Jb,Jm,Jc],[Jr,Ja,Jd,Jb,Jm,Jc,Je],[JU,Ja,Jd,Jb,Jc,Je],[JZ,Ja,Jd,Jk,Jb,Jc,Je],[JZ,Ja,Jd,Jb,Jc,Je],[Vl,Ja,Jd,Jb,Jm,Jc],[Vl,Ja,Jd,Jb,Jm,Jc,Je],[J0,Ja,Jh,Jd,Jc,Je],[J0,Ja,JA,Jd,Jb,Jc,Je],[Kb,Ja,Jd,Jb,Jc,Je],[JI,Ja,JV,Jd,Jb,Jc,Je],[JI,Ja,Jd,Jb,Jm,Jc],[J6,Ja,Jd,Jk,Jb,Jc,Je],[J6,Ja,Jd,Jb,Jc,Je],[J3,Ja,Jh,Jb,Jc,Je],[J3,Ja,Jd,Jb,Jm],[Jn,Ja,Jh,Jb,Jc,Je],[JR,Ja,Jh,Jd,Jb,Jc,Je],[JR,Ja,Jd,Jb,Jc,Je],[JB,Ja,Jh,Jd,Jb,Jc,Je],[JB,Ja,Jd,Jb,Jc,Je],[Ja,KH,Jh,Jd,Jb,Jc,Je],[Ja,KH,Jd,Jk,Jb,Jc,Je],[Ja,KH,Jd,Jb,Jc,Je],[Ja,Kd,Jh,Jd,Jb,Jc,Je],[Ja,Kd,Jd,Ji,Jb,Jc,Je],[Ja,Kd,Jd,Jb,Jc,Je],[Ja,Jh,JV,Jb,Jc,Je],[Ja,Jh,JA,Jb,Jc,Je],[Ja,Jh,Jd,Jk,Jb,Jc,Je],[Ja,Jh,Jd,Jk,Jc,Je],[Ja,Jh,Jd,Ji,Jb,Jc,Je],[Ja,Jh,Jd,Jb,Jm,Jc],[Ja,Jh,Jd,Jb,Jm,Jc,Je],[Ja,Ks,Jd,Jb,Jc,Je],[Ja,Jw,Jd,Jb,Jc,Je],[Ja,Jw,Jd,Jc,Je],[Ja,Xg,Jd,Jb,Jc,Je],[Ja,Qp,Jd,Jb,Jc,Je],[Ja,J7,Jd,Jb,Jm,Jc],[Ja,J7,Jd,Jb,Jm,Jc,Je],[Ja,J7,Jd,Jb,Jc,Je],[Ja,JV,Jd,Jk,Jb,Je],[Ja,JV,Jd,Ji,Jb,Jc,Je],[Ja,QY,Jd,Jb,Je],[Ja,JA,Jd,Jk,Jb,Jc,Je],[Ja,JA,Jd,Ji,Jb,Jc],[Ja,JA,Jd,Jb,Jm,Jc],[Ja,Jd,J4,Jk,Jb,Jc,Je],[Ja,Jd,J4,Ji,Jb,Jc,Je],[Ja,Jd,J4,Jb,Jm,Jc],[Ja,Jd,J4,Jb,Jm,Jc,Je],[Ja,Jd,J4,Jb,Jc,Je],[Ja,Jd,Jk,Ji,Jb,Jc,Je],[Ja,Jd,Jk,Jb,Jm],[Ja,Jd,Jk,Jb,Jm,Je],[Ja,Jd,KS,Jb,Jc,Je],[Ja,Jd,Ji,Jb,Jm,Jc],[Ja,Jd,Jb,Q5,Jc,Je],[Ja,Jd,Jb,Q6,Jc,Je],[Ja,Jd,Jb,JY,Jc,Je],[Ja,Jd,Jb,0xfc00fc00fc00fc00,Je],[Ja,Jd,Jb,J5,Jc],[Ja,Jd,Jb,Jm,Jc,Qc],[Ja,Jd,Ki,Jc,Je],[Jh,Jd,Jy,Jb,Jc,Je],[Jd,Jy,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 155) (nx := s6_x_5) (decHints s6_P 775 [0x55b3b0105050198f,0x57f23031b011b050,0x0316b3ab9b030931,0x1f12b37b10167f23,0x61f9031373f6f036,0xf7d9c32eb38c8bfb,0x6d61f037307f0361,0xac0502040323bb4b,0x2c4f02077f32028d,0x2d4f33f358d08b20,0x7f05151ac4b4e4f1,0xccbdad0c0209d518,0x3f91f1c097f1bc0c,0xb3f23fa272d6f02b,0x04120537652322ca,0xff2f12dc023ccd01,0x5c6f0593fdca4f54,0x0d575cb7ec93f756,0x1283f194f34fc1f0,0x183f23fa2a72a44f,0xf0bc73fdd4c65232,0xf0a61d73f4c62696,0x2d101000f3d102b6,0xebfdd0f9b2d0964f,0x34d10f114f04052c,0x0f40f30f80f02010,0x5d0e6f15c30f60f5,0x11f6c31f15f0f70f,0xf21fa0f16ca6f05c,0x5d18f30f1c0f4fc7,0x30f0c28fa7f62f0c,0x15105fd7f052f17c,0x58fb7f15a0f48f6c,0xf0d1f16c01f07c15,0xfe1f0240f0255f15,0x65f25f1b10182f72,0xdc92fe1f1211f102,0xf41c5d075fb2fa2f,0x0f0485f35f0c2f72,0xfe2f01492f82fad5,0xf01a2f5a0f195fd2,0xf020f341f02a5f45,0xb24f2d04f02f0f60,0x5c37cb5f1d2fc2ff,0xb2f1e1f21fd1f70f,0xe0f0c1f41e2f6d40,0x0101044f14134f21,0x454f090f5f2f0201,0x68fe7f064f101010,0xf13004f142f241f3,0x078f184f8c74f071,0x01ed27c388ff7f13,0x202010102ff1fe1f,0x57c182f72fbdf1f0,0x7c114f01ec0102f0,0xf71f92f91f0f1fbc,0xf1502f121203f112,0x12d1fcb12f122fa2,0x03fbb12f013b2f10,0x3f251d351f4c6531,0x0f7ab74fa1f041f5,0x6751f2320d7fc23d,0x12fb0f07c53f63a5,0xf13f1d5372a4c536,0xd2d2fc2fcc062f43,0x26947f51f6b84f08,0x2f143f7d9cb4f51f,0xf260603f7bf1face,0x82613f43432dd651,0xf4a94f81f0c1f06f,0x1d1fe5f23f6a4637,0x320d757272b02f9d,0x4f05f2f26f1713f2,0x0c0f33f50407275a,0xf5033f2141c4fd4f,0x24f46f01404140e4,0x23202027f17ffd32,0x00b04140393ab4f3,0xbdb31f105f80ff4f,0x10f25f3d15f00b00,0xbdb3b45fcd35f1db,0x65f100f55f00bdb0,0xf138fb1f08f0db4d,0x95f3c0b085f75f32,0x00005b1a5fb5f0b1]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 75 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[Jo,Ja,Jd,Jb,Jc],[Jr,Ja,Jd,Jb,Jc,Je],[J0,Ja,Jd,Jb,Jc,Je],[JI,Ja,Jd,Jb,Jc,Je],[JE,Ja,Jd,Jb,Jc,Je],[J3,Ja,Jd,Jb,Jc,Je],[Jn,Ja,Jd,Jb,Jc,Je],[Ja,Jh,Jd,Jb,Jc,Je],[Ja,JV,Jd,Jb,Jc,Je],[Ja,JA,Jd,Jb,Jc,Je],[Ja,Jd,Jk,Jb,Jc,Je],[Ja,Jd,Ji,Jb,Jc,Je],[Ja,Jd,Jb,J2,Jc,Je],[Ja,Jd,Jb,Jm,Jc],[Ja,Jd,Jb,Jm,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 75) (nx := s6_x_6) (decHints s6_P 284 [0x5b81b13b56f89c1f,0x0f4611f484db4f3f,0x4b512b410404f3fa,0x148ed414a3f01b8b,0x04057d89c4a3f6c4,0x01f40b1f404c3f84,0xdb09d941aac4c3f9,0x00c12d0401010410,0x42f32f141f4ad101,0x7cdb01011c094d08,0xc91fbd2cb0f0462f,0x10cec04a1fcc13cd,0x414c9c400dfc1ccb,0x013d042c03b1dd1d,0x85b10ac110f00fec,0xf171fcb103d143c1,0x0fc5fe0f5c17d020,0x02b40dfc6dfb02cc,0x65d30f40620f800f,0x80f846f0f4881fbc,0xc1eb513ccdd5f70f,0x5d40f95c1710f144,0x90f94147f0f48d57,0xf0931f1821f04040,0xfad89bd0f8b0dd63,0x63f970f8c6b52f50,0xf181ab33dfd4b01d,0xbb7b3435d60f09e0,0x000909d90f980f84]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_x_7 := toC16 s6_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_7 : 15 = s6_d_7.length := rfl
def s6_d_8 : List (List Nat) := [[Ja,Jd,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_8 : LevelN true s6_T 8 s6_d_8 := levelStep_fast (nl := 15) (nx := s6_x_7) (decHints s6_P 22 [0x88bab3b6d2bf5f9c,0xb9fb5b8eb7b94b6b,2176371641]) s6_cfg s6_l_7 s6_n_7 rfl (by decide +kernel)
def s6_x_8 := toC16 s6_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_8 : 1 = s6_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 9 := lowSearch s6_B s6_l_8 (by decide +kernel)

def s7_T : Nat := 0x0ae00ae00ae00ae0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (8738,3,[2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (34952,3,[2,3],false) := mkSlice (w := 3) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(8738,3,[2,3],false),(34952,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [32,64,128,512,2048]
def s7_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s7_d_3 : List (List Nat) := [[JK,J0,Ja,Jd],[J9,Jd,Jb,Jc],[0xaaa0aaa0aaa0aaa0,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[JK,Ja,Jd,Jb,Jc],[J0,Ja,Jd,Jb,Jc],[Ja,Jd,Jk,Jb,Jc],[Ja,Jd,Jb,Jc,QG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 11 [0x0000014013202105]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 8 [844366086]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0xeac8eac8eac8eac8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x08f8fa8808f8fa88
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (858993459,6,[2,0,3,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (65535,4,[0,3,2,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (2863267840,3,[1,2,3],false) := mkSlice (w := 17) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (269488144,3,[3,4],false) := mkSlice (w := 4) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (538976288,3,[3,4],false) := mkSlice (w := 5) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_9 : SliceProp true s9_R s9_T (1077952576,3,[3,4],false) := mkSlice (w := 6) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(858993459,6,[2,0,3,4],false),(2863311530,6,[1,2,3,4],false),(3435973836,6,[0,2,3,4],false),(65535,4,[0,3,2,1],false),(2863267840,3,[1,2,3],false),(3422604288,3,[0,2,4],false),(3435921408,3,[0,2,3],false),(269488144,3,[3,4],false),(538976288,3,[3,4],false),(1077952576,3,[3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,s9_s_4,s9_s_5,s9_s_6,s9_s_7,s9_s_8,s9_s_9,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(4,[]),(5,[]),(8,[]),(3,[]),(1,[(0,2,3)]),(6,[]),(0,[(1,2,3),(0,4,0)]),(1,[(3,2,3)]),(1,[]),(0,[(0,2,3)]),(0,[]),(2,[(0,2,3)]),(2,[]),(0,[(3,2,3)]),(0,[(2,2,3)]),(7,[]),(0,[(1,2,3)]),(0,[(0,2,3),(3,4,0)]),(1,[(0,1,3),(0,2,3)]),(1,[(0,1,3)]),(1,[(0,1,3),(1,4,0)]),(0,[(2,2,3),(3,2,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,4,5,6,8,10,16,17,18,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728]
def s9_QM : List Nat := [1,2,4,16,32,64,256,1024,65536,131072,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 23 23 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4,6,41,5,7,8,33,16,82,12,36,10],[23,28,24,37,11,13,14,15,26,31,34,42,77,25,29,30],[32,39,115,241,9,17,35,64,66,75,78,81,100,105,27,38],[40,43,45,46,48,50,63,73,76,84,89,97,103,52,53,54],[55,57,60,65,67,68,69,71,83,88,91,92,102,116,172,44],[47,49,51,56,58,61,62,70,72,74,79,80,86,87,90,94],[98,104,106,111,114,117,122,231,248,258,261,264,276,59,85,93],[95,96,99,101,107,108,112,113,118,119,120,131,132,139,166,171],[179,193,236,251,20,109,110,123,124,125,129,133,140,141,142,145],[146,147,155,163,165,167,168,169,170,175,176,178,191,194,195,197],[205,18,19,121,126,127,128,130,134,135,136,137,143,144,148,149],[150,151,153,154,156,157,158,159,160,161,162,164,173,174,177,180],[181,182,184,185,186,187,188,189,196,198,203,204,206,207,209,213],[227,230,234,235,237,238,242,246,247,249,250,255,21,138,152,183],[190,192,199,200,201,202,208,210,211,212,214,215,216,217,218,219],[220,221,222,225,226,228,229,232,233,239,240,244,245,253,254,256],[259,260,262,263,265,266,267,270,271,272,273]]
def s9_d_2 : List (List Nat) := [[Jo,Jk,XI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_2 : 1 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[Jo,KP,Jk,Ji],[Jo,Ja,Jk,Qu],[Jo,Jd,Ji,XJ],[Jo,Jk,KK,JQ],[Jo,Jb,XI,Jc],[KN,Jx,Jj,Jb],[Kk,Q8,Jc,Je],[Kl,XA,Jc,Je],[Kl,Q8,Jc,Je],[0x0c0cffcc0c0cffcc,Ja,Jz,Jc],[VM,Ja,Jk,Ji],[Jx,Jj,Jz,Jm],[KP,Jk,Kx,Je],[KQ,Ja,Jk,Ji],[KQ,Jb,Qb,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 1) (nx := s9_x_2) (decHints s9_P 4 [95443835]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 15 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[Jo,JK,KP,Jb,Je],[Jo,JN,J9,Jd,Jb],[Jo,JN,Jx,Jj,Jb],[Jo,Kl,Jd,Jz,Jc],[Jo,KF,Jd,Jk,Ji],[Jo,J9,J6,Jd,Jb],[Jo,J9,Jd,Jk,Ji],[Jo,Qd,Ja,Jz,Jc],[Jo,JU,Ja,Jk,Ji],[Jo,JZ,J6,Ja,Jb],[Jo,JZ,Ja,Jk,Ji],[Jo,JT,Ja,Jk,Ji],[Jo,0x7777000077770000,KP,Jb,Jc],[Jo,Jx,Ja,Jk,Ji],[Jo,Jx,Jb,Qb,Je],[Jo,KP,Jk,Jb,Je],[Jo,KP,Ji,Jb,Jc],[Jo,Ja,K7,Jk,Ji],[Jo,Ja,Jd,Jk,Ji],[Jo,Ja,Jd,Jk,Jz],[Jo,Ja,Jd,Jk,Qs],[Jo,Ja,Qh,Jk,Ji],[Jo,Ja,Jk,Ji,KC],[Jo,Ja,Jk,Ji,JQ],[Jo,Ja,Jb,Qu,Jc],[Jo,Jd,Jk,Ji,KB],[Jo,Jd,Jk,Ji,KK],[Jo,Jb,KK,JQ,Jc],[JK,KQ,Ja,Jb,Je],[JP,Kk,Jx,Jc,Je],[JP,J9,Jd,Jc,Je],[JN,Jx,Qr,Jc,Je],[KN,Jx,Ja,Jb,Jc],[KN,Jj,Ja,Jd,Jb],[KN,Ja,K7,Jb,Jc],[0x0202022202020222,Kl,Jz,Jc,Je],[0x0808088808080888,Kl,Jz,Jc,Je],[Kk,Jx,Jz,Jc,Je],[Kk,KQ,Jb,Jc,Je],[Kl,Qd,Jz,Jc,Je],[Kl,JT,Jz,Jc,Je],[Kl,Jx,Jz,Jc,Je],[Kl,Jd,Jz,Jm,Jc],[Kl,Jd,Jz,Jc,Je],[Kl,Jz,QE,Jc,Je],[KF,Jd,Jz,Jc,Je],[J9,Jd,Jz,Jc,Je],[0x0aaafaaa0aaafaaa,Jd,Jb,Jc,Je],[VI,Jx,Jb,Jc,Je],[Qd,Ja,Jz,Jm,Jc],[Qd,Jz,Qv,Jc,Je],[0x0cccfccc0cccfccc,Ja,Jb,Jc,Je],[VM,Ja,Jk,Jb,Je],[J0,Ja,Jd,Jz,Jm],[VO,Ja,Jd,Jk,Je],[J6,Jd,Ji,KB,Jc],[QQ,Ja,Jd,Jz,Je],[0x0ffff0000ffff000,Ja,Jd,Jb,Jc],[Jx,Jj,Jz,Jc,Je],[Jx,Jj,Jb,Jm,JD],[Jx,Ja,Jz,Jm,Jc],[Jx,Ja,Jb,Jm,KM],[Jx,Ja,Jb,KU,JD],[Jx,Jb,Qb,Je,JD],[Jx,Jb,XH,Jc,Je],[Jx,Jb,Jm,Jc,Vc],[Jx,Jb,Jm,Jc,Vd],[Jx,Jb,XL,Jc,Je],[Jx,Jb,Jc,XN,Je],[Jx,Qr,Jm,Jc,Je],[KP,KQ,Jb,Jc,Je],[KP,Kx,Jb,Jc,Je],[KQ,Jj,Jb,Jc,Je],[KQ,Ja,Jk,Jb,Je],[KQ,Ja,Ji,Jb,Jc],[0x88f8888888f88888,Ja,Jb,Jc,Je],[0xa2a2a222a2a2a222,Ja,Jz,Jc,Je],[0xa8a8a888a8a8a888,Ja,Jz,Jc,Je],[Jj,Ja,Jd,Jz,Jm],[Ja,Jd,Jk,Ji,Qs],[Ja,Jd,Jk,Qs,Je],[Ja,Jd,KS,Jz,Je],[Ja,Qh,Jk,Kx,Je],[Ja,Jk,Qu,Jc,Je],[Ja,Ji,Vx,Jc,Je],[Ja,Jz,XA,Jc,Je],[Ja,Jz,Q8,Jc,Je],[Ja,Jb,0xf8888888f8888888,Jc,Je],[Ja,Jb,Qu,Jm,Jc],[Ja,Jb,Q8,Jc,Je],[Jd,Ji,XJ,Jc,Je],[Jd,Jz,Qv,Jm,Jc],[Jk,KK,JQ,Jc,Je],[Ji,KB,KC,Jc,Je],[Jz,Qv,QE,Jc,Je],[Jb,Qb,0xfd88fd88fd88fd88,Jc,Je],[Jb,Qv,QE,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 15) (nx := s9_x_3) (decHints s9_P 52 [0x8b7b3ba5c2c06b4d,0x7bdb5b05b3d15bbc,0x8b3ceb4c6b6bdbdb,0x1fb6bfbfba0eb4c1,0xbbc0fb3b13b01bc0,0x00000db2c3ceb4c7]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 97 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[Qk,JN,Jx,Jb,Jc,Je],[Qk,Jx,Jb,Jm,Jc,Je],[Qw,J9,Jd,Jb,Jc,Je],[Qw,JZ,Ja,Jb,Jc,Je],[Qw,J6,Ja,Jd,Jb,Jc],[JC,Jo,JK,Ja,Jd,Jb],[JC,Jo,Ja,Jd,Jk,Jb],[JC,J6,Ja,Jd,Jb,Jc],[JC,JT,Ja,Jb,Jm,Jc],[JC,Jx,Ja,Jb,Jm,Jc],[JC,Ja,Jd,Jb,Jm,Jc],[JC,Ja,Jd,Jb,Vz,Jc],[JC,Ja,Jd,Jb,Jc,KU],[Jo,JK,JT,Ja,Jb,Je],[Jo,JK,Jx,Ja,Jb,Je],[Jo,JK,Ja,K7,Jb,Je],[Jo,JK,Ja,Jd,Jk,Je],[Jo,JK,Ja,Jd,Ji,Jb],[Jo,JK,Ja,Jd,Jb,Je],[Jo,JK,Ja,Qh,Jb,Je],[Jo,JP,Ja,Jd,Jb,Je],[Jo,Vi,Ja,Jd,Jb,Je],[Jo,JN,Jx,Ja,Jb,Jc],[Jo,JN,Jj,Ja,Jd,Jb],[Jo,JN,Ja,K7,Jb,Jc],[Jo,JN,Ja,Jd,Jk,Jb],[Jo,KN,Ja,Jd,Jb,Jc],[Jo,Kk,Jx,Jb,Jc,Je],[Jo,KF,Jd,Ji,Jb,Jc],[Jo,KF,Jd,Jb,Jc,Je],[Jo,J9,Jd,Jk,Jb,Je],[Jo,J9,Jd,Jb,Jc,Je],[Jo,JU,Ja,Ji,Jb,Jc],[Jo,JZ,Ja,Jk,Jb,Je],[Jo,J0,Ja,Jd,Ji,Jc],[Jo,JI,Ja,Jd,Jk,Je],[Jo,J6,Ja,Jd,Jk,Jb],[Jo,J6,Ja,Jd,Jb,Jc],[Jo,JT,Ja,Jk,Jb,Je],[Jo,JT,Ja,Ji,Jb,Jc],[Jo,V6,Ja,Jd,Jb,Jc],[Jo,Jx,Jj,Jb,Jc,Je],[Jo,Jx,Ja,Jk,Jb,Je],[Jo,Jx,Ja,Ji,Jb,Jc],[Jo,KP,Jb,Jc,Je],[Jo,Ja,K7,Jk,Jb,Je],[Jo,Ja,K7,Ji,Jb,Jc],[Jo,Ja,Jd,Jk,Ji],[Jo,Ja,Jd,Jk,Ji,Jb],[Jo,Ja,Jd,Jk,Ji,Jc],[Jo,Ja,Jd,Jk,Ji,Je],[Jo,Ja,Jd,Jk,Kx,Je],[Jo,Ja,Jd,Jk,Jb,Je],[Jo,Ja,Jd,Jk,Jb,KW],[Jo,Ja,Jd,Jk,Jb,JD],[Jo,Ja,Jd,Jk,Xz,Je],[Jo,Ja,Jd,KR,Jb,Jc],[Jo,Ja,Jd,KR,Jb,Je],[Jo,Ja,Jd,KS,Jb,Je],[Jo,Ja,Jd,Ji,Jb,Jc],[Jo,Ja,Jd,Jz,Jb,Jc],[Jo,Ja,Jd,Jz,Jc],[Jo,Ja,Jd,Jb,Qs,Jc],[Jo,Ja,Jd,Jb,Q5,Jc],[Jo,Ja,Jd,Jb,Qb,Je],[Jo,Ja,Jd,Jb,XG,Jc],[Jo,Ja,Jd,Jb,Jc,QF],[Jo,Ja,Jd,Jb,XO,Je],[Jo,Ja,Jd,Jb,Vb,Je],[Jo,Ja,Qh,Jk,Jb,Je],[Jo,Ja,Qh,Ji,Jb,Jc],[Jo,Ja,Jk,Jb,KC,Je],[Jo,Ja,Ji,Jb,JQ,Jc],[Jo,Jd,Jk,Jb,KB,Je],[Jo,Jd,Ji,Jb,KK,Jc],[Vh,Ja,Jd,Jb,Jm,Jc],[VF,Jx,Jb,Jm,Jc,Je],[VG,Jx,Ja,Jb,Jc,Je],[JK,Vi,Ja,Jd,Jb,Je],[JK,J9,Jd,Jk,Jc,Je],[JK,JZ,Ja,Jk,Jc,Je],[JK,Kb,Ja,Jd,Jb,Je],[JK,Jx,Ja,Jk,Jc,Je],[JK,Jx,Ja,Jb,Je,JD],[JK,Ja,Jd,Jb,KT,Je],[JK,Jd,Jk,KB,Jc,Je],[JP,Kk,Ja,Jd,Jc,Je],[JP,J0,Ja,Jd,Jc,Je],[JP,JT,Ja,Jb,Jc,Je],[JP,Jx,Ja,Jb,Jc,Je],[JP,Qf,Ja,Jd,Jc,Je],[JP,Ja,Jd,Jk,Jc,Je],[JP,Ja,Jd,Jb,Jc,Je],[JP,Ja,Jd,Jb,Je,JD],[Vi,Ja,Jd,Jb,Jc,Je],[JN,Kk,Jx,Jb,Jc,Je],[JN,J9,Jd,Jb,Jc,Je],[JN,Jx,Jj,Jb,Jc,Je],[JN,Jx,V9,Jb,Jc,Je],[JN,Jx,Ja,Jb,Jm,Jc],[JN,Ja,Jd,Vv,Jc,Je],[JN,Ja,Jd,Qr,Jc,Je],[0x00fff0f000fff0f0,Ja,Jd,Jb,Jc,Je],[KN,Ja,Jd,Jb,Jm,Jc],[KN,Ja,Jd,Jb,Jc],[KN,Ja,Jd,Jb,Jc,Je],[KN,Ja,Jd,Jb,Je],[0x0a00ff000a00ff00,Ja,Jd,Jb,Jc,Je],[Kk,Jx,Jb,Jm,Jc,Je],[Kk,Jx,Jb,Jc,Je,JD],[Kk,Ja,Jd,Jz,Jc,Je],[Kl,Ja,Jd,Jz,Jc,Je],[Kl,Jd,Jz,Jb,Jc,Je],[Kl,Jd,Jz,Jc,Je],[Kl,Jd,Jz,Jc,Je,JD],[Kl,Jd,Jb,Jc,Je,JD],[KF,Kb,Jd,Jb,Jc,Je],[KF,Jd,Jk,Ji,Jc,Je],[KF,Jd,Jb,Jc,KM,Je],[KF,Jd,Jb,Jc,Je,JD],[0x0a0aff0a0a0aff0a,Ja,Jd,Jb,Jc,Je],[J9,J6,Jd,Jb,Jc,Je],[J9,Jd,J4,Jb,Jc,Je],[J9,Jd,Jk,Ji,Jc,Je],[J9,Jd,Jk,Jb,Je,JD],[J9,Jd,Jb,Jm,Jc,Je],[J9,Jd,Jb,Jc,Je,KW],[J9,Jd,Jb,Jc,Je,JD],[VI,Ja,Jd,Jb,Jc,Je],[Qd,Ja,Jz,Jb,Jc,Je],[Qd,Ja,Jz,Jc,Je],[Qd,Ja,Jz,Jc,Je,JD],[JU,Kb,Ja,Jb,Jc,Je],[JU,Ja,Jk,Ji,Jc,Je],[JU,Ja,Jb,Jc,KM,Je],[JZ,J6,Ja,Jb,Jc,Je],[JZ,Ja,J4,Jb,Jc,Je],[JZ,Ja,Jk,Ji,Jc,Je],[JZ,Ja,Jk,Jb,Je,JD],[JZ,Ja,Jb,Jc,Je,KW],[J0,Ja,Jd,Ji,Jm,Jc],[J0,Ja,Jd,Kx,Jc,Je],[J0,Ja,Jd,Jz,Jc,Je],[J0,Ja,Jd,Jb,Jm,JD],[J0,Ja,Jd,Jc,KU,Je],[Kb,JT,Ja,Jb,Jc,Je],[Kb,Jx,Ja,Jb,Jc,Je],[Kb,Ja,Jd,Jk,Ji,Je],[Kb,Ja,Jd,Jk,Jb,Je],[Kb,Ja,Jd,Jb,Jc,Je],[Kb,Ja,Jb,JQ,Jc,Je],[Kb,Jd,Jb,KK,Jc,Je],[JI,Ja,Jd,Jk,Je,JD],[JI,Ja,Jd,Jz,Jc,Je],[JI,Ja,Jd,KT,Jc,Je],[Ql,Ja,Jd,Jk,Je,JD],[Ql,Ja,Jd,Jz,Jc,Je],[Ql,Ja,Jd,Jm,Jc,Je],[Vn,Ja,Jd,Jc,Je],[VO,Ja,Jd,Jb,Jc,Je],[VP,Ja,Jd,Jk,Jc,Je],[VP,Ja,Jd,Jc,Je],[J6,JT,Ja,Jb,Jc,Je],[J6,Jx,Ja,Jb,Jc,Je],[J6,Ja,Jd,Jk,Ji,Jc],[J6,Ja,Jb,KC,Jc,Je],[J6,Jd,Jb,KB,Jc,Je],[QQ,Ja,Jd,Jk,Jb,Je],[QQ,Ja,Jd,Jb,Jc,Je],[QQ,Ja,Jd,Jb,Je,JD],[JT,Ja,J4,Jb,Jc,Je],[JT,Ja,Jk,Ji,Jc,Je],[JT,Ja,Jk,Jb,Je,JD],[JT,Ja,KR,Jb,Jc,Je],[JT,Ja,Ji,Jb,Jm,Jc],[JT,Ja,Kx,Jb,Jc,Je],[JT,Ja,Jz,Jb,Jc,Je],[JT,Ja,Jz,Jc,Je],[JT,Ja,Jb,KT,Jc,Je],[JT,Ja,Jb,Jc,KU,Je],[Jx,Jj,Jb,Jm,Jc,Je],[Jx,Jj,Jb,Jc,Je,JD],[Jx,Ja,J4,Jb,Jc,Je],[Jx,Ja,Jk,Ji,Jc,Je],[Jx,Ja,Jk,Jb,Je,JD],[Jx,Ja,KR,Jb,Jc,Je],[Jx,Ja,Ji,Jb,Jm,Jc],[Jx,Ja,Kx,Jb,Jc,Je],[Jx,Ja,Jz,Jb,Jc,Je],[Jx,Ja,Jz,Jc,Je],[Jx,Ja,Jb,Jm,Jc,JD],[Jx,Ja,Jb,KT,Jc,Je],[Jx,Ja,Jb,Jc,Va,Je],[Jx,Ja,Jb,Jc,KU,Je],[Jx,Ja,Jb,Jc,KM,Je],[Jx,Jb,Qb,Jc,Je],[Jx,Jb,XM,Jc,Je],[Jx,Jb,Jc,Je,Vc],[Jx,Jb,Jc,Je,Vd],[Jx,Qr,Jc,Je],[KQ,Ja,Jb,Jc,Je],[0xa0a0a000a0a0a000,Ja,Jd,Jz,Jc,Je],[Qf,Ja,Jd,Jz,Jc,Je],[Jj,Ja,Jd,Jz,Jc,Je],[Jj,Ja,Jd,Jb,Jm,JD],[Ja,K7,Kx,Jb,Jc,Je],[Ja,Jd,J4,Jb,Jc,KW],[Ja,Jd,Jk,Ji,Jm,Jc],[Ja,Jd,Jk,Ji,Jc,Je],[Ja,Jd,Jk,Ji,Jc,KW],[Ja,Jd,Jk,Ji,KM,Je],[Ja,Jd,Jk,Ji,Je,JD],[Ja,Jd,Jk,Kx,Jc,Je],[Ja,Jd,Jk,Jz,Jc,Je],[Ja,Jd,Jk,Jz,Je,JD],[Ja,Jd,Jk,Jb,KT,Je],[Ja,Jd,Jk,Jb,Va,Je],[Ja,Jd,Jk,Jb,KM,Je],[Ja,Jd,Jk,Jb,Je,JD],[Ja,Jd,Jk,Jc,KU,Je],[Ja,Jd,Jk,Jc,0xff0ff000ff0ff000,Je],[Ja,Jd,Jk,Jc,QF],[Ja,Jd,Jk,Jc,QF,Je],[Ja,Jd,Jk,Vb,Je],[Ja,Jd,KR,Jb,Jm,Jc],[Ja,Jd,KR,Jb,Jc,Je],[Ja,Jd,KR,Jb,Je,JD],[Ja,Jd,KS,Jb,Je,JD],[Ja,Jd,Ji,Jz,Jc,Je],[Ja,Jd,Ji,Jb,Qs,Jc],[Ja,Jd,Ji,Jb,Jc,VA],[Ja,Jd,Ji,Jb,Jc,KW],[Ja,Jd,Ji,KT,Jc,Je],[Ja,Jd,Ji,Vy,Jc,Je],[Ja,Jd,Ji,Jc,0xfff00f00fff00f00,Je],[Ja,Jd,Kx,Jb,Jc,Je],[Ja,Jd,Vv,Jm,Jc,Je],[Ja,Jd,Jz,Jb,Jm,Jc],[Ja,Jd,Jz,Jb,Jc,Je],[Ja,Jd,Jz,Jm,Jc],[Ja,Jd,Jz,Jm,Jc,Je],[Ja,Jd,Jz,Jc,Je],[Ja,Jd,Jb,Qs,Jc,Je],[Ja,Jd,Jb,0xf0fff000f0fff000,Jc,Je],[Ja,Jd,Jb,Qb,Je,JD],[Ja,Jd,Jb,XH,Jc,Je],[Ja,Jd,Jb,Jm,Vz,Jc],[Ja,Jd,Jb,Jm,Jc,Vc],[Ja,Jd,Jb,Jm,Jc,XR],[Ja,Jd,Jb,Jm,Jc,Vd],[Ja,Jd,Jb,Jm,Jc,KW],[Ja,Jd,Jb,Jm,KM],[Ja,Jd,Jb,XL,Jc,Je],[Ja,Jd,Jb,KT,Jc,Je],[Ja,Jd,Jb,Vz,Jc,Je],[Ja,Jd,Jb,Jc,XN,Je],[Ja,Jd,Jb,Jc,0xfff000f0fff000f0,Je],[Ja,Jd,Jb,KU,JD],[Ja,Jd,Qr,Jm,Jc,Je],[Ja,Qh,Kx,Jb,Jc,Je],[Ja,J4,Jb,KC,Jc,Je],[Ja,Jk,Ji,KC,Jc,Je],[Ja,Jk,Ji,JQ,Jc,Je],[Ja,Jk,Jb,Vx,Jc,Je],[Ja,Jk,Jb,KC,Je,JD],[Ja,Ji,Jb,Qu,Jc,Je],[Ja,Jz,Jb,QE,Jc,Je],[Ja,Jz,QE,Jc,Je],[Ja,Jb,Vx,Jc,Je],[Ja,Jb,Qu,Jc,Je],[Jd,J4,Jb,KB,Jc,Je],[Jd,Jk,Ji,KB,Jc,Je],[Jd,Jk,Ji,KK,Jc,Je],[Jd,Jk,Jb,KB,Je,JD],[Jd,Jz,Jb,Qv,Jc,Je],[Jd,Jz,Qv,Jc,Je],[Jd,Jb,KK,Jc,KM,Je],[Jk,Jb,KB,KC,Jc,Je],[Jb,KB,KC,Jc,Je],[Jb,KK,JQ,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 97) (nx := s9_x_4) (decHints s9_P 510 [0xc1f1901f140f7f3f,0x60271f602f0e1f30,0x0f2c81f2c50f245b,0xa1f160f2610df7b6,0x3c6b04303d4018b0,0x1c6a5c0eceb407b3,0xc153ffbfb05c6b26,0x3b151f00f3b063f2,0xdbc12b142f01043f,0x1f5d05d30126c5b4,0x3c9dfb3b11f6d5d4,0x020ceb8da7d3d61f,0x260c0c662d10f021,0x4c2db12120c60304,0xd2d03038b06d140c,0xdad7d041f6c141f4,0x032052f361fad9d8,0xf30f120f020f333f,0xf40f2c17b0c0f266,0x0fe0f3f0f181f250,0xc2870f70f22f12f2,0x0f191f23f0b01bdc,0x3fdcdb0db80fb1f9,0x6b0a0f4a0f3da0fc,0x0f30f3cb0f30f301,0x273f80b30c0fb0fb,0xb84c34cd1fb1fcd8,0x80a8366f0355c04e,0x162f210f610dddd2,0xf1ffcfc0301c3012,0xf8010320fb130103,0x0d91bfd032bd12a3,0x10172f93f0b4f1b3,0x01ed076f82f0103b,0x18a4f270f103b3f1,0x050fd0f1bd0f0dcc,0xf1d3f0ed133f0101,0xd032f1e0f0108b12,0x1043f40f501f031f,0xc00f71f63f53fa1f,0x83f1b83f0d76f82d,0x161c60616202f81f,0x3010c0f1f0c82b0f,0xf4082a0f162f3030,0xf2d0f301dd20b111,0xdc1ddd1f83f80f92,0x22f012f1410f8282,0x0f32f24edfde0f23,0x2d042f101f2433ff,0xc1af7d221fe1f031,0x3e3f01af03038d27,0xf03032821d90fa2f,0x351f82f72f030393,0x61f7c9dfc121fc1f,0x92fdc1cda2f0e3f3,0x00000ad47c21f304]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 280 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[1030792151280,Ja,Jd,Jb,Jc,Je],[Qk,JN,Ja,Jd,Jb,Jc,Je],[Qk,Jx,Jb,Jc,Je],[Qk,Ja,Jd,Jb,Jm,Jc,Je],[Qw,Ja,Jd,Jk,Jb,Jc,Je],[Qw,Ja,Jd,Jb,Jc,Je],[JC,Jo,Ja,Jd,Jb,Jc],[JC,JK,Ja,Jd,Jb,Jc,Je],[JC,JN,Ja,Jd,Jb,Jc,Je],[JC,JI,Ja,Jd,Jc,Je],[JC,JT,Ja,Jb,Jc,Je],[JC,Jx,Ja,Jb,Jc,Je],[JC,Ja,Jd,Jk,Jb,Jc,Je],[JC,Ja,Jd,Ji,Jb,Jc,Je],[JC,Ja,Jd,Ji,Jc,Je],[JC,Ja,Jd,Jb,Jm,Jc],[JC,Ja,Jd,Jb,Jm,Jc,Je],[JC,Ja,Jd,Jb,KT,Jc,Je],[JC,Ja,Jd,Jb,Jc,Va,Je],[JC,Ja,Jd,Jb,Jc,Je],[Jo,QO,Ja,Jd,Jb,Jc,Je],[Jo,JK,Ja,Jd,Jb,Jc,Je],[Jo,JK,Ja,Jd,Jb,Je],[Jo,JN,Ja,Jd,Jb,Jc],[Jo,JN,Ja,Jd,Jb,Jc,Je],[Jo,JN,Ja,Jd,Jb,Je],[Jo,Kk,Ja,Jd,Jb,Jc,Je],[Jo,J0,Ja,Jd,Jb,Jc,Je],[Jo,JI,Ja,Jd,Jb,Jc,Je],[Jo,JT,Ja,Jb,Jc,Je],[Jo,Jx,Ja,Jb,Jc,Je],[Jo,Qf,Ja,Jd,Jb,Jc,Je],[Jo,Jj,Ja,Jd,Jb,Jc,Je],[Jo,Ja,K7,Jb,Jc,Je],[Jo,Ja,Jd,Jk,Jb,Jc,Je],[Jo,Ja,Jd,Jk,Jb,Je],[Jo,Ja,Jd,Ji,Jb,Jc],[Jo,Ja,Jd,Ji,Jb,Jc,Je],[Jo,Ja,Jd,Kx,Jb,Jc,Je],[Jo,Ja,Jd,Jb,Xz,Jc,Je],[Jo,Ja,Jd,Jb,Jm,Jc,Je],[Jo,Ja,Jd,Jb,Jm,Je],[Jo,Ja,Jd,Jb,Jc,QG,Je],[Jo,Ja,Jd,Jb,Jc,Je],[Jo,Ja,Jd,Jb,Jc,JD],[Jo,Ja,Qh,Jb,Jc,Je],[Vh,Ja,Jd,Jb,Jc],[Vh,Ja,Jd,Jb,Jc,Je],[QO,Ja,Jd,Jb,Jm,Jc,Je],[VF,Ja,Jd,Jb,Jm,Jc,Je],[VG,Ja,Jd,Jb,Jc,Je],[JK,J0,Ja,Jd,Jc,Je],[JK,JT,Ja,Jb,Jc,Je],[JK,Jx,Ja,Jb,Jc,Je],[JK,Ja,Jd,Jk,Jb,Jc,Je],[JK,Ja,Jd,Jk,Jc,Je],[JK,Ja,Jd,Ji,Jb,Jc,Je],[JK,Ja,Jd,Jb,Jm,Jc,Je],[JK,Ja,Jd,Jb,Jc,KU,Je],[JK,Ja,Jd,Jb,Jc,Je],[JK,Ja,Jd,Jb,Jc,Je,VA],[JK,Ja,Jd,Jb,Je,JD],[JP,Ja,Jd,Jb,Jm,Jc,Je],[JP,Ja,Jd,Jb,Jc,Je],[JN,Kk,Ja,Jd,Jb,Jc,Je],[JN,J0,Ja,Jd,Jb,Jc,Je],[JN,JT,Ja,Jb,Jc,Je],[JN,Jx,Ja,Jb,Jc,Je],[JN,Qf,Ja,Jd,Jb,Jc,Je],[JN,Jj,Ja,Jd,Jb,Jc,Je],[JN,V9,Ja,Jd,Jb,Jc,Je],[JN,Ja,Jd,Jk,Jb,Jc,Je],[JN,Ja,Jd,KR,Jb,Jc,Je],[JN,Ja,Jd,Jb,0xf0fff0f0f0fff0f0,Jc,Je],[JN,Ja,Jd,Jb,Jm,Jc],[JN,Ja,Jd,Jb,Jc,Je],[JN,Ja,Jd,Jb,Jc,Je,Qj],[JN,Ja,Jd,Jb,Je,JD],[0x00ff00f000ff00f0,Ja,Jd,Jb,Jc,Je],[Kk,Jx,Jb,Jc,Je],[Kk,Ja,Jd,Jb,Jm,Jc,Je],[Kk,Ja,Jd,Jb,Jc,Je,JD],[KF,Jd,Ji,Jb,Jc,Je],[KF,Jd,Jb,Jc,Je],[J9,Jd,Jk,Jb,Jc,Je],[J9,Jd,Jb,Jc,Je],[JU,Ja,Ji,Jb,Jc,Je],[JZ,Ja,Jk,Jb,Jc,Je],[J0,Ja,Jd,Ji,Jc,Je],[J0,Ja,Jd,Jb,Jm,Jc,Je],[J0,Ja,Jd,Jb,Jc,Je,JD],[Kb,Ja,Jd,Ji,Jb,Jc,Je],[Kb,Ja,Jd,Jb,Jc,Je],[JI,Ja,Jd,Jk,Jc,Je],[JI,Ja,Jd,Jb,Jc,Je,JD],[Ql,Ja,Jd,Jb,Jc,Je,JD],[Ql,Ja,Jd,Jc,Je],[Ql,Ja,Jd,Jc,Je,JD],[J6,Ja,Jd,Jk,Jb,Jc,Je],[J6,Ja,Jd,Jb,Jc,Je],[JT,Ja,Jk,Jb,Jc,Je],[JT,Ja,Ji,Jb,Jc,Je],[JT,Ja,Jb,Jm,Jc,Je],[JT,Ja,Jb,Jc,Je,JD],[0x5500ff005500ff00,Ja,Jd,Jb,Jc,Je],[V6,Ja,Jd,Jb,Jc,Je],[Jx,Jj,Jb,Jc,Je],[Jx,Ja,Jk,Jb,Jc,Je],[Jx,Ja,Ji,Jb,Jc,Je],[Jx,Ja,Jb,Jm,Jc,Je],[Jx,Ja,Jb,Jc,Je,JD],[Qf,Ja,Jd,Jb,Jm,Jc,Je],[Qf,Ja,Jd,Jb,Jc,Je,JD],[Jj,Ja,Jd,Jb,Jm,Jc,Je],[Jj,Ja,Jd,Jb,Jc,Je,JD],[Ja,Jd,J4,Jk,Jb,Jc,Je],[Ja,Jd,J4,Jb,Jc,Je],[Ja,Jd,Jk,Ji,Jb,Jc,Je],[Ja,Jd,Jk,Ji,Jc,Je],[Ja,Jd,Jk,Jb,Jm,Jc,Je],[Ja,Jd,Jk,Jb,Jc,Je],[Ja,Jd,Jk,Jb,Jc,Je,KW],[Ja,Jd,Jk,Jb,Jc,Je,JD],[Ja,Jd,Jk,Jb,Je,JD],[Ja,Jd,Jk,Jc,QG,Je],[Ja,Jd,KR,Jb,Jc,Je],[Ja,Jd,KS,Jb,Jc,Je],[Ja,Jd,KS,Jb,Je],[Ja,Jd,Ji,Jb,Jm,Jc],[Ja,Jd,Ji,Jb,Jc,KM,Je],[Ja,Jd,Ji,Jb,Jc,Je],[Ja,Jd,Ji,Jb,Jc,Je,JD],[Ja,Jd,Ji,Jc,Je,Qj],[Ja,Jd,Kx,Jb,Jc,Je],[Ja,Jd,Vv,Jc,Je],[Ja,Jd,Jz,Jb,Jc,Je],[Ja,Jd,Jz,Jb,Jc,Je,JD],[Ja,Jd,Jz,Jc,Je],[Ja,Jd,Jz,Jc,Je,JD],[Ja,Jd,Jb,Q5,Jc,Je],[Ja,Jd,Jb,Qb,Jc,Je],[Ja,Jd,Jb,XG,Jc,Je],[Ja,Jd,Jb,Jm,Jc,Qc,Je],[Ja,Jd,Jb,Jm,Jc,QG,Je],[Ja,Jd,Jb,Jm,Jc,Je],[Ja,Jd,Jb,Jm,Jc,Je,Qj],[Ja,Jd,Jb,Jm,Jc,Je,JD],[Ja,Jd,Jb,Jm,Jc,JD],[Ja,Jd,Jb,Jm,Je,JD],[Ja,Jd,Jb,KT,Jc,Je],[Ja,Jd,Jb,XM,Jc,Je],[Ja,Jd,Jb,Vy,Jc,Je],[Ja,Jd,Jb,Jc,0xff00ffaaff00ffaa,Je],[Ja,Jd,Jb,Jc,Va,Je],[Ja,Jd,Jb,Jc,XO,Je],[Ja,Jd,Jb,Jc,KU,Je],[Ja,Jd,Jb,Jc,Vb,Je],[Ja,Jd,Jb,Jc,0xff550000ff550000,Je],[Ja,Jd,Jb,Jc,0xffaaff00ffaaff00,Je],[Ja,Jd,Jb,Jc,QF],[Ja,Jd,Jb,Jc,QF,Je],[Ja,Jd,Jb,Jc,KM,Je],[Ja,Jd,Jb,Jc,Je,0xffff00aaffff00aa],[Ja,Jd,Jb,Jc,Je,VA],[Ja,Jd,Jb,Jc,Je,Vc],[Ja,Jd,Jb,Jc,Je,XR],[Ja,Jd,Jb,Jc,Je,Vd],[Ja,Jd,Jb,Jc,Je,KW],[Ja,Jd,Jb,Jc,Je,JD],[Ja,Jd,Jb,Vb,Je],[Ja,Jd,Qr,Jc,Je],[Ja,Jk,Jb,KC,Jc,Je],[Ja,Ji,Jb,JQ,Jc,Je],[Jd,Jk,Jb,KB,Jc,Je],[Jd,Ji,Jb,KK,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 280) (nx := s9_x_5) (decHints s9_P 1663 [0x72103ff2f21f21df,0x4bf7bf015bc4fd4f,0x95cf911df5b17b07,0x2c1a9f89f430317b,0xe2f131010533ddb5,0x3ca1010121b1013f,0xe4f6bbc193f27c6b,0xf21010438f158f4a,0x0bf101035eb0109a,0xf4d2f15c01030faf,0x3c4c1301a9febfc2,0xfb41414040af1303,0x11df10eb5c2d01df,0x105a13fa120af145,0xa2f23071a04013f2,0x24d0c083f41f6c23,0xf6b5d3b8b424ec6c,0x7df1f2451fa6f261,0x1f4f414bbb6f9d8d,0x2f30317f145102f4,0xf3031fade0f122f3,0x3068f60f12f1ec08,0x12b1391f1b0df0f1,0xb1f3ba1f1571e8f0,0xf013105fd0dfcb12,0x80fccad1cb5171ca,0xbd13070b037ddc8b,0xf14b1abf31058dcc,0x04013051fb0f4da0,0x6c70f1cb540f189f,0x0da0f01f09d1cd1f,0x1f80f8c1ce1f0fc4,0x66c81f42f30f63fa,0x3cc1fcdc0f23fdd4,0x0df33fb0f43f091f,0xf00fb1fdc40101cf,0xc0f242450f53f171,0x9cf3060f5dc1fd1f,0x11df41cd4cb520f1,0x30e1f11b6410abfa,0x24b2b1b60dfce2f1,0x11df30416d417141,0xc14e2f01cb01fd67,0xd0f21c1012121b6e,0x12b1a11df01cb1ed,0x105243f0c01f90f5,0x212152f0421052f2,0xd2f23404023473f1,0x20a5f278f02421d4,0x033b2020aaf12020,0x72f2d0301bf11d2d,0x1fa3f2db9f23038b,0x2f4e2f6c2010f201,0x1df5d62f23032cfc,0x0412020621b9f671,0x2811df48c6246202,0x6da4062020b272f0,0x3f4013f214300b10,0x92f66fa4fc3f82fb,0x3f0367f6d21f4b4f,0x2bb72d8f029216fd,0x2f1baf1d086f9bb1,0x2f5bf3fd3f9bb27b,0x6f28df3f10307d1b,0x09dbb2e3f98cacf8,0xf20d9fd2fd9fe9f4,0x42bb41d2f02924b2,0x041201ace9f511df,0xad14f04f5bf3bf01,0x304fccf4611dfd3f,0xfc01df10bcf2a4f0,0x5f4040b0305f0314,0x5f4071f4015f24f2,0xf45f11f0b03020f3,0x65f55f11f27f2c47,0x0e3f40f57f37f30f,0x397f75fa7f4340b3,0x7fc7f10f0b3050f4,0xfe7fd7f10fb7fdbf,0x023031c2f101df81,0x4f0dcf413f60f85f,0xf95facf8c34f85fb,0x18f24f28f1b01234,0xf01300b10d5f475f,0x2f44fb5fc5f414e2,0x0c2f3c9f23f0df06,0xf9cff9f291fe5f13,0x06ff2f8c240f5fe5,0xf54f06f2148f054f,0x7fc8f8c021212103,0x23fa8f3d4b7fb8f2,0xf4041d2f412300b1,0x02030370f4c88f98,0x36f26f32088f164f,0xf0b5f264f1030a1f,0xf72b4bb1f46f0126,0x12121eb46f82f064,0x20108af7af236f12,0xbd409101010b0591,0x3fcc09ff8f6bf030,0xd0303321dfe11dff,0x9f19f2d398f156f2,0xf0421df021df80f2,0x5f1d2bf56f103094,0x4b2bdc39f0119f0c,0x6f7bf8f7073f04f7,0xf9b2f15c39fb3f05,0x09f14f1ac2b2f149,0xeaf1daf72f29f310,0x3f0403019149f010,0x3f8fecf4078bf31c,0x059f39bf09f959f0,0x7fb11df345f521df,0xf56f4bbf44f92f1c,0x4343040304034164,0xf2f4303030331f7c,0xfc0f044ffbf3cf41,0x55f621df94f26f19,0x7fc11df015f721df,0xf84f74f97fd11dfd,0x2dbfa8f1cbf02103,0xfcdd1f79f69f0d5f,0xcf41044b2b37f7c1,0x140230ec69f92f3f,0x547f1ec8cc2f0204,0xdd074fcbf4bbff7f,0x74f216fac257f18c,0x5f821df36f29f1c0,0xaf5af42e7ff11df6,0xec06f399fe5f79f6,0xcf1cf278f4af301c,0x202303010d8fbaf0,0xff1fe9fd9f424040,0x300df9f404143002,0x6f446f39f00df9f4,0x04211df240a40407,0x5fb21df1b85f69f4,0x084fdbf31f4a7f22,0xc2f031f2413031b4,0x9f68f4ac235f11b4,0x1458f040b1b384f7,0x3031010e8fcaf4cf,0x0108f89f0131f045,0xf307afdafc4f15cf,0x305f8bf1e6f0921d,0x0282803af3121df0,0xf184f95f274f0102,0x8cac22afd0f6cff5,0xeaf8d0f54f299f02,0xfa21df0e0df18af2,0x21df28129bff6fd6,0x4f95f274f5277f82,0xf12ed7cf8cff5f18,0x212054f99f87f207,0xbf312f31f4140ed1,0x0322fbcf41430303,0xfa7ce0f4c6f24304,0xa47c044b752f42a2,0x6f48f8cfa1e4f421,0xcf6cf34f59f49f2b,0x4121f41a6f296f17,0x30109affaff4f141,0x0af93fa9f7c04030,0x01274bf01204138f,0x200bf271012144cf,0x20242120d2febf21,0x01aaf1bf41432f20,0xbc47c1a5fb9f4303,0x9f20811df4241040,0x2570214f0f24020c,0x241cf0fd240cf010,0xffbf21202bffd241,0x202211df42003ff2,0xe2f2cf51314200b1,0x1df1ccf5bf021420,0x213f1dcf01010231,0x3cf512131ecf6bf0,0x21210fcf1003ff2f,0x0191201003ff2f8c,0x11df7bf0f0f24c9f,0xd21dfc21df0d4f19,0xdf023b8f5b11df32,0x21df442ff11dfc11,0x5d11df018f24350e,0xd21dfc21df353f40,0x3f3c8f1521df0a3f,0xf463f821df621dfa,0x28fb21df4013e21d,1048046607859]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 175 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[Qk,Ja,Jd,Jb,Jc,Je],[JC,Ja,Jd,Jb,Jc,Je],[Jo,Ja,Jd,Jb,Jc,Je],[QO,Ja,Jd,Jb,Jc,Je],[JK,Ja,Jd,Jb,Jc,Je],[JN,Ja,Jd,Jb,Jc,Je],[Kk,Ja,Jd,Jb,Jc,Je],[J0,Ja,Jd,Jb,Jc,Je],[JI,Ja,Jd,Jb,Jc,Je],[JT,Ja,Jb,Jc,Je],[Jx,Ja,Jb,Jc,Je],[Qf,Ja,Jd,Jb,Jc,Je],[Jj,Ja,Jd,Jb,Jc,Je],[0xaaaa0000aaaa0000,Ja,Jd,Jb,Jc,Je],[Ja,Jd,Jk,Jb,Jc,Je],[Ja,Jd,Ji,Jb,Jc,Je],[Ja,Jd,Jb,Jm,Jc,Je],[Ja,Jd,Jb,Jc,QG,Je],[Ja,Jd,Jb,Jc,Je,Qj],[Ja,Jd,Jb,Jc,Je,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 175) (nx := s9_x_6) (decHints s9_P 569 [0x18fe5fa7f64f0e8f,0x0b307b1db09c2c07,0xf5f66b177f8b3b30,0x30301afb031f5d5b,0x8b3b4cbc01053030,0x31310eb3c14d6c5c,0x81f501aba0f5cb01,0x7fa1f010b1f6b19b,0xb16f90f1a5fccbd9,0xf61f40f120f530fc,0x5cb5cb5cb5cb6d50,0xad7d41f80f91f60f,0xfccbd71f3c23f70f,0xf88f0309d8d51f90,0x00b306d2c0f09c48,0x8fd0fcd217ffc1c3,0x303ecdd006f0d5b9,0xffc1c03030303030,0x41fed202f4cf1fe1,0xbb0202bb043f907d,0x237f53f02063fcd2,0x2fbba5f00f416f1d,0x9201f22ff0f9fd23,0xf2bb242bb2bb7b94,0xd200feb73f4e0f42,0xf85f38f39d8d51f1,0x2f10f03011f08fa8,0xf7fb8f17f22f61f6,0x0fadc3fb3f82fe1f,0x77f57f47f6af54fe,0xab9b71fa2f45c21f,0xfe4fad4fec0c4f9c,0x11f9c9babfd20f96,0xfb04fdd0c6f2cf4f,0x030332f30f05f14f,0x0f0f40fe6fd6f303,0x6f09cf4fb6fc8f03,0xa6f58f01f50f07ff,0x8f3c4fc6f041409c,0x030303a3f93f09cd,0x09bb4f3ab26f0303,0xaf1bfc1c03030303,0x6f6b3d5af27f24f2,0x5f15ffc1c65fb2f8,0xf55f45f35f21fbc2,0xf3d4f04f42f91f60,0xf094f372f2d09c46,0xab36f03030303094,0xb0303030309ba4f3,0xd78f3af24f40c8b3,0xf1f25f15f07c92fc,0x7f67f48b3b75f82f,0x4f2b14f4b23f70f8,0x70d1f70410fd6f7e,0x4b2b4bdb74c0ff6f,0x4b2b4b2b4b2b4b2b,0xf095f24f44b2b42b,0x02f34f35f0412f33,0xbd4d6cb5f67f4b3f,0xd5fc5f52f00fdccc,0x1b65f000fccbd44f,0x1f68f4af080f234f,0xf073f1b5f75fb0fc,0x96f205fac0c83f28,0x13101207f62fe6f1,0x2ac01352ac2ac310,0x87fc3fed255f45f0,0xd7fe7fb7fc7fa2f1,0x5fe3ff3f0d3f5b10,0x2f1d290f144fd5fc,38920786389]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 20 = s9_d_7.length := rfl
def s9_d_8 : List (List Nat) := [[Ja,Jd,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 20) (nx := s9_x_7) (decHints s9_P 36 [0xc3cfb9c5caba9b6d,0xbab9bab9b5b3bdbb,0xbab9bab9bab9bab9,0x6ceb7b64d4c3d5d8,7023628]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
def s9_x_8 := toC16 s9_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_8 : 1 = s9_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 0x0ae0f0e00ae0f0e0
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(858993459,7,[0,2,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,6,7,12,13,14,15,21,22,23,25,27],[0,1,2,3,4,8,9,10,11,16,17,18,19,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,64,128,4096,8192,16384,32768,2097152,4194304,8388608,33554432,134217728]
def s10_QM : List Nat := [1,2,4,8,16,256,512,1024,2048,65536,131072,262144,524288,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_7 : List (List Nat) := [[Ja,Jd,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 6) rfl rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 0x88a8f8a888a8f8a8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (65535,4,[0,2,3,1],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(65535,4,[0,2,3,1],false),(808464432,3,[0,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,11,12,13,14,15,19,21,23,27,31],[0,1,2,4,6,8,9,10,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,2147483648]
def s11_QM : List Nat := [1,2,4,16,64,256,512,1024,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3,4]]
def s11_d_4 : List (List Nat) := [[Jo,Ja,Jd,Jb,Jc],[JT,Ja,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 2 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Ja,Jd,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 2) (nx := s11_x_4) (decHints s11_P 5 [135940]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x08fafffa08fafffa
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(3435973836,5,[0,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27],[0,2,16,18,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728]
def s12_QM : List Nat := [1,4,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1]]
def s12_d_5 : List (List Nat) := [[Ja,Jd,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def stop_T : Nat := 0x2e0ceae0faf0eae0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,4,20),(5,18,50)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18374966859414961920,9,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446744069414584320,9,[0,3,1,2,4],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[1,0,2,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (23925738098196565,7,[1,2,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6124988953138320640,7,[1,2,4,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3689348814741910323,6,[0,3,2,4,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (17361641481138401520,6,[0,3,1,4,5],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (71777214277877760,6,[1,0,2,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297641735351828480,6,[3,1,2,5],false) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297829379609722880,6,[3,1,2,4],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18374686483949813760,6,[0,1,2,5],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17294086455919964160,5,[0,1,4,5],false) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (65535,4,[0,2,1,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (858993459,4,[0,2,4,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (13511005043687472,3,[0,4,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,4,5],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12297641732488560640,3,[3,1,2],false) := mkSlice (w := 49) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17294086451893370880,3,[0,1,4],false) := mkSlice (w := 44) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18374686479671623680,3,[0,1,2],false) := mkSlice (w := 56) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (38280596841562112,3,[2,5],false) := mkSlice (w := 19) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (38281180948201472,3,[2,4],false) := mkSlice (w := 35) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4899916395719950336,3,[2,5],false) := mkSlice (w := 26) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4899991161369788416,3,[2,4],false) := mkSlice (w := 42) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(18374966859414961920,9,[0,1,2,4,5],false),(18446744069414584320,9,[0,3,1,2,4],false),(71777214294589695,8,[1,0,2,4,5],false),(23925738098196565,7,[1,2,4,5],false),(6124988953138320640,7,[1,2,4,5],false),(3689348814741910323,6,[0,3,2,4,5],false),(17361641481138401520,6,[0,3,1,4,5],false),(71777214277877760,6,[1,0,2,4],false),(12297641735351828480,6,[3,1,2,5],false),(12297829379609722880,6,[3,1,2,4],false),(18374686483949813760,6,[0,1,2,5],false),(17294086455919964160,5,[0,1,4,5],false),(65535,4,[0,2,1,3],false),(858993459,4,[0,2,4,3],false),(13511005043687472,3,[0,4,5],false),(5764695485306654720,3,[1,4,5],false),(12297641732488560640,3,[3,1,2],false),(17294086451893370880,3,[0,1,4],false),(18374686479671623680,3,[0,1,2],false),(38280596841562112,3,[2,5],false),(38281180948201472,3,[2,4],false),(4899916395719950336,3,[2,5],false),(4899991161369788416,3,[2,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(13,[]),(21,[]),(16,[]),(8,[]),(12,[]),(20,[]),(11,[]),(14,[]),(5,[]),(6,[(0,3,4)]),(4,[(0,0,1)]),(1,[(0,3,4)]),(8,[(3,2,3)]),(8,[(0,2,3)]),(22,[]),(3,[]),(9,[]),(18,[]),(3,[(0,1,2),(0,2,3)]),(17,[]),(8,[(0,1,3)]),(1,[(3,2,4),(0,2,3)]),(3,[(0,1,2)]),(1,[(2,3,4),(0,2,4)]),(1,[(2,2,3),(3,5,4)]),(10,[]),(1,[(2,2,4),(0,3,4)]),(3,[(0,2,3),(0,4,1)]),(3,[(0,2,3)]),(3,[(2,0,1)]),(1,[(3,3,4)]),(3,[(0,2,3),(1,4,1),(0,0,5)]),(3,[(0,2,3),(2,4,1)]),(1,[(0,0,1),(0,3,4)]),(0,[(0,1,2)]),(3,[(0,2,3),(3,4,1)]),(1,[(0,2,3),(3,5,4)]),(3,[(0,1,2),(0,2,3),(3,5,1)]),(1,[(3,2,4),(3,5,3)]),(1,[(1,3,4),(0,5,2)]),(1,[(0,3,4),(3,5,2)]),(3,[(0,2,3),(1,4,1)]),(3,[(3,1,2)]),(3,[(0,1,2),(0,2,3),(1,5,1)]),(8,[(0,1,3),(0,2,3)]),(1,[(2,2,4),(3,5,3)]),(1,[(2,3,4),(0,2,4),(0,2,3)]),(1,[(3,2,4)]),(1,[(1,2,3),(0,5,4)]),(1,[(0,2,3)]),(1,[(0,2,4)]),(1,[(2,2,3)]),(1,[(0,2,3),(0,3,4)]),(0,[(0,3,4),(1,5,2),(3,1,3),(3,7,2)]),(0,[(0,3,4),(2,5,2),(0,5,2)]),(1,[(2,3,4)]),(1,[(2,3,4),(3,2,4)]),(1,[(3,2,4),(1,3,4)]),(1,[(0,3,4),(1,3,4)]),(1,[(2,3,4),(0,3,4)]),(1,[(3,2,3)]),(1,[(0,2,4),(3,5,3)]),(3,[(0,1,2),(3,4,0)]),(1,[(1,2,4),(0,5,3)]),(1,[(1,2,3)]),(1,[(2,2,4)]),(3,[(0,2,3),(0,1,3),(3,5,2)]),(1,[(0,0,1),(0,2,3),(1,5,6)]),(0,[(3,1,3),(0,3,4),(3,6,1),(3,7,2)]),(1,[(0,2,4),(0,3,4)]),(1,[(2,3,4),(2,2,3)]),(1,[(3,3,4),(3,5,2)]),(0,[(0,3,4),(3,5,2),(3,1,3),(3,7,2)]),(1,[]),(1,[(1,3,4)]),(3,[(0,2,3),(3,1,3),(3,5,2)]),(1,[(3,3,4),(0,0,1)]),(1,[(0,0,1),(0,2,3)]),(1,[(0,3,4),(2,2,4),(1,6,5)]),(1,[(2,2,4),(3,2,4)]),(1,[(2,3,4),(0,2,3)]),(3,[(0,1,2),(0,2,3),(3,4,0)]),(0,[(0,1,2),(1,5,0)]),(2,[(0,0,2)]),(15,[]),(1,[(3,3,4),(2,3,4)]),(1,[(2,3,4),(3,5,2)]),(1,[(1,2,4)]),(1,[(2,3,4),(0,2,3),(3,6,4)]),(1,[(0,3,4),(0,5,2)]),(1,[(2,2,3),(0,0,1)]),(1,[(0,0,1),(2,2,3),(3,6,4)]),(1,[(0,0,1)]),(1,[(0,0,1),(0,2,3),(3,6,4)]),(1,[(0,3,4),(1,5,2)]),(1,[(3,2,3),(0,3,4)]),(1,[(3,2,3),(2,2,3),(3,6,4)]),(1,[(0,2,3),(1,3,4)]),(1,[(0,2,3),(1,2,3),(0,6,4)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(3,[(0,1,2),(0,2,3),(1,5,1),(0,0,6)]),(1,[(0,3,4),(1,3,4),(3,5,6)]),(1,[(3,2,4),(1,3,4),(0,6,2)]),(1,[(3,2,4),(1,5,3)]),(1,[(1,2,3),(2,5,4)]),(0,[(0,2,3),(0,3,4),(3,6,2)]),(1,[(0,2,3),(1,2,3)]),(1,[(2,3,4),(0,2,4),(1,5,6)]),(0,[(0,3,4),(3,5,2),(2,5,2)]),(0,[(0,3,4),(3,5,2),(0,5,1)]),(1,[(0,3,4),(0,2,3),(1,6,4)]),(1,[(2,2,3),(0,3,4)]),(1,[(3,2,3),(2,2,3)]),(1,[(0,3,4),(1,2,3)]),(1,[(2,2,3),(0,5,4)]),(1,[(3,2,4),(0,2,3),(1,3,4)]),(1,[(0,2,4),(0,2,3)]),(0,[(0,3,4),(0,1,2),(3,6,3)]),(1,[(0,2,3),(3,5,1)]),(0,[(0,1,2),(3,5,3)]),(1,[(0,2,3),(3,5,0)]),(1,[(0,2,3),(1,5,0)]),(1,[(0,2,3),(1,5,4)]),(1,[(0,3,4),(0,0,3),(1,6,4)]),(7,[(2,2,3)]),(0,[(0,3,4),(1,5,2),(0,1,6)]),(3,[(0,2,3),(0,4,1),(2,0,5)]),(8,[(0,1,3),(1,4,0)]),(1,[(0,0,1),(0,3,4),(0,0,3),(1,7,4)]),(0,[(0,3,4),(2,5,2),(3,6,3)]),(0,[(0,3,4),(3,5,2),(2,5,2),(1,6,7)]),(0,[(0,3,4),(3,5,2),(3,6,1)]),(1,[(1,3,4),(0,5,2),(3,6,1)]),(1,[(1,3,4),(0,5,2),(2,0,6)]),(0,[(0,3,4),(0,5,1),(3,6,2)]),(0,[(0,3,4),(0,5,1),(1,6,2)]),(1,[(0,2,4),(1,3,4)]),(1,[(2,3,4),(0,5,2)]),(0,[(0,2,3),(0,3,4),(1,6,2),(0,1,7)]),(0,[(0,2,3),(0,3,4),(3,6,2),(2,6,2)]),(0,[(0,2,3),(0,3,4),(3,6,2),(0,6,1)]),(1,[(3,3,4),(0,3,4)]),(0,[(0,3,4),(3,1,3),(1,5,2),(3,6,7)]),(7,[(1,2,3)]),(1,[(2,2,4),(0,2,4)]),(0,[(3,1,3),(0,3,4),(3,6,2)]),(1,[(3,3,4),(3,2,3)]),(1,[(3,2,3),(0,2,4)]),(0,[(2,1,2),(0,3,4),(3,6,2)]),(0,[(0,3,4),(3,5,2),(2,1,2),(3,7,3)]),(1,[(2,2,4),(1,5,3)]),(1,[(0,3,4),(1,2,3),(2,6,4)]),(0,[(0,2,3),(3,5,1)]),(0,[(0,3,4),(3,5,2)]),(0,[(0,1,2),(0,3,4),(3,6,2)]),(1,[(3,3,4),(0,2,3)]),(1,[(1,3,4),(2,5,2)]),(1,[(0,3,4),(1,3,4),(0,6,2)]),(0,[(0,1,2),(0,3,4),(3,6,2),(0,6,1)]),(1,[(2,3,4),(3,2,4),(0,2,3)]),(0,[(3,1,3),(0,1,2),(0,3,4),(3,7,2)]),(1,[(3,2,4),(0,2,3),(1,5,6)]),(1,[(0,2,4),(0,2,3),(0,3,4)]),(0,[(0,3,4),(3,5,2),(0,1,2),(3,7,3)]),(0,[(0,2,3),(0,1,2),(3,6,3)]),(0,[(0,1,2),(0,2,3),(0,3,4)]),(0,[(0,1,2),(0,2,3)]),(1,[(0,0,3),(1,5,4)]),(1,[(0,3,4),(2,0,2),(1,6,4)]),(1,[(2,0,2),(1,5,4)]),(1,[(2,2,3),(0,2,3)]),(3,[(0,2,3),(3,4,1),(2,4,1)]),(0,[(0,3,4),(0,5,1)]),(0,[(0,2,3),(0,3,4),(1,6,2)]),(0,[(0,3,4),(3,1,3),(3,6,2)]),(0,[(3,1,3),(3,5,2)]),(1,[(0,0,1),(0,2,4)]),(0,[(0,3,4),(2,1,2),(3,6,3)]),(1,[(0,0,1),(2,2,3),(0,6,4)]),(0,[(0,1,2),(0,3,4)]),(0,[(3,1,3),(0,1,2),(0,3,4)]),(0,[(3,1,3),(0,1,2)]),(1,[(0,0,1),(0,3,4),(0,6,2)]),(0,[(0,2,3),(0,5,1)]),(1,[(0,0,1),(0,2,3),(2,2,3)]),(1,[(0,0,1),(0,0,3),(1,6,4)]),(1,[(0,0,1),(0,3,4),(2,0,2),(1,7,4)]),(1,[(0,0,1),(2,0,2),(1,6,4)]),(1,[(2,3,4),(0,2,3),(0,2,4),(1,5,7)]),(1,[(0,3,4),(1,2,3),(3,5,6)]),(0,[(0,3,4),(2,5,2),(3,6,1)]),(0,[(0,3,4),(1,5,2),(0,1,6),(3,7,3)]),(0,[(0,3,4),(0,5,2),(2,1,6)]),(1,[(0,2,4),(2,2,4),(3,6,3)]),(0,[(0,3,4),(3,5,1),(3,6,2)]),(0,[(0,3,4),(3,5,1),(1,6,2)]),(0,[(0,3,4),(0,5,1),(0,5,2)]),(0,[(0,3,4),(0,5,2),(0,5,1),(1,7,2)]),(0,[(0,3,4),(3,5,2),(0,5,1),(1,0,7)]),(0,[(0,3,4),(3,5,1),(0,5,2)]),(1,[(2,2,4),(3,3,4)]),(1,[(3,3,4),(1,3,4)]),(1,[(2,3,4),(3,3,4),(3,6,2)]),(0,[(0,3,4),(0,5,2),(1,5,2)]),(0,[(0,3,4),(1,5,2),(0,1,6),(0,5,2)]),(0,[(0,2,3),(0,3,4),(3,6,2),(3,7,1)]),(0,[(0,2,3),(0,3,4),(3,6,2),(2,6,2),(1,7,8)]),(0,[(0,2,3),(0,3,4),(2,6,2)]),(0,[(0,3,4),(3,5,1),(0,2,3),(1,6,7)]),(0,[(0,2,3),(0,3,4),(0,6,1),(3,7,2)]),(0,[(0,2,3),(0,3,4),(0,6,1),(1,7,2)]),(0,[(0,2,3),(0,3,4),(3,6,1)]),(1,[(0,3,4),(3,3,4),(3,6,2)]),(1,[(2,3,4),(0,3,4),(3,6,2)]),(1,[(0,3,4),(1,2,4)]),(0,[(0,2,3),(0,3,4),(3,5,1)]),(0,[(3,1,3),(0,3,4),(2,6,2)]),(0,[(3,1,3),(0,3,4),(2,6,2),(3,7,1)]),(0,[(3,1,3),(0,3,4),(1,6,2),(0,1,7)]),(0,[(3,1,3),(0,3,4),(0,6,2),(2,1,7)]),(0,[(3,1,3),(0,3,4),(0,6,2)]),(0,[(0,3,4),(3,5,1),(3,1,3),(1,6,7)]),(1,[(3,3,4),(1,5,2)]),(0,[(0,3,4),(1,1,3),(0,5,1)]),(1,[(1,2,4),(2,5,3)]),(0,[(0,3,4),(0,5,1),(1,1,3),(0,7,2)]),(0,[(3,1,3),(0,3,4),(1,6,2)]),(0,[(3,1,3),(0,3,4),(3,6,1)]),(0,[(0,2,3),(0,3,4),(0,6,1)]),(0,[(0,1,3),(0,2,3),(3,6,1)]),(1,[(3,2,3),(0,3,4),(3,6,2)]),(1,[(3,2,3),(3,5,4)]),(0,[(2,1,2),(0,3,4),(1,6,2)]),(0,[(2,1,2),(0,3,4),(3,5,6),(1,6,2)]),(0,[(0,3,4),(2,1,2),(3,6,5)]),(0,[(0,3,4),(2,1,2),(0,6,5)]),(1,[(2,3,4),(3,2,4),(1,6,3)]),(0,[(2,1,2),(0,2,3),(0,3,4)]),(0,[(0,3,4),(1,5,2),(2,1,2),(3,7,3)]),(1,[(2,3,4),(1,5,2)]),(0,[(0,3,4),(3,5,1)]),(1,[(0,2,4),(1,5,3)]),(1,[(2,3,4),(1,2,3)]),(0,[(0,1,2),(0,3,4),(1,6,2)]),(0,[(0,3,4),(0,1,2),(3,6,5)]),(0,[(0,3,4),(0,1,2),(0,6,5)]),(1,[(2,3,4),(3,2,4),(3,6,3)]),(1,[(0,2,3),(2,3,4),(1,6,2)]),(0,[(0,2,3),(0,3,4),(0,5,1)]),(0,[(0,1,2),(0,3,4),(0,6,1)]),(0,[(3,1,3),(0,1,2),(0,3,4),(1,7,2)]),(1,[(3,2,4),(2,2,4),(3,6,3)]),(0,[(0,1,2),(0,3,4),(3,1,3),(1,7,5)]),(0,[(0,1,2),(3,1,3),(1,6,5)]),(1,[(2,2,3),(1,5,4)]),(0,[(0,1,2),(0,1,3),(0,2,3)]),(0,[(0,3,4),(1,5,2),(0,1,2),(3,7,3)]),(0,[(3,2,3)]),(0,[(3,1,3)]),(0,[(2,1,2),(0,1,2),(0,3,4)]),(0,[(0,1,2),(0,3,4),(2,1,2),(3,7,3)]),(1,[(0,2,3),(2,2,3),(3,6,4)]),(0,[(0,2,3),(0,3,4),(0,1,2),(1,7,0)]),(0,[(0,2,3),(0,1,2),(1,6,0)]),(0,[(3,0,3),(0,3,4),(1,6,2),(0,1,7)]),(1,[(2,2,4),(2,3,4)]),(1,[(2,0,4)]),(1,[(2,0,4),(3,3,4)]),(1,[(2,0,4),(0,3,4)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,3,4),(2,5,2)]),(0,[(0,3,4),(0,5,2)]),(0,[(0,3,4),(0,5,1),(1,0,6)]),(1,[(0,0,1),(3,3,4),(3,6,2)]),(0,[(3,2,3),(3,5,1)]),(0,[(0,2,3),(0,3,4)]),(1,[(0,0,1),(0,3,4),(3,3,4)]),(1,[(0,0,1),(0,3,4),(3,6,2)]),(0,[(0,2,3)]),(0,[(3,1,3),(0,3,4)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,1,3)]),(0,[(2,1,2),(3,5,3)]),(0,[(1,1,2),(0,5,4)]),(0,[(1,1,2),(0,5,3)]),(0,[(2,1,2),(0,3,4)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,3,4)]),(0,[(0,3,4),(0,1,2),(1,6,0)]),(0,[(3,1,3),(0,3,4),(0,1,2),(1,7,0)]),(0,[(3,1,3),(0,1,2),(1,6,0)]),(1,[(2,0,4),(3,3,4),(0,0,1)]),(1,[(2,0,4),(0,0,1)]),(1,[(2,0,4),(0,0,1),(0,3,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[]),(0,[(2,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,6,7,9,11,13,14,15,20,21,22,23,25,27,28,29,30,31,37,38,39,41,43,45,46,47,50,51,57,58,59,61],[0,1,2,3,4,8,10,12,16,17,18,19,24,26,32,33,34,35,36,40,42,44,48,49,52,53,54,55,56,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,128,512,2048,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,134217728,268435456,536870912,1073741824,2147483648,137438953472,274877906944,549755813888,2199023255552,8796093022208,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,144115188075855872,288230376151711744,576460752303423488,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,16,256,1024,4096,65536,131072,262144,524288,16777216,67108864,4294967296,8589934592,17179869184,34359738368,68719476736,1099511627776,4398046511104,17592186044416,281474976710656,562949953421312,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 299 299 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,5,6,7,4,10,8,9,15,11,17,26,13],[18,14,21,12,19,20,16,24,22,25,27,37,30,314,33,36],[32,306,307,28,29,40,302,385,38,49,59,90,299,301,305,310],[311,318,341,354,363,384,41,60,309,383,390,23,31,39,42,300],[304,308,313,329,350,382,386,395,34,35,312,315,324,328,348,349],[351,353,355,362,365,369,371,388,389,433,44,45,54,85,303,316],[317,319,320,322,323,327,332,333,336,359,367,370,376,377,391,397],[43,53,57,330,331,334,335,339,340,342,343,344,345,357,361,364],[366,373,374,378,379,381,387,393,396,399,408,431,432,434,440,51],[58,86,321,325,346,347,352,356,358,360,372,439,446,447,455,578],[46,47,56,70,72,83,106,326,337,338,368,375,380,394,398,401],[409,413,425,436,437,438,478,483,524,564,567,48,52,63,84,142],[392,400,402,403,411,420,426,430,443,445,450,453,464,474,479,485],[513,522,526,527,530,538,539,540,559,571,582,599,617,62,66,69],[75,79,81,123,404,407,410,416,417,421,424,427,429,441,442,444],[449,452,459,460,462,463,465,471,472,475,481,482,488,490,514,516],[517,525,529,531,532,533,534,541,548,557,560]]
def stop_d_3 : List (List Nat) := [[Jl,Jh,Ke,Js],[Jl,Jd,Ke,Jt],[KO,Jd,Ke,Jb],[Kq,Jj,Jd,Jt],[JL,KI,Jb,Jf],[Vp,KI,Jb,Jf],[Kf,J1,Jd,Jf],[Jj,Ju,Jv,Jt],[J1,Jh,Jq,Js],[J1,KD,Jd,Jf],[J1,Jd,Kh,Jf],[Jh,Ke,Jt,Jf],[Jq,JJ,Jt,Jf],[Ju,KI,Jt,Jf],[Jd,KI,Jt,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [2845]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 15 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[JG,KO,Jj,Jd,Jb],[Jl,JF,Jj,Jd,Jt],[Jl,K0,Ju,Ji,Jc],[Jl,Ky,Jq,JH,Jc],[Jl,K2,Ja,Ju,Ji],[Jl,Kz,Ja,Jq,JH],[Jl,JL,Jj,Jh,Jf],[Jl,Kf,Jj,Jd,Jf],[Jl,Jj,Jh,Jq,Js],[Jl,Jj,KD,Jd,Jf],[Jl,Jj,Jq,Jd,Jt],[Jl,Jj,Jd,Kh,Jf],[Jl,Ja,QA,Jq,Jc],[Jl,Ja,Jh,Kg,Jc],[Jl,Ja,Jh,Ke,Je],[Jl,Ja,Jw,Ju,Jc],[Jl,Ja,Jq,K8,Jc],[Jl,Ja,Jd,Ke,Ji],[Jl,Jd,Ke,Jb,Js],[Jr,Jj,Jh,Jt,Jf],[Jr,J1,Jd,Jf,Js],[KY,Jj,Jh,Jt,Jf],[VK,Jj,Jd,Jb,Jf],[Kv,JL,Jj,Jb,Jf],[KO,Jj,Jq,Jd,Jb],[Kq,Jj,Jd,Jb,Js],[Kq,Ja,Jd,Jt,Jc],[QS,Kf,Jd,Jb,Jf],[QS,Jd,JJ,Jb,Jf],[K0,Jb,Qi,Jc,Jf],[Ky,JH,JS,Jc,Jf],[Ky,Jb,Qi,Jc,Jf],[JE,Ja,Kg,Jv,Jc],[JX,Jj,Jd,Jt,Jf],[K2,Ja,Jb,Qi,Jf],[Kz,Ja,JH,JS,Jf],[Kz,Ja,Jb,Qi,Jf],[Jn,J1,Ja,Jh,Jf],[Jn,Ja,KI,Jb,Jf],[Qm,Ja,KI,Jb,Jf],[JL,Jj,Jh,Jf,Jp],[JL,Jj,Kt,Jb,Jf],[JL,Jj,Ju,Jb,Jf],[JL,Jj,JW,Jb,Jf],[JL,J1,Jd,Jb,Jf],[JL,Jh,JJ,Jb,Jf],[JL,JJ,Jb,Jf],[Vp,Jj,Ju,Jb,Jf],[JB,J1,Ja,Jd,Jf],[V4,Jj,Jd,Jb,Jf],[Kf,Jj,Jd,Jf,Jp],[Kf,Jd,JJ,Jb,Jf],[Qz,Ja,Kg,Jc,Jf],[V5,Jj,Jd,Jb,Jf],[Jj,Xf,Jd,Jb,Jf],[Jj,Jh,Jq,Jt,Jf],[Jj,Jh,Jb,Kh,Jf],[Jj,Jh,Jb,Q7,Jf],[Jj,KD,Jd,Jf,Jp],[Jj,Kn,Jd,Jt,Jf],[Jj,Xi,Jt,Jb,Jf],[Jj,Ju,Jd,Jt,Jf],[Jj,Ju,Jv,Jb,Js],[Jj,Ju,Jt,Jb,Jf],[Jj,Ju,Jt,Jf],[Jj,Jd,Xj,Jb,Jf],[Jj,Jd,Jv,Jt,Jp],[Jj,Jd,Jv,JS,Js],[Jj,Jd,Xv,Jb,Jf],[Jj,Jd,Jt,JS,Jf],[Jj,Jd,Xw,Jb,Jf],[Jj,Jd,Xy,Jb,Jf],[Jj,Jd,Jb,XE,Jf],[Jj,Jd,Jb,XF,Jf],[Jj,Jd,KJ,Js,Jp],[Jj,Jd,Kh,Jf,Jp],[V8,J1,Jd,Jb,Jf],[V8,Jd,Jt,Jb,Jf],[J1,Ja,Jh,Jq,Je],[J1,Ja,Jw,Jd,Jf],[J1,Ja,Jq,Jd,Ji],[J1,Ja,Jd,JY,Jf],[J1,Jh,Jd,Jf,Js],[J1,Jq,Jd,Jb,Js],[J1,Jd,Jt,Jb,Jf],[Ja,Jq,Qg,JH,Jc],[Ja,Ju,Jv,Jt,Jc],[Ja,Jd,0xeeccfaf0eac0faf0,Jb,Jf],[Xa,Jd,Jb,Jf,Js],[Jh,Jd,JJ,Jt,Jf],[Jh,Ke,Jb,Jf,Js],[KD,Jd,Xs,Jb,Jf],[Jq,JJ,Jb,Jf,Js],[Ju,KI,Jb,Jf,Js],[Jd,Xq,Jb,Jf,Js],[Jd,Xr,Jt,Jb,Jf],[Jd,JJ,Jt,Jb,Jf],[Jd,JJ,Jt,Jf],[Jd,Ke,Jv,Jb,Js],[Jd,Ke,Jt,Jb,Jf],[Jd,KI,Jb,Jf,Js]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 15) (nx := stop_x_3) (decHints stop_P 56 [0xf60f1d0b7c3dbc2c,0xc2ddd40f1d1ddd40,0x5d050f360f32fbcb,0x6c6c70f0b560df4d,0xbc6c36c560dff0f3,0xd0b6c37c7c3d0b7c,0x2d05df0f50f5d4d1,0x00070f32f40f0b4d]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 101 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[VD,Jj,Jd,Jt,Jb,Jf],[VE,Ja,Jq,JH,Jb,Jc],[QK,Ja,Jw,Jd,Jc,KE],[JG,Jl,Ja,Jw,Jd,Jc],[JG,KO,Ja,Jd,Jb,Jc],[JG,JL,Jj,Jb,Jf],[JG,Jj,Jd,Jv,Jb,Js],[JG,Jj,Jd,Jt,Jb,Jf],[JG,Ja,Kw,Jv,Jb,Jc],[JC,K0,Ju,Jb,Jc,Jf],[JC,K2,Ja,Ju,Jb,Jf],[Jl,Jr,Jj,Jd,Jf,Js],[Jl,Jr,Ja,Ko,Jc,Jf],[Jl,Qy,Ja,Jd,Jc,Jf],[Jl,JF,K4,Ja,Jd,Jc],[Jl,JF,Jj,Ja,Jd,Ji],[Jl,JF,Jj,Jd,Jb,Js],[Jl,JF,Ja,Jw,Jd,Jc],[Jl,JF,Ja,Jd,Ji,Kj],[Jl,JF,Ja,Jd,Jt,Jc],[Jl,JF,Ja,Jd,JH,Jc],[Jl,KZ,Ja,Jd,Ji,Jc],[Jl,Kq,Ja,Jd,Ji,Jc],[Jl,K0,Ju,Jb,Jc,Je],[Jl,Ky,Jq,Jb,Jc,JM],[Jl,JE,Ja,Jq,Ji,Jc],[Jl,K2,Ja,Ju,Jb,Je],[Jl,Kz,Ja,Jq,Jb,JM],[Jl,Jn,Jj,Ja,Jh,Jf],[Jl,Jn,Ja,Jh,Kj,Jf],[Jl,Jn,Ja,Jh,Jc,Jp],[Jl,Jn,Ja,Ju,Jb,Jc],[Jl,Jn,Ja,J8,Jc,Jf],[Jl,Qm,Ja,Ju,Jb,Jc],[Jl,JL,Jj,Jd,Jb,Jf],[Jl,JL,Ja,Jh,Jc,Jf],[Jl,Ka,Ja,Jq,Jb,Jc],[Jl,Ka,Ja,Jd,Jb,Jc],[Jl,QV,Ja,Jw,Jd,Jf],[Jl,K3,Ja,Jw,Jd,Jc],[Jl,JB,Jj,Ja,Jd,Jf],[Jl,JB,Ja,Jd,Kj,Jf],[Jl,JB,Ja,Jd,Jc,Jp],[Jl,Kf,Ja,Jd,Jc,Jf],[Jl,JO,Ja,Jh,Jq,Jc],[Jl,Jj,Ja,Jh,Jq,Je],[Jl,Jj,Ja,Jw,Jd,Jf],[Jl,Jj,Ja,Jq,Jd,Ji],[Jl,Jj,Ja,Jd,JY,Jf],[Jl,Jj,Jh,Jd,Jf,Js],[Jl,Jj,Jq,Jd,Jb,Js],[Jl,Jj,Jd,Jt,Jb,Jf],[Jl,Jj,Jd,Jt,Jf],[Jl,Ja,Jh,Jq,Ji,Jc],[Jl,Ja,Jh,Jq,Kj,Je],[Jl,Ja,Jh,Jq,Jc,Js],[Jl,Ja,Jh,Qg,Jc,Je],[Jl,Ja,Kt,Jd,Ji,Jc],[Jl,Ja,KD,Jd,Jc,Jf],[Jl,Ja,QX,Jq,Jd,Jc],[Jl,Ja,Jw,Jq,Jd,Jc],[Jl,Ja,Jw,Jd,Kj,Jf],[Jl,Ja,Jw,Jd,Jc,XU],[Jl,Ja,Jw,Jd,Jc,Jp],[Jl,Ja,Jq,Jd,Ji,Kj],[Jl,Ja,Jq,Jd,Jt,Jc],[Jl,Ja,Jq,Jd,JH,Jc],[Jl,Ja,Jq,Ko,Jb,Jc],[Jl,Ja,Jq,JH,Jb,Jc],[Jl,Ja,Jq,JH,Jc],[Jl,Ja,Jq,Jb,JQ,Jc],[Jl,Ja,Ju,Jd,Ji,Jc],[Jl,Ja,Ju,Ji,Jc],[Jl,Ja,Jd,Kg,Jb,Jc],[Jl,Ja,Jd,Qg,Ji,Jc],[Jl,Ja,Jd,K8,Jc,Jf],[Jl,Ja,Jd,Ke,Jb,Je],[Jl,Ja,Jd,Ji,Qa,Jc],[Jl,Ja,Jd,Qa,Jb,Jc],[Jl,Ja,Jd,Xx,Jb,Jc],[Jl,Ja,Jd,JY,Kj,Jf],[Jl,Ja,Jd,Kh,Jc,Jf],[0x03030c0c0f0f0c0c,Ka,Ja,Jb,Jc,Jf],[QP,Jj,Jd,Jb,Jf,Js],[Jr,Jj,Jh,Jt,Je,Jg],[Jr,Jj,Jh,Jb,Jf,Js],[Jr,Jj,Jd,Jt,Jb,Jf],[Jr,Jj,Jd,Jt,Jf],[Jr,Jj,Jd,Jb,Kh,Jf],[Jr,Jj,Jd,Jf,Js,Jp],[Jr,J1,Ja,Jd,Jf,Je],[Jr,Ja,Jh,Jt,Jc,Jf],[Jr,Ja,K8,Jb,Jc,Jf],[Jr,Ja,Xn,Jb,Jc,Jf],[Jr,Ja,Ko,Jc,Jf,Jp],[VJ,Ja,Jh,Jb,Jc,Jf],[KY,Jj,Jh,Jt,Je,Jg],[KY,Jj,Jd,Jt,Jb,Jf],[KY,Ja,Jh,Jt,Jc,Jf],[VK,Ja,Jd,Jb,Jc,Jf],[Kv,Jn,Jj,Ja,Jb,Jf],[Kv,JL,Ja,Jb,Jc,Jf],[Kv,Jj,Jd,Jb,Jf,Js],[Kv,Ja,Jw,Jb,Jc,Jf],[Kv,Ja,Kw,Jb,Jc,Jf],[Kv,Ja,Ko,Jb,Jc,Jf],[0x0c0cfcfcccccfcfc,Ja,Jd,Jb,Jc,Jf],[0x0d0dccccddddcccc,Ja,Jd,Jb,Jc,Jf],[JF,JL,Jj,Jd,Jb,Jf],[JF,Jj,Jd,Jv,Jb,Js],[JF,Jj,Jd,Jt,Jb,Jf],[JF,Jj,Jd,Q4,Jb,Jf],[KO,Jj,Jd,Jv,Jb,Jf],[KO,Jj,Jd,Jb,Jf],[KO,Ja,Jq,Jd,Jb,Jc],[KZ,Km,Ja,Ji,Jc,Jf],[KZ,Ja,Ju,Ji,Jc,Jf],[Kq,Jn,Ja,Jd,Jb,Jc],[Kq,JO,Ja,Jd,Jb,Jc],[Kq,Jj,Ja,Jd,Jb,Je],[Kq,Ja,Jd,Jb,Kj,Je],[Kq,Ja,Jd,Jb,Jc,Js],[Kq,Ja,Jd,Jb,Jc,JM],[VR,Ja,Jd,JJ,Jb,Jf],[QS,Kf,Jd,Jb,Je,Jg],[QS,Jd,JJ,Jb,Je,Jg],[K0,Ju,Ji,Jb,Jc,Jf],[K0,Ju,Ji,Jc,Jf,Jp],[Ky,Ka,Jb,Jc,Jf],[Ky,Jq,JH,Jb,Jc,Jf],[Ky,Jb,JS,Jc,Jf,JM],[Kc,Jb,J8,Jc,Jf],[K1,Ja,Ju,Jb,Jc,Jf],[JE,Jn,Ja,Jv,Jc,Jp],[JE,Ja,Ju,Ji,Jc,Jf],[JE,Ja,Kg,Jb,Jc,Jf],[QT,Jn,Ja,Jb,Jc,Jf],[QT,Ka,Ja,Jb,Jc,Jf],[QT,Ja,Jq,Jb,Jc,Jf],[QT,Ja,Jd,Jb,Jc,Jf],[JX,Ka,Ja,Jb,Jc,Jf],[JX,Jj,Ja,Jd,Ji,Jf],[JX,Jj,Jd,Jb,Jf,Js],[JX,Ja,QX,Jd,Jc,Jf],[JX,Ja,Jw,Jd,Jc,Jf],[JX,Ja,Jq,JH,Jc,Jf],[JX,Ja,Jd,Jt,Jc,Jf],[JX,Ja,Jd,JH,Jc,Jf],[JX,Ja,Jb,JQ,Jc,Jf],[0x33000f003f000f00,Ja,Jd,Kg,Jb,Jf],[K2,Ja,Ju,Ji,Jb,Jf],[K2,Ja,Ju,Ji,Jf,Jp],[Kz,Ka,Ja,Jb,Jf],[Kz,Ja,Jq,JH,Jb,Jf],[Kz,Ja,Jb,JS,Jf,JM],[Jn,VW,Ja,Jb,Jc,Jf],[Jn,Qz,Ja,Jb,Jc,Jf],[Jn,Qz,Ja,Jc,Jf,Jp],[Jn,Jj,Ja,Jh,Jf,Jp],[Jn,Jj,Ja,Kt,Jb,Jf],[Jn,Jj,Ja,Ju,Jb,Jf],[Jn,Jj,Ja,JW,Jb,Jf],[Jn,J1,Ja,Jd,Jb,Jf],[Jn,Ja,QA,Jb,Jc,Jf],[Jn,Ja,Jh,JJ,Jb,Jf],[Jn,Ja,Jw,JW,Jc,Jf],[Jn,Ja,JJ,Jb,Jf],[Jn,Ja,Jv,Jb,Jc,QH],[Jn,Ja,JW,Ki,Jc,Jf],[Jn,Ja,Jb,0xf3f3303033333030,Jc,Jf],[Jn,Ja,J8,Jc,Jf,Jp],[Qm,Jj,Ja,Ju,Jb,Jf],[JL,Jj,Jh,Jb,Jf],[JL,Jj,Jd,Jv,Jb,Jf],[JL,Jj,Jd,Jb,Jf,Jp],[JL,Ja,Jh,Jc,Jf,Jp],[JL,Ja,Kt,Jb,Jc,Jf],[JL,Ja,Ju,Jb,Jc,Jf],[JL,Ja,JW,Jb,Jc,Jf],[JL,Jh,JJ,Jb,Je,Jg],[JL,JJ,Jb,Je,Jg],[Vp,Ja,Ju,Jb,Jc,Jf],[Km,JB,Ja,Jc,Jf,Jp],[Km,Ja,Jw,Jc,Jf,Jp],[Km,Ja,Ju,Ji,Jc,Jf],[Km,Ja,Kg,Jb,Jc,Jf],[VW,Ja,Jb,Jc,Jf],[Ka,Ja,QA,Jb,Jc,Jf],[Ka,Ja,Jw,Jb,Jc,Jf],[Ka,Ja,JW,Jb,Jc,Jf],[Ka,Ja,Jb,KA,Jc,Jf],[Ka,Ja,Jb,Ki,Jc,Jf],[Ka,Ja,Jb,0xf3f3fcfcfffffcfc,Jc,Jf],[Ka,Ja,Jb,JS,Jc,Jf],[Qn,Kr,Ja,Jb,Jc,Jf],[Qn,Ja,Jh,Jb,KL,Jc],[Qn,Ja,Jh,Jb,Jc,Jf],[VY,Ja,Jh,Jb,Jc,Jf],[Kr,JB,Ja,Jb,Jc,Jf],[QV,Ja,Jw,Jd,Jf,Jp],[JR,Ja,Jb,J8,Jf],[K3,Jj,Jd,Jb,Jf,Js],[JB,Jj,Ja,Jd,Jf,Jp],[JB,Ja,Jd,JJ,Jb,Jf],[JB,Ja,Jb,J8,Jc,Jf],[V4,Ja,Jd,Jb,Jc,Jf],[Kf,Jj,Jh,Jd,Jb,Jf],[Kf,Jj,Jd,Jb,Jf],[Kf,Ja,Jd,Jc,Jf,Jp],[Kf,Jd,JJ,Jb,Je,Jg],[V5,Ja,Jd,Jb,Jc,Jf],[0x3f3ff0f00000f0f0,Ja,Jd,Jb,Jc,Jf],[JO,Ja,Ju,Jv,Jb,Jc],[K4,Ja,Ju,Jb,Jc,Jf],[Jj,Ja,Jh,Jb,JY,Jf],[Jj,Ja,Jh,Jb,J8,Jf],[Jj,Ja,Jw,Jd,Jf,Jp],[Jj,Ja,Ju,Jv,Jb,Je],[Jj,Ja,Ju,Ji,Jb,Jf],[Jj,Ja,Jd,Kg,Jb,Jf],[Jj,Ja,Jd,Jv,JS,Je],[Jj,Ja,Jd,Ji,JS,Jf],[Jj,Ja,Jd,Qa,Jb,Jf],[Jj,Ja,Jd,KJ,Je,Jp],[Jj,Ja,Jd,JY,Jf,Jp],[Jj,Qo,Jd,Jb,Jf,Js],[Jj,QW,Jd,Jt,Jb,Jf],[Jj,Jh,Jq,Jb,Jf,Js],[Jj,Jh,Jd,Jt,Jb,Jf],[Jj,Jh,Jd,Jt,Jf],[Jj,Jh,Jd,Jf,Js,Jp],[Jj,Jh,Jb,Kh,Je,Jg],[Jj,Jh,Jb,Q7,Je,Jg],[Jj,Kt,Jd,Jb,Jf,Js],[Jj,KD,Jd,Jb,Jf],[Jj,Jq,Jd,Jv,Jb,Js],[Jj,Jq,Jd,Jt,Jb,Jf],[Jj,Kn,Jd,Jb,Jf,Js],[Jj,Ju,Jd,Jb,Jf,Js],[Jj,Ju,Jb,Jf,Js],[Jj,Jd,Jv,Jt,Jb,Jf],[Jj,Jd,Jv,Jb,Js,Jp],[Jj,Jd,JW,Jb,Jf,Js],[Jj,Jd,Jt,Jb,Jf,XS],[Jj,Jd,Jt,Jb,Jf,Jp],[Jj,Jd,Jt,Jf,Jp],[Jj,Jd,Q4,Jb,Jf],[Jj,Jd,Jb,KA,Jf,Js],[Jj,Jd,Jb,KJ,Jf,Js],[Jj,Jd,Jb,Kh,Jf],[Jj,Jd,Jb,JS,Jf,Js],[J1,Ja,Jh,Jd,Jf,Je],[J1,Ja,Jq,Jd,Jb,Je],[J1,Ja,Jd,Ji,Jb,Jf],[J1,Ja,Jd,Ji,Jf],[J1,Jd,Jb,Jf,Js],[Ja,Xa,Jd,Jb,Jf,Je],[Ja,QA,Jq,Jb,Jc,Jf],[Ja,QA,Jd,Jb,Jc,Jf],[Ja,Xf,Jd,Jb,Jc,Jf],[Ja,Jh,Jq,Jt,Jc,Jf],[Ja,Jh,Q0,Jb,Jc,Jf],[Ja,Jh,Kg,Jb,Jc,Jf],[Ja,Jh,Kg,Jc,Jf,Jp],[Ja,Jh,Kw,Jc,Jf,Jp],[Ja,Jh,Ke,Jb,Jf,Je],[Ja,Jh,Jb,Kh,Jc,Jf],[Ja,Jh,Jb,Q7,Jc,Jf],[Ja,Kt,Kw,Jb,Jc,Jf],[Ja,Kt,Jb,JQ,Jc,Jf],[Ja,KD,Jd,Jc,Jf,Jp],[Ja,QX,Jd,JS,Jc,Jf],[Ja,Jw,Ju,Jb,Jc,Jf],[Ja,Jw,Ju,Jc,Jf,Jp],[Ja,Jw,Jd,Q2,Jb,Jf],[Ja,Jw,Jd,JW,Jc,Jf],[Ja,Jw,Jd,KA,Jc,Jf],[Ja,Jw,Jd,JS,Jc,Jf],[Ja,Jw,Jb,J8,Jc,Jf],[Ja,0xc0c0fcfcccccfcfc,Jd,Jb,Jc,Jf],[Ja,Jq,Qg,Jb,Jc,JM],[Ja,Jq,K8,Jb,Jc,Jf],[Ja,Jq,JJ,Jb,Jf,Je],[Ja,Jq,Jv,JH,Jb,Jc],[Ja,Jq,JH,JS,Jc,Jf],[Ja,Jq,Jb,Qi,Jc,Jf],[Ja,Kn,Jd,Jt,Jc,Jf],[Ja,Kn,Ko,Jb,Jc,Jf],[Ja,Kn,JH,Jb,Jc,Jf],[Ja,Kn,Jb,JQ,Jc,Jf],[Ja,Xi,Jt,Jb,Jc,Jf],[Ja,Ju,Jd,Jt,Jc,Jf],[Ja,Ju,Kg,Jb,Jc,Jf],[Ja,Ju,Kw,Jb,Jc,Jf],[Ja,Ju,0xddddc0c0d5d5c0c0,Jb,Jc,Jf],[Ja,Ju,Ko,Jb,Jc,Jf],[Ja,Ju,KI,Jb,Jf,Je],[Ja,Ju,Jv,Jb,Jc,Js],[Ja,Ju,Jt,Jb,Jc,Jf],[Ja,Ju,Jt,Jc,Jf],[Ja,Ju,JH,Jb,Jc,Jf],[Ja,Ju,Jb,Qi,Jc,Jf],[Ja,Ju,Jb,JQ,Jc,Jf],[Ja,Jd,Xj,Jb,Jc,Jf],[Ja,Jd,Q0,Jv,Jb,Jc],[Ja,Jd,Kg,Jv,Jb,Jc],[Ja,Jd,Kg,Jb,Jc,Jf],[Ja,Jd,0xcfcff0f0c0c0f0f0,Jb,Jc,Jf],[Ja,Jd,K8,Jc,Jf,Jp],[Ja,Jd,0xd0d0ccccddddcccc,Jb,Jc,Jf],[Ja,Jd,0xddddc0c0d0d0c0c0,Jb,Jc,Jf],[Ja,Jd,Xq,Jb,Jf,Je],[Ja,Jd,Vt,Ji,Jb,Jf],[Ja,Jd,JJ,Ji,Jb,Jf],[Ja,Jd,Q2,Jb,Jf],[Ja,Jd,Ke,Jv,Jb,Je],[Ja,Jd,Ke,Ji,Jb,Jf],[Ja,Jd,KI,Jb,Jf,Je],[Ja,Jd,Jv,Jt,Jc,Jp],[Ja,Jd,Jv,JS,Jc,Js],[Ja,Jd,Xv,Jb,Jc,Jf],[Ja,Jd,JW,JH,Jc,Jf],[Ja,Jd,Jt,JS,Jc,Jf],[Ja,Jd,Xw,Jb,Jc,Jf],[Ja,Jd,JH,KA,Jc,Jf],[Ja,Jd,JH,JS,Jc,Jf],[Ja,Jd,Qa,Jb,Jc,Jf],[Ja,Jd,Xy,Jb,Jc,Jf],[Ja,Jd,Jb,XE,Jc,Jf],[Ja,Jd,Jb,XF,Jc,Jf],[Ja,Jd,Jb,Qi,Jc,Jf],[Ja,Jd,KJ,Jc,Js,Jp],[Ja,Jd,Kh,Jc,Jf,Jp],[Ja,Kw,JW,Jb,Jc,Jf],[Ja,Ko,Jb,JS,Jc,Jf],[Jh,Jd,JJ,Jt,Je,Jg],[Jh,Jd,JJ,Jb,Jf,Js],[KD,Jd,Xs,Jb,Je,Jg],[Jq,Jd,Ke,Jb,Jf,Js],[Ju,Xt,Ji,Jb,Jc,Jf],[Jd,Xr,Jt,Jb,Je,Jg],[Jd,JJ,Jt,Jb,Je,Jg],[Jd,JJ,Jt,Je,Jg],[Jd,JJ,Jb,Jf,Js],[Jd,Ke,Jb,Jf,Js],[QB,JJ,Jb,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 101) (nx := stop_x_4) (decHints stop_P 481 [0x02f36be2f013f68f,0xb0df0e3f307b31d0,0x62f02f3f2f03f1db,0x40f85f40f11f4d0b,0x50f32fbc12dfc0df,0x30f3f32c2cf0fd2f,0xf6c1a5f5d3d3d60f,0x42f94f84f7c70f23,0xf3d7c6c0ba4f17f3,0x0f30eddd37c52fa0,0xf3dddc39bd5f3dc4,0xc2c060f66f7c0b40,0x50f5bbcad301fdd2,0xf01f2f0f32f5b2d3,0xfb4f034d42f70f52,0xf0b030e6d71f6df5,0x2f17f0b74f64f071,0x2f75f0e72f0246d6,0x0f3d3f31f82fb1f8,0x92f340df0b340df4,0x85f11f11f92f031d,0x3f22d2d21fa2fc6f,0xf1283f80f1bc80f8,0x2fb2fb2f30b93f93,0x0fa3fb3f032f32fc,0xfd6f351fb3fa3f15,0x02f202020d2f3284,0xf314f04fc5f0e6f3,0x2f0bb0df0b1f3dc3,0xfc3f7dc3f44f24f8,0xf314f504fe3f7dd3,0xf61f010102023095,0xf6c41f23c6f90f31,0x60df334fb5f90f41,0xf0c4f64f54fb0f35,0x7c0b3d1f33f27fb5,0x6dd4fc1f6d0c0f8d,0xfc3f41f0b8d72f03,0xf03fdd3f31fc5f71,0x2f02f54f43f60f24,0xd8db2ff6f0b037f9,0xd30b0e4fd5f30b0d,0x34f95f35c58fe5f7,0x34f91f180df9d81f,0x0df0f2fe3f91f11f,0xf1f391f4b081f318,0x40df34b91f9d3e5f,0x71f75f64f0a1f30c,0xf30bf6f54f34d74f,0x3fa0fd2f23fa5fa4,0xf3dc3dc3dc3294f2,0x0f62fa4f30b07f94,0x8d61f5db4fedf3fa,0x1fdb0df3db0df00b,0xf0c5f271f70fd1f5,0x1f3ad1012f2c2c24,0xf83fa3f80f3533f0,0x58f5ce5fe2fd5fb3,0xdf3cc81fcc34fe6f,0xf3cc560df5b9d560,0xc4f93f44f02c2f21,0x4f5c42f043f20202,0xf54f85fcc91fd6fe,0xfb1f03fa1f3f6ff2,0x90fc1f0474f64ff5,0xb080df0bfdc1f04f,0xfd4f5050c0f27f30,0x0bd4fc0fa2f14f33,0x037f52f43f0b0d1f,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 346 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[0x0000303000003030,Ja,Jd,JW,Jb,Jc,Jf],[VD,Ja,Jd,Jt,Jb,Jc,Jf],[Vg,Jn,Ja,Jb,Jc,Jf],[Vg,Ja,Jd,Ji,Jb,Jc,Jf],[VE,Ja,Jd,JH,Jb,Jc,Jf],[QK,Jn,Ja,Jd,Jb,Jc,KE],[QK,Ja,Jd,Ji,Jb,Jc,KE],[JG,JC,Ja,Jd,Jv,Jb,Jc],[JG,Jl,Jn,Ja,Jd,Jb,Jc],[JG,Jl,Ja,Jd,Ji,Jb,Jc],[JG,Jl,Ja,Jd,Ji,Jc],[JG,Jn,Ka,Ja,Jb,Jc,Jf],[JG,Jn,Jj,Ja,Jb,Jf],[JG,Jn,Ja,Jw,Jb,Jc,Jf],[JG,Jn,Ja,JW,Jb,Jc,Jf],[JG,Jn,Ja,Jb,KA,Jc,Jf],[JG,Jn,Ja,Jb,Ki,Jc,Jf],[JG,JL,Ja,Jb,Jc,Jf],[JG,Ka,Ja,Jb,Jc,Jf],[JG,JO,Ja,Jd,Jv,Jb,Jc],[JG,Jj,Ja,Jd,Jv,Jb,Je],[JG,Jj,Ja,Jd,Ji,Jb,Jf],[JG,Jj,Jd,Jb,Jf,Js],[JG,Ja,Jw,Jd,Jb,Jc,Jf],[JG,Ja,Jd,Jv,Jb,Jc,Js],[JG,Ja,Jd,Jt,Jb,Jc,Jf],[JG,Ja,Jd,JH,Jb,Jc,Jf],[JG,Ja,Jd,Qa,Jb,Jc,Jf],[JG,Ja,Kw,Jb,Jc,Jf],[JC,Kv,Ja,Jd,Jb,Jc,Jf],[JC,JX,Ja,Jd,Jb,Jc,Jf],[JC,K3,Ja,Jd,Jb,Jc,Jf],[JC,Ja,Qo,Jd,Jb,Jc,Jf],[JC,Ja,Jh,Jq,Jb,Jc,Jf],[JC,Ja,Jh,Jd,Jc,Jf,Jp],[JC,Ja,Kt,Jd,Jb,Jc,Jf],[JC,Ja,Jq,Jd,Jv,Jb,Jc],[JC,Ja,Ju,Jd,Jb,Jc,Jf],[JC,Ja,Ju,Jb,Jc,Jf],[JC,Ja,Jd,JW,Jb,Jc,Jf],[JC,Ja,Jd,Jb,KJ,Jc,Jf],[0x0000f0f0c0c0f0f0,Ja,Jw,Jd,Jb,Jc,Jf],[Jl,Jr,JO,Ja,Jd,Jc,Jf],[Jl,Jr,Jj,Ja,Jd,Jf,Je],[Jl,Jr,Ja,Jd,Ji,Jc,Jf],[Jl,Jr,Ja,Jd,Kj,Jf,Je],[Jl,Jr,Ja,Jd,Jc,Jf,Js],[Jl,JU,Ja,Jd,Ji,Jc,Jf],[Jl,VL,Ja,Jd,Jc,Jf,Je],[Jl,JF,Jn,Ja,Jd,Jb,Jc],[Jl,JF,JO,Ja,Jd,Jb,Jc],[Jl,JF,Jj,Ja,Jd,Jb,Je],[Jl,JF,Ja,Jd,Ji,Jc],[Jl,JF,Ja,Jd,Jb,Kj,Je],[Jl,JF,Ja,Jd,Jb,Jc,Js],[Jl,JF,Ja,Jd,Jb,Jc,JM],[Jl,Kq,Ja,Jd,Jb,Jc,Je],[Jl,Ky,Jq,Jd,Jb,Jc,Je],[Jl,K1,Ja,Jd,Jb,Jc,Jf],[Jl,JE,Jn,Ja,Jb,Jc,Jf],[Jl,JE,Ja,Jq,Jb,Jc,Je],[Jl,JE,Ja,Jd,Ji,Jc,Jf],[Jl,Kz,Ja,Jq,Jd,Jb,Je],[Jl,Jn,Jj,Ja,Jd,Jb,Jf],[Jl,Jn,Ja,Jh,Jb,Jc,Jf],[Jl,Jn,Ja,Jh,Jc,Jf],[Jl,Jn,Ja,Jh,Jc,Jf,Je],[Jl,Jn,Ja,Jw,Jd,Jc,Jf],[Jl,Jn,Ja,Jq,Jd,Jb,Jc],[Jl,Jn,Ja,Jd,Jb,Kj,Jf],[Jl,Jn,Ja,Jd,Jb,Jc,Jp],[Jl,Jn,Ja,Jd,Ki,Jc,Jf],[Jl,QU,Ja,Jq,Jd,Jb,Jc],[Jl,JL,Ja,Jd,Jb,Jc,Jf],[Jl,K3,Ja,Jd,Jb,Jc,Je],[Jl,JB,Ja,Jd,Jb,Jc,Jf],[Jl,JB,Ja,Jd,Jc,Jf],[Jl,JO,Ja,Jh,Jd,Jc,Jf],[Jl,JO,Ja,Jq,Jd,Jb,Jc],[Jl,K4,Ja,Jd,Jb,Jc,Jf],[Jl,Jj,Ja,Jh,Jd,Jf,Je],[Jl,Jj,Ja,Jq,Jd,Jb,Je],[Jl,Jj,Ja,Jd,Ji,Jb,Jf],[Jl,Jj,Ja,Jd,Ji,Jf],[Jl,Jj,Jd,Jb,Jf,Js],[Jl,Ja,Jh,Jq,Jb,Jc,Je],[Jl,Ja,Jh,Jq,Jc,Je],[Jl,Ja,Jh,Jd,Ji,Jc,Jf],[Jl,Ja,Jh,Jd,Kj,Jf,Je],[Jl,Ja,Jh,Jd,Jc,Jf,Js],[Jl,Ja,Jh,Jd,Jc,Je,Jp],[Jl,Ja,Jh,Vs,Jc,Jf,Je],[Jl,Ja,Kt,Jd,Jb,Jc,Je],[Jl,Ja,Jw,Jd,Jb,Jc,Jf],[Jl,Ja,Jw,Jd,Jc,Jf],[Jl,Ja,Jw,Jd,Jc,Jf,Je],[Jl,Ja,K5,Jd,Jc,Jf,Je],[Jl,Ja,Jq,Jd,Ji,Jb,Jc],[Jl,Ja,Jq,Jd,Ji,Jc],[Jl,Ja,Jq,Jd,Jb,Kj,Je],[Jl,Ja,Jq,Jd,Jb,Jc,Js],[Jl,Ja,Jq,Jd,Jb,Jc,JM],[Jl,Ja,Jq,Jb,Jc,JM],[Jl,Ja,Kn,Jd,Ji,Jc,Jf],[Jl,Ja,Ju,Jd,Jb,Jc,Je],[Jl,Ja,Ju,Jb,Jc,Je],[Jl,Ja,Jd,Qg,Jb,Jc,Je],[Jl,Ja,Jd,Vs,Ji,Jc,Jf],[Jl,Ja,Jd,Xk,Jb,Jc,Je],[Jl,Ja,Jd,Ko,Jb,Jc,Jf],[Jl,Ja,Jd,Ji,Jb,Kj,Jf],[Jl,Ja,Jd,Ji,JQ,Jc,Jf],[Jl,Ja,Jd,Ji,J2,Jc,Jf],[Jl,Ja,Jd,Ji,Kj,Jf],[Jl,Ja,Jd,Ji,Jc,Jp],[Jl,Ja,Jd,Jt,Jb,Jc,Jf],[Jl,Ja,Jd,Jt,Jc,Jf],[Jl,Ja,Jd,JH,Jb,Jc,Jf],[Jl,Ja,Jd,JH,Jc,Jf],[Jl,Ja,Jd,Jb,JY,Jc,Jf],[Jl,Ja,Jd,Jb,KL,J5,Jc],[Jl,Ja,Jd,Jb,KL,Jc,Je],[Jl,Ja,Jd,Jb,J5,Jc,Jf],[Jl,Ja,Jd,Jb,JQ,Jc,Jf],[Jl,Ja,Jd,JY,Jc,Jf],[Jl,Ja,Jd,Qt,Jc,Jf,Je],[Jl,Ja,Jd,Ki,Jc,Jf,Je],[Jl,Jq,Jd,Q3,Jb,Jc,Je],[Qx,Ja,Jd,Jv,Jb,Jc,Je],[Qx,Ja,Jd,Ji,Jb,Jc],[Qx,Ja,Jd,Ji,Jb,Jc,Jf],[QO,Vm,Ja,Jd,Jv,Jb,Jf],[VH,Ja,Jh,Jb,Jc,Je],[QP,Jj,Ja,Jd,Jb,Jf,Je],[QP,Ja,Jd,Jb,Jc,Jf,Js],[Jr,JO,Ja,Jh,Jb,Jc,Jf],[Jr,JO,Ja,Jd,Jc,Jf,Jp],[Jr,Jj,Ja,Jh,Jb,Jf,Je],[Jr,Jj,Ja,Jd,Ji,Jb,Jf],[Jr,Jj,Ja,Jd,Jb,JY,Jf],[Jr,Jj,Ja,Jd,Jf,Je,Jp],[Jr,Jj,Jh,Jb,Je,Js,Jg],[Jr,Jj,Jd,Jt,Jb,Je,Jg],[Jr,Jj,Jd,Jt,Je,Jg],[Jr,Jj,Jd,Jb,Kh,Je,Jg],[Jr,Jj,Jd,Jb,Jf,Js],[Jr,Ja,Jh,Jt,Jc,Je,Jg],[Jr,Ja,Jh,Jb,Jc,Jf,Js],[Jr,Ja,Jw,Jd,Jb,Jc,Jf],[Jr,Ja,Jd,Jt,Jb,Jc,Jf],[Jr,Ja,Jd,Jt,Jc,Jf],[Jr,Ja,Jd,JH,Jb,Jc,Jf],[Jr,Ja,Jd,Jb,Kh,Jc,Jf],[Jr,Ja,Jd,Jc,Jf,Js,Jp],[Jr,Ja,K8,Jb,Jc,Je,Jg],[Jr,Ja,Xn,Jb,Jc,Je,Jg],[Jr,Ja,Ko,Jb,Jc,Jf],[VJ,Ja,Jh,Jb,Jc,Je,Jg],[KY,Jj,Jd,Jt,Jb,Je,Jg],[KY,Ja,Jh,Jt,Jc,Je,Jg],[KY,Ja,Jd,Jt,Jb,Jc,Jf],[JU,JE,Ja,Ji,Jb,Jc,Jf],[JU,VZ,Ja,Jb,Jc,Je,Jg],[JU,Jj,Ja,Jd,Ji,Jb,Jf],[JU,Ja,Jh,Ji,Jb,Jc,Jf],[JU,Ja,Jw,Jb,Jc,Je,Jg],[JU,Ja,Jd,Ji,Jc,Jf,Jp],[Kv,JE,Ja,Jb,Jc,Jf,Je],[Kv,Jn,Ja,Jb,Jc,Jf],[Kv,JO,Ja,Jd,Jb,Jc,Jf],[Kv,Jj,Ja,Jd,Jb,Jf,Je],[Kv,Ja,Jd,Jb,Jc,Jf,Js],[Qy,Ja,Jd,Ji,Jb,Jc,Jf],[Qy,Ja,Jd,Jb,Jc,Jf],[VL,Ja,Jd,Jb,Jc,Jf,Je],[JF,JE,Jn,Ja,Jb,Jc,Jf],[JF,Jn,Jj,Ja,Jd,Jb,Jf],[JF,JL,Ja,Jd,Jb,Jc,Jf],[JF,K4,Ja,Jd,Jb,Jc,Jf],[JF,Jj,Ja,Jd,Jv,Jb,Je],[JF,Jj,Ja,Jd,Ji,Jb,Jf],[JF,Jj,Ja,Jd,Xu,Jb,Jf],[JF,Jj,Jd,Jb,Jf,Js],[JF,Ja,Jw,Jd,Jb,Jc,Jf],[JF,Ja,Jd,Kw,Jb,Jc,Jf],[JF,Ja,Jd,Ko,Jb,Jc,Jf],[JF,Ja,Jd,Jv,Jb,Jc,Js],[JF,Ja,Jd,Jt,Jb,Jc,Jf],[JF,Ja,Jd,Q4,Jb,Jc,Jf],[JF,Ja,Jd,JH,Jb,Jc,Jf],[JF,Ja,Jd,Jb,JQ,Jc,Jf],[JI,Jn,Ja,Jh,Jb,Jc,Jf],[JI,Ja,Jw,Jd,Jb,Jc,Jf],[Vm,Jj,Ja,Jd,Jv,Jb,Jf],[KO,Ja,Jd,Jv,Jb,Jc,Jf],[KO,Ja,Jd,Jb,Jc,Jf],[0x0f0fcccc0c0ccccc,Ja,Jd,Ji,Jb,Jc,Jf],[0x0f0fcccccfcfcccc,Ja,Jd,Jb,Jc,Jf,Je],[0x0f0fccccffffcccc,Ja,Jd,Jb,Jc,Jf],[KZ,Ja,Jd,Ji,Jb,Jc,Jf],[KZ,Ja,Jd,Ji,Jc,Jf],[KZ,Ja,Jd,Ji,Jc,Jf,Jp],[KZ,Ja,Jd,Jb,Jc,Jf],[KZ,Ja,Jd,Jc,Jf,Jp],[Kq,Ja,Jd,Jv,Jb,Jc,Je],[Kq,Ja,Jd,Jb,Jc,Jf,Je],[Kq,Ja,Jd,Jb,Jc,Je],[Kq,Ja,Jd,Jc,Jf,Je],[VR,Ja,Jd,JJ,Jb,Je,Jg],[0x1c1c1c1c1c1c1c1c,Ja,Jh,Jb,Jc,Je,Jg],[K0,Ju,Jb,Jc,Jf,Je],[K0,Ju,Jb,Jc,Jf,Je,Jp],[Ky,JX,Jd,Jb,Jc,Jf,Je],[Ky,Jq,Jb,Jc,Jf,JM],[Ky,Jd,Jb,JS,Jc,Jf,Je],[Kc,Jn,Jh,Jb,Jc,Jf],[Kc,Kr,Jb,Jc,Je,Jg],[Kc,JB,Jd,Ji,Jb,Jc,Jg],[Kc,JB,Jd,Jb,Jc,Jf],[Kc,Jh,Jd,Ji,Jb,Jc,Jf],[Kc,Jh,Jb,J5,Jc,Jg],[Kc,Jh,Jb,Ku,Jc,Je],[Kc,Jb,J8,Jc,Je,Jg],[K1,Ja,Jd,Jb,Jc,Jf,Jp],[0x30300000f0f00000,JX,Ja,Jd,Jb,Jc,Jf],[JE,Jn,Ja,Jv,Jb,Jc,Jf],[JE,Jn,Ja,Jb,Jc,Jf,Jp],[JE,Ja,Jq,Jv,Jb,Jc,Je],[JE,Ja,Jq,Ji,Jb,Jc,Jf],[JE,Ja,Kn,Jb,Jc,Jf,Je],[JE,Ja,Ju,Jb,Jc,Jf,Je],[JE,Ja,Jd,Jv,Jc,Je,Jp],[JE,Ja,Jd,Ji,Jc,Jf,Jp],[JE,Ja,Jb,KJ,Jc,Jf,Je],[JE,Ja,Jb,JY,Jc,Jf],[JX,Kz,Ja,Jd,Jb,Jf,Je],[JX,Jn,Ja,Jd,Jb,Jc,Jf],[JX,QU,Ja,Jd,Jb,Jc,Jf],[JX,JO,Ja,Jd,Jb,Jc,Jf],[JX,Jj,Ja,Jd,Jb,Jf,Je],[JX,Ja,Jq,Jb,Jc,Jf,JM],[JX,Ja,Jd,Ji,Jb,Jc,Jf],[JX,Ja,Jd,Ji,Jc,Jf],[JX,Ja,Jd,Jb,Jc,Jf,Js],[JX,Ja,Jd,Jb,Jc,Jf,JM],[JX,Ja,Jd,Jb,Jc,Je,KV],[JX,Jd,Q3,Jb,Jc,Jf,Je],[K2,Ja,Ju,Jb,Jf,Je],[K2,Ja,Ju,Jb,Jf,Je,Jp],[Kz,Ja,Jq,Jb,Jf,JM],[Kz,Ja,Jd,Jb,JS,Jf,Je],[KG,Ja,Jh,Ji,Jb,Jc,Jf],[KG,Ja,JW,Jb,Jc,Jf,Je],[KG,Ja,JH,Jb,Jc,Jf],[0x3333000030300000,Km,Ja,Jb,Jc,Jf,Jp],[Jn,Km,Ja,Jb,Jc,Jf,Jp],[Jn,Ka,Ja,Jb,Jc,Jf],[Jn,VX,Ja,Jd,Jb,Jc,Jf],[Jn,JR,Ja,Jh,Jb,Jf],[Jn,JB,Ja,Jh,Jb,Jc,Jf],[Jn,Jj,Ja,Jh,Jb,Jf],[Jn,Jj,Ja,Jd,Jv,Jb,Jf],[Jn,Jj,Ja,Jd,Jb,Jf,Jp],[Jn,Ja,Jh,Jw,Jb,Jc,Jf],[Jn,Ja,Jh,JJ,Jb,Je,Jg],[Jn,Ja,Jh,Ji,Jb,Jc,Jf],[Jn,Ja,Jh,Jb,J8,Jc,Jf],[Jn,Ja,Jh,Jb,Ki,Jc,Jf],[Jn,Ja,Jh,Jb,Jc,Jf,Jp],[Jn,Ja,Jh,Jc,Jf,Je,Jp],[Jn,Ja,Jh,Jc,Jf,Jp],[Jn,Ja,Ks,Jb,Jc,Jf],[Jn,Ja,Kt,Jb,Jc,Jf],[Jn,Ja,Jw,Jd,Jc,Jf,Jp],[Jn,Ja,Ju,Jb,Jc,Jf],[Jn,Ja,Ju,Jb,Jc,Jf,Je],[Jn,Ja,Ju,Jb,Jc,Jf,Jp],[Jn,Ja,Jd,Kg,Jb,Jc,Jf],[Jn,Ja,Jd,Jv,Jb,Jc,Jp],[Jn,Ja,Jd,JW,Jb,Jc,Jf],[Jn,Ja,Jd,Jb,KA,Jc,Jf],[Jn,Ja,Jd,Jb,JS,Jc,Jf],[Jn,Ja,Jd,Ki,Jc,Jf,Jp],[Jn,Ja,JJ,Jb,Je,Jg],[Jn,Ja,JW,Jb,Jc,Jf],[Jn,Ja,JW,Jb,Jc,Jf,Je],[Jn,Ja,Vw,Jb,Jc,Jf],[Jn,Ja,Jb,J8,Jc,Jf],[Jn,Ja,Jb,Jc,Jf,QH],[Jn,Ja,Jb,Jc,Jf,VC],[Jn,Jh,Jy,Jb,Jc,Jf],[Qm,Ja,Ju,Jb,Jc,Jf],[Qm,Ja,Ju,Jb,Jc,Jf,Je],[Qm,Ja,Ju,Jb,Jc,Jf,Jp],[QU,Ja,Jd,Jb,JS,Jc,Jf],[JL,Jj,Jh,Jb,Je,Jg],[JL,Jj,Jd,Jb,Jf],[JL,Ja,Jh,Jb,Jc,Jf],[JL,Ja,Jd,Jv,Jb,Jc,Jf],[JL,Ja,Jd,Jb,Jc,Jf,Jp],[Km,Ja,Jh,Jc,Jf,Je,Jp],[Km,Ja,Ju,Jb,Jc,Jf,Je],[Km,Ja,Jd,Ji,Jc,Jf,Jp],[Km,Ja,Jv,Jb,Jc,Jf,Je],[Km,Ja,Ji,Jb,Jc,Jf],[Km,Ja,Ji,Jc,Jf,Jp],[0x3333cccccccccccc,Ja,Jb,Jc,Jf,Je],[Ka,Ja,Jq,Jb,Jc,Jf],[Ka,Ja,Jd,Jb,Jc,Jf],[Ka,Ja,Jb,Jc,Jf],[0x3333f0f0f0f0f0f0,Ja,Jd,Jb,Jc,Jf,Je],[VX,Ja,Jd,Jb,Jc,Jf,Je],[Qn,Kr,Ja,Jb,Jc,Je,Jg],[Qn,Ja,Jh,Jb,J5,Jc,Jg],[Qn,Ja,Jh,Jb,Jc,Je,Jg],[VY,Ja,Jh,Jb,Jc,Je,Jg],[Kr,JR,Ja,Jb,Je,Jg],[Kr,JB,Ja,Jb,Jc,Je,Jg],[Kr,Jj,Ja,Jb,Je,Jg],[Kr,Ja,Jh,Jb,Jc,Jf,Je],[Kr,Ja,Jb,Jc,Jf,Je],[Kr,Jy,Jb,Jc,Je,Jg],[VZ,Ja,Jb,Jc,Je,Jg],[QV,Ja,Jw,Jd,Jb,Jf],[JR,JB,Ja,Jd,Ji,Jb,Jg],[JR,JB,Ja,Jd,Jb,Jf],[JR,Ja,Jh,Jd,Ji,Jb,Jf],[JR,Ja,Jh,Jb,J5,Jg],[JR,Ja,Jh,Jb,Ku,Je],[JR,Ja,Jb,J8,Je,Jg],[K3,Jj,Ja,Jd,Jb,Jf,Je],[K3,Ja,Jw,Jd,Jb,Jc,Jf],[K3,Ja,Jd,Jb,Jc,Jf,Js],[JB,Jj,Ja,Jh,Jd,Jb,Jf],[JB,Jj,Ja,Jd,Ji,Jb,Jg],[JB,Jj,Ja,Jd,Jb,Jf],[JB,Ja,Jh,Jb,J5,Jc,Jg],[JB,Ja,Jh,Jb,Ku,Jc,Je],[JB,Ja,Jh,Jb,J2,Jc,Jf],[JB,Ja,Jw,Jd,Jb,Jc,Jf],[JB,Ja,Jd,JJ,Jb,Je,Jg],[JB,Ja,Jd,Jb,Jc,Jf,Jp],[JB,Ja,Jd,Jb,Jc,KV],[JB,Ja,Jd,Jc,Jf,Jp],[JB,Ja,Jb,J8,Jc,Je,Jg],[JB,Jd,Jy,Ji,Jb,Jc,Jg],[JB,Jd,Jy,Jb,Jc,Jf],[V3,Ja,Jd,Jb,Jc,Jf],[Kf,Jj,Jh,Jd,Jb,Je,Jg],[Kf,Jj,Jd,Jb,Je,Jg],[Kf,Ja,Jh,Jd,Jb,Jc,Jf],[Kf,Ja,Jd,Jb,Jc,Jf],[Qz,Ja,Jd,Jb,Jc,Jf,Je],[Qz,Ja,Jd,Jc,Jf,Je,Jp],[Qe,Jd,JJ,Jb,Je,Jg],[JO,Ja,Jh,Jq,Jb,Jc,Jf],[JO,Ja,Jh,Jd,Jc,Jf,Jp],[JO,Ja,Kt,Jd,Jb,Jc,Jf],[JO,Ja,Kn,Jd,Jb,Jc,Jf],[JO,Ja,Ju,Jd,Jb,Jc,Jf],[JO,Ja,Ju,Jb,Jc,Jf],[JO,Ja,Jd,Jv,Jb,Jc,Jp],[JO,Ja,Jd,JW,Jb,Jc,Jf],[JO,Ja,Jd,Jb,KA,Jc,Jf],[JO,Ja,Jd,Jb,JS,Jc,Jf],[K4,Ja,Jd,Jv,Jb,Jc,Jf],[K4,Ja,Jd,Jb,Jc,Jf,Jp],[Jj,Ja,Qo,Jd,Jb,Jf,Je],[Jj,Ja,Kd,Jd,Ji,Jb,Jf],[Jj,Ja,Jh,Jq,Jb,Jf,Je],[Jj,Ja,Jh,Jd,Ji,Jb,Jf],[Jj,Ja,Jh,Jd,Jf,Je,Jp],[Jj,Ja,Jh,Jb,JY,Je,Jg],[Jj,Ja,Jh,Jb,J8,Je,Jg],[Jj,Ja,Jh,Jb,J5,Jg],[Jj,Ja,Jh,Jb,Ku,Je],[Jj,Ja,Kt,Jd,Jb,Jf,Je],[Jj,Ja,Jw,Jd,Jb,Jf],[Jj,Ja,Jq,Jd,Jv,Jb,Je],[Jj,Ja,Jq,Jd,Ji,Jb,Jf],[Jj,Ja,Kn,Jd,Jb,Jf,Je],[Jj,Ja,Ju,Jd,Jb,Jf,Je],[Jj,Ja,Ju,Jb,Jf,Je],[Jj,Ja,Jd,Jv,Jb,Je,Jp],[Jj,Ja,Jd,Ji,Jb,Jf,Jp],[Jj,Ja,Jd,Ji,Jf,Jp],[Jj,Ja,Jd,JW,Jb,Jf,Je],[Jj,Ja,Jd,Jb,KA,Jf,Je],[Jj,Ja,Jd,Jb,KJ,Jf,Je],[Jj,Ja,Jd,Jb,JY,Jf],[Jj,Ja,Jd,Jb,JS,Jf,Je],[Jj,QW,Jd,Jt,Jb,Je,Jg],[Jj,Jh,Jd,Jt,Jb,Je,Jg],[Jj,Jh,Jd,Jt,Je,Jg],[Jj,Jh,Jd,Jb,Jf,Js],[Jj,Jh,QB,Jb,Je,Jg],[Jj,KD,Jd,Jb,Je,Jg],[Jj,Jq,Jd,Jb,Jf,Js],[Jj,Jd,Jv,Jb,Jf,Js],[Jj,Jd,Jt,Jb,Jf],[Jj,Jd,Jb,Kh,Je,Jg],[Jj,Jd,Jb,Jf,Js,Jp],[J1,Ja,Jd,Jb,Jf,Je],[Ja,Qo,Jw,Jd,Jb,Jc,Jf],[Ja,Qo,Jd,Jb,Jc,Jf,Js],[Ja,Kd,Jw,Jd,Jb,Jc,Jf],[Ja,Kd,Jb,JQ,Jc,Jf],[Ja,Xe,K5,Jd,Jb,Jc,Jf],[Ja,Xe,K5,Jd,Jc,Jf],[Ja,QW,Jd,Jt,Jb,Jc,Jf],[Ja,Jh,Jw,Jd,Jb,Jc,Jf],[Ja,Jh,Jq,Ji,Jb,Jc,Jf],[Ja,Jh,Jq,Jb,Jc,Jf,Js],[Ja,Jh,JA,Ji,Jb,Jc,Jf],[Ja,Jh,Jd,JJ,Jb,Jf,Je],[Ja,Jh,Jd,Ji,Jb,Jc,XT],[Ja,Jh,Jd,Ji,Jc,Jf,Jp],[Ja,Jh,Jd,Jt,Jb,Jc,Jf],[Ja,Jh,Jd,Jt,Jc,Jf],[Ja,Jh,Jd,JH,Jb,Jc,Jf],[Ja,Jh,Jd,Jc,Jf,Js,Jp],[Ja,Jh,Kw,Jb,Jc,Jf],[Ja,Jh,Ji,Jb,Q9,Jc,Je],[Ja,Jh,Ji,Jb,JQ,Jc,Jf],[Ja,Jh,Jb,JY,Jc,Jf],[Ja,Jh,Jb,JY,Jc,Jf,Je],[Ja,Jh,Jb,Kh,Jc,Je,Jg],[Ja,Jh,Jb,J8,Jc,Jf],[Ja,Jh,Jb,J8,Jc,Jf,Je],[Ja,Jh,Jb,Q7,Jc,Je,Jg],[Ja,Jh,Jb,KL,J5,Jc],[Ja,Jh,Jb,KL,Jc,Je],[Ja,Jh,Jb,J5,Jc,Jf],[Ja,Jh,Jb,Q9,Jc,Je],[Ja,Jh,Jb,JQ,Jc,Jf],[Ja,Jh,Qt,Jc,Jf,Je],[Ja,Ks,Jd,Ji,Jb,Jc,Jf],[Ja,Ks,Ji,Jb,JQ,Jc,Jg],[Ja,Kt,Jd,Ji,Jb,Jc,Jf],[Ja,Kt,Jd,Jb,Jc,Jf,Js],[Ja,KD,Jd,Jb,Jc,Jf],[Ja,QX,Jq,Jd,Jb,Jc,Jf],[Ja,Jw,Jq,Jd,Jb,Jc,Jf],[Ja,Jw,Jd,Q2,Jb,Je,Jg],[Ja,Jw,Jd,Jv,Jb,Jc,Jf],[Ja,Jw,Jd,Ji,Jb,Jc,Jf],[Ja,Jw,Jd,Ji,Jc,Jf],[Ja,Jw,Jd,Jb,Ki,Jc,Jf],[Ja,Jw,Jd,Jb,Jc,Jf,XU],[Ja,Jw,Jd,Jb,Jc,Jf,Jp],[Ja,Jw,Jd,Jb,Jc,KE],[Ja,Jw,Jd,Jc,Jf,Je,Jp],[Ja,Jw,Jd,Jc,Jf,Jp],[Ja,Jw,Jb,J8,Jc,Je,Jg],[Ja,K5,Jd,Ji,Jb,Jc,Jf],[Ja,K5,Jd,Ji,Jc,Jf],[Ja,K5,Jd,Jc,Jf,Je,Jp],[Ja,Jq,Jd,Q0,Jb,Jc,Jf],[Ja,Jq,Jd,Qg,Jb,Jc,Je],[Ja,Jq,Jd,Ke,Jb,Jf,Je],[Ja,Jq,Jd,Jv,Jb,Jc,Js],[Ja,Jq,Jd,Jt,Jb,Jc,Jf],[Ja,Jq,Jd,JH,Jb,Jc,Jf],[Ja,Jq,Ko,Jb,Jc,Jf],[Ja,Jq,Jv,Jb,Jc,JM],[Ja,Jq,JW,Jb,Jc,Jf,Je],[Ja,Jq,JH,Jb,Jc,Jf],[Ja,Jq,Jb,0xfcfc303030303030,Jc,Jf,Je],[Ja,Jq,Jb,JQ,Jc,Jf],[Ja,Jq,Jb,JS,Jc,Jf,JM],[Ja,JA,JJ,Jb,Je,Jg],[Ja,JA,JW,Jb,Jc,Jf,Je],[Ja,Kn,Jd,Ji,Jb,Jc,Jf],[Ja,Kn,Jd,Jb,Kj,Jf,Je],[Ja,Kn,Jd,Jb,Jc,Jf,Js],[Ja,Kn,Jb,Jc,Jf,JM],[Ja,Ju,Jd,Ji,Jb,Jc,Jf],[Ja,Ju,Jd,Ji,Jc,Jf,Jp],[Ja,Ju,Jd,Jb,Jc,Jf,Js],[Ja,Ju,Jv,Jb,Jc,Je],[Ja,Ju,Ji,Jb,Jc,Jf],[Ja,Ju,Ji,Jb,Jc,Jf,Je],[Ja,Ju,Ji,Jc,Jf,Jp],[Ja,Ju,Jb,Jc,Jf,Js],[Ja,Ju,Jb,Jc,Jf,Ve],[Ja,Ju,Jb,Jc,Jf,JM],[Ja,Jd,Q0,Jb,Jc,Jf],[Ja,Jd,Kg,Jb,Jc,Jf],[Ja,Jd,Kg,Jb,Jc,Jf,Je],[Ja,Jd,Kg,Jb,Jc,Jf,Jp],[Ja,Jd,Qg,Jb,Jc,Jf,Je],[Ja,Jd,Kw,Jv,Jb,Jc,Jf],[Ja,Jd,Kw,Jb,Jc,Jf,Jp],[Ja,Jd,K8,Jb,Jc,Jf],[Ja,Jd,Ko,Jv,Jb,Jc,Jf],[Ja,Jd,Ko,Jb,Jc,Jf,Jp],[Ja,Jd,Vt,Ji,Jb,Je,Jg],[Ja,Jd,Vt,Jb,Je,Jg],[Ja,Jd,JJ,Ji,Jb,Je,Jg],[Ja,Jd,JJ,Jb,Jf,Je],[Ja,Jd,Q2,Jb,Je,Jg],[Ja,Jd,Ke,Jb,Jf,Je],[Ja,Jd,Jv,Jt,Jb,Jc,Jf],[Ja,Jd,Jv,JH,Jb,Jc,Jf],[Ja,Jd,Jv,Jb,Jc,Je,QH],[Ja,Jd,Jv,Jb,Jc,Js,Jp],[Ja,Jd,Jv,Jb,Jc,JM,Jp],[Ja,Jd,Jv,JS,Jc,Je],[Ja,Jd,0xf0f0000030300000,JW,Jb,Jc,Jf],[Ja,Jd,Ji,JW,Jb,Jc,Jf],[Ja,Jd,Ji,Vw,Jb,Jc,Jf],[Ja,Jd,Ji,Qa,Jb,Jc,Jf],[Ja,Jd,Ji,Jb,KL,Jc],[Ja,Jd,Ji,Jb,Jc,Jf,XP],[Ja,Jd,Ji,Jb,Jc,Jf,QH],[Ja,Jd,Ji,Jb,Jc,Jf,VC],[Ja,Jd,Ji,Qt,Jc,Jf],[Ja,Jd,Ji,JQ,Jc,Jf,Jp],[Ja,Jd,Ji,JS,Jc,Jf],[Ja,Jd,JW,Jb,Jc,Jf,Js],[Ja,Jd,JW,Jb,Jc,Jf,JM],[Ja,Jd,JW,Jb,Jc,Je,KV],[Ja,Jd,Jt,Jb,Jc,Jf,XS],[Ja,Jd,Jt,Jb,Jc,Jf,Jp],[Ja,Jd,Jt,Jc,Jf,Jp],[Ja,Jd,Q4,Jb,Jc,Jf],[Ja,Jd,JH,Jb,Jc,Jf,0xffffc0c0f0f0c0c0],[Ja,Jd,JH,Jb,Jc,Jf,Jp],[Ja,Jd,JH,Jc,Jf,Jp],[Ja,Jd,Qa,Jb,Jc,Jf],[Ja,Jd,Qa,Jb,Jc,Jf,Je],[Ja,Jd,Xx,Jb,Jc,Jf],[Ja,Jd,Jb,KA,Jc,Jf,Js],[Ja,Jd,Jb,KA,Jc,Jf,JM],[Ja,Jd,Jb,KJ,Jc,Jf,Js],[Ja,Jd,Jb,Kh,Jc,Jf],[Ja,Jd,Jb,J8,Jc,Jf],[Ja,Jd,Jb,JQ,Jc,Jf,Jp],[Ja,Jd,Jb,JS,Jc,Jf,Js],[Ja,Jd,Jb,JS,Jc,Jf,JM],[Ja,Jd,KJ,Jc,Je,Jp],[Ja,Jd,0xf3f30000f0f00000,Qt,Jc,Jf],[Ja,Jd,JY,Jc,Jf,Jp],[Jh,Jd,JJ,Jb,Je,Js,Jg],[Jh,Jd,Jy,Ji,Jb,Jc,Jf],[Jh,Jy,Jb,J5,Jc,Jg],[Jh,Jy,Jb,Ku,Jc,Je],[Ju,Xt,Jb,Jc,Jf,Je],[Jd,JJ,K9,Jb,Je,Jg],[Jd,JJ,Jb,Je,Js,Jg],[Jd,Q3,Jb,JS,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 2456 [0xc62df4872df582df,0xf5b1d026bd42df20,0x42034af1049f6c1d,0x340f026bb42df202,0x2f57c890df022d02,0xb3013f34323f8bcd,0x9bf7e1df328bf307,0xaf9e1df11cf0219f,0xb4d1df33d1df2cf4,0x1df350f0dd1df5b7,0x3dd0f3ed0df1cf9e,0xf30303d0f902df20,0x0cb0df30bccf222d,0xf46f0b6c33d50f03,0xdfbce32dff32dfec,0x2df272df32f3d9a0,0xff62df6af7b6c3b6,0xc872df37b343c62d,0xfef1df488f591df7,0xffcf3d70df207f0d,0x7f46f0332df12f66,0x3d52df802fb52dff,0xf38f42df302052df,0xab40872df8dd5b60,0x50df3d70df5b0248,0x94f824da5fd1f5d9,0x86d0df4344d17f0b,0xdaf142f950dfcaf4,0x01fca0df2a1df70f,0xf452fc80df475f2c,0x2f3a1dfc80df2cc5,0xf84feaf6d01fa8f5,0xb8ab3a1df380df62,0x40df023492f175fa,0x1f43411f31310239,0xf302dc1df34c6f11,0xa0df180f302a2f14,0x0a0df93f180f21f1,0x7f0df011a0dfa2f1,0x3e5f231e2f301e2f,0x83f80ff5f81f021f,0x1d5f31de0df940df,0xa3fc2f324f023203,0x4a0df7d940df0234,0x214a0dfc3f17dd3f,0x70f3020f3f54ff3f,0xf04fc3f31f0622df,0x4f41f307f722dfa2,0xc3dc302822df95f0,0xc3dc39b3922dfdc2,0x22df4c2c95f3dc3d,0x030b36b3812df03a,0xfc2f41f4d31f34c3,0x166fb5f151f90f01,0xf166f61ff90df71f,0x0df1f3f8df90df04,0xfb5f43dc5bdc320a,0x1f0b21f61fd3f066,0xf180f7da3f8de3f3,0xf3023c5f1950df66,0x1fe5f940df042f81,0xfd6f940df14f12f8,0x840524bce2fe6f34,0xdf3464f11fb5fa1f,0x3d80df95f349dd80,0xf38d41f0b9d361f4,0x342df391f1d2f044,0x2fb3fc6f5b192f31,0x83f3134ec0dff6ff,0x2f85f5b182f3103f,0x64fcb71f31b1f38b,0x0dfa42df043f0f43,0xf32374f54f5d02a8,0xd3b6f034f0f34052,0xb2072fb1f03f52f9,0x9b942df6d390f020,0x42df06d44f51f5b3,0x062f3f2f02a80dfb,0xff6f91f323040df3,0x2405240248310262,0xf02a80dfc42df030,0xfa5f894f690df3a1,0x17c0df405241690d,0x22df0205305bab43,0x2df020a0fc50df2b,0xad59f0c4f42a0f47,0x2df69f059f20209b,0xccedaded99fc1fb0,0x0fadb4f99fb0f5ed,0xaddcfb4f0322df3a,0xfded0bb0fcc4dc1f,0xfdfdcc0fdad532df,0xb4f0532df0bb0f03,0xf0bc1f772df672df,0x4f33f20458f58f33,0xc0fd4fc0f27f05dc,0x0250df243fd4f43f,0x3414160df43250df,0x1cd0dfe4f78f44af,0xf70dfc50df29af02,0xf47f372df0e4f47f,0x0df36f84f0f80368,0x8f1df4bac1df20e5,0x20f4f70f3aafebf0,0xf3c4b3c40df2c4b3,0xbbaf6bf4f39cf0a0,0xf4faaf4b3c122df4,0x4b421df4b57f01f3,0xff7f042f12fe52df,0x7f3f4f062df04246,0xf832df062fbaf6d5,0xb98f3340df6b172d,0x2f67fc91df340df0,0x2f660df016b30433,0x2fe91dff91df44b7,0xb34b384b8660df07,0x80df2a1df8ab340a,0x0dfcafeafdafa8f3,0x926a1df920434866,0xdf60f77f82f15c30,0xf680df82fb8f2680,0x10bf211bf2040460,0x1bf5c212ca1df92f,0x29b201210c8f1204,0x12fc8f0b21202920,0xf3bf26f005fe52df,0x5f0160df2d1df04a,0xf80802f15f25f011,0x15fe1f15305f5311,0x1d8f0340401abe1f,0x5f2bf052013bf034,0x26f84bf406f97f33,0x2bf30b42d0df35f3,0xc15c40416fa7fe8f,0x0580dfdd5bf85f15,0x010dd580df85ff8f,0xbfc6f13c1df0109f,0x0df080409f5c0106,0x4e1df0cf5b07b02c,0xdf00cf760df470df,0xf047e1df2cf014e1,0x23f1df1039bf3b1d,0xabf3cf07f1df1010,0xba2f9c1df3202bbf,0xe4f26bd0f0c50df6,0xf023602df0302df3,0xf202142df7bf9c1d,0xf36f3132df0201ab,0x2df470df15d1df80,0xdf1bf0df9c1df123,0xc1df01401080f8c1,0x9f05f30140ad0dfa,0x3f10bd0df7bf101e,0x42df760dfc32df08,0xc52df021383f013f,0xe32dfecf4caf115f,0x42df046f4f32df10,0x010112f101d52df0,0xf9bf4d1dfbbf5025,0x1034af8bf19f3d1d,0x1df01df0df142df0,0x2d1df37b30393f5d,0xf2101031313134af,0x1e9f05f31010221d,0x2f150c0df6d1df15,0x42df760dfc32df3b,0x1010a32dfb2f513f,0xcfcbf539fb7f8cf0,0xdbf50fcbf0cb0dfa,0x632dfaafc2f9d1df,0x72dfa3f29f30cbf2,0xdf68f0dbf9a0df03,0x29f9d1dfa52df932,0x105fbf470dfcd1df,0xbc7fc7f5023760df,0x5b401e91dfc7f30a,0xb0bf17bc22df97f0,0x1ed0df06fce1df17,0xfa7f43b3f13c1df0,0x87f7bd2f101010ec,0x0df6e1dfa4fbe1df,0xf5b131ed0df7b1ed,0xf0de1df35431de0d,0xdf0f1dffe1dfee1d,0x1df02fe1df0291f1,0xdf0201058de1df1f,0x6f2f1df0d70df090,0x50101090209b021d,0x4f1df7b0df23f1df,0xdf0e6f950df012f3,0x2026f1df4f1dfe22,0x1010c3f5f1df2023,0x920211f1df0fe1df,0xf47d010412f6f1df,0xfbf1101df5f1df12,0x0101010107f1df7d,0xa1df9f1dfcf1df01,0x0209f1df2af1df57,0xe3fbf1dfaf1df032,0x2df018c1df436f04,0x202f3f320901b948,0x302252df32a42df0,0x1df35c002df152df,0xfff1df3ff1df5c90,0xcb432972df0b02da,0x262df0002df420ab,0x20362dfe50dfd7f2,0x4f5379fe7f542df0,0x1df7cf2020462df0,0x9093cf59f9c1df5f,0x2ac1dfe50df9cf20,0x032020562dfd32df,0x02f662df14f302df,0x62df02f702df0bcf,0x5f35f802df57b207,0x0862df35812df329,0xc7bf350912df5c32,0x1dfa9f35c3352df5,0xdf4cfc9f5cf4cf6d,0x5cf023f1f3d0f2a1,0xb3f1f3f1f3f1f34b,0xf02d0f8bfccf0234,0x9f322df20d0f222d,0xdf59f202023b0df6,0xdf522df30ba5fb02,0xff72df05802df702,0x72df89fed082df6c,0xdf505c0fed182dfa,0xfad282dfb72df012,0xdf9f1df04f1df3d7,0x1f7cfcbf79fadaf1,0x82df90b012df89f3,0xd72dfacf5c72df04,0x0f522dfd7f3382df,0x07b0b3079f0b2bfa,0xb8c0b712df41fbcf,0xf6b3dbcf47f0d7f6,0x1df6b98f4bf4f3db,0xdf6bb9ff4f3c9fc9,0x9fd4f06cf9b6b621,0x712dfb0fcc012df8,0xdab0dfe12dfb9f6c,0xdff12dfb9f57f0b1,0x99f057f51f90f022,0x1f7cf30f330fdcf5,0x0a9f912df9d1df3c,0x022dff12df3c9f03,0x0df34c03ab0df34b,0x622dfa22df34c3d7,0x2dfdc1df722dfd1f,0xd8f78f320922df82,0x4202df1df0d7f202,0x6cf2040242020402,0x79f3b5f87b87b020,0xdfb72df20d9f8d0b,0xf5bf1f3020abf6f1,0x012df2fd089f20f1,0x0200bd9f43f030fd,0xf200b29fbf1df7cf,0x288f0df332df3027,0x99f10501df59f180,0x0df3cfc8f12532df,0xdf10213f1df012df,0xdf2632df08cf27f1,0x1df2018101580ee1,0x120400f1df2020fe,0xc5f832df06af4018,0x0acf2ebf8f1df9cf,0x60df0b24f932df53,0x2d5f53bfa32df0bc,0xf0d8f042df2c60df,0x8f0ab3d32df202e2,0xb0453029b2940df7,0x2f34f0e9f3090df5,0xdf512d981f2e9f41,0x32df42f1df12f302,0xdf581f940df0cf0c,0x05140453029b2142,0x0df204342df10232,0xbcf080df5d72df08,0xdf2067f02fa62df0,0x9b2e8fd62df0b712,0xf572df2044fd9f0b,0x4291f016f072dfa7,0x4f40442df4972df0,0xf9f02f1302f102f5,0x2dfca1df7b3cf0df,0x0df4bf742df97f84,0x9f40f5bf9f06bf2e,0x226f42502f6ff2ff,0xf09f1bf40a1f47b0,0x9842df3742dfce1d,0x0c42df404af09090,0x1942df30b812df35,0x572df20b42df49f3,0x1f05f952df03d0df,0xc7ff1f5bf1f303fe,0xdf30b0912df2003f,0xc0df4cf1e42dfcd1,0x8ab31ff1df452dfd,0xcf560df377fe72df,0xf805f852dfb80df5,0xe90df35bfb80dfe1,0xbb8f3ab31b1f385b,0x3b1ff91dfc7ff8f5,0x0e1df5b5c5ba9f5c,0x1652df552df452df,0x5b131310af5b1313,0x2df02530fcf7b0af,0x0df602df3c60dfb5,0x2df30f0dff42dff8,0x0c1dff80df025f13,0x32df40f5fc52df5b,0xf012f4e1dff42df2,0xdf7c88f0405231f5,0x2df332df890df591,0x33f20d52df12f005,0xf52df030442df33f,0xfb691df049af274f,0xdff52df0252dfc4f,0xdf92029362df2162,0x42df282df2020462,0x0b462df6a1dfbbf5,0x2df2020562df5020,0xdf07f662df5e7f38,0xafc70df3b9f50762,0xf2d1dff60df3f9f1,0x0df1afa8f452dfc9,0x702dff60dfeaf1c7,0xab8184a62df6c0df,0x03408013f6af7438,0xf802df40803834b4,0xdfccf38ab8483d0d,0x2df044afb62dfdd1,0x2df3c70dfe12dfc6,0x5b31af4b0552dff1,0x652dfe42df3022df,0x22dfc40df5b4b1af,0x0af3f60df00af301,0x02df05b4b03034b0,0x6af04f50df1d0df9,0xf014bfb423f36af0,0xdf0222df84f14b6a,0x2df172dff62dfe62,0x2dfdcf37f672df32,0xa0df0b17f772df53,0x952df10102a0df02,0xdf3522df0572df30,0x72df100bd62dfa62,0xfae0df69f0572df0,0x2df408084814672d,0xdf2818ab8fe0dfb0,0xb72dfa72dfb7fcf1,0xc012059090701df0,0xb0950e72df313515,0xdf082dffaf539f01,0x000043282df50182]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 551 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[0x00000c0c0c0c0c0c,Ja,Jd,Jb,Jc,Jf,Je],[0x00000c0ccccccccc,Ja,Jd,Jb,Jc,Je,QJ],[Vg,Ja,Jd,Jb,Jc,Jf,Je],[0x0000c0c0cccccccc,Ja,Jd,Jb,Jc,Je,KV],[QK,Ja,Jd,Jb,Jc,Je,KE],[QL,Ja,Jw,Jd,Jb,Jc,Jg],[JG,JC,Ja,Jd,Jb,Jc,Jf],[JG,Jl,Ja,Jd,Jb,Jc,Je],[JG,JI,Ja,Jd,Jb,Jc,Jf,Je],[JG,KG,Ja,Jb,Jc,Jf,Je],[JG,Jn,Ja,Jd,Jb,Jc,Jf],[JG,Jn,Ja,Jb,Jc,Jf],[JG,Jn,Ja,Jb,Jc,Jf,Je],[JG,JO,Ja,Jd,Jb,Jc,Jf],[JG,Jj,Ja,Jd,Jb,Jf,Je],[JG,Ja,Jq,Jb,Jc,Jf,Je],[JG,Ja,JA,Jb,Jc,Jf,Je],[JG,Ja,Jd,Jv,Jb,Jc,Je],[JG,Ja,Jd,Ji,Jb,Jc,Jf],[JG,Ja,Jd,Ji,Jb,Jc,Jf,Je],[JG,Ja,Jd,JW,Jb,Jc,Jf,Je],[JG,Ja,Jd,Jb,KA,Jc,Jf,Je],[JG,Ja,Jd,Jb,Jc,Jf,Js],[JG,Ja,Jd,Jb,Jc,Jf,JM],[JC,Jr,Ja,Jd,Jb,Jc,Jf],[JC,JF,Ja,Jd,Jb,Jc,Jf],[JC,JB,Ja,Jh,Jd,Jb,Jc,Jg],[JC,JB,Ja,Jd,Jb,Jc,Jg],[JC,Ja,Jh,JA,Jb,Jc,Jg],[JC,Ja,Jh,Jd,Jb,Jc,Jf],[JC,Ja,Ks,Jd,Jb,Jc,Jg],[JC,Ja,Jq,Jd,Jb,Jc,Jf],[JC,Ja,Jd,Jv,Jb,Jc,Jf],[JC,Ja,Jd,Jb,Jc,Jf,Jp],[Jl,Jr,Ja,Jd,Jb,Jc,Jf,Je],[Jl,Jr,Ja,Jd,Jc,Jf,Je],[Jl,JF,Ja,Jd,Jb,Jc,Jf,Je],[Jl,JF,Ja,Jd,Jb,Jc,Je],[Jl,JF,Ja,Jd,Jc,Jf,Je],[Jl,JI,Ja,Jd,Jb,Jc,Jf,Je],[Jl,JI,Ja,Jd,Jc,Jf,Je],[Jl,JE,Ja,Jd,Jb,Jc,Jf,Je],[Jl,KG,Ja,Jd,Jb,Jc,Jf,Je],[Jl,Jn,Ja,Jd,Jb,Jc,Jf],[Jl,Jn,Ja,Jd,Jb,Jc,Jf,Je],[Jl,JO,Ja,Jd,Jb,Jc,Jf],[Jl,Jj,Ja,Jd,Jb,Jf,Je],[Jl,Ja,Jh,Jd,Jb,Jc,Jf,Je],[Jl,Ja,Jh,Jd,Jc,Jf,Je],[Jl,Ja,Jq,Jd,Jb,Jc,Jf,Je],[Jl,Ja,Jq,Jd,Jb,Jc,Je],[Jl,Ja,JA,Jd,Jb,Jc,Jf,Je],[Jl,Ja,Kn,Jd,Jb,Jc,Jf,Je],[Jl,Ja,Jd,Vs,Jb,Jc,Jf,Je],[Jl,Ja,Jd,Jv,Jb,Jc,Jf,Je],[Jl,Ja,Jd,Jv,Jc,Jf,Je],[Jl,Ja,Jd,Ji,Jb,Jc,Jf],[Jl,Ja,Jd,Ji,Jb,Jc,Jf,Je],[Jl,Ja,Jd,Ji,Jc,Jf],[Jl,Ja,Jd,Ji,Jc,Jf,Je],[Jl,Ja,Jd,Jb,J2,Jc,Jf,Je],[Jl,Ja,Jd,Jb,Kj,Jf,Je],[Jl,Ja,Jd,Jb,Jc,Jf,Js],[Jl,Ja,Jd,Jb,Jc,Jf,JM],[Jl,Ja,Jd,Jb,Jc,Je,Jp],[QN,Ja,Jh,Jd,Jb,Jc,Jg],[QN,Ja,Jd,Jb,Ku,Jc],[Qx,Ja,Jd,Jb,Jc,Jf,Je],[Qx,Ja,Jd,Jb,Jc,Je],[VH,Ja,Jd,Jb,Jc,Je],[QP,Ja,Jd,Jb,Jc,Jf,Je],[Vj,Jj,Ja,Jd,Jb,Je,Jg],[Vj,Ja,Jd,Jb,Jc,Jf,Je],[Jr,JE,Jj,Ja,Jb,Je,Jg],[Jr,JE,Ja,Jb,Jc,Jf,Je],[Jr,Jn,Ja,Jd,Jb,Jc,Jf],[Jr,Qe,Jj,Jd,Jb,Je,Jg],[Jr,JO,Ja,Jh,Jb,Jc,Je,Jg],[Jr,JO,Ja,Jd,Jb,Jc,Jf],[Jr,Jj,Ja,Jh,Jb,Je,Jg],[Jr,Jj,Ja,Jd,Ji,Jb,Je,Jg],[Jr,Jj,Ja,Jd,Jb,JY,Je,Jg],[Jr,Jj,Ja,Jd,Jb,Jf,Je],[Jr,Jj,Xb,Jd,Jb,Je,Jg],[Jr,Jj,Jd,K9,Jb,Je,Jg],[Jr,Jj,Jd,Jb,Je,Js,Jg],[Jr,Ja,Jh,Jb,Jc,Jf,Je],[Jr,Ja,Jh,Jb,Jc,Je,Js,Jg],[Jr,Ja,Jw,Jd,Jb,Jc,Je,Jg],[Jr,Ja,Jd,Q1,Jb,Jc,Je,Jg],[Jr,Ja,Jd,Ji,Jb,Jc,Jf],[Jr,Ja,Jd,Ji,Jb,Jc,Jf,Je],[Jr,Ja,Jd,Jt,Jb,Jc,Je,Jg],[Jr,Ja,Jd,Jt,Jc,Je,Jg],[Jr,Ja,Jd,JH,Jb,Jc,Je,Jg],[Jr,Ja,Jd,Jb,JY,Jc,Jf],[Jr,Ja,Jd,Jb,JY,Jc,Jf,Je],[Jr,Ja,Jd,Jb,Kh,Jc,Je,Jg],[Jr,Ja,Jd,Jb,Jc,Jf,XQ],[Jr,Ja,Jd,Jb,Jc,Jf,Js],[Jr,Ja,Jd,Jb,Jc,Jf,JM],[Jr,Ja,Jd,Jb,Jc,Je,0xffff0c0c00000000],[Jr,Ja,Jd,Jb,Jc,Je,KV],[Jr,Ja,Jd,Jb,Jc,Je,VB],[Jr,Ja,Jd,Jb,Jc,Je,QI],[Jr,Ja,Jd,Jc,Jf,Je,Jp],[Jr,Ja,Ko,Jb,Jc,Je,Jg],[KY,Ja,Jd,Jt,Jb,Jc,Je,Jg],[JU,K1,Ja,Jb,Jc,Je,Jg],[JU,JE,Ja,Ji,Jb,Jc,Je,Jg],[JU,JE,Ja,Jb,Jc,Je,Jg],[JU,Jn,Ja,Jb,Jc,Je,Jg],[JU,Jj,Ja,Jd,Ji,Jb,Je,Jg],[JU,Jj,Ja,Jd,Jb,Je,Jg],[JU,Ja,Jh,Ji,Jb,Jc,Je,Jg],[JU,Ja,JA,Ji,Jb,Jc,Jg],[JU,Ja,Jd,Ji,Jb,Jc,Jf],[JU,Ja,Jd,Ji,Jb,Jc,Jf,Je],[JU,Ja,Jd,Jb,Jc,Jf,Je],[Kv,Ja,Jd,Jb,Jc,Jf,Je],[Qy,Ja,Jd,Ji,Jb,Jc,Je,Jg],[Qy,Ja,Jd,Jb,Jc,Je,Jg],[JF,JE,Ja,Jd,Jb,Jc,Jf,Je],[JF,Jn,Ja,Jd,Jb,Jc,Jf],[JF,JO,Ja,Jd,Jb,Jc,Jf],[JF,Jj,Ja,Jd,Jb,Jf,Je],[JF,Ja,Jd,Jv,Jb,Jc,Je],[JF,Ja,Jd,Ji,Jb,Jc,Jf],[JF,Ja,Jd,Xu,Jb,Jc,Jf],[JF,Ja,Jd,Jb,Jc,Jf,Js],[JF,Ja,Jd,Jb,Jc,Jf,JM],[JF,Ja,Jd,Jc,Jf,Je,Jp],[JI,Jn,Ja,Jh,Jb,Jc,Je,Jg],[JI,Jn,Ja,Jd,Jb,Jc,Jf],[JI,Jj,Ja,Jd,Ji,Jb,Jg],[JI,Ja,Jh,Jd,Jb,Jc,Jf,Je],[JI,Ja,Ks,Jd,Jb,Jc,Jf,Je],[JI,Ja,Jw,Jd,Jb,Jc,Je,Jg],[JI,Ja,Jw,Jd,Jc,Je,Jg],[JI,Ja,Jd,Ji,Jb,JQ,Jc,Jg],[JI,Ja,Jd,Ji,Jb,Jc,Jf],[JI,Ja,Jd,Jc,Jf,Je,Jp],[Vm,Ja,Jd,Jv,Jb,Jc,Jf],[0x0f0f030300000000,Ja,Jd,Jb,Jc,Je,KE],[VN,Ja,Jh,Jd,Jc,Je,Jg],[0x0f0f0c0c00000000,Ja,Jd,Jb,Jc,Je,QI],[0x0f0f0c0c0c0c0c0c,Ja,Jd,Jb,Jc,Jf,Je],[Vn,Ja,Jd,Ji,Jb,Jc,Jg],[Vn,Ja,Jd,Jb,Jc,Jg],[Ky,Jq,Jd,Jb,Jc,Jf,Je],[Kc,Jn,Jh,Jb,Jc,Je,Jg],[Kc,JB,Jd,Jb,Jc,Je,Jg],[Kc,Jh,Jd,Ji,Jb,Jc,Je,Jg],[Kc,Jh,Jd,Jb,Jc,Jf,Je],[Kc,Jh,Jb,J2,Jc,Je,Jg],[K1,Ja,Jd,Ji,Jb,Jc,Jf],[K1,Ja,Jd,Jb,Jc,Jf],[JE,Jn,Ja,Jb,Jc,Jf],[JE,Kr,Ja,Jb,Jc,Je,Jg],[JE,Ja,Jq,Jb,Jc,Jf,Je],[JE,Ja,JA,Ji,Jb,Jc,Jg],[JE,Ja,Jd,Jv,Jb,Jc,Jf,Je],[JE,Ja,Jd,Ji,Jb,Jc,Jf],[JE,Ja,Jd,Jb,Jc,Jf,Je,Jp],[JE,Ja,Jb,JY,Jc,Je,Jg],[JE,Ja,Jb,J5,Jc,Jg],[JE,Ja,Jb,Ku,Jc,Je],[JX,Ja,Jq,Jd,Jb,Jc,Jf,Je],[JX,Ja,Jd,Jb,Jc,Jf,Je],[Kz,Ja,Jq,Jd,Jb,Jf,Je],[KG,Ja,Jh,Jb,Jc,Jf,Je],[KG,Ja,Jd,Ji,Jb,Jc,Jf],[KG,Ja,Jd,Jb,Jc,Jf,Je,Jp],[KG,Ja,Jb,Jc,Jf,JM],[Jn,JR,Ja,Jh,Jb,Je,Jg],[Jn,JB,Ja,Jh,Jb,Jc,Je,Jg],[Jn,Jj,Ja,Jh,Jb,Je,Jg],[Jn,Jj,Ja,Jd,Jb,Jf],[Jn,Ja,Jh,Jw,Jb,Jc,Je,Jg],[Jn,Ja,Jh,Jd,Jb,Jc,Jf],[Jn,Ja,Jh,Ji,Jb,Jc,Je,Jg],[Jn,Ja,Jh,Jb,J8,Jc,Je,Jg],[Jn,Ja,Jh,Jb,Ki,Jc,Je,Jg],[Jn,Ja,Jh,Jb,Jc,Jf],[Jn,Ja,Jh,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 551) (nx := stop_x_6) (decHints stop_P 2205 [0xff0df5b8ac3253df,0xb903ac10938138b1,0x8af1012156f12105,0xdf81bc2d313a80df,0x2310310a80df0433,0xf0b03933d950f303,0x83030960df35de2d,0x3036c03fba2f0e6f,0x7c3131303cb383cb,0x4fb4040f1dfdd60f,0xf15722df1d52df03,0xf1f52df01340190d,0x1010182f046f342d,0xb22df52f4d7c1040,0xdf70f2c2d30062df,0x32024f0f01f02742,0x1314e0df35d4e0df,0x434040842df37b5b,0x2df692df3400b340,0xf303206d30b32059,0xf322b35da2dfea2d,0xdf1072f362f5d075,0x050df1310e0dfcf2,0xf130203df1cb3431,0x62f8b1813431050d,0xdf13416d92f8c0df,0xdfc6f42026cfb9c0,0x3df8bcfbc33dfa23,0x4d0df72f04d0df82,0x3dfdd60f3fb04040,0x18cf2dffb31404d3,0x3fb0170f56f333df,0x32c790df043df56f,0x3dff33df5b03fb01,0x0375f0aa0df30b23,0xb7b30b11f392f42f,0xf038b333df043df5,0x80dbf8085f31050d,0xf8080c3f38080ab0,0x7f4b5f1df84b740d,0x028a3f084bab4b4c,0x049020601384b6b8,0x9090950df0182df1,0x020f5c2df066f920,0x20260df063f0d2df,0xb2f08083f393f028,0x9bc0df60907afc2f,0xf047b113df4f2df0,0x0280f893f320980d,0x13df6bcbb3f03b2f,0x21f093f6bfc6bcd6,0x3df383802036cb3f,0xfd2f8c2f38b3fc71,0x9d1df5b4b38030d6,0xff3f812a1df38502,0x04f590df1a5f740d,0xe3f7a1df41740df8,0x740df17d14f590df,0xd65f3c730df8f1df,0x9f1df871f65f431c,0xd33f8abb5fd60df1,0x1fd60df90fca0dfc,0x8d60df31f8d141f6,0xcd13af1df13851f4,0x5f43cd65f026b313,0x2af04343cd413436,0x4faaf3105012df23,0x2162dfe5fd5fe2f2,0x73f431cbc0ffaf05,0x10302d13202c22df,0x355fa1f0f6f290df,0xfc4f58f54f03f24f,0xd1290df81f3f2f73,0x1f17c3f2fd5f44f9,0x0523262df73f31fa,0x5b4391fcb27f77f4,0x34c234192df03230,0x1f23f7d13f84ff4f,0x2df0305bdb2df4c4,0x34c34c303536b37a,0x0f81f17fe3f94fed,0x7af021010a0fa4f9,0xd174f64f34c5b4c3,0x0c0f7afb0fd1f9da,0xf1d1fb4fb90dffd1,0x3fc1fb90df94f17a,0xf44f91fcc107f411,0x14c3cb021513df66,0x91dfcb43173f4c5b,0xe60df103035f2df5,0xf17f3c5fb8fcb37f,0xf8181323fe4fe60d,0xad173fb1f34fe60d,0xff2f47f368fe2fcc,0x1cb02104cb43f4d4,0xf30cb43173fe60df,0xb1750df403df480d,0xfd052178f3173f3c,0x691df3cb3cb1c0f3,0x1365f6bfc8c730df,0x3dfbc202365f13cd,0xdc389b57fb6fcd30,0xf6a1dfb6fa4f3dc3,0x4fe5ff3f98fb0f24,0x67f384b6f8cd60fd,0x438cdfc026b51f48,0xb6fcd78f691df343,0xdc3dcfc67f3c91df,0xaf43a0fb6f3dc343,0xf4dd343f4b6f95fb,0x41303b6f51f4cdb6,0x8f98f105215b4343,0x6f8c3403df0eaf3a,0xf37f04fb4f30353b,0x05bc91df57fb5ff6,0x4c236b3503df034c,0x4fc1f3ed5b3030b3,0xfe91df61ff5fe4f1,0x0323603df130f91d,0x7f368f1303a80df3,0x1dfdafcaf8d373f4,0xfa1f38d1f30383a0,0xcb365f67f389af88,0x0df3056056526208,0x1bf830bf08b5b179,0xf0960df00bf83050,0x281210105f05ca1d,0xe1fce0df15feb101,0x3b0df09204818184,0xf948180eb1040602,0xcf8b62df0806501a,0x682df015801acf09,0xf21010126f010db1,0x225f962022f25022,0x5f20236f043425f0,0xf92df6797d3b1df2,0x7f022f35f969b0df,0x2097f206209b0df8,0x7f20a7f1c06f92df,0xdfa7f2fa2df315f8,0x3f06f87f4bf200b2,0x1b906025062597fe,0xb2dfd8f35f095950,0x4bf503bf2bf35f5b,0xf87f3d2df4d2df10,0x0ab81025f16f401d,0x16f6e8f35f5d2df9,0x3f8202926f060ab1,0x204c23df8ee0df26,0x2eb08080ee0df97f,0xfe8f2bf04040f3f8,0x215bf53bfe8f0c1d,0xb0df23d2df120f8f,0x180812b0dfa7f012,0xd8f5d2df0104d2df,0x81810eb01083c1df,0xf0143df3e1f16f01,0xf16f4bf243df3c1d,0x10b5bf0c1df14f6b,0xf8f10101343df010,0x8010801080108010,0xf105150101501010,0xf06f08943df4743d,0xab813b1df6bf9e0d,0x6f509f046c1df581,0x7bfac1df019c1df3,0x60119fd62dfdc1df,0x4928f7e0df0a8bf4,0x92028f920119f0a0,0xf0611df09209bf90,0x428f428f60909028,0x0420246e0df90abf,0x4fb7d0df48d0df78,0x048d0df9bf0250df,0xbd04250df8bfabf4,0x151040404095fbbf,0x201bd0bd104010eb,0xfeb1511c0df56f01,0xdf1c0df5d1dff70d,0xdf2d1df14d1df6d1,0x21fbd13d1df41f70,0x0960eb0df60cbf60,0xdf8b82dfdbfeb0df,0x20210c429f4b4060,0xb19d0df55fe9f104,0x19d0dfebf4b0cf44,0xdf043c4b3c31f29f,0xf44e1df3c43c3092,0x3c4b3c41f43cdd1d,0xd0fb7f33a2df015f,0xb3c4b3c4b3c0e1df,0x9f90f3b7febffbf4,0xfb7f4801d40df4b3,0x4208ab81449f730d,0xd0dffc448f1e2df0,0xe1df0d0df39f4b40,0x40df4b51f48ab849,0xf4b1280dffc18b1c,0xb18ab81280df0e1d,0x49f3c32e2df0e1f4,0x3c833df4b7e1df6b,0x1f349fcd1df4bfbf,0x14bc01df4b6e1df6,0x8d14e33df4b10203,0xac0dffc14b14b1cf,0x0400c42cf0606343,0xcf0be1df474a32df,0x22f79ab511df0942,0xf0102cf402063f80,0x240be1df4024fd2d,0xdf247ab4740e2df0,0x0dffc4140743bfd2,0xdf6b148f16b343ac,0x165fc8fce1df1340,0xb1094b1ab340dfab,0x5450906909494b1f,0x8108b1ff0df10451,0x7660df6290974095,0x660df67660df6909,0x9b12ff1df59f1206,0x42c5f002df41210b,0xcf12a0b9902dfa20,0x2025cf124cf15123,0x2120602df94cf29b,0x13cf215cf21219b1,0x922f0970df2602df,0xdf1702df210302df,0xe2df8e2df00d2802,0xf408b020f0404049,0x7fb42df0db024f69,0x050a0629fd5f6cfd,0x8207b0301ef2df05,0x705089fe2f79f502,0xdf4056f0903a0df0,0x7f79f2d1df06b323,0x3f0407099f390dfd,0x89f88bf04d23df06,0xcf1369f1e5f8cf50,0xf60608cf99f57cf6,0x060acf160df0160d,0x2df04cb0180560ab,0xbcf780df1ff1df12,0x1012024b9f1812df,0xf05b02df030780df,0xe12df780dfa9f480,0x712dff12df1912df,0x1022af80fccf4c9f,0x1015bcf522df109b,0xed2df814034fdcf4,0x622df10120570df1,0xf23df800d0eb4010,0xdf4042f2df1f2df0,0x0df3f2df84040622,0x07b040131513df98,0x50df822df013108b,0xf50a0216472dfa00,0xdfe22df0382df1ec,0x502f9f332df590a2,0x2702b4a2df02bd9f,0xf132dffcf5dd9f20,0xdf02090f2dfebf81,0xb5c2df0343df1232,0x7f0961010102120d,0xf632df532df0201e,0xdf6d2dfa42df532d,0x42df01db232df632,0xdfd9f020203cf27d,0x1ecf5b0df02015b0,0xf7f15b0df2dc42df,0x05b0df44f9d932df,0x2df013020187d2df,0x2cfe7f91f832dfe2,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jn,Ja,Ks,Jb,Jc,Je,Jg],[Jn,Ja,Jw,Jd,Jb,Jc,Jf],[Jn,Ja,Jq,Jd,Jb,Jc,Jf],[Jn,Ja,Jd,Jv,Jb,Jc,Jf],[Jn,Ja,Jd,Ji,Jb,Jc,Jf],[Jn,Ja,Jd,Jb,Ki,Jc,Jf],[Jn,Ja,Jd,Jb,Jc,Jf,Je,Jp],[Jn,Ja,Jd,Jb,Jc,Jf,Jp],[Jn,Ja,Jd,Jb,Jc,KE],[Jn,Ja,Jb,J8,Jc,Je,Jg],[Jn,Ja,Jb,Jc,Jf,Vf],[Jn,Jh,Jy,Jb,Jc,Je,Jg],[QU,Ja,Jq,Jd,Jb,Jc,Jf],[JL,Jj,Jd,Jb,Je,Jg],[JL,Ja,Jh,Jb,Jc,Je,Jg],[JL,Ja,Jd,Jb,Jc,Jf],[Km,Ja,Jd,Jb,Jc,Jf,Je,Jp],[Km,Ja,Jb,Jc,Jf,Je],[Km,Ja,Jb,Jc,Jf,Je,Jp],[Vq,Ja,Jh,Jb,Jc,Je,Jg],[0x3333cccc3333cccc,Ja,Jd,Jb,Jc,Jg],[Kr,Ja,Jh,Jb,Jc,Je,Jg],[Kr,Ja,Jd,Jb,Jc,Je,Jg],[Kr,Ja,Jd,Jc,Je,Jg],[Kr,Ja,Jb,Jc,Je,Jg],[QV,Ja,Jw,Jd,Jb,Je,Jg],[JR,JB,Ja,Jd,Jb,Je,Jg],[JR,Ja,Jh,Jd,Ji,Jb,Je,Jg],[JR,Ja,Jh,Jd,Jb,Jf,Je],[JR,Ja,Jh,Jb,J2,Je,Jg],[JR,Jd,Jy,Jb,Je,Jg],[K3,Ja,Jd,Jb,Jc,Jf,Je],[JB,Jj,Ja,Jh,Jd,Jb,Je,Jg],[JB,Jj,Ja,Jd,Jb,Je,Jg],[JB,Ja,Jh,Jd,Ji,Jb,Jc,Jg],[JB,Ja,Jh,Jd,Jb,Jc,Jf],[JB,Ja,Jh,Jd,Jb,Jc,Jf,Je],[JB,Ja,Jh,Jb,J2,Jc,Je,Jg],[JB,Ja,Jw,Jd,Jb,Jc,Je,Jg],[JB,Ja,Jd,Ji,Jb,Jc,Jg],[JB,Ja,Jd,Jb,Jc,Jf],[JB,Ja,Jd,Jb,Jc,Jf,Je],[JB,Jd,Jy,Jb,Jc,Je,Jg],[V3,Ja,Jd,Jb,Jc,Je,Jg],[Kf,Ja,Jh,Jd,Jb,Jc,Je,Jg],[Kf,Ja,Jd,Jb,Jc,Je,Jg],[0x3f3f30303f3f3030,Ja,Jd,Jb,Jc,Je,Jg],[Qe,Jj,Jh,Jd,Jb,Je,Jg],[JO,Ja,Jh,Jd,Jb,Jc,Jf],[JO,Ja,Jq,Jd,Jb,Jc,Jf],[JO,Ja,Jd,Jv,Jb,Jc,Jf],[JO,Ja,Jd,Jb,Jc,Jf,Jp],[K4,Ja,Jd,Jb,Jc,Jf],[Jj,Ja,Kd,Jd,Ji,Jb,Je,Jg],[Jj,Ja,Kd,Jd,Jb,Je,Jg],[Jj,Ja,Jh,JA,Jb,Je,Jg],[Jj,Ja,Jh,Jd,Ji,Jb,Je,Jg],[Jj,Ja,Jh,Jd,Jb,Jf,Je],[Jj,Ja,Jh,Jb,J2,Je,Jg],[Jj,Ja,Ks,Jd,Jb,Je,Jg],[Jj,Ja,Jw,Jd,Jb,Je,Jg],[Jj,Ja,Jq,Jd,Jb,Jf,Je],[Jj,Ja,JA,Jd,Ji,Jb,Jg],[Jj,Ja,Jd,Jv,Jb,Jf,Je],[Jj,Ja,Jd,Ji,Jb,Jf],[Jj,Ja,Jd,Jb,JY,Je,Jg],[Jj,Ja,Jd,Jb,Ki,Je,Jg],[Jj,Ja,Jd,Jb,J5,Jg],[Jj,Ja,Jd,Jb,Ku,Je],[Jj,Ja,Jd,Jb,Jf,Je,Jp],[Jj,Jh,Jd,Jy,Jb,Je,Jg],[Jj,Jh,Jd,K9,Jb,Je,Jg],[Jj,Jh,Jd,Jb,Je,Js,Jg],[Jj,Jd,QB,Jb,Je,Jg],[Jj,Jd,Q1,Jb,Je,Jg],[Jj,Jd,Jt,Jb,Je,Jg],[Jj,Jd,Jb,Jf,Js],[Ja,Qo,Jd,Jb,Jc,Jf,Je],[Ja,Kd,Jw,Jd,Jb,Jc,Je,Jg],[Ja,Kd,Jd,Ji,Jb,Jc,Jf],[Ja,Kd,Jd,Jb,Jc,Jf,Je],[Ja,Kd,Jb,JQ,Jc,Je,Jg],[Ja,QW,Jd,Jt,Jb,Jc,Je,Jg],[Ja,Jh,Jw,Jd,Jb,Jc,Je,Jg],[Ja,Jh,Jq,Jb,Jc,Jf,Je],[Ja,Jh,JA,Ji,Jb,Jc,Je,Jg],[Ja,Jh,JA,Ji,Jb,Jc,Jg],[Ja,Jh,JA,Jb,Jc,Jf,Je],[Ja,Jh,Jd,JJ,Jb,Je,Jg],[Ja,Jh,Jd,Ji,Jb,Jc,Jf],[Ja,Jh,Jd,Ji,Jb,Jc,Jf,Je],[Ja,Jh,Jd,Ji,Jb,Jc,Ve,Jg],[Ja,Jh,Jd,Jt,Jb,Jc,Je,Jg],[Ja,Jh,Jd,Jt,Jc,Je,Jg],[Ja,Jh,Jd,JH,Jb,Jc,Je,Jg],[Ja,Jh,Jd,Jb,J5,Jc,Jg],[Ja,Jh,Jd,Jb,Ku,Jc,Je],[Ja,Jh,Jd,Jb,Jc,Jf,Je,Jp],[Ja,Jh,Jd,Jb,Jc,Jf,Js],[Ja,Jh,Jd,Jb,Jc,Jf,Ve],[Ja,Jh,Jd,Jb,Jc,Jf,JM],[Ja,Jh,Jd,Jb,Jc,Je,KV],[Ja,Jh,Jd,Jb,Jc,Je,VB],[Ja,Jh,Jd,Jb,Jc,Je,XT],[Ja,Jh,Jd,Jb,Jc,Je,QI],[Ja,Jh,Jd,Jb,Jc,Je,QJ],[Ja,Jh,Jd,Jc,Jf,Je,Jp],[Ja,Jh,Kw,Jb,Jc,Je,Jg],[Ja,Jh,QB,Jb,Jc,Je,Jg],[Ja,Jh,Ji,Jb,JQ,Jc,Je,Jg],[Ja,Jh,Jb,JY,Jc,Je,Jg],[Ja,Jh,Jb,J8,Jc,Je,Jg],[Ja,Jh,Jb,J5,Jc,Je,Jg],[Ja,Jh,Jb,J5,Jc,Jg],[Ja,Jh,Jb,JQ,Jc,Je,Jg],[Ja,Jh,Jb,Ku,Jc,Je],[Ja,Jh,Jb,J2,Jc,Jf,Je],[Ja,Ks,Jd,Ji,Jb,Jc,Je,Jg],[Ja,Ks,Jd,Ji,Jb,Jc,Jg],[Ja,Ks,Jd,Jb,Jc,Jf,Je],[Ja,Kt,Jd,Jb,Jc,Jf,Je],[Ja,KD,Jd,Jb,Jc,Je,Jg],[Ja,Jw,JA,Jd,Jb,Jc,Jg],[Ja,Jw,Jd,Ji,Jb,Jc,Je,Jg],[Ja,Jw,Jd,Ji,Jc,Je,Jg],[Ja,Jw,Jd,Jb,Ki,Jc,Je,Jg],[Ja,Jw,Jd,Jb,Jc,Jf],[Ja,Jw,Jd,Jb,Jc,Jf,Je],[Ja,K5,Jd,Jb,Jc,Jf,Je],[Ja,K5,Jd,Jc,Jf,Je],[Ja,Jq,Jd,Jv,Jb,Jc,Je],[Ja,Jq,Jd,Ji,Jb,Jc,Jf],[Ja,Jq,Jd,Jb,JS,Jc,Jf,Je],[Ja,Jq,Jd,Jb,Jc,Jf,Je,Jp],[Ja,Jq,Jd,Jb,Jc,Jf,Js],[Ja,Jq,Jd,Jb,Jc,Jf,JM],[Ja,Jq,Jb,Jc,Jf,Je,Vf],[Ja,Jq,Jb,Jc,Jf,JM],[Ja,JA,Jd,Ji,Jb,Jc,Jf],[Ja,JA,Jd,JH,Jb,Jc,Jg],[Ja,JA,Jd,Jb,Jc,Jf,Je,Jp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 551) (nx := stop_x_6) (decHints stop_P 1821 [0xa32df1016a0253df,0xdf20fae2dfae2df0,0x5f102db232df05e2,0xdff0f0232df173f5,0x5e2df47bcb54fc32,0xdf442df1050df420,0xeb46bf2f10102712,0x2016b18b7e2df404,0xd1df101dd0dffcf0,0x2df1dd0df73fd7f3,0xdf8e2df084eb4014,0xdf04040e7f4049e2,0x860df20fae2dfae2,0x1f0db632df632df0,0x73f55f103f542df0,0xdf313df30ee2df81,0xf3055f40e32df832,0xe2dfc32df542df69,0xdf042df55ffe2dfc,0xdf132df3213df413,0x932dff7f102023e0,0x0d32dff32df136cf,0xa1f1142dfa22df01,0xe2df0a1f73f3e0df,0xf0df0f2df050f91d,0x31a42df502a0dfae,0x19a0050df942df04,0xbd42df5050321df2,0x050df40b54e2df47,0x5150b812df152df1,0x5252df7b2df0b1f1,0x25068d2df352df50,0xe2df452df50252df,0x52df352df0aa0df3,0x5f652df552df42f4,0x0af1355f18cd1dff,0x52df852dfa22df38,0xb52df083a52df059,0x852df3922df0af85,0xf5b8c52df38383ac,0x50505025a903d90d,0x2c62df9021562df9,0x0762df96a6302df9,0x0a62df460df862df,0x0df050460df06506,0x60df90362df90246,0xdf460df60b01af64,0x0e62df5050502b62,0x0072df10f62df151,0x172df9f62df09b02,0x72df01010109b102,0x0df0172df1ecf010,0x2df010762df90277,0x010505a0372df127,0x2df0d15f0df21312,0x4f14772df5f0df57,0x92f72df062083f46,0xf02e50df920872df,0x90a72dfe50df972d,0x2df5a0df4cf482df,0x2df0dbe22df101f6,0xf5cf12582df1015c,0x670df21670df872d,0x010d72df1072df01,0x0562dfe22df10102,0xfc72dfb72df862df,0x06e72df40102d72d,0x4145a0df972df409,0x0fe72df401012040,0x2df020240c670df2,0xf10101201670dfa7,0xf282df082df1670d,0x404040670df07f74,0x82df0a0a01310a40,0x82df0b050582df14,0x2df0782df2020106,0x2df50882df520298,0x1b060906931080a8,0x060d82df926b2df0,0x4025f20202020595,0xf82dfe82df25f243,0xf404202af2df013f,0xe82df02912df792d,0xf6b8c913df6b23f4,0xd1df048c6b8c892d,0xdf3492df48c36d44,0x82df3230992dfa13,0x392df292df3b1dff,0x72330f43492df030,0x4f992df892df2ac2,0xf2020b13dfdd1df8,0x98b0dfb92df9972d,0x07b0df09020c13df,0x9090906020103df9,0xf9972df202d13df0,0x2e13df9c2df0d92d,0x3a92df87f5b2df20,0xa72df872df0572df,0xe92dfd9fc92df87f,0x01af9095d92df94f,0x060202a2df51a2df,0xdf29211df06211df,0x50505020f13df6e2,0x023df6f2df04a2df,0x92df38b2df2027b2,0x2df5a9f15f1b2dfa,0x17f5a2df07b530c9,0xc09090207056a2df,0xf6b8c6b8c6b8c6b8,0xf5d1df0a92df9b2d,0xb7f3fcf6b62f5a2d,0x3aa2dfce1dfd40df,0x9b79bd0f6bd0fb7f,0xf9bf0b92df9b79b7,0xf72f6a2df97fd92d,0xfca2dfba2df39fd0,0xf92df20239fa0fa4,0xb2dfc50df0c50df6,0xf025050901b22f00,0x0f052a2df0251a2d,0xdf032cb2df330f33,0xa2df132df306fe92,0xf3aa2df0309a2df8,0x232b34bca2dfba2d,0xf901b59501b90a6f,0xf01b59501c90f43d,0x82df35f053dfa43d,0x252df035f5882df7,0x2df504b2df3b2df5,0x91b7501b06b2df5b,0xf72b72b72b75901b,0x2df9c1df02b2df00,0xb753bf2bf4b2df3b,0xf79cab2df2b72b72,0x75f8b2df4bf05b2d,0xcb2df9b2df352df7,0x7521dfab2dffbfed,0x0dfa92df02120101,0xf0df2af14fb2df6f,0x19f2093f410c1016,0x9b4274020c2df920,0xf2bd49f0dfb92df0,0x01c2df4049b49f0d,0x24240400c1024204,0x201c2df4040d62df,0x60204c2df102b2df,0xc92df17b105c2df9,0x1e82df7c2dfaf0df,0xcad1db1817b101ac,0xf01066fb2f6c2dfc,0xf9297903a0df8c2d,0x3a0df9697969001d,0x2df1db1010108202,0x3df9291ba6f2108c,0xdff72df091b91ba4,0xf9440df332df9440,0xb43df72440df9c2d,0xdfd92df20602df9b,0xa0df27ec2df486a0,0xbce23df49b172df6,0x08abfdd2df2d2df0,0x2df2db622df6c2df,0x2df10404020b0fbc,0x0ac2df94020e7f8c,0xc2dfe8f0103b2df2,0xac1df0e8f4b2df2c,0xec2df902dc2df505,0x5600b62050652620,0x2df330f5b30f3050,0xfd1f0f7f1b82df08,0x5b2df20dbc2fbc2d,0x0772df3fb2df016f,0x2df16fa82df982df,0xfc1ffc2df452df7c,0x021200bdc2dfcc2d,0x0ec2df1db0100c01,0xb01682df01021201,0x010282010ec2df1d,0x15021201081182df,0xac2df10101021205,0x1026205150212010,0xfe92df1260df6106,0x41f82dffc2df4f0d,0x832dfc82df1282df,0xf1260df00af932df,0xc1df20c2f260dfd1,0xdf22f0d2df505908,0x40210102cf1df6b2,0x2dfa2d2df1d2df61,0x4d2df601df6a06f9,0x2df902dfa2a3d2df,0xa472df0a2ef0df0a,0x2a0df62a0df382df,0x62df206d2df7d2df,0xd2df106b72df0905,0xdf02bd2df360df0a,0xa2df060702df2c43,0x272df6462df29561,0x9d2df360df6360df,0x2df565150662df20,0xd43df0dd2df0b0cd,0x062a2df560802df2,0x16c72df01372df61,0x2df2005f0b0ad2df,0xf18d72df0b62dfa6,0x090405bd2df0ad2d,0xdf47695d0dffd2df,0x0480c151040490e2,0x196f0fd2df1a32df,0x2dffb0df3a2df020,0x1fb0df281092df2e,0xdf33f1e9f4180c15,0x7b2df2096fa3f1e2,0x25909293e2df5050,0x54028e2df419f040,0xe2df29269e2df404,0x0df4a2df0202020a,0xdf26f5c2df0202fa,0x2dfeb2dfe62dffa0,0xdf672dfcbd3facbe,0xf82f5e2df26f25c2,0xdfce2df7e2dffa0d,0x31020cfc4f58ffe2,0x00ce72df00c2df0c,0x2df8e2df27fee2df,0x2df131025be1df9e,0xdfc0f3f2df100d2c,0x2df10252f2df01f2,0x02f153c2df0c0f3f,0x47f2df5c0df5a2df,0xf479f14623df8101,0xb42740b3f4cbbf2d,0xfb45e0df6a2df7b9,0xc9f4133df8454ec4,0xfff2df409b43bccf,0x3fd4f404089f6c2d,0x80df2af59f153df4,0x3df01152df522df8,0x0f5b130f304cb400,0xcb40131162df55f3,0x3dffb2df38b2df20,0xdf0b02e12dfe1f54,0xf7f2df07b0b307c2,0x43df1200b8f2dfe4,0x1f52df0102f12df6,0x109f2df68f103010,0xb31043d52df15020,0xf003df1002df7b57,0x2df7b0dcf0e0dfb9,0x2df10e0df062dfe5,0x5bdf2df7b147f3bf,0x0840800d07b190df,0x5040408c2df4086f,0x310980df55f15909,1025]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Ja,JA,Ji,Jb,JQ,Jc,Jg],[Ja,0xcccc0c0c00000000,Jd,Jb,Jc,Je,KV],[Ja,Kn,Jd,Jb,Jc,Jf,Je],[Ja,0xccccc0c000000000,Jd,Jb,Jc,Je,QJ],[Ja,Ju,Jd,Jb,Jc,Jf,Je],[Ja,Ju,Jd,Jb,Jc,Jf,Je,Jp],[Ja,Ju,Jb,Jc,Jf,Je],[Ja,Ju,Jb,Jc,Jf,Je,Jp],[Ja,QZ,Jd,Ji,Jb,Jc,Jg],[Ja,QZ,Ji,Jb,Jc,Jg],[Ja,Jd,Kw,Jb,Jc,Jf],[Ja,Jd,Xk,Jb,Jc,Jf,Je],[Ja,Jd,Xl,Ji,Jb,Jc,Jg],[Ja,Jd,K8,Jb,Jc,Je,Jg],[Ja,Jd,Ko,Jb,Jc,Jf],[Ja,Jd,JJ,Jb,Je,Jg],[Ja,Jd,Jv,Jb,J2,Jc,Jf,Je],[Ja,Jd,Jv,Jb,Jc,Jf,Je,Jp],[Ja,Jd,Jv,Jb,Jc,Jf,Js],[Ja,Jd,Jv,Jb,Jc,Jf,JM],[Ja,Jd,Jv,Jb,Jc,Je,KV],[Ja,Jd,Jv,Jb,Jc,Je,Jp],[Ja,Jd,Jv,Jc,Jf,Je,Jp],[Ja,Jd,Ji,0xf0f0ccccf0f0cccc,Jb,Jc,Jg],[Ja,Jd,Ji,Jb,J5,Jc,Jg],[Ja,Jd,Ji,Jb,Q9,Jc,Je],[Ja,Jd,Ji,Jb,JQ,Jc,Jf],[Ja,Jd,Ji,Jb,Ku,Jc,Je],[Ja,Jd,Ji,Jb,J2,Jc,Jf],[Ja,Jd,Ji,Jb,Jc,Jf,Je,Jp],[Ja,Jd,Ji,Jb,Jc,Jf,Vf],[Ja,Jd,Ji,Jb,Jc,Jf,Jp],[Ja,Jd,Ji,Jb,Jc,KE],[Ja,Jd,Ji,Jb,Jc,QJ],[Ja,Jd,Ji,Ki,Jc,Je,Jg],[Ja,Jd,Ji,Jc,Jf,Je,Jp],[Ja,Jd,Ji,Jc,Jf,Jp],[Ja,Jd,0xf0f0303000000000,Jb,Jc,Je,KE],[Ja,Jd,JW,Jb,Jc,Jf,Je],[Ja,Jd,Jt,Jb,Jc,Jf],[Ja,Jd,0xf0f0c0c000000000,Jb,Jc,Je,QI],[Ja,Jd,Vw,Jb,Jc,Jf,Je],[Ja,Jd,JH,Jb,Jc,Jf],[Ja,Jd,Jb,KA,Jc,Jf,Je],[Ja,Jd,Jb,KJ,Jc,Jf,Je],[Ja,Jd,Jb,JY,Jc,Jf],[Ja,Jd,Jb,JY,Jc,Jf,Je],[Ja,Jd,Jb,Kh,Jc,Je,Jg],[Ja,Jd,Jb,J8,Jc,Je,Jg],[Ja,Jd,Jb,Qt,Jc,Jf,Je],[Ja,Jd,Jb,Ki,Jc,Jf,Je],[Ja,Jd,Jb,KL,J5,Jc],[Ja,Jd,Jb,KL,Ku,Jc,Je],[Ja,Jd,Jb,KL,Jc,Jf,Je],[Ja,Jd,Jb,KL,Jc,Je],[Ja,Jd,Jb,J5,Ku,Jc],[Ja,Jd,Jb,J5,Jc,Jf],[Ja,Jd,Jb,Q9,Jc,Je],[Ja,Jd,Jb,JQ,Jc,Jf],[Ja,Jd,Jb,0xfcfcf0f000000000,Jc,Je],[Ja,Jd,Jb,JS,Jc,Jf,Je],[Ja,Jd,Jb,0xfcfcffff00000000,Jc,Je],[Ja,Jd,Jb,Jc,Jf,Je,XP],[Ja,Jd,Jb,Jc,Jf,Je,QH],[Ja,Jd,Jb,Jc,Jf,Je,VC],[Ja,Jd,Jb,Jc,Jf,Js,Jp],[Ja,Jd,Jb,Jc,Jf,JM,Jp],[Ja,Jd,Jb,Jc,Je,KE,0xfffff3f3f0f0f0f0],[Ja,Jd,Qt,Jc,Jf,Je],[Jh,Jd,Q1,Jy,Jb,Jc,Je,Jg],[Jh,Jd,Xo,Jy,Jb,Je,Jg],[Jh,Jd,Jy,Ji,Jb,Jc,Je,Jg],[Jh,Jd,Jy,Jb,Jc,Jf,Je],[Jh,Jy,Jb,J2,Jc,Je,Jg],[Jq,Jd,Q3,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 551) (nx := stop_x_6) (decHints stop_P 1046 [0xdf810749040253df,0x3201750df1010022,0xf503df480df7a2df,0xf1480df2af01192d,0x3df3012df151ff0d,0x920750df303df160,0x5c31212010290102,0x903dfe70df8a2df1,0x9b1e70df281292df,0xe70df7cf81518af1,0x2dfe32df1013df31,0x3acd2f703df88fd3,0x31055f330f5b130f,0xf803df852dff32df,0x5ce43df31d2fac88,0xfe70df385c1df1df,0x1392dfe03df39a2d,0x31222dfe70df7cf8,0xfe42dff42dff03df,0xf19af3a03df1e70d,0xdf8d6f3b03dfc03d,0xdf5b1ef1df3ace70,0x180852df052df322,0x3ac9af5b1d03df38,0xe90df60909090d6f,0x0df3be90df609097,0x020fa2f0d2df06e9,0x713df613df0960df,0x502af810c7f0f0df,0xf09f20909010aaf4,0x6f2813df50500b09,0xdf0fb813dfaf2df3,0x4e1dff4fa13df913,0x82df1ba6f1bf43df,0xf9f0103df9053dfd,0x40dfbf1df09440df,0x3df440df90d13df4,0x6b0bf48ab9d1dfe1,0x3438f1dfaba52df1,0xb2df49b2df8ccdab,0xb92f7f2df6d1df0f,0xdf4b49f8c3552df6,0x3423dfee1df6bde1,0xbd01df6b123df49f,0xf6b102034bf2df16,0xb223df1523df1f1d,0x5f1020316bfb6b16,0x3dfcc0dfaa2dfcd6,0x523df99f8492df42,0xfab3a03df81142df,0x38fc849f1df87f1d,0x7af1df31ac0df131,0x9460606af76af049,0x04041d2df0b23df4,0xdf01c2df40b23df4,0x1dff50df0bd042d2,0xf40baf033df8079e,0x3df464060fb0b23d,0x98f85dbfcbf080b2,0xca1df1bf0b23df40,0x40fc4344bfcc03df,0x23df3fe1df7d0df0,0x2df38f1f30fb0809,0xf443df082ea0dfba,0x703df8cf8bc2df69,0xffc3b52df80b03df,0xcea0df5f1df82f1d,0x78cdea0df467f38f,0xb3d94943bfb90904,0x0606462ab9090473,0xf3f1f05b43434134,0xdfea0df3f1f343f1,0x0dfbbf033df43ca2,0x3d03df803df434ea,0x4ea0dfc52df952df,0xb6f1df3f1df4f1df,0x6b4020316b67fcd5,0x3c0dfda2df020249,0xf10101592df233df,0xdf203df722dfcf2d,0x742df842df46f333,0x0723df48f013c0df,0xb56fe6f823df341d,0xf7bf24c2dfab2df9,0xbf0c1dfdc2dfcc2d,0x123df9b11f8f2df5,0xf0b40f8a0df533df,0x633df123df9b6e1d,0xff91dfe91df733df,0x942df01045456e1d,0xf0923df110f18af1,0xdff8f2ec2df7040d,0xdf2df9f2dff8fec2,0xf223df3b822df85f,0xfa80df32f8af933d,0xdfa33df223df3b1c,0xf0821cfdafcafb33,0xdff33df4c0dfea2d,0x342df043df081692,0x88b808184c0df838,0x0dffa2df0201ab40,0x30109cf14143dfbe,0xbe0dfc3f743df481,0xdf02020824370df1,0xd2df12012b0df0b2,0xf287410101acf083,0x2a1df943df812b0d,0x0df8eb2b0df7a1df,0x040408044d2df02b,0x3df5055d2dfbb2df,0x0a02a0df02a0df24,0x0ed2df80343df105,0x831f23df0faf8108,0x31077f80808050eb,0xdf849d2df0ab0eb8,0x610100bb23df03a1,0x101050104513f0df,0xf0ec00b04a8f8138,0xbb23df0a8f81ad2d,0xf8407bd2df065600,0x2df05cd2df08b0ea,0xdff50df07ff2dfdd,0xfb09e1df6a1df443,0x80df1b2df0826060,0xc8181792df543df8,0xf1442df643df808a,0x80df8133df48623d,0x560ab408ec838088,0xf5b2313c23df8130,0xdf03b42df030ff0d,0x5b1856fd23df3323,0x31ac1c42df31308b,0x5b38af5b430e23df,0xdf6bffc2df3cb2df,0x030e03df903df652,0x733df633df3423df,0x5f313038a0df5b4b,0x23df030013df3135,0x5b4bb33dfa33df35,0xfb391909a93038af,0xf0faf81ed2df0303,0x01ba6f901b0b843d,0x2df0801df0209595,0x0121df21b43df948,0xd42df01582df0101,0x62df922f50b43df1,0xd43df1c43df0150c,0xdf122df153df1230,0xb8f407b401050111,64]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 401 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[QL,Jn,Ja,Jd,Jb,Jc,Jg],[QL,Ja,Jd,Ji,Jb,Jc,Jg],[JG,Ja,Jd,Jb,Jc,Jf,Je],[JC,Jr,Ja,Jd,Jb,Jc,Je,Jg],[JC,JI,Ja,Jd,Jb,Jc,Jg],[JC,Ja,Jh,Jd,Jb,Jc,Je,Jg],[JC,Ja,JA,Jd,Jb,Jc,Jg],[JC,Ja,Jd,Jb,Jc,Jf],[Jl,Ja,Jd,Jb,Jc,Jf,Je],[QN,Ja,Jd,Jb,J2,Jc,Jg],[QN,Ja,Jd,Jb,Jc,Jg],[0x0303000003030000,Ja,Jd,Jb,Jc,Je,Jg],[Vj,Ja,Jd,Jb,Jc,Je,Jg],[Jr,JE,Ja,Jd,Jb,Jc,Je,Jg],[Jr,JE,Ja,Jd,Jc,Je,Jg],[Jr,JE,Ja,Jb,Jc,Je,Jg],[Jr,Jn,Ja,Jd,Jb,Jc,Je,Jg],[Jr,Qe,Ja,Jd,Jb,Jc,Je,Jg],[Jr,JO,Ja,Jd,Jb,Jc,Je,Jg],[Jr,Jj,Ja,Jd,Jb,Je,Jg],[Jr,Ja,Xb,Jd,Jb,Jc,Je,Jg],[Jr,Ja,Jh,Jb,Jc,Je,Jg],[Jr,Ja,Jd,K9,Jb,Jc,Je,Jg],[Jr,Ja,Jd,Ji,Jb,Jc,Je,Jg],[Jr,Ja,Jd,Jb,JY,Jc,Je,Jg],[Jr,Ja,Jd,Jb,Jc,Jf,Je],[Jr,Ja,Jd,Jb,Jc,Je,XQ,Jg],[Jr,Ja,Jd,Jb,Jc,Je,Js,Jg],[Jr,Ja,Jd,Jb,Jc,Je,JM,Jg],[Jr,Ja,Jd,J2,Jc,Je,Jg],[JU,Ja,Jd,Ji,Jb,Jc,Je,Jg],[JU,Ja,Jd,Jb,Jc,Je,Jg],[0x0e0e0e0e0e0e0e0e,Ja,Jd,Jb,Jc,Je,Jg],[JF,Ja,Jd,Jb,Jc,Jf,Je],[JI,JE,Ja,Jd,Jb,Jc,Je,Jg],[JI,Jn,Ja,Jd,Jb,Jc,Je,Jg],[JI,Jj,Ja,Jd,Jb,Je,Jg],[JI,Ja,Jh,Jd,Jb,Jc,Je,Jg],[JI,Ja,Ks,Jd,Jb,Jc,Je,Jg],[JI,Ja,JA,Jd,Jb,Jc,Je,Jg],[JI,Ja,Jd,Xm,Jb,Jc,Je,Jg],[JI,Ja,Jd,Ji,Jb,Jc,Je,Jg],[JI,Ja,Jd,Ji,Jb,Jc,Jg],[JI,Ja,Jd,Jb,Jc,Jf,Je],[VN,Ja,Jd,Jb,Jc,Je,Jg],[0x0f0f0c0c0f0f0c0c,Ja,Jd,Jb,Jc,Je,Jg],[Kc,Jh,Jd,Jb,Jc,Je,Jg],[K1,Ja,Jd,Ji,Jb,Jc,Je,Jg],[K1,Ja,Jd,Jb,Jc,Je,Jg],[JE,Jn,Ja,Jb,Jc,Je,Jg],[JE,Jj,Ja,Jd,Jb,Je,Jg],[JE,Ja,Jh,Jd,Jb,Jc,Je,Jg],[JE,Ja,Jh,Jd,Jc,Je,Jg],[JE,Ja,JA,Jb,Jc,Je,Jg],[JE,Ja,Jd,Ji,Jb,Jc,Je,Jg],[JE,Ja,Jd,Jb,Jc,Jf,Je],[JE,Ja,Jb,J2,Jc,Je,Jg],[0x3030f0f03030f0f0,Ja,Jd,Jb,Jc,Je,Jg],[0x3232323232323232,Ja,Jd,Jb,Jc,Je,Jg],[KG,Ja,Jd,Jb,Jc,Jf,Je],[Jn,Jj,Ja,Jd,Jb,Je,Jg],[Jn,Ja,Jh,Jd,Jb,Jc,Je,Jg],[Jn,Ja,Jh,Jb,Jc,Je,Jg],[Jn,Ja,Jw,Jd,Jb,Jc,Je,Jg],[Jn,Ja,JA,Jd,Jb,Jc,Jg],[Jn,Ja,Jd,Ji,Jb,Jc,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 401) (nx := stop_x_7) (decHints stop_P 1344 [0xe1df58f1df0cb2df,0x76882df786f750fc,0xbfb909097192dffb,0x145f2c1202fb9fb3,0xf62f1dc92df72f2d,0x82f3fb01f0df792d,0x70f1f0df32023af7,0xf22c10101f0f75f3,0xdf4d5ddd82f01f60,0x52f6d16c342f11f0,0x060a8f60fb7c3d5b,0x67af6047f10eb01c,0x0740df6060740df0,0x8f726f6792f740df,0x665f6765f80f63b4,0xaf42df0a020ff7f0,0x10db038f01b063f0,0xc6f85f02620942df,0xf0607afa2f0607af,0x06086f021f7af066,0x8bb72df7cba2f0cb,0xd83f92f221f75af7,0xb11f76fb2f93f3b3,0x0b5f2d34c03034c3,0xb8d61f372df51f03,0xaf9d39ce5fa90df8,0x4c34c34c76f03cb5,0x34f314fa90df34c3,0xfc2fe2fa5f95f04f,0x41f31fa90dfd3fa3,0x3ff3f81f90f7d6c3,0x3f9d38d61fa90dfe,0xd5f71fc5fd6fd2fb,0x90dfc3fe6f76f24f,0xf960df6060ec0cba,0x0960df60b644f791,0xab06ea2df58b0ec6,0x3f60370dfeb6a202,0xf370df6a6370df00,0xa501506af1df06b1,0xbf1df0a050170df0,0xabfcf1df9c1df60a,0x0b0f5f650a0170df,0xba89f0a64f170df6,0x74f0b0a50b4f650d,0x7f22f0b01c65022f,0x60a591df513f0200,0xf1c23f513f051c62,0x03f601b84f91c7a0,0x1cb50df522df17f0,0x5f5f084f9ad07fed,0x626a4fb50df6094f,0xa065061c2a0f0650,0x4f6aba0df252df67,0xaba0df13fb0f22f8,0x0accba0df6a170df,0x06c1f50aed2501ba,0x06263f620250601c,0x694f20202070df46,0x6070df6296060101,0xa202d1f070dffd60,0xf0202eb6062252df,0x227fc0feb6a60617,0xe11df2230dfcc120,0xd92df1dfa2dfa1f1,0xf27fc0f2743f0b1f,0xdfa4f08e92dff92d,0xcc123f37f0201e11,0x11df74fe4f2164f0,0x1ffda3fc2f9af81e,0x6a0ebe11df892f0d,0x106060ff0dfeb060,0xb0f068fff0df043f,0xf0ad0a2dfd4f5601,0x0601c60658f33fb0,0xdf5a0a0eb78f37f5,0xfe4f506c4f50a1a2,0x76042026eca1eb88,0x28fbd479069990df,0x40a41990df98f020,0xdf4928ff4f67faaf,0xcaf909bd92049e91,0xdf7a0a202f91dfbd,0x9228fabdeba7a990,0xfabd0990dfc91df0,0x990dfbdbafa28f57,0x76a61cdafbd2bd90,0x4b3c762b790b062b,0x8c52df1010a1f13c,0xb77f1f01df5afc8f,0x83c13c4b18b0bf48,0xb3c4b1faff01df4b,0xeaf817a1dfca1df4,0xa1df41bf4b1f01df,0x3fc8f877f1f01df6,0x11f4bb8f4d6fd2fb,0x0699f0610ff01df8,0xdf0c90df0390df06,0x0c406390df060390,0x7f06044e1df04064,0xf15f40405f0497f8,0x12df9003f653f753,0x3f753fd40dfe1f7f,0x0dfe1f7d40df0975,0x0df63f96062027d4,0x2692053f927902c9,0x5f9c90df40453f96,0xc90df25f06c90df0,0xa52df952df606202,0x4696f4046920296f,0xd4064096f3b1df06,0x4940640486f9a400,0x06460fd0df06a960,0xb952df24706fd0df,0x3b43b474904748f3,0x8f97a52df606f48f,0x1f6722f74722f794,0x46748f64a7f948fe,0x52df3b1df2b1f476,0x78b06f48b410f3bb,0x8415f3b7c040825f,0x0f06f3bc3fe6f35f,0x0d8f62b3ba60b671,0x3ba6fd0df6763b2b,0x1b763b0b0671e0df,0xfa2abba1b2a1ba6f,0xdf5bf09fa970dff8,0x70df923c1df1b970,0xdf00d06bf970df29,0x404d72df062dff52,0x20f06c1df4040aaf,0x060db0736f505050,0xb0701b8c1df50505,0x25060505f5f00b01,0x05a201b0505a5026,0x0df7bf0490df060a,0xdf07063f00d07049,0x657ff4f0060dfd72,0x060df60060df7bf0,0xdf0dc1df060df060,0x6fc72df0b2df0230,0x8c1dfac1df64f073,0xc1dfeafd3f9bf8bf,0x519f06070b60df5d,0x1b02af02af0a0bbf,0xa2df02b02b0650a0,0x562df462df5b2df2,0x60f5d1df045f045f,0x56d1df07dcbf1dbf,0x022df622df01b02b,0xacd1df505ebf0275,0x02a250f7f601a2df,0x0e1dfb7f5050a5a5,0x606fbf352dfde1df,0xfe1df02dba5dd1df,0x0dfebf020205bf27,0xa9d1df6b0df0b06b,0xf039f6b0dfdb29f0,0xdf00cfc7fdb2db05,0x5e52df162df06162,0xd1df20f02dbdd1df,0xe52df0cb49f5050d,0x92df600d0eb405a5,0x486f062dff52df03,0x01cf404039fbaf40]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jn,Ja,Jd,Jb,Ki,Jc,Je,Jg],[Jn,Ja,Jd,Jb,Jc,Jf],[Jn,Ja,Jd,Jb,Jc,Jf,Je],[JL,Ja,Jd,Jb,Jc,Je,Jg],[Vq,Ja,Jd,Jb,Jc,Je,Jg],[Vq,Ja,Jb,Jc,Je,Jg],[JR,Ja,Jh,Jd,Jb,Je,Jg],[JB,Ja,Jh,Jd,Jb,Jc,Je,Jg],[JB,Ja,Jd,Jb,Jc,Je,Jg],[Qe,Jj,Jd,Jb,Je,Jg],[Qe,Ja,Jh,Jd,Jb,Jc,Je,Jg],[JO,Ja,Jh,Jd,Jb,Jc,Je,Jg],[JO,Ja,Jd,Jb,Jc,Jf],[0x8888cccc8888cccc,Ja,Jd,Jb,Jc,Je,Jg],[0x8c8c8c8c8c8c8c8c,Ja,Jd,Jb,Jc,Je,Jg],[K4,Ja,Jd,Jb,Jc,Je,Jg],[Jj,Ja,Jh,Jd,Jb,Je,Jg],[Jj,Ja,JA,Jd,Jb,Je,Jg],[Jj,Ja,Jd,Ji,Jb,Je,Jg],[Jj,Ja,Jd,Jb,J2,Je,Jg],[Jj,Ja,Jd,Jb,Jf,Je],[Jj,Jd,K9,Jb,Je,Jg],[Jj,Jd,Jb,Je,Js,Jg],[Ja,0xb0b0b0b0b0b0b0b0,Jd,Jb,Jc,Je,Jg],[Ja,Kd,Jd,Ji,Jb,Jc,Je,Jg],[Ja,Kd,Jd,Jb,Jc,Je,Jg],[Ja,Jh,JA,Jb,Jc,Je,Jg],[Ja,Jh,Jd,Jy,Jb,Jc,Je,Jg],[Ja,Jh,Jd,K9,Jb,Jc,Je,Jg],[Ja,Jh,Jd,Ji,Jb,Jc,Je,Jg],[Ja,Jh,Jd,Jb,XK,Jc,Je,Jg],[Ja,Jh,Jd,Jb,J2,Jc,Je,Jg],[Ja,Jh,Jd,Jb,Jc,Jf,Je],[Ja,Jh,Jd,Jb,Jc,Je,Js,Jg],[Ja,Jh,Jd,Jb,Jc,Je,Ve,Jg],[Ja,Jh,Jd,Jb,Jc,Je,JM,Jg],[Ja,Jh,Jd,Jb,Jc,Je,Qj,Jg],[Ja,Jh,Jd,J2,Jc,Je,Jg],[Ja,Jh,Jb,J2,Jc,Je,Jg],[Ja,Ks,Jd,Jb,Jc,Je,Jg],[Ja,Jw,Jd,Jb,Jc,Je,Jg],[Ja,0xc8c8c8c8c8c8c8c8,Jd,Jb,Jc,Je,Jg],[Ja,Jq,Jd,Jb,Jc,Jf,Je],[Ja,JA,Jd,Ji,Jb,Jc,Je,Jg],[Ja,JA,Jd,Ji,Jb,Jc,Jg],[Ja,JA,Jd,Jb,Jc,Jf,Je],[Ja,JA,Jd,Jb,Jc,JM,Jg],[Ja,0xcccc0c0ccccc0c0c,Jd,Jb,Jc,Je,Jg],[Ja,0xcccc8888cccc8888,Jd,Jb,Jc,Je,Jg],[Ja,QZ,Jd,Jb,Jc,Je,Jg],[Ja,QZ,Jb,Jc,Je,Jg],[Ja,Jd,Kw,Jb,Jc,Je,Jg],[Ja,Jd,Xl,Jb,Jc,Je,Jg],[Ja,Jd,Xm,Jb,Jc,Je,Jg],[Ja,Jd,QB,Jb,Jc,Je,Jg],[Ja,Jd,Ko,Jb,Jc,Je,Jg],[Ja,Jd,Q1,Jb,Jc,Je,Jg],[Ja,Jd,Jv,Jb,Jc,Jf,Je],[Ja,Jd,Ji,Jb,JQ,Jc,Je,Jg],[Ja,Jd,Ji,Jb,J2,Jc,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 401) (nx := stop_x_7) (decHints stop_P 1349 [0x162df162df0cb2df,0xdf0dbfbffbf5020f,0x07079e1df5050860,0x262df49f9e1df36f,0x720270706e1df08f,0x7f0202cd1df811df,0xe1df8c1df74f0cfb,0xf811df4dddee1df6,0xa1dfe3fbe1df7e1d,0xf08b362df3a2df06,0x3f2cf43b5dc7f045,0xd52df06515f01cff,0x02b2f1df1f1df02b,0x53ba0860df3f1df5,0x0df0d90df067f1df,0xf3b753b7f1df60d9,0x1b38f1b38f3bd90d,0x5091b0bba1b3cfa0,0xa770dfef1dfa0a0a,0x1df770df9d1df59f,0x02002df770df90ff,0xc92f7f951db29fa2,0xf4cff8fa279fa020,0x1df0a870df2a870d,0x29f902dfa0ca0aef,0xf802df85f602df0c,0x69f740a0a202702d,0xf02020ca870df20f,0xa0a0a00c0870df5c,0xf0b02df4870df0c0,0xb7d7f6cf0c20c4c6,0x7f08cfbb71becf7b,0x052df021b672b750,0xcf1b61b5038f01ba,0x60a020506501b268,0xf5013f25238f01b2,0xff72df79cf505013,0x23f29cf9c78b812d,0x712dfbcf9cf0facf,0x05a506027a1df04f,0x27202b0a2b71c275,0xf1b812df2b22b22b,0xb7a22df082dfc32d,0xf9c22df8cfb22df1,0x5cf4cf0a9f901c84,0x084f9e12df0e40df,0x90c9fe40dfebfb9f,0x271b02b0ccfe40df,0xb9f01b0df03fa9f0,0xf700f01b0df222df,0x0a9f912df700f700,0xdf94fc9fc91df98f,0xf7d0fe1f7d0f7222,0x1b02dcfd0f7d0fe1,0x2df0501ce12df070,0xc79c02b822df5772,0xfa4f0ccffcf79c79,0x2dfcd1df770f122d,0xdcffaf14f922df32,0x7ed5b22dfbb7bb2b,0xf2bbb72b7e22df2b,0xf71f1df2bad0c22d,0x70b272fcf2b72bd9,0x0400f4274022b22b,0x2bd48b0df912df02,0x0b02df400f48b0df,0xb0df290a41532df4,0xba27a02332df4948,0x0d08b0dfa9f09201,0xa0d0cabba8b0df2a,0x1e7f0d20d908b0df,0x0f11dfb9f092a7a0,0xdba6a7a2a7a570df,0xf932dff11df570df,0xf2570df9a2f0a32d,0xdf091b01be9f570d,0x5a501b2a50a6fa22,0xf091b0501b38f01b,0x61b50a5021cab22d,0xf8b2df72501b38f0,0xc9f2020203c1df00,0xdf2746f0d167a0df,0x32df400fff1df7a0,0x63fb02df4602df7f,0x67fa652df152df01,0x9fa32df932df9060,0x6263f67a0df263f3,0x0d32df63fe32df60,0x8f6595062601b91b,0xf02af1df920501b3,0x0df0ba0df506b60d,0xb60df44f342df0b6,0xbf279b2df02442df,0x4b0dfccf020209c6,0x18fcc19cff9f0201,0xdf19c002df4b0df2,0xf302df2d1b2df132,0xf802df07742df0e7,0x1852dfd7f6cf702d,0x9f5d1df832df10cc,0x0cfc7fb7f842df2e,0xe42df542df14b0df,0xd32dfe32dfa5f95f,0x20db4b0df25f21f2,0x2df5a010b0fc22df,0x2f1df5a0b0f7cf01,0xfd8f06142df042df,0xdba42dff9f501b38,0xa08af0c0a0a02a20,0x646ff32df0adb0a0,0xb42df8af0742df10,0xf5db0a89f5a02a20,0xbc42df842df50646,0x6260df99f902620d,0x60df60607f1df9a0,0x0a0ad42df260df02,0x9f2ab2df02abf1df,0x9f1df650e12df600,0xf902df0959fcf1df,0xf552df452df6b60d,0x2dfb60df20afb60d,0xdff12df062020285,0xa311df27a96f0311,0xf4e1dfa6196f0ca7,0x52df952df311df96,0x52df96f296f80f0a,0xdf022df02020202b,0xf26b4f0af7f500b0,0x232dfbbdf1df0b0d,0x4f0f7f20f0c69f0a,0x52df02550fe52dfb,0x220f97f87f062dff,0xb07262df362df20f,0xbb2df0202b05a501,0x27b07b09c0c1df27,0x01122dfda0df7b20,0x3af2c1acfa62df02,0xda2df862df132df1,0x0df3d1df2d1dfa1f,0x0f1df409c4d1dfda,0xc1df010832df108f,0xbb62df02c1c62dfa,0xa0df6e1df2d62df7,0x41f31f1af662df4d,0xbda0df483f0762df,0x086f0600d0600d0c,0x6f040407932df0a4,0x9202027070e62df8,0x9786f222df911df7,0x64604064ec982df0,0x91df9172df0486f0,0x3a0df7bfa32df90e,0xfe7f086f94911df2,0x01fe9f008f045fb1,0x62df090f072df107,0x62df5a58f1df0cbe,0xdf0a750df0600d0f,0xb02b0a2b060a0750,0x972df0ac06aac061,0x72df3bac06a73bac,0x6020ff42df03baca,0xdf00f0df00f0df75,0x0df070a0b72df0f0,0x0608e0dfd72df08e,0x0fd0df0fd0df06a5,0x2b0601b052dfecf2,0x6e72df5591df02b0,0x1bf72df2b02b02b0,0xf51b6c1fe22df1b7,0xb2b71b2b71b2b7c1,0xc6b8c6b218c6b171,0x22df011df6b8c6b8,0xbcf382df6b8c6b13,0xf102a1df10132df1,0x2df1011df8bf182d,0x1df4482df6b42f66,0x1011df76f8d61f7e,0x1df10f2bf410f77f,0x82df682df282df01,0x3f6b8b77f18d61f7,0x532df408b011df49,0x0bd04172df152df0,0x7f0607f50dfa7f0a,0x2dff50df07982dfa,0x060b82dff50df0a8,0xdf270df6a8f3a1df,0x0df07982df090070,0x2df270df0c82df27,216]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Ja,Jd,Ji,Jb,Jc,Jf],[Ja,Jd,Ji,Jb,Jc,Jf,Je],[Ja,Jd,Ji,Jb,Jc,Qj,Jg],[Ja,Jd,0xf0f03030f0f03030,Jb,Jc,Je,Jg],[Ja,Jd,Jt,Jb,Jc,Je,Jg],[Ja,Jd,JH,Jb,Jc,Je,Jg],[Ja,Jd,Jb,0xf0f0fcfcf0f0fcfc,Jc,Je,Jg],[Ja,Jd,Jb,JY,Jc,Je,Jg],[Ja,Jd,Jb,Ki,Jc,Je,Jg],[Ja,Jd,Jb,0xf4f4f4f4f4f4f4f4,Jc,Je,Jg],[Ja,Jd,Jb,0xf5f5f0f0f5f5f0f0,Jc,Je,Jg],[Ja,Jd,Jb,J5,J2,Jc,Jg],[Ja,Jd,Jb,J5,Jc,Je,Jg],[Ja,Jd,Jb,J5,Jc,Jg],[Ja,Jd,Jb,JQ,Jc,Je,Jg],[Ja,Jd,Jb,0xfcfcf0f0fcfcf0f0,Jc,Je,Jg],[Ja,Jd,Jb,Ku,J2,Jc,Je],[Ja,Jd,Jb,Ku,Jc,Je],[Ja,Jd,Jb,J2,Jc,Jf,Je],[Ja,Jd,Jb,Jc,Jf,Je,Vf],[Ja,Jd,Jb,Jc,Jf,Je,Jp],[Ja,Jd,Jb,Jc,Jf,Js],[Ja,Jd,Jb,Jc,Jf,JM],[Ja,Jd,Jb,Jc,Je,KV],[Ja,Jd,Jb,Jc,Je,KE],[Ja,Jd,Jb,Jc,Je,VB],[Ja,Jd,Jb,Jc,Je,QI],[Ja,Jd,Jb,Jc,Je,QJ],[Jh,Jd,Jy,Jb,Jc,Je,Jg],[Jd,Jy,Jb,Jc,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 401) (nx := stop_x_7) (decHints stop_P 572 [0x9b79b79b79bcb2df,0xbdcf411df79b79b7,0xfb82df332df79b79,0x6f6c1dff91dfba2d,0xdfd1fd82dfd32df3,0x2df762df411dfdc1,0x411df76d1df52ff8,0x92df8b411dfb8f8b,0xfb8f24f71f592df0,0xdafcaf0e7f47411d,0xe62df6d04fde32df,0x06f3b10f48b1cf3b,0x5fc5f492dfe82df4,0xdf6090978b06f3bd,0xf16f3bfca72df972,0xa0a7292dffc6fc26,0x3b56f3b56f70a0a0,0x632dfd9f00f3b56f,0xdf042df0a691df0a,0xb2b3b2b58f33f142,0x46f7892df2b3b2b3,0xdf7c4f46f56c4f0a,0xb040df3b040dff62,0x2df040df3b040df3,0x606790df06a6a7b9,0xf02020623b790df7,0x2dfaeb0b11df522d,0xf4a0a0a0aabf0625,0xfeb606462674c50d,0xff92dfeb2eb6b11d,0x0622df676260e92d,0x6860df07606a6065,0x860df60eb65392df,0x2b7623a2df860df2,0x619f5622b76253f2,0x452df08a2dfec070,0xfec0ec6982df0a07,0xf0629a2dfec07a2d,0xf342df5d11df722d,0x0982df519f06552d,0x52df04a2dfec0ec6,0xff50df0ec5060756,0x07060ba2df50aa2d,0xca2df2f0df0ec606,0xf8a2df2ec6bbf060,0xf0c11df822df5691,0x0df0bbf560af442d,0xfc11df60c82df614,0x0f6f0b07a2df5a2d,0xf8182df018f852df,0x2df6a2dfd82df0e2,0xc079a2dff2f54f7a,0x0131ee1dfc62df0e,0xf05e8fa92dff82df,0x30f330f0850df03a,0x922dfe01df3830f3,0x0f032712df2b2df3,0xaf8e42df542df033,0xcbf31afe01df9bf9,0x1df2cf3b2df072df,0x72df572df672dfbe,0x04f1df1d30772df8,0xfe01df5f1df6f1df,0xd3782df682df282d,0xf092dfe82dfc8f89,0x5f8b2f3592df492d,0xf3ace01dfc8f10f3,0xcf3bb2f735af9d76,0x5fa62df37f0f9f7f,0x2df382df3f1df3b7,0xf892dfca1df34f2b,0xdfe4f0842df7b01d,0x8fdbf82fd62dfb62,0x81f3b2df482df3b0,0x42df73afb92df1bf,0xdf3bbc272df47f29,0xdf70a0a73b76f582,0xdf192df3b3aface1,0xf73bf32f4b2df692,0x9c2b3b2b78f0a42d,0xdf3b0b88f0c42df7,0xd42df73b4bf0b992,0x92df3b40f472df26,0x0aa6f01ba3b65af2,0xfaa70df79fa7a3cf,0xdfa70dffe1dfab2d,0xb50a6f7b2df096b2,0xdf0a70df98b2df01,0x2b75a0a09b2dfa70,525851130479]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 156 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[QL,Ja,Jd,Jb,Jc,Je,Jg],[JC,Ja,Jd,Jb,Jc,Je,Jg],[Jr,Ja,Jd,Jb,Jc,Je,Jg],[JI,Ja,Jd,Jb,Jc,Je,Jg],[JE,Ja,Jd,Jb,Jc,Je,Jg],[Jn,Ja,Jd,Jb,Jc,Je,Jg],[0x4444444444444444,Ja,Jd,Jb,Jc,Je,Jg],[Qe,Ja,Jd,Jb,Jc,Je,Jg],[JO,Ja,Jd,Jb,Jc,Je,Jg],[Jj,Ja,Jd,Jb,Je,Jg],[Ja,Jh,Jd,Jb,Jc,Je,Jg],[Ja,JA,Jd,Jb,Jc,Je,Jg],[Ja,Jd,K9,Jb,Jc,Je,Jg],[Ja,Jd,Ji,Jb,Jc,Je,Jg],[Ja,Jd,Jb,XK,Jc,Je,Jg],[Ja,Jd,Jb,J2,Jc,Je,Jg],[Ja,Jd,Jb,Jc,Jf,Je],[Ja,Jd,Jb,Jc,Je,Js,Jg],[Ja,Jd,Jb,Jc,Je,JM,Jg],[Ja,Jd,Jb,Jc,Je,Qj,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 156) (nx := stop_x_8) (decHints stop_P 678 [0xa1df05f3b45f736f,0x70a0a75bf3af78bc,0x73b3af40f3b3af1d,0xb7e0f78bc91dfcaf,0x0f70c1df76f78b7b,0xf32f3b76f73dbc05,0x6762f1c6c76f3b76,0xdf21f6e0f72fa1c7,0x6785f5d6a21df140,0xa75f1c18f15f92f7,0xf1c6da21df42f61c,0x21f672fa18f52fc6,0x2faa21df2c70ff0f,0x18fbc82f618f01fa,0xf753f11f18fa21df,0xf4d2a1dfc3f5d653,0x7dd3f201df79afd6,0x53f753f753f10f8b,0x2f10f7b3f201df76,0x3f7e6f201dfc2f6d,0xf77dd3f201df10fa,0x1b0e3f10f3b10f32,0x140df71f01b07070,0xf0821dfe0f51f90f,0x02d30dfdaf0707a5,0x060df2821df41f02,0x70ff0f71f51f90f0,0x1dfd30df31fb5f2c,0xf2d30dfc2f061f82,0xf071b071b08dd30d,0x1df81f4de1f91fa5,0x08f45f9d0301df59,0xe2f301df72027070,0x31f01f34fe5f0db2,0x8fa3f44f0251d79d,0xf71b754ff2f08f20,0xabb2b7bbe0fc1f25,0xdf7bb2b7bb2b75a0,0xb7bbe0f71b94f3a1,0xb2b42f007f74fbb2,0x1df84fa8f7bb2b7b,0x13f72bbbe0f17f3b,0x2b7bb2b7bb2b52f0,0x4fb4f74fb0fbb23f,0xfe2f7a0f41f6dada,0xcd50dfb3f7edd50d,0xb6c1df09f758f1bc,0x1bac4f1b7abb14f1,0x7f1be0fa4f07fc0f,0x18f72fa230df13f3,0x1fe0fd30df51f90f,0xff5f7a7e4ffdabbb,0x88f78fd4f230df64,0x3fae0f51f90f72fa,0xf230df34fe5f68f3,0xdfd2f50f47f27fe0,0xb043f230dfe0f230,0xdf7202707a71b071,0x5f0fda7cb2a0fa11,0x9d0a11dfc5f05da3,0xb5f0a033fa45f08f,0xfa11df45f9d0798f,0xf245fe6f3d057ff4,0xc4fb0fbb7bbbaf45,0x7bb93feaf2b775f5,0x0f7bb2b7bb2b7e0f,0x0f700f700f700f70,0x8b7ed711df700f70,0x80f06f7a1dffdd1f,0xffaf27fa5f95f83f,0x57ff4f711df61f82,0xf711df78b44f40f7,0xf7711df8b10f7dd3,0xb8f8b3b8b7dd3f0b,0x91df06c0f7bb777f,0xf7bb2b7bb5024f76,0x0701b0627bb2b7e0,0xd4f50ad721df701b,0xdf71f021f688f78f,0xf21f18f65071fd30,0xdf140df60faf721d,0xf07a7f97f87f0721,0x2bf140df4d0dd760,0xc79cd8f140df23bf,0xccc021df79c79c79,0x8f43f23f16f79c79,0xbfaaf021df8d11fd,0xf2f26f7bafd5f2d4,0xe8f6a1df021df54f,0x3f6c777fb8fb2f7c,0x7f7b4fbb8b021dfe,0xf3bf6f2b67fc6f03,0xb3be0f7bb2bf3f1b,0x2f568f78bf8f16f2,0x3b850df708f98f7a,0x0df3b850df04fc8f,0x3c1df850df726f85,0x91df7e91df0647f7,0xf0bf3b5af03fa1ff,0x006bf5af3b5af710]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Ja,Jd,Jb,Jc,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 31 [0x0f6c70f3d5dbb62f,0x0df7c42fbb921df6,0x921df32f2d2cdda4,0xfa40df50f1d52f4d,0xdfbc40f6df0f921d,0x01fa40df921dfa40]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3318285277468879584
def wit : Circuit := ⟨[⟨.or, [0,1]⟩,⟨.and, [0,3]⟩,⟨.and, [1,2]⟩,⟨.and, [4,5]⟩,⟨.not, [9]⟩,⟨.and, [2,10]⟩,⟨.and, [1,9]⟩,⟨.or, [7,12]⟩,⟨.not, [8]⟩,⟨.and, [14,13]⟩,⟨.or, [11,15]⟩,⟨.or, [6,4]⟩,⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 5) (p1 := 53) (p2 := 61) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_132975__k13

theorem PEqualNP.Outside.V_meta_132975__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3318285277468879584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3318285277468879584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132975__k13.upper, PEqualNP.Outside.V_meta_132975__k13.lower⟩
