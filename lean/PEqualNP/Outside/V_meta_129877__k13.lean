import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129877__k13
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


def wBank : List (List Nat) := [[0xf0f00000f0f0000,0xffffffffaaaaaaaa,0xcccccccc,0xff0fff00ff0fff00,0xffff0000ffffcccc,0xf0f00000f0f00000,0xc0c0c0c0c0c0c0c0,0xcfcfcccccfcfcccc,0xfffff0f0fffff0f0,0xf0f00000f0f0,0xf000f000f000f0,0xff000000ff0000,0x44444444,0xffff000033330000,0xf000f000f000f000,0xcccccccc88888888],[0xccccfcfcccccfcfc,0xffffccccffffcccc,0xffffaaaaffffaaaa,0xfcfcfcfcfcfcfcfc,0xaaaaaaaaeeeeeeee,0xcccccccc00000000,0xf0ff0f00f0ff0f0,0xf0f00000f0f0c0c0,0xff0f0000ff0f0000,0xf000ff00f000ff00,0xffff00000000,0x5555555500000000,0xffccffccffccffcc,0xaaaa0000aaaa0000,0xc0c0ccccc0c0cccc,0x3333000033330000],[0xffff0000ffff4444,0xffaaffaaaaaaaaaa,0xffffffffffff0000,0xf000f0f0f000f0f0,0x3030303030303030,0xff00fff0ff00fff0,0xff00ff00,0xaa00aa00aa00aa,0xffffff00ffffff00,0xff000000ff00,0xcccc0000cccc,0xffff000000000000,0xa0a0a0a0a0a0a0a,0xf0f0c0c0f0f0c0c,0xaaaa0a0aaaaa0a0a,0xaaaaaa00aaaaaa00],[0xfff0fff0fff0fff0,0xcccc0000cccc0000,0xf0f0f000f0f0f00,0xcc00cc00,0xf0f0f0f0b0b0b0b0,0xa0a0a0a0a0a0a0a0,0xf0faf0faf0faf0fa,0xeeeecccceeeecccc,0xffffaaaa,0xff00ff0033003300,0xffff0000aaaa,0xffff0000,0xffffffff0000ff00,0xff00ff0000000000,0xffcfccccffcfcccc,0x5555000055550000],[0xf3f3f0f0f3f3f0f0,0xc0c0f0f0c0c0f0f0,0xf5f50000f5f50000,0x4444cccccccc,0xcccccccc00cc00cc,0xffff0000ffffcc00,0xff00ff00ff00,0x4444444444444444,0xffffffffffffaaaa,0x5500550055005500,0xfcfc0000fcfc,0xf0c0f0c0f0c0f0c,0xfcfc0000fcfc0000,0xffff00aaffff00aa,0xff550000ff550000,0xff0fff0cff0fff0c],[0xaaaa0000aaaa,0x303000003030000,0xf0fff0f0f0fff0f0,0xf0f0f000f0f0f000,0xcccc0c0ccccc0c0c,0xff000f00ff000f00,0xff33ff00ff33ff00,0xaaaafafaaaaafafa,0xf0f00000f0f04040,0xffff4444,0xcccccccc00004444,0xffffffff00004444,0xffff0000bbbb0000,0xffff0000aaaa0000,0xffffaaaa00000000,0x5050505050505050],[0xffff0a0affff0a0a,0xecececececececec,0xf0000000f0000,0xa0a00000a0a0000,0xfafaf0f0fafaf0f0,0x5555550055555500,0xa0a0aaaaa0a0aaaa,0xf0c0f0c0f0c0f0c0,0xc0c0c0c080808080,0xf0f0c0c0f0f0,0xf0f0f0f030f030f0,0xfafafafafafafafa,0xffff4444ffff4444,0x55550000,0xaaaaaaaaffffaaaa,0x5555555555550000],[0x88888888cccccccc,0xeeeeeeeeaaaaaaaa,0xffff5555ffff0000,0xffffaaaaaaaaaaaa,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xf3f0f3f0f3f0f3f0,0xf000f000f000f00,0xc0c0fcfcc0c0fcfc,0xc0c00c0cc0c00c0c,0xff0ffff0ff0ffff0,0x3f3f30303f3f3030,0xcececccccececccc,0xff0aff00ff0aff00,0xff0fcc0cff0fcc0c,0xffcc0000ffcc],[0xf000fa00f000fa,0xf0f0fafaf0f0fafa,0xfcccfcfcfcccfcfc,0x5050f0f05050f0f0,0xff03ff00ff03ff00,0xcccfcccccccfcccc,0xf050f050f050f050,0xf0f3f0f0f0f3f0f0,0xff30ff30ff30ff30,0xffff00f0ffff00f0,0xfc00fc00fc00fc,0xff00cc00ff00cc,0xff00f000ff00f0,0xfcfcccccfcfccccc,0xf0f0c0c0f0f0c0c0,0xc0c0c0c000c000c0],[0xf0f04040,0xf0f0f0f0,0xf000f0c0f0c0f0,0x30303030f0f030f0,0x40404040,0xc0c0c0c0,0xcc00cccccccc,0xaaaaffaaffaaffaa,0xffffffffaaaa,0xa0a0a0a0e0e0e0e0,0xcccccccc0000cc00,0xffffaaaa33332222,0xcccc00cccccc00cc,0xcccccccccccc0000,0x444400004444,0x5500ff00ff00],[0xff00ff000000ff00,0xffffffff0000,0xcccc8888cccc8888,0xeeeeaaaaeeeeaaaa,0xcccc,0xcc00cc00cc00cc00,0xffff00ff00000000,0xff000000ff000000,0x33003300ff00ff00,0x4444444400000000,0xffffccccffff0000,0x8a8a8a8a8a8a8a8a,0xf2f2f2f2f2f2f2f2,0xaf00af00af00af00,0xa0f0a0f0a0f0a0f0,0x5544554455445544],[0xf0fffc00f0fffc,0xf0000f00f0000f00,0xcfcffcfccfcffcfc,0xf3f0c0c0f3f0c0c,0xfff0f0c0fff0f0c,0xf000f0faf000f0fa,0xff0f000aff0f000a,0xeeceeecceeceeecc,0xff0eff0cff0eff0c,0xaaf0fa00aaf0fa,0xc0cccc00c0cccc,0xcc00fc00cc00fc,0xcf00cc00cf00cc,0xff000a00ff000a,0xc0cfcfc0c0cfcfc,0xe0e0c0c0e0e0c0c],[0xf030f000f030f00,0xf0500000f050000,0xf0f000a0f0f000a,0xf000f300f000f300,0xf0f0f0c0f0f0f0c,0xf3f00000f3f0000,0xfaf00000faf0000,0xfaf00aa0faf00aa,0x2a2a0a0a2a2a0a0a,0x30ff303030ff3030,0x33f300f033f300f0,0x8888a8a88888a8a8,0x8a8a88888a8a8888,0xaa0aaa00aa0aaa00,0xf0c0f0f0f0c0f0f0,0xf0f0fffcf0f0fffc],[0xf0f30000f0f30000,0xf0fa0000f0fa0000,0xf0fa00aaf0fa00aa,0xf0fff0fcf0fff0fc,0xfc00fcfcfc00fcfc,0xff030000ff030000,0xff55f050ff55f050,0xfff5f0f0fff5f0f0,0xff00ff30ff00ff30,0xff00fffcff00fffc,0xccccccfcccccccfc,0xe0e0c0c0e0e0c0c0,0xf0000000f0,0x303000003030,0xfff00000fff0,0x30003000300030],[0x33000000330000,0xf0000000f00000,0xa0aaaaa0a0aaaaa,0x3030000030300000,0x3330333033303330,0x3333303033333030,0x3333330033333300,0x5f5f00005f5f0000,0xaaaaa0a0aaaaa0a0,0xccfcccfcccfcccfc,0xccffccccccffcccc,0xcfcf0000cfcf0000,0xf0f05050f0f05050,0xffcc0000ffcc0000,0xfff00000fff00000,0xfff0ff00fff0ff00],[0xfffcfffcfffcfffc,0xffff3030ffff3030,0xffffa0a0ffffa0a0,0xfffffcfcfffffcfc,0xffffffccffffffcc,0xfffffff0fffffff0,0x3030303070707070,0xcccccccc8c8c8c8c,0xaaaaaaaaeaeaeaea,0xfafa0000fafac8c8,0x4040c0c0c0c0,0xc000c0c0c0c0,0xffff55550000,0xffff5555aaaa,0xffff0044ffff4444,0xcccc00cc],[0xcccc8888,0xeeeeaaaa,0xff00ccccffcc,0xffaa0000aaaa,0x44004444444444,0x33332222ffffaaaa,0x44004400ff00ff00,0xcccc00cccccccccc,0xcccccccc8888cccc,0xccccffcc0000ff00,0xf0f000f0f0f0f0f0,0xffffffff0000cc00,0xffffffff3300ff00,0xaaaaffaaaaaaaaaa,0xcc88cc8888888888,0xeeaaeeaaaaaaaaaa],[0xffffffaaffffaaaa,0xff00,0x555500000000,0xcc000000cc00,0xcccc00000000,0xff0000000000,0xcc00cccccccccc,0xffffff00000000,0x3300ff003300ff00,0x3333ffff00000000,0x33ff33ff00000000,0xaaaa0000ffff0000,0xaaaaffff00000000,0xaaaaffffaaaaaaaa,0xbbbbbbbb00000000,0xcc00cc0000000000],[0xcccc0000cccccccc,0xff000000ff00ff00,0xff00ff00ff000000,0xffff0000ffffff00,0xffffcc00ffffcc00,0xffffff00ffff0000,0xffffffff44444444,0xffffffff55550000,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffff000000]]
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
def n0_d2_0 := decStates n0_I wBank 9 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x2c2c2c2c2c2c2c2c
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,0x20]
def n1_QM : List Nat := [1,2,0x10,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2e2e2e2e2e2e2e2e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x20]
def n2_QM : List Nat := [1,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d2_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 := lowSearch n2_B n2_l2 (by decide +kernel)

def n3_T : Nat := 0x3e3e3e3e3e3e3e3e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x10,0x20]
def n3_QM : List Nat := [1,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 7 5 3 8 0x1249 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x6e6e6e6e6e6e6e6e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20,0x40]
def n4_QM : List Nat := [1,0x10,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 7 5 3 8 0x1249 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x7e7e7e7e7e7e7e7e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20,0x40]
def n5_QM : List Nat := [1,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 3 6 2 4 0x555 0xfff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0,11,7,1,2,9,6,10,15,8,3,12]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d2_0 := decStates n5_I wBank 9 3 [0xac16ab1c753a14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
def n5_x2 := toC16 n5_d2
set_option maxHeartbeats 0 in
theorem n5_len2 : 3 = n5_d2.length := by decide +kernel
def n5_d3_0 := decStates n5_I wBank 9 3 [0x3a8f3a0f160f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 3) (nx := n5_x2) (decHints n5_P 4 [0x21]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
def n5_x3 := toC16 n5_d3
set_option maxHeartbeats 0 in
theorem n5_len3 : 3 = n5_d3.length := by decide +kernel
def n5_d4_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4_0 : LevelN true n5_T 4 n5_d4_0 := levelStep_fast (nl := 3) (nx := n5_x3) (decHints n5_P 12 [0xba9280176543]) n5_cfg n5_l3 n5_len3 rfl (by decide +kernel)
def n5_d4 : List (List Nat) := n5_d4_0
theorem n5_l4 : LevelN true n5_T 4 n5_d4 := n5_l4_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 := lowSearch n5_B n5_l4 (by decide +kernel)

def n6_T : Nat := 0x8e8e8e8e8e8e8e8e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x80]
def n6_QM : List Nat := [1,0x10,0x20,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x20,0x80]
def n7_QM : List Nat := [1,2,0x10,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d2_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 := lowSearch n7_B n7_l2 (by decide +kernel)

def n8_T : Nat := 0x8ee08ee08ee08ee
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n8_B n6_B n6_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0]],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x800]
def n8_QM : List Nat := [1,0x10,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d4_0 := decStates n8_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 2 [0x3e0]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 := lowSearch n8_B n8_l4 (by decide +kernel)

def n11_T : Nat := 0xafe0afe0afe0afe
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n11_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d3_0 := decStates n11_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 0 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x2acc2acc2acc2acc
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n12_B n1_B n1_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,0x40,0x80,0x200,0x800,0x2000]
def n12_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x1000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d4_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x5e0]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 := lowSearch n12_B n12_l4 (by decide +kernel)

def n13_T : Nat := 0x2aec2aec2aec2aec
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n13_B n5_B n5_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000]
def n13_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d5_0 := decStates n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 2 [0x8fe0]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n15_T : Nat := 0x3efe3efe3efe3efe
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n15_B n3_B n3_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n15_QM : List Nat := [1,0x100,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x5e0]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0x3ffe3ffe3ffe3ffe
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n16_B n5_B n5_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1],[1,2],[2],[2,1],[1,2,1]],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000]
def n16_QM : List Nat := [1,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d5_0 := decStates n16_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0xcfe0]) n16_cfg (LevelN_nil true n16_T 4) rfl rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 := lowSearch n16_B n16_l5 (by decide +kernel)

def n17_T : Nat := 0x6eea6eea6eea6eea
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf000f000f000f000,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n17_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n17_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n17_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 12) n17_B n0_B n0_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(0,[(3,0,2),(2,1,3)]),(0,[(0,0,1)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n17_QM : List Nat := [1,4,0x10,0x100,0x1000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 7 7 63 10 6 64 0x41041041041041 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0,1,3,2,7,4,6,5,8,12,10,9]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d4_0 := decStates n17_I wBank 9 3 [0x61b5697c9c6a5f2b,0x15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 7 [0x2777320]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxHeartbeats 0 in
theorem n17_len4 : 3 = n17_d4.length := by decide +kernel
def n17_d5_0 := decStates n17_I wBank 9 2 [0x6a3e5f1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 3) (nx := n17_x4) (decHints n17_P 48 [0x9283332214500511,0x6006111225151114,0x2126164111233214]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
def n17_x5 := toC16 n17_d5
set_option maxHeartbeats 0 in
theorem n17_len5 : 2 = n17_d5.length := by decide +kernel
def n17_d6_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l6_0 : LevelN true n17_T 6 n17_d6_0 := levelStep_fast (nl := 2) (nx := n17_x5) (decHints n17_P 16 [0x29e00b33a41181e0,0x131]) n17_cfg n17_l5 n17_len5 rfl (by decide +kernel)
def n17_d6 : List (List Nat) := n17_d6_0
theorem n17_l6 : LevelN true n17_T 6 n17_d6 := n17_l6_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 7 := lowSearch n17_B n17_l6 (by decide +kernel)

def n18_T : Nat := 0x808a808a808a808a
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,0x80,0x8000]
def n18_QM : List Nat := [1,4,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d3_0 := decStates n18_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 0 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 := lowSearch n18_B n18_l3 (by decide +kernel)

def n19_T : Nat := 0x8eee8eee8eee8eee
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n19_B n6_B n6_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0],[0,2],[2]],[1,2,3,5,6,7,9,10,11,15],[0,4,8,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x8000]
def n19_QM : List Nat := [1,0x10,0x100,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d4_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0x2e0]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0xaaecaaecaaecaaec
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d3_0 := decStates n20_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 0 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 := lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0xacccacccacccaccc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n21_B n7_B n7_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[2]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d3_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 1 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 := lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0xacecacecacecacec
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 := lowSearch n22_B n22_l3 (by decide +kernel)

def n23_T : Nat := 0xeafceafceafceafc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n23_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n7_B n7_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n23_QM : List Nat := [1,2,0x100,0x400,0x1000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0,1,4,3,2,10,7,5,8,6]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d2_0 := decStates n23_I wBank 9 1 [0xec4922]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 1) rfl rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxHeartbeats 0 in
theorem n23_len2 : 1 = n23_d2.length := by decide +kernel
def n23_d3_0 := decStates n23_I wBank 9 4 [0x71e0e12498927726,0x1d86d5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 1) (nx := n23_x2) (decHints n23_P 2 [0x32]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxHeartbeats 0 in
theorem n23_len3 : 4 = n23_d3.length := by decide +kernel
def n23_d4_0 := decStates n23_I wBank 9 4 [0x60f84c7c923c771f,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 4) (nx := n23_x3) (decHints n23_P 13 [0x7021386200345]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxHeartbeats 0 in
theorem n23_len4 : 4 = n23_d4.length := by decide +kernel
def n23_d5_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 := levelStep_fast (nl := 4) (nx := n23_x4) (decHints n23_P 15 [0x3151649414712ae0]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 := lowSearch n23_B n23_l5 (by decide +kernel)

def n24_T : Nat := 0x8eeeeee08eeeeee
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,27,31),(3,17,25),(4,9,25)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 16) n24_B n8_B n8_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[0],[0,3],[3]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,27],[0,4,8,12,16,20,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x8000000]
def n24_QM : List Nat := [1,0x10,0x100,0x1000,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n24_d5_0 := decStates n24_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0xae0]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 := lowSearch n24_B n24_l5 (by decide +kernel)

def n25_T : Nat := 0xaeafcfc0aeafcfc
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,21,29),(4,1,17)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,4,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x55005500550055,4,[1,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0x3300330033003300,4,[0,2,4],false),(0xf000f000f000f00,3,[0,1,4],false),(0xf000f000f000f,3,[0,1,4],false),(0x2222222222222222,4,[4,2,3],false),(0x33003300330033,3,[0,2,4],false),(0x2200220022002200,3,[2,4],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n25_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 1) n25_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 9) n25_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 18) n25_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 8) n25_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n25_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n25_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 9) n25_B n0_B n0_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(3,[(3,2,3)]),(3,[(1,2,3)]),(10,[]),(3,[(3,2,3),(3,0,3)]),(11,[]),(3,[(3,2,3),(1,1,4)]),(12,[]),(3,[(3,1,3)]),(3,[(3,1,3),(1,2,4)]),(3,[(1,1,3)]),(3,[(1,1,2)]),(3,[(3,0,3)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,27],[0,1,8,9,16,18,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n25_QM : List Nat := [1,2,0x100,0x200,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 22 22 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[6,5,0,3,1,2,4,9,12,7,10,22,25,23,24,26],[27,28,33,11,15,8,31,29,30,21,34,32,16,13,14,18],[38,37,35,39,36,17,20,19]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n25_d4_0 := decStates n25_I wBank 9 6 [0x15846002981c1455,0x1caa180e958461d,0x1f060aa03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 3 [0x1c19]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxHeartbeats 0 in
theorem n25_len4 : 6 = n25_d4.length := by decide +kernel
def n25_d5_0 := decStates n25_I wBank 9 18 [0x15c3a0a2b0001457,0x2cac000595c100a,0x74005e1f800bc1d,0x17406002b878005d,0x147e5e168fc0e00,0x1007e231b8143a5e,0xe3d080f43037]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := levelStep_fast (nl := 6) (nx := n25_x4) (decHints n25_P 95 [0x6a16661b16690b8b,0x660063b1902b131,0x4b3c9061802c6180,0x1160163109b4b239,0xb73311999713b117,0x39995b1e11b134c2,0xb9b3e0770011773,0]) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
def n25_x5 := toC16 n25_d5
set_option maxHeartbeats 0 in
theorem n25_len5 : 18 = n25_d5.length := by decide +kernel
def n25_d6_0 := decStates n25_I wBank 9 12 [0xfc1637050dc123f,0xfc7c1f1f8907e00,0xfc263f028fc3a3e,0x207e11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_0 : LevelN true n25_T 6 n25_d6_0 := levelStep_fast (nl := 18) (nx := n25_x5) (decHints n25_P 380 [0x2005c00255044405,0x771e033001103702,0x3331e16116000700,0x2b6161616166c2e1,0x1160b73b75e91161,0x10063337c3e10016,0xe090911004b61616,0xc0bb254451b00ab2,0x3a111db30022cb08,0x7070ba005b6b773,0x3013222054451ba,0x451e09720220282e,0x223013709c02054,0x5be4009ac2202208,0x5b007b6111eb69e8,0x808444be51100eb6,0xb62b1e6080808080,0x45454b600666b00f,0x1713372e02027bfb,0x528ab7700777a731,0x2022002022280454,0xe031100330009bc2,0x24845450580283,0xc0079cc0201e2,0x4505002210130303,0x73b8b02024045,0x10130303000a]) n25_cfg n25_l5 n25_len5 rfl (by decide +kernel)
def n25_d6 : List (List Nat) := n25_d6_0
theorem n25_l6 : LevelN true n25_T 6 n25_d6 := n25_l6_0
def n25_x6 := toC16 n25_d6
set_option maxHeartbeats 0 in
theorem n25_len6 : 12 = n25_d6.length := by decide +kernel
def n25_d7_0 := decStates n25_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_0 : LevelN true n25_T 7 n25_d7_0 := levelStep_fast (nl := 12) (nx := n25_x6) (decHints n25_P 41 [0x4cb5454545452542,0xc232324b2bb26b45,0xb7bdb32b1e35b20,0x3b2e31b]) n25_cfg n25_l6 n25_len6 rfl (by decide +kernel)
def n25_d7 : List (List Nat) := n25_d7_0
theorem n25_l7 : LevelN true n25_T 7 n25_d7 := n25_l7_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 8 := lowSearch n25_B n25_l7 (by decide +kernel)

def n26_T : Nat := 0xaeafefc0aeafefc
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x2222222222222222,5,[2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x55005500550055,4,[1,2,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0x3300330033003300,3,[0,2,4],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf000f000f000f,3,[0,1,4],false),(0x33003300330033,3,[0,2,4],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n26_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 1) n26_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 1) n26_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n26_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 18) n26_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n7_B n7_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(3,2,3)]),(6,[]),(7,[]),(3,[(3,2,3)]),(8,[]),(3,[(1,2,3)]),(9,[]),(2,[(0,1,2)]),(1,[(3,2,3),(2,1,4)]),(1,[(3,2,3),(1,1,4)]),(1,[(1,2,3)]),(1,[(3,1,3)]),(1,[(0,1,3)]),(3,[(3,1,3)]),(3,[(1,1,3)]),(3,[(3,0,3)]),(0,[(3,1,3)]),(2,[(3,0,2)]),(0,[(2,1,3)]),(2,[(3,0,2),(1,1,3)]),(2,[(2,0,2)]),(0,[(1,1,3)]),(2,[(0,0,2)]),(3,[(3,1,3),(1,2,4)]),(10,[]),(3,[(1,1,2)]),(1,[(1,1,3)]),(1,[(3,1,3),(2,2,4)]),(3,[(3,2,3),(1,1,4)]),(1,[(2,1,3)]),(1,[(2,1,3),(2,2,4)]),(1,[(2,1,3),(1,2,4)]),(1,[(0,1,3),(1,1,3)]),(1,[(2,1,2)]),(2,[(2,0,1)]),(2,[(0,0,1)]),(1,[(2,1,2),(2,3,4)]),(1,[(2,1,2),(1,3,4)]),(1,[(1,1,2)]),(2,[(3,0,1)]),(2,[(1,0,2)]),(2,[(3,1,2)]),(1,[(0,2,3)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,17,19,21,22,23,25,27],[0,1,8,16,18,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n26_QM : List Nat := [1,2,0x100,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 49 49 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[8,10,0,3,1,5,7,2,4,12,9,22,30,28,27,24],[17,11,34,23,49,18,25,26,35,92,31,20,50,82,78,6],[32,19,120,76,91,63,220,129,54,55,65,56,74,51,83,53],[58,75,81,77,57,66,227,45,140,119,61,62,64,52,90,89],[85,97,59,237,157,136,39,244,86,87,79,84,98,99,88,96],[73,94,93,60,95,130,101,214,141,122,132,128,121,106,112,134],[148,146,147,223,67,69,41,72,80,29,70,100,71,135,180,183],[182,186,184,185,221,124,225,115,197,13,131,222,165,105,104,114],[181,113,111,139,117,116,118,200,212,229,133,152,191,202,187,188],[44,16,33,68,102,158,108,126,103,160,178,193,192,235,37,137],[163,123,198,216,167,224,226,213,201,196,125,210,168,174,173,143],[176,175,179,144,107,190,110,189,195,194,241,228,109,142,150,149],[230,151,231,154,153,164,254,170,203,156,155,219,256,236,257,238],[258,204,206,199,208,233,217,169,215,40,166,211,209,127,138,205],[240,242,243,245,253,251,247,162,249,248,161,38,159,207,15,46],[42,218,145,177,171,172,234,36,239,232,47,21,14,250,252,255],[48,43,246]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n26_d3_0 := decStates n26_I wBank 9 1 [0x64f051]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
def n26_d4_0 := decStates n26_I wBank 9 52 [0x7812650c8781271,0x14d6037019288e03,0xe27800164464b,0x1640610001c43210,0x589a231914c822d,0x782c4d3c858b279,0x14d6216298782c59,0x588e030b11c3216,0x1e82c5301858a67a,0xf564162681c2c4d,0x158327b29ad06eb3,0xbcac2317958062e,0x78ca080c878e218,0x2d46e361194c0605,0x11c064c2380c8447,0x18006475b0dc9a18,0x1546c102c80c2055,0x1c9a4203934067c,0xc0e553e81caa4e,0x15406612a93c0e55,0xdcaab81b95406b7,0x1f8aa110e060ca03,0x1f00caa1c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 1) (nx := n26_x3) (decHints n26_P 2 [0xe9b]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxHeartbeats 0 in
theorem n26_len4 : 52 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 52) (nx := n26_x4) hs n26_cfg n26_l4 n26_len4 rfl
def n26_d5_0 := decStates n26_I wBank 9 192 [0x7800093680ca057,0x12730f0001279,0x24e60300024ce19,0x15c0e00049b40600,0x1289e360496c0609,0x28fe57001289e0b,0x15c46272b81cc45d,0x9cba10139743027,0x17430ba2eae47e07,0x28ae075e17420bb,0xbc145619028ae4b,0x1749a0a2b8d81457,0x1743813051d40e0a,0x15c221c051d47c0a,0x12c1657400dd0280,0x15c5e0b2b0c81657,0x2cba4c0593c6c0b,0x208165d0382cba10,0x144ae192895d7a37,0x1cc65d0198cae03,0x174062c2b8945857,0x2f8b60716174202c,0xfd803f1bafcba05,0x58005b0b0009ec1,0x9000730c8900073,0x20c005b3d800b603,0x1d45e002f0b8005e,0x143c00368643c00,0x780079018780075,0x8c005b20800b608,0x640073098640073,0xd60302800ce08,0x13c1005001ac2605,0x9e4c0013c8400,0x180004f268009e4e,0x15d08002b8940057,0xb6030015cfa00,0x190005b20000b652,0xc00730184c0073,0x40005908000ba08,0x1d4f8002ea14005d,0x140e00368640e00,0xc0e003a81c005d,0xfc6e002e984005d,0x7c5a5d120b4bac2,0x1749e2d2bb0c5a57,0xc8bc1c169740e2d,0xc6457178c8bc65,0x585e050b16d883f,0x5876080b13c2c3f,0x1798e3f630fd8a3f,0x3247e031215c3ec8,0xfc061f2b8603e4f,0x41965d29994bcca,0x17406352b81d985d,0x198ba033315c0e35,0x943a5701b34ae07,0x174201d2e80c3a57,0xb8ba251715c0e1d,0x945c562a0b8b810,0x1780a2f2f0405c5c,0x78aa190f154a62f,0x154a85508904ba03,0x15c32072b894a855,0x8cae1c1195c0607,0x15d9c3b04218b628,0x14b6520296c0605,0xfd9e3f32014b640,0x3487ed11fa1c7ed0,0x3507e082113da63f,0x609ed51f80c2657,0xfc104e279f87e11,0x946ed81bb5c7ed6,0xc3057420ddb237,0x15c60182b8703057,0x440657018dc5018,0x13cae4f1b8200657,0xf410362da1c7611,0x154205502840b2da,0x2147a2508154203d,0x640e55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := n26_g5 (decHints n26_P 329 [0xec10f9bdc00f1cfd,0xbba2f0d92f1cfc9b,0x36e0f5a66d0f1d,0x3d74f0feb1b20f2d,0xbfb603430f01e0f7,0x2f01f3d8888c6886,0x5d34dc2f321f11fb,0x67b3d2ff0f1e86d6,0x75f631f2c1bebe2f,0x7d50f40f7b9c77d,0xa2f34200841f140f,0x10f92f00f09fcfd,0x1dcb0851f061b51f,0xbeb3c28d67b86608,0x1b1b06609028d3c1,0xf2c27d240fa3c38d,0x60966050f0605630,0x2f22636eb3a69c3a,0xdc019d0f4b0a682e,0x31f207b62011ec0d,0x707b67beb20eb1b8,0xd23b3860f2b7861f,0x6637b71f371f67b9,0x36209ad70ff2f068,0x5200312ac85f81f0,0x60691f0b0661f233,0x6686801774b0660f,0x71c3c1e69b8d1e1b,0x1e15d36d4d29d2,0xf0202d2c00145032,0xf2603f606021f211,0x1110156bb98c9311,0x1010]) (by decide +kernel)
def n26_d5_1 := decStates n26_I wBank 9 18 [0x17406072e8140e5d,0xc0e55038f46007,0x1740a372e8ddb65d,0x2087a13339642267,0x1747c182e958265d,0xf87a112b1742288,0x1704a572b154ae56,0x2057]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_1 : LevelN true n26_T 5 n26_d5_1 := n26_g5 (decHints n26_P 28 [0x10111013f757057,0x10111203f010100]) (by decide +kernel)
def n26_d5 : List (List Nat) := (n26_d5_0 ++ n26_d5_1)
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := (LevelN_append n26_l5_0 n26_l5_1)
def n26_x5 := toC16 n26_d5
set_option maxHeartbeats 0 in
theorem n26_len5 : 210 = n26_d5.length := by decide +kernel
def n26_d6_0 := decStates n26_I wBank 9 183 [0xa05f6e8fdb83f,0x17c4e092f814a05f,0x249e2c0497c1609,0x125b00024be00,0x1785c092f874125f,0x24b654049745c09,0x13c123f2a824ae05,0x24ba250495c1009,0xfc943f2b824bc10,0xfc00622fb787e7f,0x9caee01fb7c7e62,0x4e5f0589cae0a,0xfc10272f8144e5f,0x7c145f00028bee1,0x17c300a2f84c145f,0x28be110517d120a,0xc014570e028ae08,0xfc268a2f8a01457,0x90165f0002cbe8a,0x17c460b2f87c165f,0x2cbe520597c0a0b,0x20165f0882cbe13,0x15c600b2b8701657,0x45165f458fc500b,0x144be084617d183f,0x17c00632f9447e00,0xb0be051617c002c,0x17c963f02b88be08,0xbe240016c4800,0x198005f1a800be1f,0x17c3c002e874005f,0x9e190015c0e00,0x4c005f02800be05,0x17c38002f80c005f,0x44005f000fc6000,0x15c50002f820005f,0xb6130016c0600,0x17c5a3f03800ba08,0xa0645f190fc222d,0x90ba051216dc63f,0x17dc83f08890ba13,0x7cbe050f97c821f,0xc03e5f2b07cbe40,0xfc221f2e84c3e5d,0x194bc831fb987ee5,0x17c10352fb9c7e28,0xb87c080e97c0a1d,0xbcbc2f1f021d05f,0x3a47e101f9047e28,0xfc0e3f758fdd43f,0x14be671fa187e23,0x700a5f09814be8d,0x14be110297c0a3f,0x200a4f14014be08,0xfc10052d84c0a5b,0xfc228e2fa387eec,0xfd023f1414cbe53,0x1087e401f9487e36,0x17d1a3f260fcc83f,0xfc303f128fc6013,0x1387e561fa207e03,0x17dde3f770fdda3f,0x3c07e081817c2230,0xfcc03f448fc9a3f,0x3cc7e081fbc87ef1,0xdc4a377a8fde83f,0x1847a071e8407a03,0x70ba1c099746e3d,0x11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 := levelStep_fast (nl := 210) (nx := n26_x5) (decHints n26_P 3275 [0x11bbf01255144415,0x14441501bc611122,0x109f6131180f0155,0x5b89b70ab0101331,0x19d36710f5451ad5,0xf54ab366d0f84c6b,0xe190f95f1861f741,0xf5ba5f94d101cec5,0xd4b0ac5f0b23fb5,0xa0f1e0e5fd5f0019,0x545c1120fdc2d4e0,0x1db544b08f5f733f,0x114db1853fcb43f,0x3f9181173f01163f,0x7771101110188118,0xf61e180f0173fcb1,0x1101110116f91106,0x801011121e126f01,0x9f011881119fcbf1,0x101bc911116f0112,0xf01255144415011,0x3311bc6131122118,0xf1101206e1011101,0x1183f53f1139f36,0x13911106f01149f,0x43f1159fcb110111,0x9f91126f1120163f,0xdb101110129f9114,0xf91e1771159f0175,0x501110119f91139,0x120180f002550444,0x330093f603102220,0xe04b004b0cb4b000,0x233254455d0070f3,0x30222031069f1,0x445060081f1b001b,0x1bc603133120025,0xb46f306009099003,0x5445a66fd9cca1f0,0xda66b62260dbf062,0x101611101544596b,0x79f0100544500110,0x60006089f100ebf,0x8851f88633484640,0xfac63377844681d,0x8801f8033484648b,0xc3300f6778446880,0x66fa3fb1f556f584,0xf63541599f5367fc,0x3b9f50586f076fa9,0x9a16111210254456,0xf13666d6b9611666,0x2f123696f02001c9,0x3668d110b3f368cb,0x101c1f002366a116,0x33266236a363cd9f,0xc886e9fa6f622662,0x1f66f2f6663c3368,0x6336688b3f121e38,0x68bd1e6b6f666339,0x31233613f2e68c2f,0x322321025445000,0x6fb6e9fc6f0060,0xfc3fa1f313a00fb6,0x362016f9f1366e0,0x4cd3f616b3620322,0x1d6f3a31636631f8,0xaf0060230616636,0x300e3f025d50f300,0x22602e6f62602309,0x7d0003360886033,0x8833bc660116611e,0x21e3d3f606063300,0x5445332c1e083d08,0x322300161af12002,0x2000c60060c6fbf,0xa6b3200254450003,0x6b60066b3103003,0xfa2aff3fd1f20030,0x544530f9c0b0e1,0x330004f6033b0c0f,0xfa02ff1f0b3af400,0x5458eb8b71f55b12,0x91f760f5412ff6f4,0x445454507f045db8,0x2cd3002332544515,0xcdcd4af001b31b22,0xb7d1b006f2f61b00,0xb02022f10914f203,0x224e01134f24f220,0xc044ff3f6c17f201,0x540b47f837f727f5,0x45445867f8b57f5b,0x1f0b87f877f754f5,0xf0bd1f8b778b97ff,0xa7f632f1b3b64fc0,0xb2b74fc7f1bb7f6,0xb00b2d1c64f74f1e,0xf75f81e0e7fd7f20,0xf5afe7f84f1b875,0x4fbdaccc7f1bb7f3,0x994f934fa4f996b9,0x4f17c21a74fdd20f,0xc4f02bf7f111ed9b,0xfbd4f20022017c09,0xa66af70fe1fed00b,0xaf01b001b36203a6,0xf25445993a033667,0xcc300220b0c0f0d1,0x101001133aabda,0xe4f3b1e02b0c08f2,0xb18f93660107c16b,0x7f28f667fbbbbeb5,0x42fa7f632f9c8afd,0xff4fc4fb4f3aae4f,0xb02dc4d42fb4f24,0xeda4ff4f220b022,0x2f64f4e00b0000b0,0x71f1e020a07c94f4,0x7b0020b0b57f8b8b,0x7b84ffd8af6af28f,0xec0dd00f7fdd5af,0x20b0c0f038f25445,0x3352f658f648f300,0xf62f000b0b8b122a,0x78f200072f0b0b68,0x254450072f010c,0x33a3aabda88f3002,0x362ca00a13faa001,0x54452c00605f98f1,0x100110131631101,0x1001212110121212,0x12201192e2770,0x1e0c0f6e09af2277,0x233200544522062f,0x69006062e02162,0x21020a8f70115f3b,0xf200100020125f20,0x11001779060300b8,0x3e01e20aaf80f000,0x2f02e20b8f15f077,0x63203b2005445227,0x54451e03b0210230,0x6023322062106100,0x55544150066c0060,0x1541043883552102,0xf070758897f18855,0x6080805f00c8f60c,0x34a0420025445880,0xb088115555b55388,0x1d8f45452bbaf5b3,0x1cb01ee54db3b054,0x8b5f1011e81e01e8,0x60601fe5043b01e,0x35f8c2f1e81e01e8,0x408883d2e818f00,0x88898f0045f681e,0xb145154145883d08,0x31631121180f012c,0x1914b15f11102102,0x11145454b004b44f,0x12212e04b04b14b0,0x4545600020023603,0x2602322300601e1,0x100600600454562e,0x2454532232602160,0x21e00b0002c0f00,0x50b000b1e136032a,0xb00b00b00b00454,0x1220360320b022e0,0xf911cf45154145,0x9e6f6112122cf102,0x613103311bc61311,0x3531439d3fc3f111,0x3551b2f120255154,0x5176f88caf101344,0x1031231324515414,0x22311b2feaf11daf,0x1021e1016faf1013,0x10163020ed4b1112,0x631110120245451b,0xf100b0021101a131,0xbfa63ab35f7c1a5,0x22b07c190f1bf1e1,0xed011f002b011121,0xf0e8f07c000bf1e0,0x10120255454511e5,0x451088a441388355,0x2131631110120245,0x24545100b00210a2,0x6a33131631110120,0x5106a63c8f45f101,0x550202005b545455,0x3d2f8f0f83380088,0x2cdcd434355a441,0x89da9f851f885502,0x8b1f002bf344cd43,0x26645453bf3bf01f,0x603a1fd6f666a020,0x45454bf4bf31033,0x25fe2fe2f0002020,0x455ab21023663f3f,0x41412b2b02025545,0x5c8855388312f07f,0x8f885502024541e5,0x454541043883f1fd,0x1f0212100120202b,0x452b050f0003603e,0x32121002b01e145,0x6932026302022036,0x6102020606454596,0x3003600911313191,0xa6f5bf5bf4545aca,0xf0292f24cf3cf02a,0x311a303ab3f96fc1,0x1aab6faaa3bd82fa,0x202a66a4545a66a1,0xa6a6a6aa303a66a0,0x2020069454569133,0x9691132321169af0,0x6aaf454566c600,0x3f16166c6b8f0202,0x8555cf233266c000,0xe3fe3f0202554343,0x4366f86fb1f16bf1,0x32e3f04545558843,0x3231b1011e030230,0x1310202454500602,0x24545a6661363993,0x3396911313111020,0x303096360096302a,0x60cd6fb00454560a,0x80202004343554e0,0x8887bf101a3f01d,0x5456cf0554043483,0x360a303110202004,0x454555055511630,0x884141f6f0020200,0x45455540f0838383,0xa202020101020200,0x2024545551163030,0x555838388a404110,0x3030a01010202454,0x3b003b45453b0116,0x56000630300b3e0,0x8f10160c00404545,0x240454505000600f,0x60006000a66b020,0x5f9669161f36f160,0x2e0606160136f00f,0xb66009c5f1019161,0xbfbb91fbb37f6bbb,0xf6bb9bbb77fbb668,0x17f608f2e614f6d4,0xcc0de4fc4f88f66a,0xcb1cb009bf6a682f,0x33f910fcb9141f,0x12e085f0914b01cb,0x9a0f23f1026f1919,0xb27f8b00abfd0f00,0x4f8bfc8b7b8b60f8,0xf07b038f00b8b005,0x7f7b6d7af7b2e0a2,0x5e7e0f007bd1f00f,0x1011e81e01e8ae75,0x7cf6e755e71e847f,0xaf1e81e71e8021f0,0xfb221e71e887f00b,0x303031e01daf018c,0xc0c1e71e02200313,0x303002268f00eaf3,0x22033032e0]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6 : List (List Nat) := n26_d6_0
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := n26_l6_0
def n26_x6 := toC16 n26_d6
set_option maxHeartbeats 0 in
theorem n26_len6 : 183 = n26_d6.length := by decide +kernel
def n26_d7_0 := decStates n26_I wBank 9 18 [0xfc4e3f048fca03f,0x7e2c1f82c7e0a,0xfc6a3f0f8fc483f,0x707e131f8147e1d,0xfc103f088fc603f,0x28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_0 : LevelN true n26_T 7 n26_d7_0 := levelStep_fast (nl := 183) (nx := n26_x6) (decHints n26_P 1110 [0x5e7f55522e727454,0xde435558535c7f55,0xd0020f1e89e72e45,0xf4144a2fdb511e82,0xbf85f021f9f5fd81,0xac12200f01c1b6f9,0x1a6fd8f92f93153f,0x4bbcad03310f99b,0xdb4ddb91ecdb1db0,0xb04b14b01db0070f,0x9dad0ac191912e04,0xe727434dc0095d0d,0x448bf555d7f55522,0x5e499f555d9f5554,0x38d1e3be76e43445,0x83c2e3f0f4d7dd2f,0x1abf62158414b0f5,0xe0f2c139c1e3266d,0xb0f869fd0f9b186f,0xf838d1e318b0f868,0xf331650f1b0f8b0,0xc33301f631f63333,0x3eb333d140f13339,0x7f626584644c5833,0x6e6f03f2c6268c63,0x81e322f357f11f1d,0x33c1e34c84c8684c,0x3341f6b1f64c84c8,0x3360f695f633334f,0x1fdcd5f21f33324f,0x72745433322f3339,0x553555853544422e,0x4471e476f555b9f5,0xe89e71e454456e45,0xf1e844feca4fc3f1,0x20b566f45b45b564,0x2f74fbd67fd1fc5f,0xabcdda0f22f6f0b3,0x51fb3f4af3aff3f3,0x53f02fcc332afa1d,0x44f5be1f5b8b5b0b,0x2d5ba3faf0f5ba5b,0x7ced0b84fa1f0b5b,0x2f0b23f0ba0bf1fa,0xa0f02fcca3df4fa1,0x91fa46fa5d0d9ddd,0x11e252f277474777,0xf062f1396d179f93,0x29e71e227f01c16b,0x9122248f6e252f22,0xf0097ced1072f191,0x290f27747477741,0x68f32f0d3f98f62f,0x6c8c02bf88f30c8f,0xf7e2e8f229e74e23,0xf6c01ff8f6c22290,0x5460f006c12f0005,0x44221e708f757274,0x509f555355585354,0x89e77e455e4caf55,0x4541e8e1f156f11e,0x555221e7e4f75727,0x5558535e5f55589f,0x55e454452e474e43,0xf14fa8f1e89e744,0x1ab2bab2b1e8a3f7,0xc3fab141594f4ab5,0xfaba8fabd2fab91,0xf122bd6f77f21ab2,0xb72f12b35f33f162,0x5f2b43f2b92b54f2,0x92c10af931fcac10,0x73f919142f02fcc3,0xf902fccac145f63f,0x44e722272221f983,0xf2252f3e25e74777,0x222e8f5e258f2252,0x35f33ffb50f25ffb,0xfc1f03fb84fa1f00,0x93f0c4f03061f71,0x22b1f00fb32f0f2f,0x21e7477748e72227,0x78f2232236e258f2,0xf5f1b330f1e3222,0x54fb4f1b6d0c1f,0x1af034f2e3222f1f,0x855f88c013f004f0,0x5846581e39855f86,0x9625f655f855f849,0x638f626c1f6261e3,0x92e39c1e3f8f6d4f,0x4f2e39c33f4f9c6f,0x1d6c2f982f607f92,0xe247774ce7222722,0x290f6e278f2248f2,0x3f0c31fd4f0c90f2,0x93f0a7f15f23f004,0x95f000c28f47f1c0,0x297fb5f3004f030c,0xa4f5c56f3b003b22,0xc0014f5c7d5c6b5c,0xb03b45c5040596f5,0x93f023e03b03b03,0xf6b40fc6f6ba5f02,0xdda0fad045f63f73,0xbd5f006bdd42fa0f,0xc018fb7f3082f036,0x365f865f86808adf,0x17fc9f5865f8081e,0x6064faf465f5840,0xbf02004f022e01e3,0xf46f0083f3eb1e31,0xf7bf9b082f016f06,0x33322f3322f3e387]) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_d7 : List (List Nat) := n26_d7_0
theorem n26_l7 : LevelN true n26_T 7 n26_d7 := n26_l7_0
def n26_x7 := toC16 n26_d7
set_option maxHeartbeats 0 in
theorem n26_len7 : 18 = n26_d7.length := by decide +kernel
def n26_d8_0 := decStates n26_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_0 : LevelN true n26_T 8 n26_d8_0 := levelStep_fast (nl := 18) (nx := n26_x7) (decHints n26_P 40 [0xf42d434dc45d2742,0xf20d2fd249b470,0x320fac39d210f232,0x4d3ad3ec1cfc81f]) n26_cfg n26_l7 n26_len7 rfl (by decide +kernel)
def n26_d8 : List (List Nat) := n26_d8_0
theorem n26_l8 : LevelN true n26_T 8 n26_d8 := n26_l8_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 9 := lowSearch n26_B n26_l8 (by decide +kernel)

def n28_T : Nat := 0x2acceccc2acceccc
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,9,25)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,3,2,4],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n28_B n17_B n17_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[2,3,6,7,10,11,13,14,15,18,19,22,23,25,27,29],[0,1,4,5,8,9,12,16,17,20,21,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000]
def n28_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n28_d7_0 := decStates n28_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l7_0 : LevelN true n28_T 7 n28_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 2 [0x1efe0]) n28_cfg (LevelN_nil true n28_T 6) rfl rfl (by decide +kernel)
def n28_d7 : List (List Nat) := n28_d7_0
theorem n28_l7 : LevelN true n28_T 7 n28_d7 := n28_l7_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 8 := lowSearch n28_B n28_l7 (by decide +kernel)

def n29_T : Nat := 0x3efefeee3efefeee
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,4,20)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n29_B n17_B n17_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[3]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28,29],[0,4,8,16,24,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000]
def n29_QM : List Nat := [1,0x10,0x100,0x10000,0x1000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 127 25 7 128 0x1020408102040810204081020408102040810204081 0x7fffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d7_0 := decStates n29_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l7_0 : LevelN true n29_T 7 n29_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 2 [0x1cfe0]) n29_cfg (LevelN_nil true n29_T 6) rfl rfl (by decide +kernel)
def n29_d7 : List (List Nat) := n29_d7_0
theorem n29_l7 : LevelN true n29_T 7 n29_d7 := n29_l7_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 8 := lowSearch n29_B n29_l7 (by decide +kernel)

def n31_T : Nat := 0xaaccecccaacceccc
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,9,25)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n31_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 4) n31_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 8) n31_B n20_B n20_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[2,3,6,7,10,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,4,5,8,9,12,16,17,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n31_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 3 3 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0,1,2]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d5_0 := decStates n31_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 12 [0x220110012210]) n31_cfg (LevelN_nil true n31_T 4) rfl rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 := lowSearch n31_B n31_l5 (by decide +kernel)

def n33_T : Nat := 0x3f3fffbffa2aea2a
def n33_R : List Nat := [0,1,2,3,4,5]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,6,14),(4,12,28),(5,0,32)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0x5555555555555555,8,[3,5,4,2,1],false),(0xcccccccccccccccc,8,[3,0,5,4,2],false),(0xf0f0f0f0f0f0f0f0,9,[3,0,5,4,1],false),(0xff00ff00ff00ff00,8,[0,5,2,4,1],false),(0x5500550055005500,7,[5,2,1,4],false),(0x4444000044440000,4,[3,5,2],false),(0xcccc0000cccc,6,[3,0,5,2],false),(0xf0f00000f0f0,6,[3,0,5,1],false),(0xff000000ff000000,5,[0,2,5,1],false),(0x5500000055000000,4,[2,5,1],false),(0xffffffff,6,[3,0,4,2,1],false),(0xcc000000cc000000,4,[0,2,5],false),(0xff000000ff,5,[0,5,1,2],false),(0xffff0000,4,[3,0,2,1],false),(0xffff,4,[3,0,1,2],false),(0xf0f00000f0f00000,4,[3,0,5,1],false),(0xf0000000f0,4,[5,0,1],false),(0x4400440044004400,4,[5,2,4],false),(0xf000f000f000f0,5,[5,0,4,1],false),(0xff00ff00ff00ff,6,[0,5,4,2,1],false),(0xcccc0000,3,[3,0,2],false),(0x4444444444444444,5,[3,5,4,2],false),(0x444400004444,3,[3,5,2],false),(0xa0a0a0a0a0a0a0a0,4,[1,4,5,3],true),(0xf0f0,3,[3,0,1],false),(0x4400000044000000,3,[2,5],false),(0xcccc,3,[3,0,2],false),(0xcc00cc00cc00cc,5,[5,0,4,2],false),(0x505000005050,3,[3,5,1],false),(0xcc000000cc,4,[5,0,2],false),(0x8888888888888888,4,[2,4,5,3],true),(0x8080808080808080,3,[3,5,4],false),(0x5050000050500000,3,[3,5,1],false),(0xf000f000f000f000,6,[0,1,4,5],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n33_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 8) n33_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 8) n33_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 18) n33_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 24) n33_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 24) n33_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 26) n33_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 20) n33_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 10) n33_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 18) n33_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 5) n33_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 26) n33_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 3) n33_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 7) n33_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 20) n33_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 12) n33_B n16_B n16_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(2,2,3)]),(7,[]),(8,[]),(2,[(1,2,3)]),(9,[]),(10,[]),(11,[]),(1,[(2,2,3)]),(7,[(1,1,2)]),(12,[]),(13,[]),(14,[]),(2,[(1,2,3),(2,2,3)]),(4,[(0,0,3)]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(2,[(2,2,3),(2,0,3)]),(2,[(2,0,3),(1,2,5),(2,2,3)]),(2,[(2,2,3),(3,2,4)]),(20,[]),(21,[]),(2,[(1,1,3),(3,2,4)]),(2,[(3,1,4),(1,3,5),(1,1,2)]),(2,[(1,1,2),(2,2,3)]),(22,[]),(2,[(1,1,3),(1,1,2),(2,2,3)]),(2,[(1,1,3),(2,2,3)]),(2,[(1,1,3),(3,2,5),(2,2,3)]),(2,[(2,2,3),(2,4,5)]),(2,[(3,3,4),(0,2,5)]),(2,[(1,1,3),(2,2,5)]),(2,[(2,2,3),(1,1,5)]),(23,[]),(4,[(3,0,3)]),(0,[(3,1,2)]),(6,[(1,1,2)]),(24,[]),(25,[]),(2,[(1,2,3),(2,4,5)]),(2,[(1,2,3),(0,4,5)]),(2,[(1,2,3),(3,2,4)]),(26,[]),(2,[(3,3,4),(1,2,3)]),(2,[(1,2,3),(3,1,5)]),(2,[(1,2,3),(1,1,5)]),(2,[(1,1,2),(1,2,3)]),(4,[(0,0,3),(3,0,3)]),(27,[]),(28,[]),(2,[(2,0,2)]),(29,[]),(4,[(3,0,2)]),(2,[(2,0,2),(3,2,4)]),(4,[(0,0,2),(3,0,2)]),(2,[(2,0,2),(2,4,5),(3,2,4)]),(2,[(3,2,4),(1,3,5),(2,0,2)]),(4,[(0,0,2)]),(2,[(0,2,4),(3,1,5)]),(2,[(0,2,4),(2,0,2)]),(2,[(2,0,2),(2,4,5)]),(2,[(0,0,2)]),(2,[(0,0,2),(3,2,4)]),(2,[(0,0,2),(1,1,5),(3,2,4)]),(2,[(3,2,4),(1,3,5),(0,0,2)]),(2,[(0,0,2),(2,4,5)]),(30,[]),(2,[(0,0,2),(1,1,5)]),(31,[]),(2,[(2,0,3)]),(2,[(2,0,3),(3,2,4)]),(2,[(2,0,3),(2,4,5),(3,2,4)]),(2,[(3,2,4),(2,0,3),(2,5,6)]),(2,[(3,2,4),(2,0,3),(1,5,6)]),(2,[(0,2,4),(2,0,3)]),(2,[(2,0,3),(0,2,4),(1,5,6)]),(2,[(3,3,4),(2,0,3)]),(2,[(2,0,3),(1,2,5),(3,3,4)]),(2,[(2,0,3),(2,2,5)]),(2,[(2,0,3),(1,2,5)]),(2,[(2,0,3),(2,4,5)]),(2,[(3,2,4)]),(2,[(0,2,4),(3,2,4)]),(2,[(0,2,4),(1,1,2),(3,2,4)]),(2,[(0,2,4),(3,2,4),(1,3,6)]),(1,[(3,1,2)]),(2,[(3,1,2),(3,2,4)]),(1,[(1,1,2)]),(2,[(3,1,2),(3,2,4),(2,3,6)]),(4,[(3,0,2),(2,3,4)]),(2,[(3,1,2),(3,2,4),(1,3,6)]),(2,[(1,1,2),(3,2,4)]),(0,[(3,1,4),(2,2,5)]),(2,[(1,1,2),(3,2,4),(2,3,6)]),(2,[(1,1,2),(3,2,4),(1,3,6)]),(2,[(1,1,2),(0,4,5),(3,2,4)]),(2,[(3,2,4),(2,3,5)]),(7,[(3,2,3),(1,1,4)]),(32,[]),(7,[(3,1,3),(1,2,4)]),(2,[(3,2,4),(3,3,5)]),(2,[(3,2,4),(1,3,5)]),(33,[(2,1,3),(2,2,4)]),(1,[(3,2,4),(1,1,5),(2,2,3)]),(2,[(3,2,4),(2,0,5)]),(2,[(3,2,4),(0,0,5)]),(2,[(1,1,2),(2,4,5)]),(2,[(3,2,4),(3,1,5)]),(2,[(3,2,4),(1,1,5)]),(0,[(0,1,4)]),(2,[(0,2,4)]),(2,[(0,2,4),(1,3,5)]),(2,[(0,2,4),(2,0,5)]),(2,[(3,1,2),(0,2,4)]),(2,[(0,2,4),(1,1,2)]),(2,[(1,1,3),(0,2,4)]),(2,[(0,2,4),(1,1,5)]),(2,[(3,3,4)]),(2,[(3,3,4),(3,1,2)]),(2,[(3,3,4),(1,1,2)]),(2,[(1,1,2),(0,4,5),(3,3,4)]),(2,[(3,3,4),(1,1,3)]),(2,[(1,1,3),(3,2,5),(3,3,4)]),(2,[(1,1,3),(2,4,5)]),(2,[(0,0,4)]),(2,[(0,0,4),(2,2,5)]),(2,[(0,0,4),(1,2,5)]),(2,[(3,1,2)]),(2,[(1,1,2),(3,1,2)]),(2,[(3,1,2),(1,3,5)]),(2,[(3,1,2),(2,4,5)]),(2,[(1,1,2)]),(2,[(1,1,2),(3,3,5)]),(0,[(3,1,2),(2,4,5)]),(2,[(1,1,2),(0,4,5)]),(2,[(1,1,3),(1,1,2)]),(2,[(1,1,3),(0,2,5),(1,1,2)]),(2,[(1,1,2),(3,1,4)]),(2,[(1,1,3)]),(2,[(1,1,3),(3,2,5)]),(2,[(1,1,3),(0,2,5)]),(2,[(1,1,3),(0,4,5)]),(2,[(3,1,4)]),(2,[(3,1,4),(2,2,5)]),(2,[(3,1,4),(1,2,5)]),(2,[(3,1,4),(1,3,5)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,3,5,9,11,13,14,15,17,19,21,25,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,56,57,58,59,60,61],[0,2,4,6,7,8,10,12,16,18,20,22,23,24,26,38,54,55,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,0x20,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n33_QM : List Nat := [1,4,0x10,0x40,0x80,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x4000000000,0x40000000000000,0x80000000000000,0x4000000000000000,0x8000000000000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 155 155 1048575 44 20 1048576 0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[5,6,12,25,30,9,4,0,1,42,3,17,23,11,45,13],[24,18,16,61,29,2,8,96,15,77,21,57,34,20,66,75],[94,47,46,60,63,32,58,110,31,103,22,43,67,101,118,151],[100,123,98,44,14,115,140,125,10,7,95,141,90,136,157,172],[171,117,153,156,155,51,102,137,154,119,177,145,148,147,173,160],[161,166,91,146,88,144,59,78,180,179,169,178,195,214,99,105],[55,76,126,70,158,185,165,181,186,183,182,164,168,192,174,176],[193,194,116,132,33,139,143,133,187,184,189,188,162,170,175,167],[213,92,104,197,225,128,87,149,159,163,191,215,216,226,196,201],[199,208,233,41,281,135,111,93,35,200,204,224,203,205,206,198],[114,62,26,36,122,267,38,69,250,54,106,190,222,223,221,97],[64,228,37,27,202,207,212,210,211,219,48,263,264,28,232,251],[68,241,40,127,130,52,248,19,74,121,134,236,278,53,235,152],[150,269,124,275,249,252,253,138,112,65,129,227,73,209,220,217],[218,109,243,261,79,238,237,71,246,113,247,262,50,39,85,265],[239,244,83,277,231,234,230,271,89,268,272,229,49,274,276,279],[280,120,242,266,289,81,80,72,131,86,82]]
def n33_d4_0 := decStates xRoots6 wBank 9 4 [0x4071a0e10ba3ca9,0x42e063a02e682a4,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 0 []) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxHeartbeats 0 in
theorem n33_len4 : 4 = n33_d4.length := by decide +kernel
def n33_d5_0 := decStates xRoots6 wBank 9 41 [0xc4841a0e0303121,0x2e06061d20407018,0x3009210b81866748,0x12c01804748801c0,0x44006489d2064817,0x310cf107018b278,0x2e922ac68692ac1c,0x819265c811ec568,0x4144841a0e030512,0x42e060a1d2040701,0x78810d0568111e56,0x360e031e20e2d018,0x4018a9100380c709,0x4063a47217031d25,0x1d20d1a018e9021a,0x7285c88568106806,0x5a170795a040703c,0x1834680e38c08f72,0x66a0b956041a038e,0x4a08af82b868172a,0x170a1d4043581828,0x40c763e428571ac,0x210b95c041]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 4) (nx := n33_x4) (decHints n33_P 38 [0x30ffbbc80ffb6cdb,0xb1dbfbb5f90ffb1c,0xf80f90f8c5ebdbf,0xf80f4b90f1c1b5f3,0x8c30f590f80f6c30,0x2b92f92f]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxHeartbeats 0 in
theorem n33_len5 : 41 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n33_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 41) (nx := n33_x5) hs n33_cfg n33_l5 n33_len5 rfl
def n33_d6_0 := decStates xRoots6 wBank 9 48 [0x2f02250af06a50af,0x341a06061da69061,0x507830ed02018187,0x18738101e0c3b41,0x2bc080e061ce0d07,0x2a578812a5785c18,0x195e04030cced22a,0x4768800c023b42e3,0x41a150121a450300,0x3b402040a8090d00,0xd07808ed0211004,0x8ed008341e02434,0x68801e023b4b80f0,0xf0121a0407808e,0x15e2007008e70081,0x204895e901fcb002,0x7c1c592dc0c592f4,0x4432dc0c432f5f43,0x2f5f63f804864f03,0xc7b050d2578192c,0x68de017e15e014b9,0xaf00a60af4c0def,0x6a64af498fe0449,0x1a060a1da044c95e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 := n33_g6 (decHints n33_P 172 [0xd9fc60dfb60dff6f,0xdbdbb2fdb00bca2f,0x2f31ffb3b90f0d1f,0x2fdb10130f80fbcc,0xbcd3ffbe2f90f2bd,0xff3ffb1cfbe3f80f,0x7b0007fdb0096c30,0x92f8cb5fe1f40ffb,0x92f04ffbb5ffbf2f,0xb41fd4f119b0b4b,0x1014b118c0c119b,0xb41f11d4f7b5012e,0x4f0ab51f14f51f04,0xab1ceb017e4f53be,0x3feb7b1c03feb11c,0xeb001c01ceb020,0xb017901c6ceb04c0,0x999320ba0f0c19ba,0xdb0db0bdb0b02b90,0xff6f13f861f8c505,0x9bf1f9b9bf6fd9]) (by decide +kernel)
def n33_d6_1 := decStates xRoots6 wBank 9 26 [0xe0a1ce0403050ed,0x50af020382873834,0x20317a5a0317a170,0x40c5e81072063b53,0x7168b710018ad2d,0x5a200795a042215a,0x3804080f3b4080f2,0x6f10038a72d838b,0x21a8af1c85caf2c,0x5c041a15e0d1a15e,0x9b01e7e010d6143,0x4fe1095c041095c0,0x29b27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_1 : LevelN true n33_T 6 n33_d6_1 := n33_g6 (decHints n33_P 142 [0x4ff1f50f24f9bf4f,0xbab6c50f9bfb23f2,0xc13fabab1c33f1ca,0xb1c34f02f8c9b8c0,0xb43f4bfb1e01cabf,0x3f14ffb00f0f00ef,0x4b8c8c40f0e6c4b3,0xf44f31f02e94bf2f,0xfb4b34f10e3f6ce2,0xffb05fb55fbfb43f,0xffb02f1e5fb1e0f0,0xb5f5e1f140f4b61,0x2fd2f01d1f104f8c,0x3fd3f01cc2f131fb,0x63f53f23ff4fd9ff,0x90b1e2b12f2b8c6c,0xeb000b2b2b92b99,0x1ceb1c01c6ceb2e,0x1c]) (by decide +kernel)
def n33_d6 : List (List Nat) := (n33_d6_0 ++ n33_d6_1)
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := (LevelN_append n33_l6_0 n33_l6_1)
def n33_x6 := toC16 n33_d6
set_option maxHeartbeats 0 in
theorem n33_len6 : 74 = n33_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n33_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 74) (nx := n33_x6) hs n33_cfg n33_l6 n33_len6 rfl
def n33_d7_0 := decStates xRoots6 wBank 9 48 [0x2061fa1501030fd,0x30ef06808187783c,0x7880040c3bcb8020,0x60f0617a0401030e,0x2bcb80c2bc1a0c2b,0x185f010185788018,0x695e010d1b4ef0a0,0x67785404333f4746,0xfe041995e04010c,0x413008ef800feff,0x6c0467834360233c,0x22f4021b011bc040,0xdd068540476a700,0x102a023b4021501,0x7d07808bd22008bd,0x41e02374020f011,0x106808ef4e808bd0,0x4578041a0233c0,0x2008ef22808af10,0x46f004080233c02,0x11bc210117c010a0,0x22639e023f804240,0x98b602098af0d0a,0x3a1d9de3a1d95e21,0xb23f804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 := n33_g7 (decHints n33_P 1035 [0x443ff0f89b4410b4,0x33f041f51f49c9,0xb02d90043f009b9b,0x2f03b00901f0f03,0x999744993b09b02d,0x9b3e9449022f099c,0x7fdbdb90f3b41f9b,0xb92f2e07b4b4b7b1,0x3b99930f3b7d14f3,0x993b92e07b96c2e9,0x9fbfb922f090993b,0x9990900103b6c559,0xfb80f05f051f09b0,0x2d02d6c556c27ffb,0x4003f6ce4f0d4f00,0x63f3e9441e94c974,0xb12f03b1c0000b,0x192e02b2b93b3b2e,0xf531b10b1b2b9091,0xc6c07b9b4b4b7d31,0xffbfb8c54f4b8c06,0xe4b7d4b7d4b9b37,0x13f4b8c4b44f0e6c,0xababacf00b70074b,0x119baaa011aa19b,0x11708c4b0c0acf1e,0x3aa39babab1c00b7,0xc0bc1e0111c77701,0x7b9b51514b01c4bb,0x9b47f6b6b1e031f1,0xb47f113b9b006c6c,0xb1e047f9b7d47f9,0x9b09b6c6c9b32f0,0x4032f6c32f032f11,0x8b2779b9bebeb224,0xe4ceb440021beb2,0xbbcf23e0ebeb8beb,0x20bcf001e1010339,0x19b4b11014b0c000,0x6b50f1110b9b7c11,0xc9b7c17c7c117c6b,0x850f40f64f64f449,0xb0b9c9c64f9c228,0x64f9c64f4464f222,0xb4b9bc5f1110064f,0x11c5f0b0b40f1e14,0x837389c9c0b0ec5f,0xb31f39b9c357f57f,0x1e9c1b1b8c4b54f4,0xc9c0c81b9c80c57f,0xf897489c999b57f8,0x5f002f9c9c74f74,0x74f74f4ccb4433f0,0x74f74f9c74f84cb8,0xc4c824c9c9415f79,0xcb434fe1febeb249,0x9c4c9c4c4c9c4ccb,0xeb9ceb444ceb4c4c,0x2e109b7c81718eb,0x9b014b7c811806b0,0xf50f9b9b13b1009b,0x3b50f2d09b9b0133,0xb110006c6cb0fb0f,0xb2d7db0f2d3b3b13,0x134f3bb0f9b9b3b3,0xe0b0f3bb0fb0f3b1,0x54b9bfbfbb2f00b1,0x1f1e0101010104b5,0xc2f4bd1f0000b0f,0x539bfbfb61f00b2e,0x24f1e01010101035,0x9b08c4b0c0000b0,0x102f40f9b010103b,0xc6cecec040f009b0,0x6cec0001011003b6,0xec011e1f0ec9b1e0,0xbebeb4c9b440ec6c,0xb1b4ceb28b8b49b9,0xb8beb0e4ceb24001,0x36639b99ccf22ebe,0xb2b25f2b9b6b6996,0x1b29bccf21b7b6b9,0x2221b9ba0f8b0c22,0xb003b0ebeb00b28b,0xb04c2e0eb7767f09,0x3b441b00eb03b8be,0xab1c0770711703b0,0x11c777013aa39bab,0x1101c4bbc0bc3e01,0x52baa55fc7b2c57b,0xb5fc54b56655fc5,0x4b02b2b04bfc2b2b,0xfb8c54f4b8c1114b,0x2b1e511550be9ffb,0xe9f58c54b4be9f0e,0x1e65b6e35550b555,0xc9b0c3e5b6661e3,0xe5b1e26b0b0b6b9b,0x1e26b5b0b0b7b6b1,0xb1e21e66b0b0b6b,0x2e0550b3b1e035f0,0xb84f5db0db11db,0xabf2f48847447010,0x410b1e013aa30bab,0xb03b5a2f444e3f4,0]) (by decide +kernel)
def n33_d7_1 := decStates xRoots6 wBank 9 48 [0x2f0d0e0af150e0af,0x41bc2b1c15e311c1,0x63f8053c5f004243,0x1fd3e3b8493e5b90,0x1e2a3f41e2a2f52c,0x10a8ee1e0a8af008,0x6972316f021fc021,0x2bc43032f802462d,0x3457a8034579b834,0x51dc0109068ee1e0,0x4a12bd4237804243,0x1de0a3f886085f08,0x36578041e473f20c,0x59bcaf0206caf068,0x6013817c013797c2,0x2bc08142bc1a142b,0x7e5a1fe0e3e8f062,0x3848fe018417a9a1,0xe4af020f4af850f,0x1159de3c1595e04,0x1205657920]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_1 : LevelN true n33_T 7 n33_d7_1 := n33_g7 (decHints n33_P 1427 [0x550b1c881101110b,0xcf0dcf000b01c2e0,0xb77f1e135f00b5d,0x77f000b077f2e055,0xc880b444011577f0,0xb01c3e04b1c9b1,0xb1c1e14bbc0bc00,0xb1c0b0b007000b1c,0xc0bbcbc1c0b1cbc0,0xb0b00b1c1e00b0bb,0xc01c2b92e0977200,0x91e01c01c002b001,0x912110220004466,0x74490b03b2b90900,0xa31cababd2f02711,0x200880111c44013a,0x4f02000d3f00f3f,0xc3531c5bc7b01c4b,0xcbc2b0b52b5552b1,0x51c51c1c551c51c1,0xae350b5250b551c5,0xb2b1c2b1c2b5e35b,0x5b1e22b552b5b2b5,0x6b556b5b1c5b1c5b,0x2e26b5b557b6b1e2,0xabab07f027007525,0x80119b00011aa19b,0xf4b0c020f4f0008,0x3b01013b100220a,0x1f9ff9f0003b443b,0x3b03b6cf9f13b0,0x3b084c03b3b93b,0xf1e010b1100b08c0,0x155ecf0b50c880ec,0x3b1100b0773b2e01,0xb0eb2beb04c2e0eb,0x8807007441100eb0,0x11aa19bababfcf0,0xfcf2e0880119baa,0xb4b4b00a0f4b0c00,0x30c32b32b33309b9,0x110c2c53f3332b5b,0x2c52c5117b1e5b0c,0x3f5b7b5b5b22c521,0xb2c35322bdbdb2c5,0x2b2220b0bdb2c3b3,0x13b13b3b23bdb222,0xb5bdb5bdbdb2db3b,0xc2b1b2b2b2515122,0x6b2b3663fc2b92b6,0x4c2b6cfc26622b2b,0x2b2b0b1e2b7b2b7b,0xb0111e00b2b002b9,0xb2b0bbb1100b1e1b,0x5bb5112bbb1bb002,0xb0b111bb2b2b111e,0x7f0000b5001157bb,0x1087f007b0b00b08,0xe0115587f0b587f1,0x5f2c2c00b077d5f2,0xf0b0d5f2bd5f000d,0x7792e011002b2bd5,0xb092b900093b00b0,0xb6b1e106b0b4e090,0x10b556bbb0b6b0bb,0x202b050bb0db05e,0xbbb55bb7b9e1bb12,0x3e10b6b115252e27,0xb006b5bb2e1bb1e0,0x6631e94c91150056,0x6b92b0af2b96b993,0xb2e91b1e9691b67b,0x1c088071171b90c8,0xb777013aa30babab,0xbbc000bc00800810,0x1b2e35e400b01c4,0x7b09e45bee41e31e,0x94f99771e01e21e0,0x443e9444cb991e49,0x6bdb6b9b116b3b6b,0x106b17b6b4b6b7c,0xc9b6b9b7c6b06b00,0xb6b6c7c6b7c6b7c7,0xf0bfb0b011000b06,0xb00010012b552b32,0x2f2b32f00032f000,0x111e02b2b32f0b03,0x6b06b116b002b06b,0x2b7c6b2b7c0007c0,0x7007006606b1e06b,0xb06b2b92e0977007,0x4ceb222e06b06b96,0x24ceb7778b740066,0xbeb8beb4c4c28b22,0xdf6f0e9b3b44eb2e,0xdb9be5f6b112e9b2,0x19b017b4b4b7b9b,0x9b7df5f9b97f6b11,0x9b00006f009b023f,0x6c9bfbfb45f01100,0x16f011010016c55,0xb07b4e036f6c26f,0xb7b880fc1e00b000,0x5fe0114b4bfc9b4,0x1e07b0351e3de05b,0x71e03335331e01e2,0xcabab0b00b1e0171,0xa7f800814413aa31,0x701c4bb7f0b04b00,0x5fabab0b00b2e070,0x65f800810011aa15,0x3b08c4b0c0b04b00,0xb03b3be80df9993b,0x13b03b3b90e6b06,0x16c997b4e93b991,0xdf8081e07070001,0xdfabab0b0b1e045,0x81aa0a10b1aa145,0x4fe00b08c4b0c80,0x1e07b0351e3de05b,0xb2e03335331e01e2,0xaf0e2b02b025f0b2,0x1affb0b14b10b4b1,0x100150b51af58c0b,0xaf0e6c06c050b3e5,0xb9b4b4b14b10b4b2,0xb4b3af4b8cfb46ff,0xb0e4b511510014b9,0x30df0b830df0b0b9,0xc7b119b0b9bfc0b8,0x17b0e0bfc0bfc0bf,0x1c84f06b000a1e01,0x5db11000db0000b1,0xb00050b50dbdb0b,0xb35f0]) (by decide +kernel)
def n33_d7_2 := decStates xRoots6 wBank 9 31 [0x2200974ef00834af,0x7c025c2bc905d2bc,0x7f858fe5b1fd363,0x3780440578806f86,0x4285f0040857914,0x45f4347e009b8be0,0x17c01090c4ee10c3,0x3f004241537802a2,0x48e25f005465f43c,0x611084be88084be0,0x4245d3b80212159d,0x9c8be009b0be00,0x25e27802122f1bc,0x4e65f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_2 : LevelN true n33_T 7 n33_d7_2 := n33_g7 (decHints n33_P 964 [0x3b3b2d7ddbdb3b3b,0x1e3bdb0e6b02d6b0,0x6c4edb3bdbdb13b1,0x3b103b4b7b4b7b6c,0x3b1063f06b0001,0xb0993b2b91100090,0xb3b01c12f03b0002,0x6b06b03b3b2d9993,0x93b9913b11e3b90e,0x72e013b16c997b4e,0x1e0bc0067f9b0171,0xbcab1c01c4bbc808,0x1c071711c1a3a3ab,0xe0c7f17170008800,0xb0bfb01c54af8081,0x14100a3a3ab1cab0,0x8081e05b07071e04,0xb5bab0b0bfb07b53,0x72e010100a1a133a,0x7b4b38081e05b070,0x1a1a133ab5bab5b0,0xd7f05fe0a0a1a17b,0xe0e7f01e55af5de0,0x1e51e00be2ffb0b1,0x90b00b3e02b94e0,0x99092b92e022f91e,0x9fe052b52bfb9fb9,0xe07b0351e3de05b0,0x1e31e00b5bfb0b1,0xec0b00b3e02bec4e,0xec1010105f15f1e0,0xbfbecfb0eec0ec2b,0x20010100052b50e2,0x7977479740066992,0xb3b448e94c8b4c99,0x77170b7077660b90,0xb993b0b0b3b3b971,0xb13b10b0b90b0b3,0x351e3de05b05fe0,0x335331e01e21e07b,0x36634c99eb991e03,0x26626b2b2b6b1b1b,0x3c1eeb1b991b4ceb,0xb4403b001b4c0c,0xb0eb6ceb000eb03b,0x660eb00441100ebe,0xb2e0eb03b0022077,0xb00b44ebeb03b6ce,0xeb440020200beb0,0x41b00eb03b6ceb2e,0x5b5b1b994c0203b4,0xb0b0b6b1e35b1b99,0xb0b6b1e31e91e26,0xb7b6b35b1e31e26b,0x3323e31e26b5b0b0,0x7766092e09001e23,0x903b990112100220,0x21013b2e0944111e,0x1b00903b99771011,0xb4c2b4c990200b44,0x2b2b92b92b91b2b2,0x6b0e2b90b2b63639,0xb2b62b0b2b2b002b,0x2b2b6b2b6b6c7c60,0x2b2b6b2b6b2b7b6b,0x62b62b6b6363226b,0xb3bdb2b1e22b226b,0xbdb0b2cdb3b0b3b0,0xb2b2b0b0bdb0b0bd,0xb900110b0b2e00b0,0xb93b2e93b992e3,0x7444ac00111c1c00,0xc4ac00eac494f447,0x3b00b406602baca,0x2b7c4e07c4446b42,0x6602b7c206b06b,0xb96e09001e706b02,0xb2b1c001c90b01c2,0xb01c0000b2b002b0,0x9001feb06b020000,0x20222e02b06c01f0,0xb01f01f0904c0f3f,0x1f0001f6b901f2b2,0x2b1e9201f1e26b0,0x2022b92b2c3e22b0,0xb20e3b91e06b06b0,0x929993b9913b13b3,0x101772b92b7b662e,0x3e02220]) (by decide +kernel)
def n33_d7 : List (List Nat) := (n33_d7_0 ++ (n33_d7_1 ++ n33_d7_2))
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := (LevelN_append n33_l7_0 (LevelN_append n33_l7_1 n33_l7_2))
def n33_x7 := toC16 n33_d7
set_option maxHeartbeats 0 in
theorem n33_len7 : 127 = n33_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n33_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 127) (nx := n33_x7) hs n33_cfg n33_l7 n33_len7 rfl
def n33_d8_0 := decStates xRoots6 wBank 9 48 [0x223fa907f01290bf,0x791c185f808185fc,0x4da5f804185f8307,0x5f8cc7f010ccbf00,0x8bf14808bf13008,0x30117e1b0113e1a0,0x42a022f428022fc3,0x578e4045f8f4045f,0x8bf02008bf06808,0x20117e010117e120,0x408022bc020227c4,0x5b8684c5f8a44c5b,0x18b70a898bf52898,0x21d95e221317e3d1,0x4023b2fc363b2fc3,0x1e1fc703f848705f,0x7c507f898ff121fd,0xbf0d8a8bf148a8a,0x1515e121515e0115,0x1a1495f151fc44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l8_0 : LevelN true n33_T 8 n33_d8_0 := n33_g8 (decHints n33_P 3440 [0xdc0d2f104004111,0x1119d104b01b0a0f,0xb9bfbfb6af10b1e0,0xaf002e101014b554,0x70014b6af1110b16,0xab0ab00010172e0,0x9d10130a0a000f7f,0xf7f11e01e15e04e1,0xb101e11e5f7f5de1,0xe11e51e10bf7ffb0,0x2e080800072e0701,0xd2e03005b0ab0ab,0x51e300fe05b03fe0,0xb5bfb0b1e07b03,0x9b7441e07b01e31e,0xcdc73fe2fcb80f5c,0xd4f18b1b1b8b73fd,0x99b1e41192f0f3f0,0x73fcb90f8b48b61f,0xf3b8b1b1b8b73f99,0x414f3b30f0b2f041,0xb4490fcb73f8bcb4,0x924973f73f8b73fc,0x66994d4d93d495c4,0x49493e41191e011b,0x49497e4940404949,0xb51fcb5c61f90999,0xb39ad9ab9ab9ad9c,0xf003f013b38ba9a1,0x5e411e4f3b00301d,0xb949404049494949,0x404cb4cbcb494adc,0xd1b9adad4cb4cb40,0xd9ad3bad00ad3b9a,0x1b8b1b8b3b003b9a,0xc9cb908f9903b03b,0x1df093b8b6699aca,0xb82e4ef0df3b9040,0x2e948b48b98b1e9c,0x7e9cb94451f90ecb,0x3b4403b03b1b998b,0x3b3b4cb43b3b18f9,0xd663b9acac3b7af,0x8d9993b3b3e03b3b,0xe3b90e6b06b03b3b,0x2b7b4e93b9913b13,0xf90013b144f3b2b9,0xc48b8b4a1b1b0013,0xb56fdcdc0cf2f0c0,0xb110c007f00c18b9,0x6f0cf1f1b8b8b1e1,0x1b8b1b8b56f5b5b5,0x4b50f4b24f7b339b,0x6f1e8b1b1b7b7b8c,0x8b0c0c1b1bf1f0c5,0x3373338b37356f8c,0x1e35b3ab3ab3333c,0xb331133038af0331,0x3338b338b1b8b3e1,0x8b1b8b1b8b1b8b1b,0xb1e35b1b5b1b5b5b,0x31b8b1b0c1b4b1b4,0xb5b4b4b7b7b38b1e,0x4b7b4b7b5e31e5b7,0xb6838aa1b8a8338b,0x66f5b5b66f2268b8,0x533f7b339baaa8b3,0xb41b1b7b7b8c546f,0xf0c0c8880c8b48b8,0x12266fdcdc0cf2,0xc0c66f1e8b1b1b1,0x6f8c8b0c21b1b28b,0x9b00021b1b29b8b6,0x600040f09b4af0,0xaa39bfbfb9af10b6,0x881140043e101013,0x119af0dc002f108,0x1119af0001209b01,0xb1101018b0c1110b,0x28f121e0111019b8,0x1014b554b9bfbfb,0xf0dc0188140043e1,0x1011104b01b028,0x14b28f111211128f,0x48b5c71e41101010,0xfd9bebebfdfd2227,0xb043f09b8b1b1b8b,0x84842cbf0f8b34f9,0x28b21b2eb2eb25c,0xb41b48b48b2e49b0,0xc5c45c4fd5c04041,0xb1bfd8b404045c45,0xbebfd00fdfd8b8b1,0xfd2279974441b008,0xf09b6b8b668b9b99,0x2cb24438f6b9b075,0x8b21b2fd2dc25c88,0xd24f0f28b4441001,0xbfd8bfd2442225cf,0xb0228b1b22fdeb29,0x44461f99b8b48b09,0x1b8b9b9960f5c9b7,0xb9b0aaf09b9b8b1b,0xf5c5c9bcb44baf9,0x5c5c8b53f9b8b8b6,0x1b8b9bdc9b60f288,0x25c8884410018b1b,0x60f5c449b5c60f5c,0x9c90f9b9c9ba0f8b,0x9b7c9b71f71f7888,0xf0b19b9c9cf1f71f,0x9c1e2888e1f10bc2,0xb0b11e9c71f9c7c,0x11e271f5e2d1f221,0x9c9c71f71f888122,0x71f0b0b71f17c71f,0x1211e210b0b11e21,0x5b5bcaf2268b8b62,0x59b6b3aa31b21b9b,0x8b421b7b6b9b5daf,0xbcaf28b28b2463f2,0xafdc2221b288b829,0x18b29ba0f8b0c2c,0xb8b8b1b2221b2210,0x1b9b5b5beaf9b9b1,0xb8b1b8b1b339ba1b,0x7b7b9b4bfaf4b9b7,0xbeaf0e8b48b41b1b,0x1b1b9b8b9b88b829,0xf8b0c9beafdc9b9b,0x288210018b9b9ba0,0x30fbaf9b2d2d9b8b,0xf42f1e1f12d9b14f,0x42f9bdbb0fdb9b42,0xd17b9b0e7d9b7b8c,0x2f2db0f2d4e19d19,0x3f9b1e17d2d7d2d4,0x142f134f9b2d04fd,0xb0f42f8c2e1e1fae,0xb142f1e1b0f42f7d,0x7d9b1e19b42fb0f9,0xbcc10b1e01e19b8c,0x101114b554b9bfbf,0x1cc0004041006e10,0x14bcc1110b8183e,0x4b1001dc00cc10,0x700718810101011b,0xb668b9bfbfbdc10b,0xe031f09b1e101018,0x11141e1ff0df09b3,0x8181e1dc0012f9b0,0xc00dc018bdc1110b,0x9b0201411b008bd,0x5d22778b908f99b7,0x4f3b8b668b5dacac,0x4448f3bd3f00bf0f,0xcb778cb9cb848774,0x248b9b8b8b5d8bcb,0xbcb5d22f0f28b48b,0xe2fe3fcb244d1f2c,0xb0e5d8b5d8cb8cb8,0xb8bdc5ddc5deb5de,0x3b1b8b1b8b1b8b1,0xbf121e044010103b,0x1014b554b9bfbfb1,0x4008181118186e10,0x2f01e121111bf040,0xa0f014b1bf81818d,0x101111b004bdc00,0xb78b4cb53f8b7411,0x5debeb5d5dcbd1fc,0x23f03b8b1b1b8b5d,0x78cbcb847404f3b0,0xb48b8b4cb444cb47,0xf041b8b48b1b45d8,0xdcbf0f5c8b08b412,0x404cb4cbcb4cb45,0x8bcb84cb84a2fcb4,0x5d3b8b8b1b1b5d,0x3beb4c4ceb3b5d,0x3b03b1b8b1b8b3b,0xb00b2f41faaf9b00,0xeec9bcccc9dc2f9,0x54b54b50f24fcc9b,0xec001104e1faf9b,0x3ff4f2e06c04b0cc,0xd1ec1cc9d43f9b02,0xc2f9b101014b14b9,0xccc4b4bcccc9d1e1,0xcec9beccc00cccce,0x33f4b9b4b004b9bc,0x33131133309b114b,0xaa12e3135b6e31e6,0xaa5b2e30c2e33e6a,0x4b5b5b00fe624e3a,0x4b0c557b4b5b4b5b,0x5b557b7b0b9b4b0b,0xb57b0b0b5b5b0b7b,0x2b2b02c57b84f50,0x52fcfbfb7b4b114b,0x652b65510050117b,0xa335fc55b54b51b5,0x2b2b52b525553aa5,0x7b57b4b554b4bfc2,0x333e623e5284f2e5,0x5b4e38382e383883,0xaa04fe6aaa133313,0x5b27e37b335b2e3a,0x4b1b4b5b1b5b1b5b,0x4b7b7b1b0c1b0c1b,0x7b4b7b1e5b7b5b4b,0x80c1b21b43c3c44b,0x12258f1d1d0c3c8,0x220e3c263c621b10,0xaa2a33258f25b28b,0xc0c0c58f227b5523,0xb58f8c3c0c2221b3,0x5b6e31e6221b20b0,0x5f38e6aaa1e37aaa,0x6b30c1e33e5b9e65,0xb35b1e31e26b0b0b,0x331e26b5b0b0b7b6,0x2b2b01e2aaa3337b,0x2fcfbfb7b4b114b0,0xa11355117b000515,0x6560e2b5a1a003a0,0x554b54b54b4bfc2b,0x555b55fc57b57b1b,0xe525a5a3a3535552,0x137f1125f21157b1,0x12e01117f2e1bbbe,0x4e15050bb202203e,0x120202b050bb0db0,0x27bbb55bb7b9e1bb,0x6b76b0b70005252e,0x666b0b6b0b6b0b44,0xb29b1123b200220b,0x10017b5527c2d,0x7c9b20b6b9b7c202,0x200222b7c20b6b0d,0x43b770b3b18f90b7,0xd663bdbacac3b3b4,0xb13b100077100220,0xb8d0ddbdb3b3b770,0xe3bdb22208d200b0,0xb4edb3bdbdb13b13,0x3b1200257b57b2b2,0x177000e5f45f0101,0xbfb0b1c01107110b,0xb110b7770156650,0xe0bc00a7f0b6e020,0x51c001c01c5bc4,0xb74e00b1e00b005,0xb808031f1c7011c1,0xb1cab0b11f1c68f0,0x30ba5a531c11f0ba,0x136f0b70778d010b,0x2e02b050bc0bc5e0,0x11f11f8d0b08d8d,0x26f00504b11f0bc,0x1f11f09b00b016f0,0xf0011f1cbc11f551,0x50b11fbc0b1c11,0xb0036f0b50d50b5,0xab000101e1f5f00,0x4130a0a00083f0ab,0x1e12000001df0001,0x65f041e104040404,0xe583f5de183f1004,0x10b83ffb0b101e11,0xe08083e01e11e51e,0xa0a00078f0ab0ab2,0xf1e0200fe022e030,0x78f01e578f5de078,0x72e01e51e01e21e0,0xab0ab00010172e0,0x101df000101e15b,0x11e01e15e01e1200,0xb101e1351e3de15b,0x3335333e10b5bfb0,0xb00010172e0701e1,0x30a0a0002bf0ab0a,0xe01110115e05e101,0xe52bf500fe12bf11,0xe5101e11e2101e11,0x6181a18a82e10111,0x11a1a4e101e16111,0x18181113e01e101,0x5f001113bf3e,0xc59e13bf19e01e1,0xc1e50b3bffb0b1e5,0x712100010b100050,0x2b660a0f09000700,0xb088000b200b044,0xe012b552b88f0bfb,0x8f040b40044110b1,0xa0f2b88f00044008,0x7700b002b88f0b0,0x603b0ac000765f00,0x3b1000203b0442b6,0x2ba4f00013b10001,0xb00b4040015f000,0x54f22f1e04400a4f,0xa4f03b2ba4f80808,0xb52b02bfba4ffb0e,0x44013b100013b052,0x8176e101e172e171,0x404045e10177811,0x8f100415f0411104,0x8f52e18118106e19,0xffb0b1e098f01e59,0xf1e01e51e0500b98,0x104e106e105e1016,0xf100fe01e1818118,0xa8f51811810ae1a8,0xa8f00ba8ffb0b1e5,0x701111e0501e51e0,0x881e0771e04bf000,0xbab1e00f0df00080,0x3005f0df5b00ab0a,0xe3de05b03fe022e0,0x31e01e21e07b0351,0xa000a0a3e033353,0x11176f3e01e14e,0x1100600062e027f0,0x1100a0a00076f4e0,0x10010176fbe01101,0xb0b1e576f5101010,0x584f1e50b76ff]) (by decide +kernel)
def n33_d8_1 := decStates xRoots6 wBank 9 48 [0x2f0a8a4bf188a4af,0x497ea61497e2b149,0xaf230ee461fc782,0xd17ea70d15e3f0d,0x441a2bc241a2bc02,0x61fc023a2fc743f8,0xfe155417f171fe2,0x343fc647f8c0fea8,0x72f9523f91d525fc,0x4365f9c0365f8048,0xa86c9f1886cbf8d,0x7c220d97e720d97e,0x7380fe6f1fc021b2,0x1fe383f9b87f0a0f,0x44bf8f8ff1e1fe3a,0x21895e121895e011,0x2887f4e0ff201fc4,0x3f09054bf38854bf,0xaa0a9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l8_1 : LevelN true n33_T 8 n33_d8_1 := n33_g8 (decHints n33_P 3584 [0xb2e01818111013e0,0x11610005bf00111b,0xa1a1105e19e02e16,0x557b4b9e1bb103e1,0xb54b9bbbdb9b4b4b,0xf0b1e0400457b4b4,0xf01d01881221e06b,0x10606200b010117b,0x37bf0bfb0b10b000,0x10101e1330baaa0b,0x14b0c10b2e17bf11,0x2c00010b0b11010,0xbb7b07b7b03e107b,0xb7b0b8f0b017b1e1,0x12b0502c02c01e10,0xb10b02c016161116,0x7b2c557b7b00fe1b,0x110bbbdb0b1bb1e1,0x7b7b2c50ba111a1a,0x305b05b7e0115,0x6062e00b0000d0b,0xb07b531011e05b00,0x1a5a103000b5bfb0,0xa1a10b133353a13,0x5e0305b05bce00ba,0x5b06061e020b00b,0x5bfb0b07b531011e,0x1a5a13335303000b,0xa1a10b11e00ba13,0x811173332c37300a,0x15b3ab3ab3331181,0x123a3a30311a1a3e,0x32c3335b2b5b2b1e,0x5b122b2c21e1332c,0x1335b35b33302fe1,0x335e125b5b215b1e,0xc35af31e123332c3,0xe1bb5b35bbb31e12,0xb5b5b2c1e1232c31,0xe1bb122ce7f21e1b,0x102e12bb5b21bbd,0x1e0bb2e03e170007,0x101102e108e102e1,0x5bb2b9e1bb19e04e,0x52b6bbbdb6b2b2b5,0x5503e160006052b,0x4e15a0a50151bb5,0x50501115112b02b,0x51506fe1bb12b02b,0x116bbbdb6b1e5bb,0x20007701e5111511,0xb66093f0ac004407,0x93f0002c2c020002,0x3f2022e006f0002b,0x93f2b93f1013e09,0x2bfb93ffb93f93f2,0x1200052b52b2b20,0x72e071e0144f100,0x2e072e086f4e0110,0x1116e011011177,0x10010186f1e006f,0x586f510101101101,0x86ffb0b1e086f01e,0xf5f3e01e51e0500b,0xe11e0c8f4e0114e0,0x101c8f02fe011073,0x5110110101010100,0x1e0c8f01e21e5c8f,0x2e0701111e0501e5,0xab0ab2e08080007,0x11e030a0a00000f,0xfe000f05fe010707,0x1e000f01e500f500,0xe51e0500b00ffb0b,0x720007700e5f1e01,0x2b66000f0ac00440,0xf00013b0277000,0xb00b2e094f0002b,0xf000f2b00f6e000f,0x2b02bfb00ffb0e00,0x13f92e045f052b5,0xc33371b1e8b71b0,0x30c9bab5bab5bd8f,0xb04b17b3381b81b3,0xba288b81ba217b04,0xb31b1b38b1b8b2e1,0xf0c21b8b28b1b8b1,0x1b1b330c1b5b1bd8,0x227b1b4b1b7b4b33,0x38b1b1b0c3228b1b,0x5b27bd8f4b4b8c7b,0x38b1b31b31b32d8f,0x552b57527b4b220c,0x5ab5551181811175,0x1a133a5a503bb5ab,0xe135531e2b4e1a2e,0x555bb3de1bb11e21,0x35331e11e2151e13,0xca21b43c3c43e153,0x22e8f1d1d0c3c880,0x3c21b3c282281001,0x332e8f25b20c220e,0xce8f227b24b1e21b,0x8c3c0c2221b3c0c0,0x333c373220b0be8f,0xab3333c383833373,0x13030311e35b3ab3,0x1b5b2e1b83a3a383,0xc1b4b1b3333c335b,0xb5b1b5b5b21b3c26,0xb4b1b4b33c1e35b1,0xb7b35b1e320c1b21,0x325b5b27b5b4b4b7,0x7027b4b225e37b3,0xab0001181811172e,0x81a1a181e15b0ab0,0x1e12000201df000,0xfe15b11e01e15e,0x11e5b101e134b1e3,0xe0701e13334b333e,0xab0001181811172,0x18130a0a000bb0ab,0x10115e04e1882e10,0xb4b02fe1bb11e011,0x1e11e2101e11e4bb,0xb2721e101111e210,0x222a28282a272221,0xa2a2283f8f2ab2ab,0xb333120202128823,0xb0b0b6b31b1b35e1,0x1b31e1bf8f1b1e26,0x1b1e26b0b0b6b31b,0xbf8f6b30e1bf8f32,0x6b30b31e26b4b0b0,0xb49cb493e2332233,0x1b66994d4d98b49c,0x494949493e41001,0x99949494e491e404,0xb2ab2225c22cb220,0xe01232a2a2321d2a,0x40494949495e4121,0x5c4941d5c2242240,0x1d4242404045c45c,0x1d001d6b91d1d91d,0x202e26b006b1e26b,0x681f4ac481f97770,0x4429465f08bf403e,0xcb8cb84984292449,0x40401e6cb4ac481f,0x49bfcb4cbcb4cbcb,0xf3b1e681f6cb8498,0xc81f81fac81f0081,0x6ac9ac9ac81f81fa,0x7703b03b03b03b9e,0x42422209f8b28447,0x28b21b2eb2eb22,0x4c99eb227997449b,0x47746b006b8b668b,0x5ceb24249975c25c,0xb2ebeb8beb25c222,0x2db29b1123b2000e,0x20201127b22b27c,0xb6b0b446b76b0b70,0x207220b666b0b6b0,0xb6b9b7c20206b0b7,0xb7c20b6b0d7c9b20,0x6b3e011206b220b6,0x6b7c6bdb6b088011,0x744116b1e016c55,0x6b06b00046b40007,0x7c06b02440666b0,0xc6b06b6c7c004004,0x78722cb226b006b7,0x2008e28482427484,0x4c44c2e422742274,0xe25c2204041b41b4,0x496f5c2002e296f2,0xc404045c45c5c45c,0x6f6beb3c1b1b96f3,0x26b006b6b96f009,0xb5527c2fb21e019f,0x7071e01021e02022,0xc004041e07c00200,0xb7c26b006b06b2b7,0x2720702006062b02,0x2b5527c2fb201100,0x700208d02001001,0x6b2b7c4043e07c07,0x62b2b26b006b7c20,0x209f2e2021e02060,0x22219f223e6c0f2e,0x6c0f4c99c0feb4e7,0xf0f1e26b0b0b6b1e,0x6b1e6c0f64c994c2,0xf1e26bc0f0b0bc0f,0xb6b1e29e61e92c0,0x8083e07770b6b,0xa03000ab0ab029f,0x10107072e07000a,0x29f1e039f02fe07,0x2b2b5529f2b00fe,0x1e06b7c96b1e029f,0xc741e0abf052b52b,0x3feb22274cb8b5c5,0x8ba3f4cabebab4ca,0x1e019b38ba1ba1b3,0x5c447285c847414c,0x1b41b48b48b48b44,0x5c28b409f8b40404,0x45c45c5c45c4a3f,0xba3f8b245c422404,0xf00a3fa3f8b8b1b1,0xb008b2a3feb2eba3,0xfcb909b0228b1b21,0x460f945c4445c461,0x8f940404949498b,0xf92974745c5c98b4,0x938b60f9ab9ab960,0x74191e019b39a1ba,0xc49460f5c7985c84,0x5c45c404045c45c5,0xfa0f98b1b960f8b4,0xb960f99b960f0060,0x9b1b8b1b8b1b008,0x2b02b090904e109b,0x1110b8d018f903e1,0xb1cab0bbb1c11818,0xba2ba2b31cbb0ba,0xd0b0070117171113,0xbb7b00fe1bb170b8,0x90b1bb1e19bb2b2b,0x12b7b2b0b1e10bbb,0x1e10070007037f2e,0x18181113e01e15e0,0xa000bb0ab0ab0001,0x1bb1e172e17130a0,0x2101e11e2bbb2bde,0x5fbe03e11e21e11e,0xe08080002be05008,0xa0a00085f0ab0ab2,0x1070701072e07030,0x2b5585f2bde085f0,0x285f921e085f02b,0x8484741e052b521e,0x472e4201fe484474,0x9f4ab4ab44474848,0x14bbf344a4aa1e44,0xfe449f4244144404,0x49f01e1b49f1b00,0x731e01e21e01e21e,0xb337373e01df33c3,0xb6b1e35b1b5b2e1,0xab3338b331e26b0b,0x13030311e35b3ab3,0x35b1b5b1b5b5b233,0x1e31e26b0b0b6b1e,0x26b5b0b0b7b6b35b,0xf0071e233323e31e,0xf0006cdb1e0707cb,0x3b006b06b40400a6,0x3b02440663b0ac0,0xdb00013b100013b1,0xb6cdb80800040040,0x56c56c03b3edb03,0x17144013b100013b,0x111040404042e171,0x43e105e1004a6f04,0xe181187e1bb102e1,0xe0bb04b4b55bb4b1,0xb1e04b0ebbbeb9b1,0x5e1026f1e054b54,0xd01106e105e100fe,0x5bb4b8118be1bb19,0xbb06bbbdb6b4b4b5,0x11e04b054b56b1e0,0x6e02e10070007011,0xb6f01011e0111011,0xa0a03000ab0ab0,0x1811181e19d10181,0x127e155e1b6f1118,0x1e14b4b55b6f4b1e,0x2101e12b6fb6f210,0x70007011101154b5,0x11e01e16e02e100,0x11100ab0ab0dbf01,0x2081a1a18111818,0x132e1dbf10040f00,0xe134b550c3102fbe,0x33e15bdbf5b9b101,0x1711172e150c34b5,0x41e10404040404e,0xab059f0101004ebf,0x18100a0a03000ab0,0x10031f0002081717,0xb5559f4b00fe159f,0xb59feb9b101e14b4,0x2241e154b54b1e1e,0x3ccd3d22cbcb2224,0x44cb1e2cb20b0b3d,0xb0023c21b2cd2927,0x224cbcd8cb8cb443,0xc1b1b3ccd1d1dcd4,0xd8844cb2cb810013,0x7fbf0b07cdcd3cc,0x69f0b011141107,0x660b79f0bfb0b10b,0xb3e020210101e14b,0x8181e179f110cf00,0x79f014b79f10b11,0xb0201411b004b1d0,0x2fb2120004042e00,0x3e10101114b5527c,0x4b7c12118181e17c,0x16b006b6b006b01,0x811801]) (by decide +kernel)
def n33_d8_2 := decStates xRoots6 wBank 9 44 [0x1f11054bf00854bf,0x783c7f220fe010a9,0x5463fa747f0083cb,0x221e97f211fce23f,0x7c887f1c8fea01fc,0x4af090acaf008acb,0x974bf068de2215,0x7d4c3fc8c7f020fe,0x6122f17e721fcd83,0x3fc907f398fe5e1f,0x30fe3c1fe4a3faa8,0x4bf11004bf938ff2,0x3fca47f940fe4800,0x697c041bc903fca8,0xbe398fc211f8423,0x109]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l8_2 : LevelN true n33_T 8 n33_d8_2 := n33_g8 (decHints n33_P 3473 [0x6d3dcbcb22279727,0xb3e242240b0b3d3c,0xb0023c6626d2ac2c,0xd1f2cb24cb6d2e43,0x6deb21e6d8cb8cb4,0xc23c1b21d6d1d6d2,0x10103b021b3c1b3,0xc2fb21204043e044,0xc3e10101e14b5527,0x14b7c8181122e17,0x1116b006b6b006b,0xcb42274cb2741101,0x46d4c44c3d4cb444,0xd469f041b3d43c1b,0xb6d2cbd1fcb22203,0xb0023c21b26d6d2e,0xcbcb4cb46dcb4443,0x84cb84cb40404cb4,0x6d3beb6d1b1b6d6d,0x3beb4c4ceb3b6d00,0xb03b1b4c1b3c3b00,0x3c3c71b3c3c71b03,0x5b1b3c1b1b3c1b1b,0x1b3c31b3c1b33c1b,0x333c1b3c1b6c1b4b,0xcab5bab5bc6f0c3,0xb17b3381b81b330c,0x1ba3c83c17b04b04,0xc1b5b1bc6f0c81ba,0xb0c1b4b331b1b330,0xf2f0c0c1b3c1b8c4,0x8c7b33c1b1b0c31b,0x6f5bc6f7bc6f4b4b,0xb1b31b31b31b35bc,0xc74cbcb744b7b4b7,0x4c44c43d44cb4424,0x4c4cb404041b41b4,0xab4cb3febcb51fcb,0xba1b33cb3f4cabeb,0xcb13b1e013b34ca1,0xcb4b3fcb84747cb8,0xb40cb4cb43ccbcb4,0xe2fcbcb4cb454f0c,0x3beb3c1b1bb3f3c4,0xfebb3f3bb3f00b3f,0x3c1b3c3b003bebb3,0xc2797cb703b03b1b,0xc4c3d9bfcb99cb24,0x90e4c43d43d4c3d4,0xb4c663c4cacaceb9,0x447747cb2cb3b003,0xb22fcbcb3ccbeb84,0x9cbcb94a2fe3f0ec,0x3ceb4c4c4eeb451f,0x704403b03b1b4c1b,0x1e15e01e1007000,0xab0ab01cf01011e,0x182e18100a0a0300,0x2f00fe11cf182e18,0x1e14b4b551cf4b1d,0x56b1e16b7c7c6b10,0x404004db04ae154b,0x7111004cbf043e10,0xab0bb0de1bb17111,0x18100a0a03000ab0,0xb0035f0002081717,0xb101e194b2b2bbb4,0x2b4b2b4b1e19bb99,0xd4222cb444cb41e1,0x493d43c94cd9493,0xbcb22492403d4fbf,0xb494cdcb74cb974c,0x4cb4240404cb4cbc,0x933ccd9ab9ab9cd9,0x213b1e013b39a1ba,0x3c1b9cd3c8474798,0x2cd923bcd00cd3b9,0x3b0223c1b23b003b,0x337053702b02b3e0,0xb4b202b2e0330530,0x3805380334b04b05,0xb33304b022e05303,0x7b5351e3ab353a,0x1e0a300025b5b255,0xe31e0313a3a313a3,0x202cf22b0050553,0xb124b7c2b65622b2,0x7cfb26b556b56b14,0x1526b556b56b57b2,0x3a352550d5255100,0xb5b2b1e1521e525a,0x1e13e3730d3735b2,0x184e15b10b2b0d2b,0xb35b3ab333be1811,0xb0b15b1e135b1e3a,0x3a311a1a3e10b5b5,0x3330d333e1a3030d,0x8b1b8b2e1b17f2e1,0x1b8b1b3e3738b373,0x1b5b5b8b1b8b1b8b,0x3838b383335b1b5b,0xb9b1b4b1b4b38b1e,0xab35b3ab3331b8b1,0x5b4b4b7b7b38b1e3,0x13030311e31e5b7b,0x3338b3e3a38383a3,0x2b02b2e04b7b4b7b,0xb2e0303033705370,0x334b04b05b4b2b02,0x4b0053033805380,0x53ab33304b06b050,0xb55007b5351e3ab3,0x31e0a30006b5b5b6,0x3331e03a31313a3a,0xc3b3b50507b53335,0x72795f2972c2cdb2,0x2203b0b89f0b2c2,0x3b3b43b423bdb222,0xac22cdb13b13b3b2,0x62622edb2db3b2db,0x7b22b2c3b6e7f22c,0xf010223e03b257b5,0x1e100013b1d6f99,0x7111712b0502c02c,0xb2c089f2c01e171,0x2c55bb7b06fe1bb1,0xbb00bb1c1bb1e17b,0x7b53e10bbbdb0b1c,0x18d1157b50b57b00,0xe1036f0bd6f00b01,0x3e12b050bb0db01,0xbb1abf00d6f00202,0x17bbb55bb7b06fe1,0xbb00bb6b1e21bb1e,0x7b007b552523e16b,0xb4e125f0af110115,0x17b2d7d7bbbdbdbb,0x1bb138f2d48f2d1e,0xe17bbbbbdbbb7bde,0xb1e1dbbbdbbb1bb1,0x2c3b3b1e17d7b7d7,0x3b795f3b972c2cdb,0x6b03b3b3cf3b927,0x3b43b43b3bdb0e6b,0xdbac3b2cdb13b12e,0x3b62c63b4edb3bac,0x723b3b2b7b2b7b2c,0xb1b9f903ba9f1e07,0x101115e01e100013,0x1cc13e0700070110,0x5cc51e18111801fe,0xab0cc0110101111e,0x1110bccfb0bab000,0x1e5a000a03011010,0x1811101110111011,0x4e07000701fe0118,0x7b31e080008ee0fc,0xab07b2e07b03555,0xe0300bfcfb0bab00,0xb4e05353a000a032,0x5b2e010a0a01007,0x2702c272e030502c,0xb0b4fb4f2202c202,0x280222e0503b4f05,0xc55b4f3020280b7f,0x226bb4f00b4f6b32,0x31e2ab2b4f2ab2,0x2533a512132a5135,0x2002a012a0125233,0x71e14115e41e12e0,0xf14448bf44817181,0xf1e18171817ce1d0,0xab4d0f4101e13ed0,0x4101e11ed0fab444,0x2e14111e5a444a43,0x1fe04497f444240,0x9f1e019f1e070007,0xc9f51e080008ee0c,0xab0c9f2e0c9f01e5,0x2e05027cfb2ab000,0xe021e01e5a000a03,0x10b171e070101072,0xbc004cf0b0001707,0xb01c5bc1e01011e0,0x5651c001c0bbcfb0,0x10b150056c7f0b56,0xd00b1e00b0070717,0x2c001f5e00b2e08,0x2270121272e02b05,0xc4f22205cf22c201,0x504bc4f001f0c4f,0x202802af280222e,0x4f6b01f2c55c4f2c,0x4f2ab2226bc4f00c,0x2a53250051e2ab2c,0x125252a5d7f232a,0x5e12e0200270127,0x2b7b0bb92c0db92c,0xf9208e17b2b2c02c,0x118ce1bb1222c095,0x92c2b2bbb7b1e181,0xbb9ab9bb1c1bb1e1,0xb31c1e12bb92ab1c,0x11127b2b2a2b39a2,0x7079221e171117,0x7000701e15e01e1,0x181a181ace1fc13e,0xb0101e135557b31e,0xbfcfb0bab000ab07,0x181a181811102e10,0x2e101157b35531a,0x15e01e1007b00020,0x16cf13e07000701e,0xe56cf51e181118ee,0xab06cf0101e11,0xa0301e127cfb2ab,0x18102e10111e5a00,0xfc4e070007ee082e,0x557b31e080008ee0,0xab07b2e07b035,0xa032e03027cfb2ab,0x21e057b3553a000,0xd05b2e0a01010a2e,0xd0b00d0d2e030500,0x91f0d0b700d0d700,0xf0050391f05b091f,0xb09b00b005f005b,0x91f38040f9b807cf,0xb91f0091f7b30d55,0xb91f0b0b91f5b0b7,0x3ab0b91f91fab5,0xba513a5135335335,0x10b27f000b00b8f0,0xa0da010ba0b8f,0x70f4847484705fe4,0xe70f847484701fe4,0xf41e70f1e070f03,0x1e1b1e0ab444ab47,0x444141e0a444a434,0x3e15e01e14cb4041,0xfe1bb100700074e0,0x11e2bbb2b8111803,0xbb06bbbdb6b101e,0x301e2b1e1ab000ab,0x11717104e1a000a0,0x2b52f00011101171,0x39f00707072023e0,0x52f40401013e052f,0x52ffb0e52f052f2b,0x2b50e2bac0052ffb,0x1a9f100206062b5,0x70700071703b4e01,0xb3e02b9000113b,0xb94047e0939f000b,0xac009fb9fb999092,0x99f6062b52b52b,0x103b8d08d5e0b9f9,0xb77e1b30e1b35e1b,0x31e1ba5f0e1b70e1,0xa1b81ba8e1b31b1b,0x5f4b30e1ba5f381b,0xb5ba5f5ba5f1e4ba,0xb3ab0e1bab1ba5f1,0x1b831b331b331b31,0x1b11b1e4ba1b83a,0x15e01e133301b11b,0x1bb100700072e01e,0xe4bbb4b8111803fe,0xb06bbbdb6b101e11,0x4b6b1e1ab000ab0b,0x84e1a000a0306b4b,0x135531e2b6e18111,0x12b57555751e2b1e,0x5bb38111805fe1bb,0x6bbb5b6b151e1355,0x333e1ab555ab5bb5,0x54e1a503a5335335,0xe0111511a111a1a1,0x8000803fe0e6f06f,0xb1e0e6f01e5e6f5,0xab0e6f00be6ffb,0xa0301e51e0ab0,0x11008d5e0d6f0a,0xbf2e02b050cc0ec,0x4b9d1ec1cc9d75f0,0xccc19d19d1010151,0xccc00cccceccc55c,0xdaf5005eccceccce,0x333e5b09d11546f5,0xc9b0c1e6330c30c3,0x331e26b0b0b6b9b0,0xe5b1e636335b35b3,0x1e26b5b0b0b7b6b1,0x37b333766655f636,0xb0b6b663ce67b33,0x5b62f62f1e21e66b,0xf0c8cf1e662f0c5b,0xf0c27b8c0c7b0c67,0xf5b62f1e662f6263,0x62ffc5b62f7b5b62,0x655f9e6262f5b27b,0x21e67b3af111df7b,0x7b02fe1bb127b2cf,0x1bb1e17bbb2c2cbb,0xe12bbdb2dbbbdbbb,0x127b2c22c7b2c7b1,0x90a1feb22c95f25e,0x15f00a6f01e6a1f0,0x69f0b065f00ebf00,0xa1f60904c012f9b0,0x93ba1f00a1f3b1e6,0xf9a1f0b9a1f00a1f,0x700fe61e90ba1fa1,0x3b06f00b089f0b77,0xcf0b94f013b03cf1,0xf1920a7f0b05cf24,0x7772013b0195]) (by decide +kernel)
def n33_d8 : List (List Nat) := (n33_d8_0 ++ (n33_d8_1 ++ n33_d8_2))
theorem n33_l8 : LevelN true n33_T 8 n33_d8 := (LevelN_append n33_l8_0 (LevelN_append n33_l8_1 n33_l8_2))
def n33_x8 := toC16 n33_d8
set_option maxHeartbeats 0 in
theorem n33_len8 : 140 = n33_d8.length := by decide +kernel
def n33_d9_0 := decStates xRoots6 wBank 9 18 [0x7e3b1fc4c3f8087f,0x63f8687f148fe2a1,0x528fe1b1fc7e3f91,0x7d4e3f8547f188fe,0x47f090fe2b1fc7a3,0x887f00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l9_0 : LevelN true n33_T 9 n33_d9_0 := levelStep_fast (nl := 140) (nx := n33_x8) (decHints n33_P 1533 [0xb41f92f09f24f78b,0xbdc10f10f850f878,0x3fe4f10f10fabdca,0xf1108f31fa8ba8b0,0xf221dfe01dfd1f34,0x4e8ebf133f180f90,0x3f11e8b10f8bdc8b,0x1f8be1ff0f8b18b4,0xe850fae810f813ff,0xdc10f8b8b10f10f2,0x10f110f10fdc10f1,0xf161f8b1dc10fdc,0x44f102f18bb2f8b4,0xc8380c03f372e676,0xb3ab5bb1f3ef0df0,0xf7b13aa2fab1f5ba,0xa5e6aaa17b30f3cb,0xc5b5bb1fb1f6e62e,0xc0c7b1eae2fab1f0,0x1fa0cb2f0ce3f7b8,0xb1ffc5bb1f7b1eab,0xf1ea5bb1f5bb1f7b,0xbd2f7b2eaa2faac2,0x117111baf171f2f7,0x1bb1ab1ab2e18181,0xe1dd2e10bf1a1a11,0xb8d0d7bbbdbdbbb1,0xb104f8df3f8d1e17,0xbbbbdbbb7b00fe1b,0xdbbbdbbb1bb1e17b,0x3f3e10d7b0d7b1e1,0xf18187123f11171d,0xa163f111ab1ab172,0xf11112f188811a1,0x5072f0bb01e8118,0xf046f011155f112b,0x72f6e816e872f884,0x72f1e1bb72f5572f,0x5f1e1bb72fbb72f1,0x111e5f1158c58c13,0xf0818163f072e676,0xf5bab0ab5bc1f0da,0x5fa7f45f01ea1ac1,0xea5e6fbf36f30f09,0x1f15b1c1fc1f7e61,0x5f135f1116f11eac,0x1f11eac1fa161f1f,0xbc1f5bc1f1c1f00c,0x1026f1ac2f6ea1a5,0x7053f05bf07097f0,0xd05f0df0818112f0,0x45f0ededab0abbbe,0xdd22f0401df5a0a5,0x50ed0bb00110111,0xb7f0c7f1054f012b,0x514bed1bb1eded20,0xd144f129d119d111,0xed00ed1bbed55ede,0x97f00d7f12edbb21,0xf1122f0115f2f521,0xb4dab0e4d1e787d3,0x41166a6a6664d4da,0x4f06f1123f0111df,0xdf441fd4fa11df49,0x77725fee787770f0,0x7e4d1e64d6de84d8,0x81811171701015e6,0x6a666bb1ab1ab2e1,0x11b11df11177766a,0xe1bb14e71ce7aaf1,0x1e11e6bb67e11e61,0xe15e6dbbbdbbb1bb,0x85c94f2775f7c7f2,0xbc0f20f239f0af82,0xa6a66620f20fab2a,0x7f53f22cf9bf1266,0x20f77775f04fe716,0x1e620f5cc0f5c20f,0x5cbbf25c84f5c0cf,0xf1e620f6213ff1f,0xc0f20f20fc0f20f2,0xe6220f20fc0f20f2,0x6766676204f38f25,0x8a86e62ea1e61e86,0xc3f1bab3ab1bc3f3,0x1163f319f1b11888,0xb03f3e11df1b68f3,0xa7e8a5e8c3f827f1,0x3f4b4bc3f11eac3f,0xea1a5bc3f5bc3f1c,0xdf1714b14b1ae2f5,0xbb0db01e81171201,0xf01117af116c04b0,0xb1ab1118180cf07c,0x8837f1a1a111bb1a,0x817f111f11df1118,0xb4bbb7b3e819e8bb,0xbdbbb1bb1e17bbb4,0x7b4b7b116f1e1dbb,0xfb8f721116bf114b,0x3d1e894f273d301d,0x13c3d3c3de0f1d1d,0x23db9f48f213d99f,0xab1de0f2850f8bbf,0xa3c68f2e0fe0fab2,0x4cfd6f113afe7fa2,0xfde8e0f1e81112f2,0xf3c1de0fe0f8850,0x1e0fe0f1de0f11de,0xc21f5f3c12e0f1d2,0x676e621a9f12e3f3,0xe1bb17e61ea66766,0xabae11ea1a811184,0xb1e11eabbaab1bb1,0x11ea1a5bbb5bbb1b,0x1ea5af111021df11,0x6676e6d7f2e13ea1,0x667676421df321df,0x5b5b82f82f5e61ea,0xaf0c80c68f382f0c,0xc27b8c0c7b1ea834,0xf5bab5b82f3240f0,0x2f7b1ea82faab382,0x82f5b27b82ffc5b8,0x5f35cf7b13aa2fa2,0x8af2aaa2f8ea17b4,0x7bbb2cdb2c1e127b,0x1df18bf1717b2c2c,0x21118cf1e1717152,0x11188e1bb122c4bf,0x7bbb2c2cbb7b7e18,0xbb1e1ab1bb1ab111,0x5f1a1a1112bbdb21,0xc2126f1e1a12af16,0xe1a6f11ed2e127b2,0x21df77177100fe71,0xf183f121f21f7776,0x155f117af11e621,0xf199f8123f081faf,0x21f11e621f6143,0x1f0ab021f21f121f,0xf21f83f21fab83f2,0x7771e6a666a4e683,0x3cf89f54f0108cf1,0xe753f0f4f07f9cf0,0xf2e7677bd2e725f2,0xd75f7775f6e7621d,0xcf1e6bdcbadcbbdb,0xcbb9f48fcb46fcb7,0xdf001dfcbe1ff0f,0xd68cb41f51f8cbff,0xadbdbdadbdbd1e6b,0xbdbdadbdbdadbdbd,0xa8e6abadbdbdabad,0xff3fc11df4bfa666,0x4f9cfd11df169fb7,0x11077705f15f11,0xf010012b050dd0bb,0x709cf07038f0c11d,0x4bdd1bb1ddddabf0,0xa9f1e5f116bf1151,0xf081101df0102f1,0xdd1bbdd55dddd818,0xdddbbddbbdd1dd00,0xf1001abbbdd0ab0d,0xf0a018f55d2f58a,0xd022f011a6f11a53,0x11122fe]) n33_cfg n33_l8 n33_len8 rfl (by decide +kernel)
def n33_d9 : List (List Nat) := n33_d9_0
theorem n33_l9 : LevelN true n33_T 9 n33_d9 := n33_l9_0
def n33_x9 := toC16 n33_d9
set_option maxHeartbeats 0 in
theorem n33_len9 : 18 = n33_d9.length := by decide +kernel
def n33_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l10_0 : LevelN true n33_T 10 n33_d10_0 := levelStep_fast (nl := 18) (nx := n33_x9) (decHints n33_P 52 [0x67a7ab7ab751f787,0xe4f750f714f724f7,0x8a803fab8ab8abab,0x890f861f892f8b2f,0xa13fad4fa44fdeab,0x41f30f40ff1fa80f]) n33_cfg n33_l9 n33_len9 rfl (by decide +kernel)
def n33_d10 : List (List Nat) := n33_d10_0
theorem n33_l10 : LevelN true n33_T 10 n33_d10 := n33_l10_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 11 := lowSearch n33_B n33_l10 (by decide +kernel)

def raw : Nat := 4557642547923184170
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n33_T) (V := 13) (p0 := 1) (p1 := 7) (p2 := 15) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n33_B n33_L h hlt

end PEqualNP.Outside.V_meta_129877__k13

theorem PEqualNP.Outside.V_meta_129877__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642547923184170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642547923184170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129877__k13.upper, PEqualNP.Outside.V_meta_129877__k13.lower⟩
