import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127267__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 18374966859414961920
def w9 : Nat := 17940362863843014904
def w10 : Nat := 14178673876263027908
def w11 : Nat := 4919131752989213764
def w12 : Nat := 18085043209519168250
def w13 : Nat := 15914838024376868060
def w14 : Nat := 3472328296227680304
def w15 : Nat := 10127624197330734220
def w16 : Nat := 5497853135693827148
def w17 : Nat := 11574427654092267680
def w18 : Nat := 13889313184910721216
def w19 : Nat := 5787213827046133840
def w20 : Nat := 3526372316402430192
def w21 : Nat := 12259548201515919906
def w22 : Nat := 12249977906276641280
def w23 : Nat := 14699973487531969536
def w24 : Nat := 57421771435671756
def w25 : Nat := 18229723555195321596
def w26 : Nat := 18378344610675883788
def w27 : Nat := 14916149568230969088
def w28 : Nat := 18226345803934399728
def w29 : Nat := 922126094231669964
def w30 : Nat := 868082074056920076
def w31 : Nat := 18432388630850633676
def w32 : Nat := 1080880403494997760
def w33 : Nat := 16204198715729174752
def w34 : Nat := 18384537154654240546
def w35 : Nat := 2459565876494606882
def w36 : Nat := 18422818335611355050
def w37 : Nat := 6076574518398440532
def w38 : Nat := 14757394382794312704
def w39 : Nat := 18446462603027742720
def w40 : Nat := 5714861512335508548
def w41 : Nat := 868294004923223244
def w42 : Nat := 18442520853841248000
def w43 : Nat := 18397203674638057284
def w44 : Nat := 22236815223095364
def w45 : Nat := 12288259087233755784
def w46 : Nat := 17361376567555522560
def w47 : Nat := 18432107379212156928
def w48 : Nat := 6144129543616877892
def w49 : Nat := 6867801708908467524
def w50 : Nat := 1084522862180368332
def w51 : Nat := 17364755143450165452
def w52 : Nat := 17361601744100969676
def w53 : Nat := 225176545447116
def w54 : Nat := 14754016683072998400
def w55 : Nat := 3688504170768249600
def w56 : Nat := 1085086035472220160
def w57 : Nat := 18446742978492890880
def w58 : Nat := 18432387754677305088
def w59 : Nat := 14757170082422194176
def w60 : Nat := 8608424273594762308
def w61 : Nat := 18389322083230547712
def w62 : Nat := 18429010879589711808
def w63 : Nat := 18388477864458649392
def w64 : Nat := 14703351238792891404
def w65 : Nat := 18229670572478745804
def w66 : Nat := 1081144286285725440
def w67 : Nat := 18445899429735890892
def w68 : Nat := 18392419407486713856
def w69 : Nat := 18389041707765399552
def w70 : Nat := 3378575894642892
def w71 : Nat := 3689517697150995660
def w72 : Nat := 70932570320928972
def w73 : Nat := 18378345435309604812
def w74 : Nat := 6076556857492915268
def w75 : Nat := 18446687779573189836
def w76 : Nat := 3689292520605548544
def w77 : Nat := 71776119077928960
def w78 : Nat := 67555025218437360
def w79 : Nat := 17348130476094714048
def w80 : Nat := 54044020174749888
def w81 : Nat := 17307597460963651632
def w82 : Nat := 57420895262343168
def w83 : Nat := 17361588498421825728
def w84 : Nat := 17361429550272098352
def w85 : Nat := 14770906264011328764
def w86 : Nat := 3689348595698578176
def w87 : Nat := 17361640450346250240
def w88 : Nat := 264913582878960
def w89 : Nat := 12153149036796881064
def w90 : Nat := 18442521884633399280
def w91 : Nat := 18446473641093696010
def w92 : Nat := 12295014589755599520
def w93 : Nat := 6147507294877799760
def w94 : Nat := 18445336677350834170
def w95 : Nat := 18446462645977415690
def w96 : Nat := 18446556405113509200
def w97 : Nat := 2814792717434890
def w98 : Nat := 18446650250148948650
def w99 : Nat := 187647121205930
def w100 : Nat := 18375529817958448898
def w101 : Nat := 18446464810640933378
def w102 : Nat := 18433514547937607632
def w103 : Nat := 18446692194799571152
def w104 : Nat := 18374967005443850018
def w105 : Nat := 18377781652132396810
def w106 : Nat := 18397485201154441040
def w107 : Nat := 18446550907555369040
def w108 : Nat := 18374967589559402410
def w109 : Nat := 2459795468266435314
def w110 : Nat := 2459530554683556354
def w111 : Nat := 18374967890207113200
def w112 : Nat := 6510615555426900570
def w113 : Nat := 3689347710935314994
def w114 : Nat := 18374967933156786170
def w115 : Nat := 17723071912712929280
def w116 : Nat := 18446743021442563850
def w117 : Nat := 68961369310167040
def w118 : Nat := 3689294728218739202
def w119 : Nat := 18374966902364634890
def w120 : Nat := 14757448241684217084
def w121 : Nat := 18379189027016277770
def w122 : Nat := 18446727516610621680
def w123 : Nat := 18446743708637331370
def w124 : Nat := 2459583537400132146
def w125 : Nat := 9838298827789478056
def w126 : Nat := 2314885530818453536
def w127 : Nat := 144680345676153346
def w128 : Nat := 15046755950319947984
def w129 : Nat := 18446500132451983906
def w130 : Nat := 37529424241186
def w131 : Nat := 3617008641903833650
def w132 : Nat := 18446738554676574970
def w133 : Nat := 275951648832250
def w134 : Nat := 11038065953290
def w135 : Nat := 3689330050029789730
def w136 : Nat := 1085097073538173450
def w137 : Nat := 17361652519204354810
def w138 : Nat := 12297917687000660730
def w139 : Nat := 12297652773417781770
def w140 : Nat := 18403677745132797798
def w141 : Nat := 18394107449893519172
def w142 : Nat := 7378697629483820646
def w143 : Nat := 13527405908887011328
def w144 : Nat := 52635820657147904
def w145 : Nat := 15986934255957377024
def w146 : Nat := 18446463479201071308
def w147 : Nat := 18446686903399861248
def w148 : Nat := 281251638476748
def w149 : Nat := 876173328588
def w150 : Nat := 280375465148160
def w151 : Nat := 18446518678120772352
def w152 : Nat := 71776995251257548
def w153 : Nat := 18374967735588290508
def w154 : Nat := 14757170958595522764
def w155 : Nat := 3674993371882992384
def w156 : Nat := 18446575191300466278
def w157 : Nat := 18446537661876225092
def w158 : Nat := 13474975696904305408
def w159 : Nat := 18446729724223812338
def w160 : Nat := 205608674441984
def w161 : Nat := 15924971278159633664
def w162 : Nat := 18446668211702184704
def w163 : Nat := 4971692514797879296
def w164 : Nat := 18374742559042843392
def w165 : Nat := 18393901841219077188
def w166 : Nat := 3746769490960921344
def w167 : Nat := 57702146900819916
def w168 : Nat := 14738179901698377864
def w169 : Nat := 18374686483949813760
def w170 : Nat := 13522827173100698538
def w171 : Nat := 14771525306237779968
def w172 : Nat := 6148895926524396612
def w173 : Nat := 13527593556008217258
def w174 : Nat := 14700029562624999168
def w175 : Nat := 18422724877122972330
def w176 : Nat := 57646071807790284
def w177 : Nat := 14699974363705298124
def w178 : Nat := 12297829382462507530
def w179 : Nat := 18446744073620093610
def w180 : Nat := 12297641735351828480
def w181 : Nat := 12297829379778152970
def w182 : Nat := 18446744073441177600
def w183 : Nat := 3772834016
def w184 : Nat := 262705969688302
def w185 : Nat := 17216698429492559872
def w186 : Nat := 17216961131689414158
def w187 : Nat := 4042322160
def w188 : Nat := 262705985416958
def w189 : Nat := 18446744073423220462
def w190 : Nat := 17294086455919964160
def w191 : Nat := 18446744069987246626
def w192 : Nat := 18446744072850558156
def w193 : Nat := 187647136934650
def w194 : Nat := 14757432788391882478
def w195 : Nat := 18446744073441136640
def w196 : Nat := 15769840
def w197 : Nat := 18446744073655868620
def w198 : Nat := 4008636142
def w199 : Nat := 18446744069430313200
def w200 : Nat := 12297791853048793224
def w201 : Nat := 18446744069414584320
def w202 : Nat := 2694881440
def w203 : Nat := 11574392332281217152
def w204 : Nat := 4026593280
def w205 : Nat := 17361641481122672640
def w206 : Nat := 14757395259776105724
def w207 : Nat := 15728880
def w208 : Nat := 18446744069665066734
def w209 : Nat := 18446744073692839680
def w210 : Nat := 18369900232523579118
def w211 : Nat := 4277075694
def w212 : Nat := 1075813776603614958
def w213 : Nat := 18446744072917930192
def w214 : Nat := 3503345872
def w215 : Nat := 768438411859724970
def w216 : Nat := 17447774138291909154
def w217 : Nat := 18216212550151634124
def w218 : Nat := 3435973836
def w219 : Nat := 18446744073476960802
def w220 : Nat := 266227842871842
def w221 : Nat := 18446744073655876812
def w222 : Nat := 4062376482
def w223 : Nat := 18446744069450367522
def w224 : Nat := 153687682371944994
def w225 : Nat := 2863311530
def w226 : Nat := 12297829381900372104
def w227 : Nat := 14911082941339586286
def w228 : Nat := 12297651115560405128
def w229 : Nat := 18446744073120046300
def w230 : Nat := 18446744073420992204
def w231 : Nat := 15982393049595305420
def w232 : Nat := 18446744071738919562
def w233 : Nat := 18446744072277895850
def w234 : Nat := 178956970
def w235 : Nat := 18446744071707461802
def w236 : Nat := 18446744069593500330
def w237 : Nat := 18062524867779689130
def w238 : Nat := 4205509290
def w239 : Nat := 18446744070255686178
def w240 : Nat := 3612504973555937826
def w241 : Nat := 18446744072886341358
def w242 : Nat := 18062524863742609930
def w243 : Nat := 275608051448490
def w244 : Nat := 3689348814724018722
def w245 : Nat := 3471757038
def w246 : Nat := 768438411849239050
def w247 : Nat := 3689348813918700066
def w248 : Nat := 3689348814455579170
def w249 : Nat := 1152657617700129450
def w250 : Nat := 230531523540025890
def w251 : Nat := 11574251594792829056
def w252 : Nat := 12659491613432581260
def w253 : Nat := 5787368359969479900
def w254 : Nat := 5787249148857184368
def w255 : Nat := 1157442765409226768
def w256 : Nat := 12297679264776069666
def w257 : Nat := 17216735958916801058
def w258 : Nat := 1157667941954673884
def w259 : Nat := 4278255360
def w260 : Nat := 17361641477111808240
def w261 : Nat := 250482414
def w262 : Nat := 572662306
def w263 : Nat := 18446744072109465760
def w264 : Nat := 3381691970726276846
def w265 : Nat := 18446744070559908932
def w266 : Nat := 17601461820663854148
def w267 : Nat := 3974950124
def w268 : Nat := 17072280789786094828
def w269 : Nat := 18446546492328987724
def w270 : Nat := 18446744070694653004
def w271 : Nat := 18180183203368467532
def w272 : Nat := 18446744070223048752
def w273 : Nat := 17294098181180684970
def w274 : Nat := 17293910534059479040
def w275 : Nat := 17294087143114731680
def w276 : Nat := 6872295447291972684
def w277 : Nat := 17294100526232829132
def w278 : Nat := 11683078652985254434
def w279 : Nat := 18446476673340607692
def w280 : Nat := 3705461980
def w281 : Nat := 67730947078922480
def w282 : Nat := 17207390840222969548
def w283 : Nat := 18446744073135775180
def w284 : Nat := 2292877482
def w285 : Nat := 9847833801217706154
def w286 : Nat := 178916010
def w287 : Nat := 206338818882474
def w288 : Nat := 12727366751153598624
def w289 : Nat := 5787355114290335952
def w290 : Nat := 841101858
def w291 : Nat := 17339123139398922400
def w292 : Nat := 14757395259808743150
def w293 : Nat := 13898320521606512864
def w294 : Nat := 17294086456098880170
def w295 : Nat := 14757395259003424494
def w296 : Nat := 14757395259540303598
def w297 : Nat := 18216212550187417326
def w298 : Nat := 12297829382437251208
def w299 : Nat := 8102099357864587376
def w300 : Nat := 17149969068787297792
def w301 : Nat := 4966983229185606894
def w302 : Nat := 17216773488341042244
def w303 : Nat := 18446744073407622656
def w304 : Nat := 18446744073456906480
def w305 : Nat := 8584554829632927522
def w306 : Nat := 6124988953138320640
def w307 : Nat := 12731870419501494448
def w308 : Nat := 12682330067674640384
def w309 : Nat := 49540351826854064
def w310 : Nat := 17361464872083148880
def w311 : Nat := 18374779942438196480
def w312 : Nat := 11574511543393512684
def w313 : Nat := 16927600444109941482
def w314 : Nat := 3038287259199220266
def w315 : Nat := 13455272147882261178
def w316 : Nat := 17361553176610775200
def w317 : Nat := 48038393173158570
def w318 : Nat := 67741985144875770
def w319 : Nat := 16927342153366634496
def w320 : Nat := 12297904441321516782
def w321 : Nat := 11574286366848065568
def w322 : Nat := 12605204747216924398
def w323 : Nat := 1224997790627664128
def w324 : Nat := 18446639212082995360
def w325 : Nat := 18446556061516125440
def w326 : Nat := 17197820544983690922
def w327 : Nat := 2497847057451721386

def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w6,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w7,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 4574601124375183228
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,3,4,5,6,8,9,10,12],[0,1,7,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,64,256,512,1024,4096]
def s1_QM : List Nat := [1,2,128,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 9 4 16 4581298449 68719476735 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 3761688987579986996
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32]
def s2_QM : List Nat := [1,2,8,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w9],[w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w4,w2],[w11,w4,w2],[w4,w2,w12],[w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8536140394893047414
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16,32,64]
def s3_QM : List Nat := [1,8,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w3,w4,w12],[w14,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8459015074435331428
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,5,8,12,13,14],[0,1,3,4,9,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,32,256,4096,8192,16384]
def s4_QM : List Nat := [1,2,8,16,512,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 6 6 64 1090785345 68719476735 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1504]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 8970181431921507452
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64]
def s5_QM : List Nat := [1,2,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w15,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w4,w2],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 13599952493558414524
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128]
def s6_QM : List Nat := [1,2,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w16,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w4,w2],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 17565432473880687556
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,7,8,13,14],[0,3,5,10])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,128,256,8192,16384]
def s7_QM : List Nat := [1,8,32,1024]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 5 4 16 69905 1048575 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1504]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 6944656592455360608
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [32,64]
def s8_QM : List Nat := [2,4,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2]]
def s8_d_1 : List (List Nat) := [[w17,w18],[w14,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w17,w4,w2],[w14,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [4896]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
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
def s9_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 8484911167435732416
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[6,7,8,10,12,13,14],[2,4,9,11,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,256,1024,4096,8192,16384]
def s10_QM : List Nat := [4,16,512,2048,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 31 7 5 32 1108378657 34359738367 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,4,5,3,6]]
def s10_d_3 : List (List Nat) := [[w20,w3,w4,w8],[w21,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w22,w4,w2,w8],[w3,w23,w4,w2,w8],[w24,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 8 [1076961792]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 13 [16237258132095514336,1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 17795682518166861558
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16,128]
def s11_QM : List Nat := [1,8]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 3 4 2 4 85 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,3]]
def s11_d_1 : List (List Nat) := [[w7,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w3,w2,w25],[w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 2 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12321]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 18319796922153238076
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[3,1,2],false),(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[2,3,4,5,9,10,11,12,13,14,15],[1,6,7,8])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,512,1024,2048,4096,8192,16384,32768]
def s12_QM : List Nat := [2,64,128,256]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 7 7 15 11 4 16 1172812402961 17592186044415 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,1,7,8,10,16,0,14,3,4,5,6,9,11,12,20],[17,18,19,13]]
def s12_d_3 : List (List Nat) := [[w3,w18,w25,w8],[w3,w4,w2,w26],[w3,w4,w27,w2],[w3,w4,w28,w8],[w29,w3,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [6]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 5 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w3,w18,w4,w2,w8],[w3,w4,w2,w25,w8],[w30,w3,w4,w2,w8],[w3,w23,w4,w2,w8],[w3,w4,w2,w8,w31],[w24,w3,w4,w2,w8],[w32,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 5) (nx := s12_x_3) (decHints s12_P 24 [10756849303426175489,4307157264]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 7 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 7) (nx := s12_x_4) (decHints s12_P 21 [5887085825533804800,628171564578484916]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 15625477333024561368
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,16,128]
def s13_QM : List Nat := [2,4,32]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 3 3 8 73 511 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s14_T : Nat := 8457889157348357472
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,6,8,10,12,13,14],[1,2,4,7,9,11,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,64,256,1024,4096,8192,16384]
def s14_QM : List Nat := [2,4,16,128,512,2048,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 127 7 7 128 4432676798593 562949953421311 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s14_d_3 : List (List Nat) := [[w3,w4,w33,w8],[w3,w4,w2,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w3,w4,w1,w2,w8],[w35,w3,w4,w2,w8],[w3,w4,w2,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 8 [1427182595]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 24 [9307782840853554,128867966978]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 8589621456524310324
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,4,5,8,9,13,14],[0,1,3,6,7,11,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,16,32,256,512,8192,16384]
def s15_QM : List Nat := [1,2,8,64,128,2048,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 127 7 7 128 4432676798593 562949953421311 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,3,1,4,5,6]]
def s15_d_3 : List (List Nat) := [[w37,w4,w2,w8],[w3,w4,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w11,w4,w2,w8],[w3,w4,w2,w25,w8],[w30,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 8 [356528896]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 17 [1305501167620473568,4385]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 15947489619899112784
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[4,6,8,15],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [16,64,256,32768]
def s16_QM : List Nat := [1,4,32,128,512]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 4 5 32 33825 1048575 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9186273709218607940
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,16,20),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (281470681808895,4,[0,1,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (71777214294589695,6,[0,2,4,1],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s17_B s13_B s13_L (by decide +kernel)
def s17_Z : List SliceD := [(71776119077928960,4,[0,1,2],false),(12297641735351828480,4,[1,2,3],false),(281470681808895,4,[0,1,3],false),(1085102592571150095,5,[0,1,4,3],false),(361700864190383365,4,[4,1,3],false),(71777214294589695,6,[0,2,4,1],false),(6148914691236517205,6,[2,1,3,4],false),(16557098929935,4,[0,1,3],false),(12297829382473034410,6,[1,2,4,3],false),(17361641481138401520,6,[0,1,3,4],false),(264913582878960,4,[0,1,3],false),(14757395258967641292,4,[4,2,3,0],true),(723401728380766730,3,[1,4,3],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(2,[(3,0,1)]),(3,[(0,0,1)]),(4,[]),(4,[(3,0,1)]),(5,[(3,0,3),(0,1,2)]),(5,[(0,1,2),(0,0,3)]),(0,[(0,0,1)]),(2,[(0,0,1)]),(5,[(3,1,2),(0,0,3)]),(5,[(3,0,3)]),(1,[(1,0,2)]),(6,[(0,1,3),(1,4,2)]),(7,[(3,0,1)]),(8,[(1,0,3)]),(6,[(0,1,3),(0,0,3)]),(9,[(0,0,1)]),(7,[(0,0,1)]),(6,[]),(9,[(3,0,1)]),(1,[(1,1,2)]),(3,[(3,0,1)]),(9,[(3,0,1),(1,2,3)]),(1,[(3,1,2)]),(6,[(3,0,3),(1,4,1)]),(0,[(3,0,1),(3,3,2)]),(6,[(0,0,3)]),(9,[]),(5,[]),(10,[]),(0,[]),(8,[]),(9,[(2,1,2),(1,4,3)]),(11,[]),(2,[]),(5,[(0,1,2)]),(6,[(1,1,2)]),(5,[(0,0,3)]),(8,[(2,0,3)]),(6,[(2,1,2)]),(6,[(0,1,3)]),(6,[(1,1,3)]),(9,[(0,0,1),(1,1,3)]),(6,[(2,1,3)]),(9,[(2,1,3),(0,0,1)]),(6,[(3,1,3)]),(6,[(3,0,3)]),(6,[(1,2,3)]),(9,[(0,0,1),(1,2,3)]),(6,[(3,2,3)]),(8,[(0,0,1)]),(8,[(3,0,1)]),(8,[(2,1,3)]),(5,[(0,1,3)]),(9,[(1,1,2)]),(7,[]),(5,[(3,1,3)]),(9,[(2,1,2)]),(5,[(1,1,3)]),(9,[(1,1,2),(0,4,0)]),(12,[]),(9,[(1,1,2),(2,4,0)]),(5,[(3,1,2)]),(9,[(1,2,3)]),(5,[(2,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,6,8,9,12,13,18,19,20,21,22,24,25,26,27,29,30],[0,1,3,4,5,7,10,11,14,15,16,17,23,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,64,256,512,4096,8192,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,536870912,1073741824]
def s17_QM : List Nat := [1,2,8,16,32,128,1024,2048,16384,32768,65536,131072,8388608,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 66 66 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,28,4,22,29,14,34,19,32,20,56,31,2,0,21,11],[35,12,6,27,17,5,36,7,38,3,15,9,8,58,23,39],[55,13,41,16,18,30,40,63,47,66,69,25,73,76,78,37],[51,67,68,72,75,52,70,74,77,79,80,46,107,108,109,10],[24,71,81,82,53,94,83,84,99,110,115,64,26,50,85,86],[87,88,89,91,95,97,57,100,106,111,114,118,119,121,123,125],[128,134,135,145,90,92,93,96,98,54,101,102,103,104,105,112],[113,117,120,122,126,129,130,131,132,133,136,33,42,44,45,48],[59,61,116,124,127,148,149,43,49,60,62,137,138,139,140,141],[142,143,144,146,147,150,151,152,153,154,155,65]]
def s17_d_4 : List (List Nat) := [[w0,w38,w2,w31,w39],[w40,w4,w8,w31,w39],[w24,w40,w4,w8,w39],[w41,w11,w4,w42,w39],[w40,w4,w8,w43,w39],[w44,w40,w4,w8,w39],[w45,w4,w46,w8,w47],[w48,w4,w46,w8,w47],[w49,w4,w8,w31,w39],[w50,w3,w4,w42,w39],[w3,w4,w51,w42,w39],[w41,w3,w4,w52,w8],[w53,w41,w3,w4,w42],[w41,w3,w54,w42,w39],[w41,w55,w3,w42,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 13 [13452844731217326123,1780401]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 15 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w0,w4,w46,w8,w31,w39],[w56,w0,w4,w8,w31,w39],[w0,w4,w2,w31,w39,w57],[w24,w0,w4,w46,w8,w39],[w24,w56,w0,w4,w8,w39],[w0,w4,w2,w8,w58,w39],[w0,w4,w2,w58,w39],[w0,w59,w4,w46,w8],[w0,w59,w4,w2,w8,w57],[w60,w4,w2,w8,w39],[w53,w0,w4,w46,w8],[w0,w4,w2,w8,w61,w39],[w0,w38,w4,w2,w8,w39],[w11,w4,w2,w8,w62,w39],[w11,w4,w2,w8,w63,w39],[w11,w4,w46,w8,w31,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 15) (nx := s17_x_4) (decHints s17_P 56 [5422600789285456763,18110857290674138219,10127469713797376876,8618987254240221952,13973174353828519429,2002954408076947905,0]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w56,w11,w4,w8,w31,w39],[w24,w11,w4,w46,w8,w39],[w24,w56,w11,w4,w8,w39],[w11,w4,w2,w8,w58,w39],[w11,w4,w2,w58,w39],[w11,w59,w4,w46,w8],[w11,w4,w2,w8,w61,w39],[w11,w64,w4,w2,w8,w39],[w41,w11,w4,w2,w8,w39],[w11,w4,w2,w8,w42,w39],[w11,w4,w2,w42,w39],[w11,w4,w46,w65,w8,w39],[w41,w11,w4,w46,w8,w39],[w11,w4,w46,w8,w42,w39],[w11,w4,w46,w42,w39],[w66,w11,w4,w46,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 15) (nx := s17_x_4) (decHints s17_P 79 [14316991031734964077,630533751338391222,1953202327583955230,14065795740177525504,12964714454447242067,12950030092375986321,12932987593443980222,12921107384523351985,1782449]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w40,w4,w8,w39],[w24,w3,w4,w2,w62,w39],[w45,w4,w46,w8,w31,w39],[w56,w45,w4,w8,w31,w39],[w45,w4,w2,w31,w39,w57],[w45,w4,w2,w8,w47,w39],[w48,w4,w46,w8,w31,w39],[w56,w48,w4,w8,w31,w39],[w48,w4,w2,w8,w47,w39],[w24,w3,w4,w46,w31,w39],[w24,w56,w3,w4,w31,w39],[w3,w4,w2,w58,w31,w39],[w3,w59,w4,w46,w8,w31],[w3,w59,w4,w2,w31,w57],[w3,w4,w2,w31,w42,w39],[w50,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 15) (nx := s17_x_4) (decHints s17_P 49 [1294239247639828889,6773729938103202272,15615889582625426695,7812357130350873857,3729889936605744235,263093]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w3,w4,w46,w31,w42,w39],[w3,w4,w46,w8,w67,w39],[w50,w3,w4,w46,w8,w39],[w3,w4,w46,w8,w47,w31],[w3,w38,w4,w2,w31,w39],[w3,w4,w2,w47,w31,w57],[w24,w3,w4,w2,w8,w68],[w24,w3,w4,w2,w58,w39],[w24,w56,w3,w4,w8,w69],[w24,w3,w59,w4,w46,w8],[w3,w4,w2,w51,w8,w39],[w70,w3,w4,w2,w8,w39],[w24,w3,w4,w2,w42,w39],[w3,w4,w46,w51,w8,w39],[w70,w3,w4,w46,w8,w39],[w24,w3,w4,w46,w42,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 15) (nx := s17_x_4) (decHints s17_P 41 [74506969655620530,12406269091199438867,13853159351460588403,14305767042616115]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w3,w38,w4,w2,w58,w39],[w71,w3,w4,w2,w8],[w53,w3,w4,w2,w42],[w3,w4,w46,w52,w8],[w53,w3,w4,w46,w65,w8],[w53,w41,w3,w4,w46,w8],[w53,w3,w4,w46,w42],[w72,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w73,w39],[w3,w54,w4,w2,w8,w39],[w3,w54,w4,w2,w42,w39],[w3,w4,w2,w42,w67,w39],[w70,w3,w4,w2,w42,w39],[w55,w3,w4,w2,w42,w39],[w74,w4,w46,w65,w8,w39],[w41,w3,w4,w65,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 15) (nx := s17_x_4) (decHints s17_P 81 [16409625776698885739,12321860343121496752,13455263305725500080,1953067639774490802,12370045789110381533,8877486755195588155,13995837182636209074,3466394268723395379,5987105]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w72,w3,w4,w46,w8,w39],[w3,w4,w46,w8,w73,w39],[w41,w3,w4,w8,w42,w39],[w41,w3,w4,w42,w39],[w3,w54,w4,w46,w8,w39],[w55,w3,w4,w46,w8,w39],[w3,w54,w4,w46,w42,w39],[w3,w4,w46,w42,w67,w39],[w70,w3,w4,w46,w42,w39],[w55,w3,w4,w46,w42,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 15) (nx := s17_x_4) (decHints s17_P 49 [8877477065381097499,16123416747580283835,12696126554925023198,15254516001227683768,12948899115618775481,4049]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := ((s17_d_5_0 ++ (s17_d_5_1 ++ s17_d_5_2)) ++ (s17_d_5_3 ++ (s17_d_5_4 ++ s17_d_5_5)))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append s17_l_5_0 (LevelN_append s17_l_5_1 s17_l_5_2)) (LevelN_append s17_l_5_3 (LevelN_append s17_l_5_4 s17_l_5_5)))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 90 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w0,w4,w2,w8,w31,w39],[w24,w0,w4,w2,w8,w39],[w0,w59,w4,w2,w8,w39],[w0,w4,w2,w8,w39,w75],[w53,w0,w4,w2,w8,w39],[w76,w0,w4,w2,w8,w39],[w0,w4,w46,w8,w39],[w56,w0,w4,w8,w39],[w0,w4,w2,w8,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 286 [15801806515323358203,11235104898019679179,14823552936443681771,11235297770166771721,13027154545484426139,2025718075692530628,8580591016984060,15424719648412376043,14267516241013492168,17296581041003286729,14322843869137280020,12682715649712062561,8684910526679718665,13848199460027369408,2661658324778404609,12323537551078257487,13384331818203874000,17296011470963523257,211932483161856,13741013439361355403,14037722034813783756,14631802855853534896,13896138725963533312,990807157655002573,882982427063999500,5713661376951421952,927099220801912244,2371990572911427645,61643074554600192,0]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w77,w0,w4,w2,w8,w39],[w11,w18,w4,w2,w8,w39],[w14,w11,w4,w2,w8,w39],[w11,w4,w2,w8,w31,w39],[w24,w11,w4,w2,w8,w39],[w11,w59,w4,w2,w8,w39],[w76,w11,w4,w2,w8,w39],[w78,w11,w4,w2,w8,w39],[w11,w4,w46,w2,w8,w39],[w11,w4,w46,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 293 [11235104922443301319,2446774886899706779,914453976959458523,5445864848462018680,3716482982743421933,12969605599206288697,4150405288430993460,13816960917444607929,10633858862126775741,23844792110741263,5432354027188287365,5425445899357409285,542556279142659254,17518814205840711804,12150725736617281,707158600071447888,23843330365561136,4111648884784279558,5765620811970852408,10635695518168037647,10589705007504853168,17879067014863231283,11066350995981939618,18099751263016098192,2235961415006925728,2268473012320935429,31496602]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w56,w11,w4,w8,w39],[w77,w11,w4,w2,w8,w39],[w3,w4,w2,w8,w62,w39],[w3,w18,w4,w2,w8,w31,w39],[w24,w3,w18,w4,w2,w8,w39],[w3,w4,w2,w8,w63,w39],[w24,w14,w3,w4,w2,w8,w39],[w45,w4,w2,w8,w31,w39],[w48,w4,w2,w8,w31,w39],[w24,w3,w4,w2,w31,w39],[w3,w59,w4,w2,w8,w31,w39],[w3,w4,w79,w2,w8,w31,w39],[w3,w4,w46,w2,w8,w31,w39],[w3,w4,w46,w8,w31,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 259 [698058760923318681,9646758509623061342,5405332420841658368,5405638968141000718,1144750451500962379,3700869488987870237,1383082229933016490,8679052012178846017,1374498472612736040,5500290426795668162,13279984982984219580,2298232610881236157,7007560355284775676,13813876787294549532,7273564869801770431,7738507143497600870,8206961478042722123,13983414009272363883,5828218733897912071,7152911414772983026,1147297898087797747,626154013422171831,17359037968781345343,5710299601813048288,4569863967584601543,29686998872502]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w56,w3,w4,w8,w31,w39],[w3,w4,w2,w31,w39,w57],[w3,w4,w2,w8,w47,w31,w39],[w80,w24,w3,w4,w2,w8,w39],[w24,w3,w4,w81,w2,w8,w39],[w82,w24,w3,w4,w2,w8,w39],[w24,w3,w4,w2,w8,w69,w39],[w24,w3,w59,w4,w2,w8,w39],[w24,w76,w3,w4,w2,w8,w39],[w24,w3,w4,w46,w2,w8,w39],[w24,w3,w4,w46,w8,w39],[w24,w56,w3,w4,w8,w39],[w3,w4,w2,w8,w58,w39],[w3,w4,w2,w58,w39],[w3,w59,w4,w2,w8,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 271 [13500767031465356892,15921052437687308141,12830522018629615824,7717932230295778,5746512517642550555,14105527677308625396,12902626793146672819,7204949149425691558,1130950333136061199,3099253980701913277,313069491926905391,5488536580276811012,17514836788547368636,4014880659023774867,7805505847359823,8915738543491382299,13964585728990032687,1093014669402903234,12806054809672203458,1093179522522735301,14318846604808993986,12839534873101760182,6562610021489968128,7805940292874753371,7812430472527244173,6155131335909750469,7732881440373994922,6175936314854757739,4542455968333917035,755924750428]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w3,w59,w4,w46,w8],[w3,w59,w4,w2,w8,w57],[w3,w4,w83,w8,w39],[w3,w4,w84,w8,w39],[w53,w76,w3,w4,w2,w8],[w53,w3,w4,w46,w2,w8],[w53,w3,w4,w46,w8],[w3,w4,w2,w8,w61,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 221 [2236248448125419660,12817398508714461381,13093566868388254129,17343839240067593649,12805340890276245472,739729037798987189,5767427820389187103,12733412491860509184,284443388283394,804792088045694465,4551094212504331,432351114388758544,48137720287701856,12442150743474966545,13455980580999048108,25682404323668666,7132217332376407615,12876548557564983087,8511764860800594928,3511131642389751928,1482340680708401]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w3,w4,w85,w2,w8,w39],[w3,w64,w4,w2,w8,w39],[w3,w4,w2,w65,w8,w39],[w41,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w42,w39],[w3,w4,w2,w42,w39],[w3,w4,w46,w65,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 289 [3905503263055112038,1244143673396229686,2916215058061108580,23662882088761119,7360617005687370549,3702581795079284514,5022183191495402851,8684928411201963510,3392886175686115379,3081468137629024580,2461251443121374547,18136029958100988475,11980408601756385091,2358614328355566347,4268096561956458512,4192634802603639829,3666970488672076722,17608852385868006338,3878711657347047253,6580668505169605570,10025772472434144181,3396594234886391986,2429181117360452408,9655453148589991983,281899911175035]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w41,w3,w4,w46,w8,w39],[w3,w4,w46,w8,w42,w39],[w3,w4,w46,w42,w39],[w66,w3,w4,w46,w39],[w3,w4,w46,w8,w39],[w3,w38,w4,w2,w8,w39],[w86,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 260 [6880137038931886219,32352104684933881,13092852724998807073,3120894426540602801,4261445533969832738,18383618521059340427,13111438602198301603,13239377505652247387,79722543454575399,4261464024345682448,12948888738967790370,18257529064886772273,17578591363509739493,12948330180240941595,8872790260320809395,8875322918276135867,17555582267861967387,3612761198302016080,13986802802512059163,13526476965478959884,2860667785923200955,3738055343014281489,4629900118877750033,9801836103113649924,310946497153759080,16168122902326428736,2]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w3,w4,w87,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 90) (nx := s17_x_5) (decHints s17_P 30 [13527607885738926112,72755999259101703,1966336]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3)) ++ ((s17_d_6_4 ++ s17_d_6_5) ++ (s17_d_6_6 ++ s17_d_6_7)))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3)) (LevelN_append (LevelN_append s17_l_6_4 s17_l_6_5) (LevelN_append s17_l_6_6 s17_l_6_7)))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 71 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w0,w4,w2,w8,w39],[w11,w4,w2,w8,w39],[w3,w18,w4,w2,w8,w39],[w14,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 71) (nx := s17_x_6) (decHints s17_P 200 [17067281090395142263,13670131027589061485,15788946472127601449,11037687750791650253,1081142413113510877,702837586264036535,6733798387034567161,16225727449506789160,2167870093962403105,370212313840632594,2261367966335608067,1301859019058963191,2898210041689187614,2563377507807926130,15469058387203138370,15397009782985596378,7502821534853109034,408228743625136741]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w3,w4,w2,w8,w31,w39],[w24,w3,w4,w2,w8,w39],[w3,w59,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 71) (nx := s17_x_6) (decHints s17_P 229 [16119741924066978893,11742939509182189492,13031362304237014967,17430168360552740063,17430162795079591072,15202497670458467010,4945221002660154204,6920632601866947615,4920108396407716810,17591410969268723775,3742503388095706272,14685909406546582474,5529378813349514180,11597970265300191007,2180040234741396548,5624762886106706447,565140212737406238,558582726528061564,2281712186786391390,11937446439298614270,6048347296014207834,2259581106235527168,743358853536915471]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w3,w4,w2,w8,w39,w75],[w53,w3,w4,w2,w8,w39],[w76,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 71) (nx := s17_x_6) (decHints s17_P 191 [578439903431233472,4540385670801835688,16153016631089053189,16145422256585371684,578464065446215746,2306125660485060360,15123157917639116351,795777771707751947,12731872615609851947,8433973296768298754,5764739052372789408,13425845821947072850,1082559421939885376,16141164951313117271,46550089832179282,5766213958282248944,5244251]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w78,w3,w4,w2,w8,w39],[w3,w4,w46,w2,w8,w39],[w3,w4,w46,w8,w39],[w88,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 71) (nx := s17_x_6) (decHints s17_P 239 [9507700738072579955,3481900305442075171,1733763753049205328,1302992812968779282,4473223467064484894,1083309399212301842,16252110100980857019,9579758037991721730,2286459586139603698,94908746978500858,4765434369658725425,2166299668081942036,13551059358163095557,3396523956741638920,13525171504764068853,18104230496018952693,12683738615687918275,48413726193747717,3100683977890496,6773942833540829504,2164545528806945249,128897319649]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w56,w3,w4,w8,w39],[w3,w4,w2,w8,w39,w57],[w77,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 71) (nx := s17_x_6) (decHints s17_P 156 [2237655824365518305,1139688619651108291,409841609291971790,8106605636173029581,5485178325666232960,17501096947257241668,17304202252002477170,4901011577148281075,13427248644939400256,1518472084042961074,2236549721059508779,16149415828307320578,4975070922538330705,4901117453461206302,4]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := ((s17_d_7_0 ++ s17_d_7_1) ++ (s17_d_7_2 ++ (s17_d_7_3 ++ s17_d_7_4)))
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append s17_l_7_0 s17_l_7_1) (LevelN_append s17_l_7_2 (LevelN_append s17_l_7_3 s17_l_7_4)))
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 17 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 17) (nx := s17_x_7) (decHints s17_P 44 [9765923332704145095,6988413425885742983,15930024947130423508,9292176128693162301]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 9186357512620507004
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s18_QM : List Nat := [1,2,128,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 10 4 16 73300775185 1099511627775 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 18068717411758045888
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [64,128,2048,4096]
def s19_QM : List Nat := [4,8,16,32,256]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 31 4 5 32 33825 1048575 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 6365935209750747224
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [8,16,64]
def s20_QM : List Nat := [1,2,4,32,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 31 3 5 32 1057 32767 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3]]
def s20_d_1 : List (List Nat) := [[w3,w5],[w89,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := toC16 s20_d_1
theorem s20_n_1 : 2 = s20_d_1.length := rfl
def s20_d_2 : List (List Nat) := [[w0,w3,w2],[w35,w3,w2],[w3,w2,w25],[w30,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 2) (nx := s20_x_1) (decHints s20_P 2 [16]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 4 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 4) (nx := s20_x_2) (decHints s20_P 4 [12816]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 6221254864074593878
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,4,16]
def s21_QM : List Nat := [1,8,32]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 7 3 3 8 73 511 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,1,2,5]]
def s21_d_1 : List (List Nat) := [[w3,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1 := toC16 s21_d_1
theorem s21_n_1 : 1 = s21_d_1.length := rfl
def s21_d_2 : List (List Nat) := [[w3,w4,w25],[w3,w25],[w30,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 1) (nx := s21_x_1) (decHints s21_P 1 [0]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 3 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 3) (nx := s21_x_2) (decHints s21_P 5 [274960]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 6152010963225695584
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[5,6,10],[1,2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,64,1024]
def s22_QM : List Nat := [2,4,16,128,2048,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 63 3 6 64 4161 262143 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2]]
def s22_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 19 [2306175069813871072,303960064]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 8639724766894651366
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2,7,8,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,128,256,8192,16384]
def s23_QM : List Nat := [1,8,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 7 6 3 8 37449 262143 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [53216]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 8609887964089841532
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,3,4,5,6,8,9,10],[0,7,11])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,256,512,1024]
def s24_QM : List Nat := [1,128,2048]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 7 8 3 8 2396745 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1248]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 9186920471163993982
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,4,8,11,13,14],[0,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,16,256,2048,8192,16384]
def s25_QM : List Nat := [1,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 3 7 2 4 5461 16383 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [53216]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 6293313557640927062
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[1,2,4,8,9,10],[0,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,16,256,512,1024]
def s26_QM : List Nat := [1,8,32,2048,8192]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 31 6 5 32 34636833 1073741823 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2272]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 6295882171422832506
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14355442858917939,5,[0,2,4],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s27_B s21_B s21_L (by decide +kernel)
def s27_Z : List SliceD := [(16557098929935,4,[1,0,3],false),(14355442858917939,5,[0,2,4],false),(281470681808895,5,[1,0,2,3],false),(3689348814741910323,6,[0,2,4,3],false),(868082074056920076,4,[0,3,4],false),(1085102592571150095,5,[1,0,3,4],false),(71777214294589695,6,[1,0,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(12297829382473034410,4,[3,4,2,1],true),(225176545447116,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1),(1,3,2)]),(2,[]),(3,[(2,0,1),(1,4,2)]),(4,[(1,0,2)]),(5,[]),(4,[]),(6,[]),(3,[(2,0,1),(1,1,3)]),(3,[(1,1,3)]),(3,[(1,0,1),(1,4,3)]),(6,[(2,1,2)]),(6,[(1,1,2)]),(3,[(1,1,3),(2,4,0)]),(3,[]),(5,[(3,0,1)]),(7,[]),(8,[]),(6,[(3,0,1)]),(2,[(3,0,1)]),(9,[]),(3,[(2,0,1)]),(6,[(1,1,3)]),(6,[(2,1,3)]),(3,[(2,0,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,6,8,10,13,14,16,17,18,19,20,25,26,28],[0,2,7,11,21,27,29])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,32,64,256,1024,8192,16384,65536,131072,262144,524288,1048576,33554432,67108864,268435456]
def s27_QM : List Nat := [1,4,128,2048,2097152,134217728,536870912]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 25 25 127 17 7 128 (ofL [72624976668147841,4539061041759240]) (ofL [1152921504606846975,576460752303423487]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[5,0,14,6,2,7,17,16,15,9,18,27,25,26,28,11],[29,30,20,23,8,12,1,3,4,10,13,19,21,22,24,31]]
def s27_d_4 : List (List Nat) := [[w7,w3,w4,w90,w91],[w7,w92,w4,w90,w39],[w7,w93,w4,w90,w39],[w92,w4,w2,w94,w39],[w3,w4,w2,w90,w95],[w3,w4,w2,w90,w96]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [2993]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 6 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w7,w3,w4,w2,w8,w91],[w3,w4,w2,w8,w91],[w7,w3,w4,w90,w39],[w92,w3,w4,w2,w90,w39],[w3,w4,w2,w90,w94,w39],[w97,w3,w4,w2,w90,w39],[w93,w3,w4,w2,w90,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 6) (nx := s27_x_4) (decHints s27_P 47 [1536624679215477172,10636107225244963099,3797553405454628099,12732075293239786169,15]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 7 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w35,w3,w2,w8,w39],[w3,w4,w2,w12,w8,w39],[w7,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w98],[w99,w3,w4,w2,w8,w39],[w3,w4,w2,w90,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 7) (nx := s27_x_5) (decHints s27_P 187 [7675093082365723170,4049724768217599082,2747196185119943224,1466685083477305127,6103702433030078529,433221067829088692,5063284035553020672,4690330954770971460,8233816160329597185,4343256440979394599,4122072670529676411,5506595278363418654,16221465786159464929,197885186049]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 6 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 6) (nx := s27_x_6) (decHints s27_P 28 [4748202149591232994,382923962321230651,1987585]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 6158519805775672610
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,8,13,14,16,21,22],[0,3,6,9,15,23,29])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,256,8192,16384,65536,2097152,4194304]
def s28_QM : List Nat := [1,8,64,512,32768,8388608,536870912]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 7 7 128 4432676798593 562949953421311 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [135136]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 9184668636990046070
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[],[0]],[1,2,4,8,11,12,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,16,256,2048,4096,8192,16384]
def s29_QM : List Nat := [1,8,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 7 8 3 8 2396745 16777215 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,4,7]]
def s29_d_3 : List (List Nat) := [[w0,w1,w2,w8],[w3,w4,w5,w8],[w3,w4,w2,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 3 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w0,w3,w4,w2,w8],[w3,w4,w1,w2,w8],[w35,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 3) (nx := s29_x_3) (decHints s29_P 6 [1311522]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 3 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 3) (nx := s29_x_4) (decHints s29_P 14 [2166759315495474226,992]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 6292187640553953106
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,16,64,256,512,1024]
def s30_QM : List Nat := [1,4,8,32,2048,8192]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 63 6 6 64 1090785345 68719476735 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1504]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 8607636129915893620
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s31_B s9_B s9_L (by decide +kernel)
def s31_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,16,32,256,512]
def s31_QM : List Nat := [1,2,8,128]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 15 5 4 16 69905 1048575 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 6302602214694672210
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (16557098929935,3,[1,0,3],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (4222189076152335,3,[1,0,4],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
def s32_Z : List SliceD := [(71777214294589695,6,[1,0,2,4],false),(3689348814741910323,6,[0,2,3,4],false),(281470681808895,5,[0,1,2,3],false),(16557098929935,3,[1,0,3],false),(1085102592571150095,4,[1,0,3,4],false),(4222189076152335,3,[1,0,4],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(0,[(3,0,1)]),(2,[(2,0,1)]),(1,[(0,0,3)]),(1,[(3,0,1)]),(1,[(1,0,1)]),(1,[(3,0,3)]),(1,[(0,0,1),(1,0,1)]),(1,[]),(0,[(1,1,2),(2,4,0)]),(0,[]),(1,[(2,0,1),(1,4,2)]),(0,[(2,1,2),(1,4,3)]),(2,[]),(1,[(2,0,1),(1,4,3)]),(0,[(2,1,2),(3,4,3)]),(0,[(1,2,3)]),(0,[(3,1,2),(1,4,0)]),(3,[]),(1,[(3,0,1),(1,4,2)]),(4,[]),(5,[]),(1,[(3,0,1),(1,4,3)]),(0,[(1,1,3),(2,4,0)]),(1,[(2,0,3),(1,4,2)]),(2,[(1,0,3)]),(0,[(2,1,3)]),(1,[(2,1,3),(1,4,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[(1,0,3)]),(0,[(1,1,3)]),(1,[(2,0,3)]),(1,[(1,1,3)]),(1,[(2,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,4,6,8,9,10,16,17,18,21,22,25,26,28],[0,2,3,5,7,11,13,19,23,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,16,64,256,512,1024,65536,131072,262144,2097152,4194304,33554432,67108864,268435456]
def s32_QM : List Nat := [1,4,8,32,128,2048,8192,524288,8388608,134217728,536870912]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 39 39 2047 14 11 2048 (ofL [36046397799139329,1126449931223104,8392706]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[22,10,15,12,3,20,4,6,7,16,32,0,1,2,45,46],[47,50,54,64,28,72,34,44,48,51,52,57,18,23,65,66],[67,30,31,37,39,40,41,42,43,49,53,55,56,14,62,63],[68,69,35,36,38,11,58,59,60,61,21,24,27,70,71,29],[33,75,80,5,8,9,13,17,19,25,26,73,74,76,77,78],[79,81,82,83,84]]
def s32_d_4_0 : List (List Nat) := [[w35,w3,w2,w100,w39],[w35,w3,w2,w8,w101],[w35,w3,w2,w102,w39],[w35,w3,w2,w8,w103],[w35,w3,w2,w104,w39],[w35,w3,w2,w105,w39],[w35,w3,w2,w8,w91],[w35,w3,w2,w106,w39],[w35,w3,w2,w8,w107],[w35,w3,w2,w108,w39],[w109,w3,w2,w8,w39],[w110,w3,w2,w8,w39],[w35,w3,w2,w111,w39],[w112,w3,w4,w8,w39],[w113,w3,w2,w8,w39],[w3,w4,w2,w114,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w3,w4,w2,w105,w91],[w3,w4,w2,w115,w105],[w3,w4,w2,w105,w116],[w117,w3,w4,w2,w105],[w118,w3,w2,w8,w39],[w118,w3,w2,w8,w91],[w3,w4,w2,w119,w39],[w7,w3,w4,w106,w39],[w7,w3,w4,w8,w107],[w7,w3,w4,w111,w39],[w3,w4,w2,w108,w98],[w3,w120,w2,w8,w98],[w3,w4,w2,w111,w98],[w3,w4,w2,w121,w39],[w3,w4,w2,w108,w122],[w3,w4,w2,w108,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [11]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_d_4_2 : List (List Nat) := [[w124,w3,w2,w8,w39],[w125,w3,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_2 : LevelN true s32_T 4 s32_d_4_2 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ (s32_d_4_1 ++ s32_d_4_2))
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 (LevelN_append s32_l_4_1 s32_l_4_2))
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 34 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w126,w35,w3,w2,w8,w39],[w35,w3,w2,w5,w8,w39],[w127,w35,w3,w2,w8,w39],[w35,w3,w128,w2,w8,w39],[w35,w3,w2,w8,w39,w129],[w130,w35,w3,w2,w8,w39],[w35,w17,w3,w2,w8,w39],[w35,w3,w2,w12,w8,w39],[w7,w35,w3,w2,w8,w39],[w35,w19,w3,w2,w8,w39],[w35,w3,w2,w8,w39,w98],[w99,w35,w3,w2,w8,w39],[w35,w3,w2,w8,w39,w122],[w88,w35,w3,w2,w8,w39],[w17,w3,w4,w12,w8,w39],[w7,w3,w4,w12,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 34) (nx := s32_x_4) (decHints s32_P 33 [7837596418282629915,5442102400402704399,16963912239982536116,27328436]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w131,w3,w2,w12,w8,w39],[w131,w3,w2,w8,w39],[w3,w4,w2,w8,w39,w132],[w133,w3,w4,w2,w8,w39],[w7,w3,w4,w2,w105,w39],[w3,w4,w2,w105,w39],[w7,w3,w4,w2,w8,w91],[w3,w4,w2,w8,w39,w91],[w3,w4,w2,w8,w91],[w134,w3,w4,w2,w8,w39],[w7,w3,w4,w2,w115,w8],[w7,w19,w3,w4,w8,w39],[w7,w3,w4,w8,w39,w122],[w88,w7,w3,w4,w8,w39],[w3,w13,w2,w8,w39],[w3,w4,w2,w106,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 34) (nx := s32_x_4) (decHints s32_P 53 [951240269017829649,2508746682279857949,4526912425734937809,2433302656573185433,342227190077852555,1388379453]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w3,w4,w2,w8,w107],[w99,w3,w4,w2,w8,w98],[w135,w3,w2,w8,w39,w98],[w135,w3,w2,w8,w39],[w88,w3,w4,w2,w8,w98],[w136,w3,w4,w2,w8,w39],[w3,w4,w2,w137,w8,w39],[w99,w3,w4,w2,w108,w39],[w3,w4,w2,w108,w39],[w99,w3,w4,w2,w8,w122],[w3,w138,w4,w2,w8,w39],[w139,w3,w4,w2,w8,w39],[w3,w120,w2,w8,w39],[w3,w4,w2,w111,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 34) (nx := s32_x_4) (decHints s32_P 59 [14207730990163800079,3880234037290147347,7859049414760807481,2526255978918244623,5962771732420597425,18284176328274959,86769675]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5 : List (List Nat) := (s32_d_5_0 ++ (s32_d_5_1 ++ s32_d_5_2))
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append s32_l_5_0 (LevelN_append s32_l_5_1 s32_l_5_2))
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 46 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w35,w3,w2,w8,w39],[w17,w3,w4,w2,w8,w39],[w3,w4,w2,w12,w8,w39],[w7,w3,w4,w2,w8,w39],[w19,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w98],[w99,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w122],[w88,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 46) (nx := s32_x_5) (decHints s32_P 299 [14275932306975342865,7054004101519731901,16460584852463709164,487356410295819011,7782237489287267619,554220155480490064,1953732663223355399,8947474617279693691,15242346193835176060,13030003141304311212,11550742408684774344,8605657711535052234,3459344304075616273,61768501715488803,12839423567287775308,13482565326494966314,2233996937786421279,1309054892581791698,4752151597218368909,10172139768879849371,10099799837524013675,14234484615290406379,153620816340356184,2233826310833160738,1225122008582790918,15132991988628652834,792806321209282489,34284034]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 9 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 9) (nx := s32_x_6) (decHints s32_P 24 [16419223452199272929,5413858495126293281,4076123]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 8646479616581465958
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s33_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (71777214294589695,6,[2,0,1,4],false) := mkSlice (w := 0) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (18446462603027742720,6,[0,1,3,2],false) := mkSlice (w := 16) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false),(17361641481138401520,6,[0,1,3,4],false),(71777214294589695,6,[2,0,1,4],false),(18446462603027742720,6,[0,1,3,2],false),(16557098929935,4,[0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1),(0,0,1)]),(0,[(1,0,1),(0,0,1)]),(2,[(0,1,2),(1,1,2)]),(1,[(2,0,1),(1,4,2)]),(0,[(2,0,1),(1,4,3)]),(2,[]),(3,[(2,0,1),(1,4,2)]),(3,[]),(1,[(2,0,1),(3,4,3)]),(4,[]),(2,[(2,1,2),(3,4,3)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(1,[(0,0,1)]),(1,[]),(0,[(0,0,1)]),(2,[(0,1,2)]),(3,[(0,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(1,1,2)]),(3,[(1,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(2,[(2,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[],[0]],[5,6,12,17,18,19,20,23,24,25,26,28],[0,3,4,7,16,27])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [32,64,4096,131072,262144,524288,1048576,8388608,16777216,33554432,67108864,268435456]
def s33_QM : List Nat := [1,8,16,128,65536,134217728]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 26 26 63 12 6 64 (ofL [18300341342965825,65]) (ofL [1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,6,8,15,12,17,1,26,14,19,25,27,2,29,4,5],[16,20,33,28,3,37,21,23,24,31,7,10,34,13,18,35],[22,38,39,9,11,30,32,41]]
def s33_d_3 : List (List Nat) := [[w0,w2,w140,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 1 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w0,w3,w2,w141,w39],[w142,w3,w2,w8,w39],[w142,w0,w2,w8,w39],[w142,w1,w2,w8,w39],[w3,w143,w4,w2,w141],[w35,w3,w2,w141,w39],[w144,w3,w4,w2,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 1) (nx := s33_x_3) (decHints s33_P 1 [7]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 7 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w35,w0,w4,w2,w8,w39],[w0,w3,w1,w2,w8,w39],[w0,w1,w2,w8,w39],[w35,w3,w1,w2,w8,w39],[w35,w3,w4,w2,w34,w39],[w3,w4,w2,w34,w39],[w35,w3,w4,w145,w2,w8],[w35,w11,w3,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 7) (nx := s33_x_4) (decHints s33_P 47 [1973342660144626528,13381913147329851830,8911492354015735913,5425495370401266540,13387707218615139131,3760]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 8 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w0,w3,w4,w2,w8,w39],[w3,w4,w1,w2,w8,w39],[w35,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 8) (nx := s33_x_5) (decHints s33_P 118 [1154525913265478727,8697788658648072533,13094309768147089436,3218714235962611077,3690988761971603883,6638970074880344171,660771010715760313,12590564893216945099,3130218053328191770,14675784004352593019,10765531]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 3 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 3) (nx := s33_x_6) (decHints s33_P 32 [2166231627170623671,135703992845992418,16663306288]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 6159328900305016064
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,16,20),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (14757395258967641292,6,[0,2,4,3],false) := mkSlice (w := 2) s34_B s22_B s22_L (by decide +kernel)
def s34_Z : List SliceD := [(14757395258967641292,6,[0,2,4,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[8,10,12,17,19,20,21,22],[0,1,2,4,6,9,11,13,16,18,23,25])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [256,1024,4096,131072,524288,1048576,2097152,4194304]
def s34_QM : List Nat := [1,2,4,16,64,512,2048,8192,65536,262144,8388608,33554432]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [151520]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 6148946358030397986
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (17361641481138401520,5,[0,1,4,3],false) := mkSlice (w := 4) s35_B s30_B s30_L (by decide +kernel)
def s35_Z : List SliceD := [(17361641481138401520,5,[0,1,4,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[1,5,9,12,14,16,18,20,24],[0,2,3,4,6,7,8,10,11,17,19])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,32,512,4096,16384,65536,262144,1048576,16777216]
def s35_QM : List Nat := [1,4,8,16,64,128,256,1024,2048,131072,524288]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [3808]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 6904123577324298192
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s36_B s5_B s5_L (by decide +kernel)
def s36_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[4,7,8,11,14],[0,5,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [16,128,256,2048,16384]
def s36_QM : List Nat := [1,32,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 7 5 3 8 4681 32767 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [1504]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 3710815787141789516
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s37_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s37_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (14757395258967641292,4,[2,4,3,0],true) := mkSlice (w := 2) s37_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (47851476196393130,3,[2,1,4],false) := mkSlice (w := 1) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s37_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (187647121205930,4,[2,1,3],false) := mkSlice (w := 1) s37_B s2_B s2_L (by decide +kernel)
def s37_Z : List SliceD := [(361700864190383365,5,[1,3,4],false),(5787213827046133840,5,[1,3,4],false),(16557098929935,4,[0,1,3],false),(14757395258967641292,4,[2,4,3,0],true),(47851476196393130,3,[2,1,4],false),(12297829382473034410,5,[1,2,3,4],false),(187647121205930,4,[2,1,3],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,1)]),(0,[(2,0,1),(1,3,2)]),(1,[(2,0,1),(1,3,2)]),(2,[]),(1,[(2,0,1),(3,3,2)]),(3,[]),(4,[]),(1,[(2,0,2),(1,3,1)]),(1,[(2,1,2),(3,3,0)]),(5,[]),(6,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,6,9,10,12,13,14,17,18,19,20,21,22,24,25],[1,4,5,7,11,15,23,26,27,30])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,64,512,1024,4096,8192,16384,131072,262144,524288,1048576,2097152,4194304,16777216,33554432]
def s37_QM : List Nat := [2,16,32,128,2048,32768,8388608,67108864,134217728,1073741824]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 23 23 1023 15 10 1024 (ofL [1127000493261825,1127000493261825,1049601]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[1,8,5,7,0,11,4,12,14,23,3,30,2,25,16,18],[20,21,13,24,26,27,28,29,31,32,33,36,39,22,6,9],[10,15,17,34,35,19,37,38,40,41]]
def s37_d_4 : List (List Nat) := [[w11,w4,w2,w8,w146]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 1 = s37_d_4.length := rfl
def s37_d_5_0 : List (List Nat) := [[w24,w11,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w147],[w3,w23,w4,w2,w39,w57],[w148,w3,w4,w2,w8,w39],[w24,w3,w4,w2,w8,w146],[w3,w4,w2,w8,w39,w146],[w3,w4,w2,w8,w146],[w149,w3,w4,w2,w8,w39],[w24,w3,w4,w2,w8,w69],[w24,w3,w4,w2,w39,w57],[w150,w24,w3,w4,w2,w39],[w3,w4,w2,w8,w39,w151],[w3,w4,w2,w8,w151],[w150,w3,w4,w2,w8,w75],[w152,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w153,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_0 : LevelN true s37_T 5 s37_d_5_0 := levelStep_fast (nl := 1) (nx := s37_x_4) (decHints s37_P 40 [7666980360217016580,3535662322261846694,5248523506451]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_1 : List (List Nat) := [[w53,w3,w4,w2,w8,w57],[w3,w38,w4,w2,w8,w39],[w3,w154,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_1 : LevelN true s37_T 5 s37_d_5_1 := levelStep_fast (nl := 1) (nx := s37_x_4) (decHints s37_P 5 [6309313]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5 : List (List Nat) := (s37_d_5_0 ++ s37_d_5_1)
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := (LevelN_append s37_l_5_0 s37_l_5_1)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 19 = s37_d_5.length := rfl
def s37_d_6_0 : List (List Nat) := [[w11,w4,w2,w8,w39],[w3,w23,w4,w2,w8,w39],[w3,w4,w2,w8,w31,w39],[w24,w3,w4,w2,w8,w39],[w155,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w75],[w53,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_0 : LevelN true s37_T 6 s37_d_6_0 := levelStep_fast (nl := 19) (nx := s37_x_5) (decHints s37_P 271 [1815265127434634720,12786051412299838235,360769060668673,1403834600179962945,361136465460144942,5171171484549461301,5776344962135244867,2536653041018016005,9842655309809302443,1223830433283905611,4904420080927905109,1230364582238491153,3469867601567617331,12403514953511948368,13920921255566918210,14705378967281795883,2532626570136400139,5774022051385583026,12960264814557835856,1288612373107731248]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_1 : List (List Nat) := [[w150,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_1 : LevelN true s37_T 6 s37_d_6_1 := levelStep_fast (nl := 19) (nx := s37_x_5) (decHints s37_P 36 [4755802644263535952,18091736035980612132,9145815564]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6 : List (List Nat) := (s37_d_6_0 ++ s37_d_6_1)
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := (LevelN_append s37_l_6_0 s37_l_6_1)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 9 = s37_d_6.length := rfl
def s37_d_7 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 9) (nx := s37_x_6) (decHints s37_P 25 [12878238711386510048,3315808223008336569,2994354]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 8608488191298076262
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (1080880403494997760,5,[0,1,4],false) := mkSlice (w := 8) s38_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s38_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (280375465148160,5,[0,1,2],false) := mkSlice (w := 8) s38_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s38_B s3_B s3_L (by decide +kernel)
def s38_Z : List SliceD := [(1080880403494997760,5,[0,1,4],false),(1085102592571150095,6,[0,1,3,4],false),(280375465148160,5,[0,1,2],false),(67555025218437360,4,[0,1,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(1,[]),(2,[(0,0,1),(1,0,1)]),(0,[(2,0,1)]),(3,[]),(2,[(2,0,1),(1,3,2)]),(0,[]),(2,[(2,0,1)]),(1,[(2,0,1),(1,4,3)]),(2,[]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(2,[(0,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(1,0,1)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[],[0]],[1,2,5,6,9,10,11,12,13,14,20,25,26],[0,3,4,8,15,27])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2,4,32,64,512,1024,2048,4096,8192,16384,1048576,33554432,67108864]
def s38_QM : List Nat := [1,8,16,256,32768,134217728]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 18 18 63 13 6 64 (ofL [18300341342965825,4161]) (ofL [1152921504606846975,262143]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[1,6,9,7,2,14,10,18,4,27,19,21,3,12,15,20],[13,16,17,22,32,8,25,35,24,11,28,30,23,0,5,33],[26]]
def s38_d_3 : List (List Nat) := [[w0,w2,w8,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 1 = s38_d_3.length := rfl
def s38_d_4 : List (List Nat) := [[w0,w3,w2,w8,w157],[w142,w3,w2,w8,w39],[w142,w0,w2,w8,w39],[w142,w1,w2,w8,w39],[w3,w4,w5,w8,w129],[w3,w158,w4,w2,w157],[w35,w3,w2,w8,w157],[w3,w4,w8,w129,w159],[w160,w3,w4,w2,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 1) (nx := s38_x_3) (decHints s38_P 2 [711]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 9 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w35,w0,w4,w2,w8,w39],[w0,w3,w1,w2,w8,w39],[w0,w1,w2,w8,w39],[w35,w3,w1,w2,w8,w39],[w35,w3,w4,w5,w8,w39],[w35,w3,w4,w161,w2,w39],[w35,w3,w4,w2,w8,w129],[w3,w4,w2,w8,w129],[w35,w11,w3,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 9) (nx := s38_x_4) (decHints s38_P 35 [9344976803305597248,12361135896639126667,14644223516707727795,3514]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 9 = s38_d_5.length := rfl
def s38_d_6 : List (List Nat) := [[w0,w3,w4,w2,w8,w39],[w3,w4,w1,w2,w8,w39],[w35,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 9) (nx := s38_x_5) (decHints s38_P 96 [12760298818676636007,12818818266980046117,814020845288248754,12698808448541584140,13165062379150946582,12698755855621206967,9349773111207553128,6632520371884251944,54658587833291]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 3 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 3) (nx := s38_x_6) (decHints s38_P 29 [135704000897764263,144135941863366942,18997504]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 3710815752782051140
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s39_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (868082074056920076,3,[4,3,0],true) := mkSlice (w := 2) s39_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s39_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s39_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6 : SliceProp true s39_R s39_T (6148914691236517205,5,[1,3,4],false) := mkSlice (w := 0) s39_B s0_B s0_L (by decide +kernel)
def s39_Z : List SliceD := [(5787213827046133840,5,[1,3,4],false),(361700864190383365,5,[1,3,4],false),(723401728380766730,3,[1,3,4],false),(868082074056920076,3,[4,3,0],true),(67555025218437360,3,[0,1,4],false),(16557098929935,3,[0,1,3],false),(6148914691236517205,5,[1,3,4],false)]
set_option maxRecDepth 16384 in
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_6
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(1,[(0,0,1)]),(2,[]),(3,[]),(0,[(1,0,1)]),(0,[(2,0,2),(1,3,1)]),(0,[(2,0,1),(1,3,2)]),(4,[]),(0,[(1,0,2)]),(1,[(2,0,2),(1,3,1)]),(1,[(2,0,2),(3,3,1)]),(0,[(2,0,2),(3,3,1)]),(0,[(3,0,2)]),(5,[]),(0,[(3,0,2),(1,3,1)]),(6,[(3,0,2),(1,3,1)]),(0,[(2,1,2),(3,3,0)]),(0,[(3,1,2),(3,3,0)]),(0,[(2,0,1)]),(6,[(1,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(6,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,6,8,10,13,14,16,18,19,21,22,24,25,29],[0,3,5,11,15,23,26,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [4,64,256,1024,8192,16384,65536,262144,524288,2097152,4194304,16777216,33554432,536870912]
def s39_QM : List Nat := [1,8,32,2048,32768,8388608,67108864,134217728,1073741824]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 33 33 511 14 9 512 (ofL [18049651735527937,144397213884223496]) (ofL [1152921504606846975,1152921504606846975,63]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0,5,9,1,4,15,7,28,3,20,24,41,38,39,40,11],[32,35,36,37,6,10,42,22,23,25,29,33,34,12,43,44],[52,2,13,14,16,45,46,48,49,53,54,59,61,69,70,30],[31,8,17,18,19,21,47,50,51,55,56,57,58,60,62,63],[64,65,66,67,68,71,72,73,74,26,27,75,76,77,78,79]]
def s39_d_4 : List (List Nat) := [[w11,w4,w2,w8,w162],[w11,w163,w4,w2,w8],[w11,w4,w2,w153,w39],[w11,w4,w2,w164,w39],[w4,w2,w8,w165,w39],[w11,w38,w2,w8,w39],[w166,w3,w4,w2,w39],[w167,w3,w4,w2,w39],[w77,w3,w4,w2,w151],[w168,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 10 = s39_d_4.length := rfl
def s39_d_5_0 : List (List Nat) := [[w11,w4,w2,w8,w141,w39],[w11,w158,w4,w2,w8,w39],[w11,w4,w2,w8,w39,w157],[w11,w143,w4,w2,w8,w39],[w11,w23,w4,w2,w8,w39],[w24,w11,w4,w2,w8,w39],[w11,w59,w4,w2,w8,w39],[w53,w11,w4,w2,w8,w39],[w11,w4,w2,w169,w8,w39],[w11,w4,w2,w8,w39,w57],[w150,w11,w4,w2,w8,w39],[w77,w11,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w147],[w3,w23,w4,w2,w39,w57],[w48,w4,w2,w8,w39],[w3,w4,w2,w169,w31,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5_0 : LevelN true s39_T 5 s39_d_5_0 := levelStep_fast (nl := 10) (nx := s39_x_4) (decHints s39_P 48 [3459612701612585008,3479232707458773048,4612442689441378587,4096128561476]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5_1 : List (List Nat) := [[w77,w3,w4,w2,w31,w39],[w148,w3,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w146],[w149,w3,w4,w2,w8,w39],[w24,w3,w4,w2,w39,w57],[w150,w24,w3,w4,w2,w39],[w170,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w151],[w3,w4,w2,w8,w151],[w3,w4,w171,w2,w8],[w77,w155,w3,w4,w2,w39],[w3,w4,w2,w8,w58,w39],[w3,w59,w4,w2,w8,w57],[w172,w4,w2,w8,w39],[w152,w3,w4,w2,w8,w39],[w53,w3,w4,w2,w153,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5_1 : LevelN true s39_T 5 s39_d_5_1 := levelStep_fast (nl := 10) (nx := s39_x_4) (decHints s39_P 70 [16631419097670406,2355948995945305156,1228112780366782737,856704545788193,2645305865253098564]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5_2 : List (List Nat) := [[w3,w4,w2,w8,w153,w39],[w3,w4,w2,w153,w39],[w53,w3,w4,w2,w164,w39],[w3,w4,w2,w164,w39],[w53,w3,w4,w2,w8,w57],[w53,w77,w3,w4,w2,w8],[w173,w4,w2,w8,w39],[w3,w4,w2,w8,w61,w39],[w3,w4,w2,w61,w39],[w3,w174,w4,w2,w39],[w4,w2,w8,w175,w39],[w176,w3,w4,w2,w8,w39],[w3,w38,w4,w2,w8,w39],[w3,w154,w4,w2,w8,w39],[w3,w177,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5_2 : LevelN true s39_T 5 s39_d_5_2 := levelStep_fast (nl := 10) (nx := s39_x_4) (decHints s39_P 91 [5433112903729480886,2461155313498990155,4899952825074852396,15064875115772939284,16222547589929377303,4621293431388054561,7136464026974925315,5]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5 : List (List Nat) := (s39_d_5_0 ++ (s39_d_5_1 ++ s39_d_5_2))
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := (LevelN_append s39_l_5_0 (LevelN_append s39_l_5_1 s39_l_5_2))
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 47 = s39_d_5.length := rfl
def s39_d_6_0 : List (List Nat) := [[w11,w4,w2,w8,w39],[w3,w23,w4,w2,w8,w39],[w3,w4,w2,w8,w31,w39],[w24,w3,w4,w2,w8,w39],[w155,w3,w4,w2,w8,w39],[w3,w59,w4,w2,w8,w39],[w3,w4,w2,w8,w39,w75],[w53,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6_0 : LevelN true s39_T 6 s39_d_6_0 := levelStep_fast (nl := 47) (nx := s39_x_5) (decHints s39_P 298 [8882985348473566688,4256659327755083824,14677426762036747777,2563261270723921091,1334519877585829888,779423090156773666,12817562374543508481,13950375938660438809,14664288010079657420,10762720549789536307,14684991612384942363,1225002107876134601,1152096326281854995,2462925910728200464,13054769013862507025,5912983320013265501,15372433787713179922,1086497812557926737,1417245934379929875,4619075771955217155,1090784460399662340,10444552278920618229,13425535804367944209,1026404030]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6_1 : List (List Nat) := [[w76,w3,w4,w2,w8,w39],[w3,w4,w2,w169,w8,w39],[w3,w4,w2,w8,w39,w57],[w150,w3,w4,w2,w8,w39],[w77,w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6_1 : LevelN true s39_T 6 s39_d_6_1 := levelStep_fast (nl := 47) (nx := s39_x_5) (decHints s39_P 189 [5366716601267216,17442935016304751376,10111392469633552848,140245066260215057,3660319422291460128,5931771026579009568,14410182076835542818,13192663035003657931,2675261531187543999,3683681850489972053,15259557979057422338,5900380866649152804,361190952453604416,6176041803559630128,2690156671331583413,1317]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6 : List (List Nat) := (s39_d_6_0 ++ s39_d_6_1)
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := (LevelN_append s39_l_6_0 s39_l_6_1)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 13 = s39_d_6.length := rfl
def s39_d_7 : List (List Nat) := [[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := levelStep_fast (nl := 13) (nx := s39_x_6) (decHints s39_P 28 [7718076863096079072,3593884851395857275,48497519715287808]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 8 := lowSearch s39_B s39_l_7 (by decide +kernel)

def stop_T : Nat := 6148952220653385446
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,4,12),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (67555025218437360,6,[4,0,5,1],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (252645135,4,[4,0,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71776119077928960,5,[0,5,2,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,9,[4,0,3,1,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (858993459,6,[4,3,2,0],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (16557098929935,4,[0,1,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294901760,6,[0,3,2,1],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4042322160,5,[4,0,3,1],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,3,4,5],true) := mkSlice (w := 5) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689292520605548544,6,[0,3,2,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1095216660735,6,[0,1,2,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,4,5,3,1],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12273903644374837845,7,[0,4,2,1,5],false) := mkEqSlice (src := 0) (dst := 3) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4278255360,6,[4,0,1,2],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,3,5,1],false) := mkSlice (w := 20) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (264913582878960,6,[0,1,5,3],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,4,1,5,2],false) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,3,5,2],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11068046444225730969,7,[0,4,3,5,2],false) := mkEqSlice (src := 0) (dst := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (65535,6,[3,0,1,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (280375465148160,6,[0,1,5,2],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1080880403494997760,5,[0,4,1,5],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12297829381041378645,6,[0,4,2,3,1],false) := mkEqSlice (src := 0) (dst := 5) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (14355442858917939,5,[4,2,0,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2863311530,4,[2,3,1,4],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (11936128518282651045,8,[4,0,3,5,1],false) := mkEqSlice (src := 0) (dst := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3472328296227680304,5,[4,0,3,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4222189076152335,5,[0,4,1,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14757226376558555955,8,[0,1,3,2,5],false) := mkEqSlice (src := 1) (dst := 4) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14106333703424951235,8,[4,0,3,5,1],false) := mkEqSlice (src := 1) (dst := 2) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3674993371882992384,4,[4,0,2,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
def stop_Z : List SliceD := [(67555025218437360,6,[4,0,5,1],false),(252645135,4,[4,0,1],false),(71776119077928960,5,[0,5,2,1],false),(4294967295,9,[4,0,3,1,2],false),(858993459,6,[4,3,2,0],false),(16557098929935,4,[0,1,5],false),(4294901760,6,[0,3,2,1],false),(4042322160,5,[4,0,3,1],false),(11574427654092267680,4,[1,3,4,5],true),(3689292520605548544,6,[0,3,2,5],false),(1095216660735,6,[0,1,2,5],false),(17361641481138401520,8,[0,4,5,3,1],false),(12273903644374837845,7,[0,4,2,1,5],false),(4278255360,6,[4,0,1,2],false),(17361376567555522560,5,[0,3,5,1],false),(264913582878960,6,[0,1,5,3],false),(18374966859414961920,8,[0,4,1,5,2],false),(281470681808895,8,[0,1,3,5,2],false),(11068046444225730969,7,[0,4,3,5,2],false),(65535,6,[3,0,1,2],false),(280375465148160,6,[0,1,5,2],false),(1080880403494997760,5,[0,4,1,5],false),(12297829381041378645,6,[0,4,2,3,1],false),(14355442858917939,5,[4,2,0,5],false),(2863311530,4,[2,3,1,4],true),(11936128518282651045,8,[4,0,3,5,1],false),(3472328296227680304,5,[4,0,3,5],false),(4222189076152335,5,[0,4,1,5],false),(14757226376558555955,8,[0,1,3,2,5],false),(14106333703424951235,8,[4,0,3,5,1],false),(3674993371882992384,4,[4,0,2,5],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[(0,0,1)]),(2,[(3,1,2),(1,1,3)]),(3,[(0,0,1),(0,2,4)]),(3,[(3,2,4)]),(4,[(0,1,2),(3,2,3)]),(5,[]),(6,[(0,0,2),(0,1,2)]),(4,[(0,0,3),(0,1,2)]),(7,[(0,0,1)]),(4,[(0,1,2),(3,0,3)]),(8,[]),(4,[(3,1,2),(3,0,3)]),(4,[(0,0,3),(3,1,2)]),(7,[(3,0,1)]),(9,[(0,1,2),(2,0,2)]),(0,[(1,1,3),(0,4,0)]),(0,[(1,1,3),(2,4,0)]),(6,[(3,1,2)]),(10,[(0,0,1),(1,0,1)]),(11,[]),(3,[(0,0,1),(3,2,4)]),(3,[(3,2,4),(3,0,1)]),(2,[(0,0,2)]),(1,[(3,0,1)]),(11,[(0,0,4),(2,0,1)]),(6,[(3,1,2),(0,1,2)]),(1,[]),(6,[(2,0,2),(0,1,2)]),(12,[(2,0,2),(1,5,4)]),(13,[(3,0,1)]),(5,[(1,0,2)]),(14,[]),(9,[(0,1,2)]),(15,[(1,0,1),(0,0,1)]),(9,[(3,0,2),(3,1,2)]),(16,[]),(7,[(1,1,3)]),(9,[(3,1,2)]),(11,[(1,1,4),(3,0,4)]),(11,[(3,1,4),(3,0,4)]),(11,[(0,0,1)]),(9,[(0,0,2),(0,1,2)]),(16,[(1,0,2),(2,5,1)]),(9,[(0,1,2),(1,4,3)]),(9,[(3,1,2),(1,4,3)]),(9,[(2,0,2)]),(9,[(1,0,2)]),(6,[(0,1,2),(1,0,3)]),(6,[(1,0,3),(3,1,2)]),(17,[(0,0,1),(0,2,4)]),(17,[(3,2,4)]),(18,[(0,0,1)]),(18,[(2,0,1)]),(11,[(0,0,1),(3,2,3)]),(4,[(0,0,3)]),(11,[(1,0,4),(0,5,1)]),(19,[(1,1,2)]),(6,[(1,0,3)]),(15,[(1,2,3)]),(11,[(1,0,4),(2,5,1)]),(20,[(2,0,1),(1,4,2)]),(19,[(0,1,3),(1,4,2)]),(13,[(1,1,2),(0,4,0)]),(10,[(2,2,3),(1,0,3)]),(9,[(1,0,3),(2,2,3)]),(14,[(1,1,2)]),(10,[(1,0,1)]),(6,[(0,0,2),(1,4,3)]),(13,[(1,1,2),(2,4,0)]),(2,[(3,1,2)]),(3,[]),(11,[(0,0,1),(2,0,4)]),(21,[(0,0,1)]),(21,[(2,0,1)]),(16,[(2,0,2),(1,5,4)]),(22,[(0,2,3)]),(17,[]),(13,[(2,1,2),(1,4,3)]),(0,[(0,0,1)]),(10,[(2,0,1)]),(23,[]),(16,[(3,0,2),(1,5,1)]),(16,[(3,0,2),(1,5,3)]),(4,[(0,2,3),(0,1,2)]),(23,[(0,1,2)]),(24,[]),(10,[(3,0,1),(1,4,3)]),(15,[(3,0,1),(1,4,2)]),(10,[(3,0,1)]),(16,[(0,0,1)]),(20,[(3,0,1),(1,4,3)]),(9,[(0,0,2)]),(5,[(1,1,2)]),(16,[(2,0,1)]),(11,[(3,1,4),(1,5,3)]),(21,[(1,2,3)]),(25,[(2,1,4),(2,1,2)]),(11,[(3,3,4),(1,5,1)]),(13,[(3,0,1),(1,2,3)]),(23,[(3,0,2)]),(3,[(0,2,4),(2,1,4)]),(10,[(2,0,3)]),(6,[(0,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(10,[(1,0,3)]),(11,[(2,0,3),(1,5,2)]),(16,[(2,0,4),(1,0,4)]),(4,[(0,1,2)]),(23,[(2,1,3)]),(10,[(0,0,1)]),(17,[(0,0,1),(3,5,4)]),(11,[(0,0,1),(0,0,4)]),(9,[]),(17,[(1,0,1),(0,0,1)]),(20,[(0,0,1),(1,0,1)]),(18,[(0,2,4)]),(16,[(0,0,2),(1,0,2)]),(4,[(3,1,2)]),(18,[(3,2,4)]),(4,[(0,2,3)]),(11,[(2,0,4)]),(16,[(0,0,2)]),(16,[(0,0,1),(0,0,2)]),(17,[(2,0,1),(0,2,4)]),(17,[(3,2,4),(0,0,1)]),(17,[(3,2,4),(2,0,1)]),(17,[(2,0,1),(3,5,4)]),(9,[(3,0,2)]),(16,[(0,0,1),(2,0,2)]),(16,[(3,0,2),(2,0,2)]),(17,[(1,0,1),(2,0,1)]),(16,[(2,0,2),(1,0,2)]),(11,[(3,0,4)]),(17,[(0,0,4),(3,1,4)]),(17,[(3,2,4),(1,0,1)]),(6,[(0,0,2)]),(16,[(0,0,1),(1,0,2)]),(10,[(0,0,2)]),(25,[(2,1,2)]),(17,[(3,0,4),(1,5,1)]),(9,[(2,0,1)]),(26,[(0,0,1)]),(17,[(1,0,1),(0,5,4)]),(27,[(0,0,1)]),(17,[(1,0,1),(0,2,4)]),(28,[(1,0,1)]),(20,[(3,0,1)]),(11,[(2,0,1),(2,0,4)]),(27,[(2,0,1)]),(28,[(0,2,3)]),(16,[(2,0,1),(1,0,2)]),(28,[(3,2,3)]),(29,[(1,1,4),(0,5,0)]),(0,[(2,1,3)]),(2,[]),(0,[(1,1,3)]),(4,[(3,1,3)]),(17,[(1,0,1),(3,5,4)]),(11,[(1,0,4),(1,1,4)]),(16,[(1,0,2),(1,1,2)]),(4,[]),(11,[(3,1,4),(1,0,4)]),(16,[(3,1,2),(1,0,2)]),(10,[(1,0,1),(0,4,2)]),(3,[(1,1,3),(0,5,2)]),(17,[(1,0,1),(1,5,3)]),(20,[(1,0,1)]),(9,[(1,0,3)]),(17,[(1,0,1)]),(9,[(2,0,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(9,[(1,1,3)]),(9,[(2,1,3)]),(16,[(1,0,2),(2,5,4)]),(11,[(1,0,4),(2,5,3)]),(17,[(3,0,4)]),(3,[(2,1,3),(3,5,2)]),(3,[(3,2,4),(2,1,3)]),(16,[(2,0,1),(2,0,2)]),(25,[(2,1,4)]),(11,[(0,0,4)]),(16,[(2,0,2)]),(16,[(2,0,1),(0,0,2)]),(17,[(0,2,4)]),(30,[]),(9,[(1,0,1)]),(4,[(1,1,3)]),(16,[(2,0,1),(2,0,4)]),(16,[(1,2,4),(2,0,2)]),(17,[(3,0,1),(3,5,4)]),(17,[(3,2,4),(3,0,1)]),(11,[(3,0,4),(1,5,1)]),(17,[(3,0,1),(1,5,3)]),(20,[(3,0,1),(1,4,2)]),(11,[(3,0,4),(1,5,2)]),(3,[(3,1,3),(0,2,4)]),(11,[(1,0,4)]),(16,[(0,0,1),(3,0,2)]),(25,[(0,1,4)]),(21,[]),(17,[(0,2,4),(3,0,1)]),(11,[(3,0,4),(1,5,3)]),(17,[(0,0,4),(1,5,1)]),(17,[(3,0,1)]),(18,[]),(29,[(0,0,1)]),(29,[(0,0,4)]),(11,[(2,0,1)]),(17,[(0,2,4),(2,0,4)]),(11,[(1,1,4)]),(11,[(3,1,4),(3,5,0)]),(11,[(3,1,4)]),(0,[]),(13,[(0,1,3),(1,2,3)]),(25,[(0,0,1)]),(25,[(3,0,1)]),(15,[(1,0,3)]),(6,[(3,0,2)]),(17,[(3,0,4),(3,5,1)]),(25,[(1,0,4)]),(25,[(3,0,4)]),(17,[(0,1,4),(1,5,0)]),(17,[(0,1,4),(3,5,0)]),(17,[(3,1,4),(1,5,0)]),(17,[(3,1,4),(3,5,0)]),(10,[]),(6,[(2,0,1)]),(26,[(3,0,1)]),(16,[(2,0,1),(1,2,4)]),(17,[(0,0,1),(0,5,4)]),(16,[(1,1,2),(0,5,0)]),(16,[(1,1,2),(2,5,0)]),(16,[(3,1,2),(3,5,0)]),(16,[(1,0,4),(2,5,2)]),(11,[(2,0,3),(1,5,4)]),(16,[(2,0,4),(1,5,2)]),(17,[(0,2,4),(1,1,3)]),(16,[(2,0,2),(2,5,4)]),(16,[(1,2,4),(2,0,4)]),(16,[(2,0,4)]),(11,[(1,2,3),(1,5,4)]),(10,[(1,1,3)]),(3,[(0,1,3),(3,5,4)]),(3,[(1,1,3),(2,1,3)]),(3,[(0,1,3),(1,1,3)]),(3,[(0,2,4),(0,1,4)]),(3,[(0,1,4),(0,1,3)]),(17,[(0,0,1)]),(3,[(0,1,3),(3,1,4)]),(3,[(0,0,1),(2,1,3)]),(3,[(0,0,1),(0,1,3)]),(3,[(2,1,3),(0,2,4)]),(3,[(0,1,3),(0,2,4)]),(3,[(0,1,3),(3,2,4)]),(17,[(2,0,1)]),(16,[(1,0,2)]),(3,[(1,1,3),(0,1,4)]),(17,[(0,0,4)]),(16,[(3,0,2)]),(3,[(1,1,3),(0,1,2)]),(3,[(0,0,1),(1,1,3)]),(28,[]),(3,[(3,0,1),(1,1,3)]),(26,[]),(29,[(1,1,4)]),(17,[(3,1,4)]),(3,[(1,1,3),(1,0,3)]),(3,[(1,1,3),(0,5,4)]),(6,[]),(3,[(1,1,3),(0,2,4)]),(3,[(1,1,3),(3,2,4)]),(3,[(2,1,3),(3,5,4)]),(29,[(2,1,4)]),(3,[(0,1,4),(2,1,3)]),(3,[(3,1,4),(2,1,3)]),(3,[(0,1,2),(2,1,3)]),(3,[(3,1,2),(2,1,3)]),(29,[(3,0,1)]),(3,[(3,0,1),(2,1,3)]),(25,[]),(3,[(0,0,1),(3,1,4)]),(3,[(0,1,4),(1,5,3)]),(3,[(0,0,1),(0,1,4)]),(3,[(3,0,1),(0,1,4)]),(3,[(0,1,4),(3,3,4)]),(3,[(3,1,4),(1,5,3)]),(15,[]),(3,[(3,0,1),(3,1,4)]),(3,[(0,1,2),(1,5,3)]),(3,[(3,0,1),(0,1,2)]),(3,[(3,1,2),(1,5,3)]),(3,[(3,0,1),(3,1,2)]),(17,[(0,1,4)]),(3,[(0,0,1),(3,3,4)]),(3,[(1,0,1),(0,2,4)]),(16,[(1,0,1)]),(3,[(0,2,4),(3,0,1)]),(3,[(3,0,1),(3,3,4)]),(3,[(3,0,1),(2,2,3)]),(0,[(3,1,3)]),(3,[(3,3,4),(1,5,1)]),(3,[(3,3,4),(3,5,1)]),(0,[(0,1,3)]),(3,[(2,2,3),(1,5,1)]),(3,[(2,2,3),(3,5,1)]),(3,[(1,0,3),(0,2,4)]),(16,[(1,1,2)]),(3,[(3,0,3),(0,2,4)]),(16,[(3,1,2)]),(16,[(1,0,4)]),(3,[(0,2,4),(1,5,1)]),(3,[(0,2,4),(3,5,1)]),(16,[(1,2,4)]),(3,[(0,2,4),(1,5,3)]),(3,[(2,1,3)]),(3,[(0,1,3)]),(3,[(1,1,3)]),(29,[]),(3,[(0,1,4)]),(3,[(3,1,4)]),(3,[(0,1,2)]),(3,[(3,1,2)]),(3,[(3,0,1)]),(3,[(0,0,1)]),(3,[(3,3,4)]),(3,[(2,2,3)]),(3,[(0,2,4)]),(20,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,5,6,7,9,10,12,13,15,18,21,22,23,26,28,30,37,38,40,41,42,45,46,52,54,56,60],[0,3,4,8,11,16,17,19,20,24,25,29,31,39,43,47,53,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,32,64,128,512,1024,4096,8192,32768,262144,2097152,4194304,8388608,67108864,268435456,1073741824,137438953472,274877906944,1099511627776,2199023255552,4398046511104,35184372088832,70368744177664,4503599627370496,18014398509481984,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [1,8,16,256,2048,65536,131072,524288,1048576,16777216,33554432,536870912,2147483648,549755813888,8796093022208,140737488355328,9007199254740992,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 331 331 4194303 28 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,18014402804450304]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[11,38,6,114,20,13,79,0,215,36,77,67,42,27,33,25],[32,94,228,41,18,86,3,155,73,50,19,51,81,24,119,210],[72,85,271,55,202,92,122,22,71,162,136,23,127,156,30,90],[129,7,130,199,138,183,120,184,258,113,74,180,212,59,137,214],[103,43,248,80,124,84,186,140,272,125,134,58,49,207,254,4],[109,143,12,149,220,255,170,178,260,87,8,121,168,198,146,34],[308,111,21,60,123,310,266,9,252,325,200,208,126,250,282,299],[218,261,52,89,117,145,297,82,141,205,246,257,332,35,181,346],[128,182,193,194,213,274,281,288,317,75,83,115,133,144,152,161],[329,333,334,335,132,160,217,331,345,348,68,100,135,164,283,319],[336,338,344,44,53,347,384,268,284,285,314,337,46,47,350,56],[116,118,139,163,339,341,349,351,358,364,380,383,142,227,253,269],[296,307,309,311,321,1,340,342,343,352,353,356,357,61,359,366],[372,374,382,393,394,395,442,461,462,464,472,157,226,233,235,298],[304,365,375,381,389,400,412,420,98,449,453,454,102,466,237,263],[276,318,322,326,14,48,355,360,367,368,377,378,386,387,390,392],[397,404,405,413,421,95,426,443,450,460,104]]
def stop_d_3 : List (List Nat) := [[w99,w178,w4,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w180,w181,w4,w1,w182],[w183,w184,w3,w4,w182],[w3,w4,w185,w186,w182],[w187,w188,w3,w4,w189],[w184,w3,w4,w186,w182],[w180,w181,w4,w190,w191],[w35,w180,w181,w190,w192],[w35,w180,w181,w4,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w193,w3,w4,w2,w191],[w17,w3,w4,w194,w195],[w196,w99,w3,w4,w179],[w99,w178,w3,w4,w195],[w196,w3,w4,w194,w195],[w196,w99,w3,w4,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 6 [2309779670919248991]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 14 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w198,w35,w3,w2,w39,w182],[w187,w35,w3,w1,w39,w182],[w187,w35,w3,w1,w39,w199],[w17,w200,w1,w190,w39,w201],[w202,w3,w4,w1,w39,w182],[w198,w17,w3,w4,w39,w182],[w198,w180,w3,w4,w2,w182],[w187,w180,w3,w4,w1,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 13 [17448865047566884795,2278836788223827953,15]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w180,w181,w4,w1,w190,w201],[w187,w180,w3,w4,w1,w199],[w198,w99,w3,w4,w2,w182],[w187,w99,w3,w4,w1,w182],[w187,w99,w3,w4,w1,w199],[w203,w200,w1,w190,w39,w201],[w200,w33,w1,w190,w39,w201],[w183,w184,w3,w4,w190,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 11 [17436177586553079280,5636099573]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w184,w3,w4,w33,w201,w182],[w204,w184,w3,w4,w33,w201],[w184,w3,w4,w33,w205,w201],[w183,w3,w4,w1,w39,w182],[w198,w3,w4,w33,w39,w182],[w187,w3,w206,w185,w8,w189],[w204,w187,w3,w4,w185,w189],[w207,w187,w3,w4,w185,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 8 [75982940521296207,466797]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w198,w3,w4,w185,w2,w182],[w187,w3,w4,w185,w1,w182],[w3,w4,w185,w186,w190,w201],[w187,w3,w4,w185,w1,w199],[w204,w3,w4,w185,w186,w201],[w187,w184,w3,w206,w8,w189],[w204,w187,w184,w3,w4,w189],[w207,w187,w184,w3,w4,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 13 [6877548993968496418,6913571957753581046,87]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w198,w184,w3,w4,w2,w182],[w187,w184,w3,w4,w1,w182],[w184,w3,w4,w186,w190,w201],[w187,w184,w3,w4,w1,w199],[w183,w204,w184,w3,w4,w201],[w204,w184,w3,w4,w186,w201],[w187,w188,w3,w4,w1,w201],[w187,w3,w4,w8,w39,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 12 [17691810767379427663,700132793932865300]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w3,w4,w2,w39,w208,w209],[w187,w3,w4,w210,w39,w182],[w211,w3,w4,w2,w39,w182],[w3,w4,w2,w39,w208,w182],[w187,w3,w4,w190,w39,w208],[w187,w212,w3,w4,w39,w182],[w207,w3,w4,w128,w39,w191],[w78,w3,w4,w39,w191,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 8 [3295215524954866]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w214,w78,w35,w3,w39,w192],[w215,w17,w4,w216,w39,w201],[w17,w3,w4,w39,w191,w182],[w202,w35,w3,w190,w39,w192],[w202,w35,w3,w4,w39,w182],[w215,w35,w17,w217,w39,w201],[w218,w35,w17,w3,w39,w182],[w180,w3,w4,w2,w191,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 2 [0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w187,w180,w3,w4,w190,w191],[w187,w35,w180,w3,w190,w192],[w218,w35,w180,w3,w2,w182],[w187,w35,w180,w3,w4,w182],[w35,w180,w181,w4,w190,w201],[w187,w35,w180,w3,w4,w199],[w187,w78,w180,w3,w4,w191],[w187,w78,w35,w180,w3,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 8 [9175792250553628015,120547056]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w99,w78,w3,w4,w216,w201],[w99,w3,w4,w2,w191,w182],[w187,w99,w3,w4,w190,w191],[w187,w99,w35,w3,w190,w192],[w187,w99,w35,w3,w4,w182],[w187,w99,w35,w3,w4,w199],[w207,w99,w3,w4,w2,w191],[w187,w99,w78,w3,w4,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 2 [38896]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w187,w99,w78,w35,w3,w192],[w187,w3,w4,w8,w39,w219],[w220,w78,w3,w4,w216,w201],[w187,w35,w3,w8,w39,w221],[w187,w3,w4,w216,w39,w182],[w222,w3,w4,w2,w39,w182],[w187,w3,w4,w190,w39,w219],[w3,w4,w2,w39,w223,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 5 [4218233036]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w187,w3,w4,w190,w39,w223],[w187,w224,w3,w4,w39,w182],[w187,w35,w3,w217,w39,w182],[w187,w35,w3,w190,w39,w221],[w225,w17,w180,w3,w4,w182],[w218,w17,w180,w3,w4,w182],[w99,w17,w3,w4,w195],[w202,w99,w3,w4,w190,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 12 [3202637373001302715,2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w202,w99,w3,w4,w182],[w99,w215,w17,w4,w217,w201],[w225,w99,w17,w3,w4,w182],[w99,w17,w226,w4,w190,w201],[w218,w99,w17,w3,w4,w182],[w215,w17,w227,w217,w39,w201],[w17,w228,w3,w4,w190,w201],[w187,w180,w3,w13,w8,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 7 [38237320158194]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w187,w180,w3,w4,w8,w229],[w187,w99,w3,w13,w8,w192],[w187,w99,w3,w4,w8,w229],[w187,w99,w3,w4,w8,w230],[w187,w99,w3,w231,w8,w192],[w187,w180,w3,w4,w8,w232],[w187,w6,w180,w4,w8,w233],[w99,w3,w4,w2,w195,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 5 [492444487499]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w234,w99,w3,w4,w2,w195],[w196,w99,w3,w4,w195],[w187,w99,w3,w4,w8,w232],[w187,w99,w3,w4,w8,w235],[w187,w99,w3,w4,w8,w236],[w99,w3,w4,w2,w236,w209],[w187,w99,w3,w4,w8,w221],[w187,w99,w3,w4,w237,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 21 [18270860089658319474,3217807408459915533,179300386671]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w238,w99,w3,w4,w2,w182],[w99,w3,w4,w2,w236,w182],[w187,w99,w3,w4,w190,w236],[w187,w99,w215,w3,w4,w182],[w187,w99,w3,w4,w217,w182],[w187,w99,w3,w4,w190,w221],[w187,w3,w4,w8,w39,w239],[w3,w4,w2,w39,w239,w209]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 3 [1202]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w187,w240,w3,w8,w39,w192],[w187,w3,w4,w8,w39,w241],[w187,w3,w4,w237,w39,w236],[w238,w3,w4,w2,w39,w236],[w3,w4,w2,w39,w239,w182],[w187,w3,w4,w190,w39,w239],[w187,w240,w3,w190,w39,w192],[w187,w240,w3,w4,w39,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 3 [12266283]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w181,w3,w4,w237,w39,w182],[w3,w4,w242,w237,w39,w182],[w187,w243,w3,w4,w237,w182],[w238,w243,w3,w4,w2,w182],[w187,w244,w3,w4,w190,w39],[w187,w3,w4,w190,w39,w241],[w245,w3,w4,w2,w39,w182],[w187,w3,w4,w227,w39,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 15 [3175283077656998434,3429523906105567]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w246,w3,w4,w190,w39,w236],[w187,w3,w4,w217,w39,w236],[w187,w247,w3,w4,w190,w39],[w187,w3,w4,w39,w236,w179],[w181,w3,w4,w190,w39,w236],[w187,w215,w3,w4,w39,w221],[w215,w181,w3,w4,w39,w182],[w187,w248,w3,w190,w217,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 8 [16127687076641312991,2101008]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w187,w249,w3,w4,w217,w39],[w187,w250,w3,w4,w190,w39],[w181,w3,w4,w217,w39,w182],[w181,w3,w4,w190,w39,w221],[w251,w228,w3,w4,w190,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 2 [603]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)))) ++ (((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ (stop_d_5_12 ++ stop_d_5_13))) ++ ((stop_d_5_14 ++ stop_d_5_15) ++ (stop_d_5_16 ++ (stop_d_5_17 ++ stop_d_5_18)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 (LevelN_append stop_l_5_12 stop_l_5_13))) (LevelN_append (LevelN_append stop_l_5_14 stop_l_5_15) (LevelN_append stop_l_5_16 (LevelN_append stop_l_5_17 stop_l_5_18)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 149 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w180,w1,w190,w2,w201],[w78,w0,w180,w1,w2,w201],[w0,w17,w180,w3,w4,w190,w201],[w78,w3,w4,w128,w1,w39,w201],[w35,w3,w4,w33,w190,w39,w201],[w212,w35,w3,w2,w8,w39,w201],[w212,w35,w3,w190,w2,w39,w201],[w198,w35,w3,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 36 [4415706078379003,13771743499061804831,17295000168943277327,3482312004199746]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w35,w3,w1,w2,w39,w201,w182],[w204,w35,w3,w1,w2,w39,w201],[w187,w35,w3,w1,w190,w39,w201],[w35,w3,w1,w2,w39,w201,w199],[w198,w78,w35,w3,w2,w39,w201],[w187,w78,w35,w3,w1,w39,w201],[w17,w200,w1,w2,w8,w39,w201],[w17,w3,w1,w190,w39,w75,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 19 [10470592860217171899,2283402386289325663,43290888894303]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w53,w17,w3,w1,w190,w39,w201],[w184,w17,w3,w4,w190,w201],[w202,w3,w4,w1,w190,w39,w201],[w215,w17,w4,w1,w190,w39,w201],[w212,w17,w3,w4,w190,w39,w201],[w198,w17,w3,w4,w190,w39,w201],[w17,w3,w4,w1,w39,w201,w182],[w204,w17,w3,w4,w1,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 44 [7630109446512863,16072622547871490288,945765125869872384,5768536554823746057,5768536555566999647,210]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w3,w252,w1,w2,w8,w39,w201],[w19,w200,w1,w2,w8,w39,w201],[w253,w3,w1,w2,w8,w39,w201],[w198,w180,w3,w4,w190,w2,w201],[w180,w3,w4,w1,w2,w201,w182],[w187,w180,w3,w4,w1,w190,w201],[w180,w3,w4,w1,w2,w201,w199],[w198,w78,w180,w3,w4,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 26 [8000643773991203323,7417569030685520376,1089765616772917631,412349648430591931]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w187,w78,w180,w3,w4,w1,w201],[w99,w3,w4,w33,w190,w201],[w99,w212,w3,w4,w2,w8,w201],[w99,w212,w3,w4,w190,w2,w201],[w198,w99,w3,w4,w190,w2,w201],[w99,w3,w4,w1,w2,w201,w182],[w204,w99,w3,w4,w1,w2,w201],[w187,w99,w3,w4,w1,w190,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 38 [2427483282060999567,5414648554593471307,9168610650311095474,17436177607356827898,823040]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w99,w3,w4,w1,w2,w201,w199],[w198,w99,w78,w3,w4,w2,w201],[w187,w99,w78,w3,w4,w1,w201],[w200,w3,w1,w190,w2,w39,w201],[w78,w200,w3,w1,w2,w39,w201],[w203,w200,w1,w2,w8,w39,w201],[w254,w200,w1,w2,w8,w39,w201],[w200,w33,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 23 [8498781508284569845,12789963659182847023,60220234591072095]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w255,w200,w1,w2,w8,w39,w201],[w200,w1,w190,w2,w39,w201],[w78,w200,w1,w2,w39,w201],[w3,w33,w1,w190,w39,w75,w201],[w256,w3,w1,w190,w2,w39,w201],[w78,w256,w3,w1,w2,w39,w201],[w3,w257,w1,w190,w2,w39,w201],[w78,w3,w257,w1,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 55 [4825447687975015039,18105312040674081787,13813718715020787515,13781846296635354111,2238838972764631994,2238835759664787729,15416999174978028273,1353195962034]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w53,w3,w33,w1,w190,w39,w201],[w258,w3,w1,w2,w8,w39,w201],[w183,w3,w4,w185,w2,w8,w201],[w187,w3,w4,w33,w185,w8,w201],[w3,w4,w33,w185,w2,w201,w209],[w259,w3,w4,w33,w185,w2,w201],[w183,w184,w3,w4,w2,w8,w201],[w184,w3,w4,w33,w190,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 13 [5735037416269575154,397060]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w184,w3,w4,w33,w190,w201],[w187,w184,w3,w4,w33,w8,w201],[w184,w3,w4,w33,w2,w201,w209],[w259,w184,w3,w4,w33,w2,w201],[w183,w3,w4,w1,w190,w39,w201],[w212,w3,w4,w33,w190,w39,w201],[w198,w3,w4,w33,w190,w39,w201],[w3,w4,w33,w1,w39,w201,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 37 [4967576972899851008,18122204413151279727,5275949389786656741,8008385037831439392,13103818]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w204,w3,w4,w33,w1,w39,w201],[w187,w3,w4,w185,w8,w189],[w198,w3,w4,w185,w190,w2,w201],[w198,w78,w3,w4,w185,w2,w201],[w3,w4,w185,w1,w2,w201,w182],[w187,w3,w4,w185,w1,w190,w201],[w3,w4,w185,w1,w2,w201,w199],[w187,w78,w3,w4,w185,w1,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 45 [10343898623378862303,22606268038782463,8735382739935061,17434013767074513563,17296126157397818303,8213861861035138825,80]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w3,w206,w185,w1,w2,w8,w201],[w3,w4,w185,w186,w2,w8,w201],[w187,w3,w206,w185,w1,w8,w201],[w183,w187,w3,w4,w185,w8,w201],[w187,w3,w4,w185,w186,w8,w201],[w204,w187,w3,w4,w185,w1,w201],[w207,w187,w3,w4,w185,w1,w201],[w3,w4,w185,w1,w205,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 29 [1004759081650444095,17554786032077934563,717558812841603853,18266584693563275762,148379159975026545]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w3,w4,w185,w1,w260,w2,w201],[w187,w184,w3,w4,w8,w189],[w198,w184,w3,w4,w190,w2,w201],[w198,w184,w78,w3,w4,w2,w201],[w184,w212,w3,w4,w2,w8,w201],[w184,w212,w3,w4,w190,w2,w201],[w184,w3,w4,w1,w2,w201,w182],[w204,w184,w3,w4,w1,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 34 [10817067140948686623,2238834407719461343,4674487961164579313,436580203859562241,13122916272119457522,300028799204991]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w187,w184,w3,w4,w1,w190,w201],[w184,w3,w4,w1,w2,w201,w199],[w187,w184,w78,w3,w4,w1,w201],[w184,w3,w206,w1,w2,w8,w201],[w184,w3,w4,w186,w2,w8,w201],[w187,w184,w3,w206,w1,w8,w201],[w183,w187,w184,w3,w4,w8,w201],[w187,w184,w3,w4,w186,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 28 [5329420752081581135,13118829555676629493,17363061839792353024,17744428083944800219,130]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w204,w187,w184,w3,w4,w1,w201],[w207,w187,w184,w3,w4,w1,w201],[w184,w3,w4,w1,w205,w2,w201],[w184,w3,w4,w1,w260,w2,w201],[w3,w4,w2,w8,w39,w201,w208],[w261,w3,w4,w2,w8,w39,w201],[w187,w212,w3,w4,w8,w39,w201],[w3,w4,w2,w210,w39,w201,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 31 [15664046370851651199,18041947136762256886,2158722034978779761,2818677564953976615,16121599299464393436,767345]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w187,w3,w4,w190,w210,w39,w201],[w211,w3,w4,w190,w2,w39,w201],[w3,w4,w190,w2,w39,w201,w208],[w261,w3,w4,w190,w2,w39,w201],[w212,w3,w4,w2,w39,w201,w182],[w187,w212,w3,w4,w190,w39,w201],[w78,w35,w180,w3,w4,w128,w201],[w99,w78,w35,w3,w4,w128,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 31 [3151306347104944882,8861877490014428660,2160521243540998466,9736214735791257991,19339]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w35,w3,w4,w128,w39,w201,w199],[w207,w35,w3,w4,w128,w39,w201],[w78,w3,w4,w128,w39,w201,w191],[w78,w35,w3,w128,w39,w201,w192],[w218,w78,w35,w3,w128,w39,w201],[w78,w35,w3,w4,w39,w201,w213],[w214,w78,w35,w3,w4,w39,w201],[w180,w3,w4,w2,w8,w201,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 19 [18154801470400508127,13893524714716020943,13669189158435773506,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w99,w3,w4,w2,w8,w201,w213],[w99,w78,w3,w4,w128,w201],[w35,w17,w180,w3,w4,w190,w201],[w99,w35,w17,w3,w4,w190,w201],[w17,w3,w4,w216,w8,w39,w201],[w35,w17,w3,w217,w8,w39,w201],[w17,w3,w4,w190,w216,w39,w201],[w224,w17,w3,w4,w190,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 21 [13989801270119824684,17869807253892246562,6944]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w17,w3,w4,w190,w39,w201,w191],[w262,w17,w3,w4,w190,w39,w201],[w35,w3,w4,w190,w39,w201,w263],[w202,w35,w3,w4,w190,w39,w201],[w35,w17,w4,w190,w237,w39,w201],[w215,w35,w17,w4,w190,w39,w201],[w35,w17,w3,w190,w217,w39,w201],[w29,w35,w17,w3,w190,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 12 [17495429981281206495,8001611412740804473,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w35,w17,w3,w190,w39,w201,w192],[w218,w35,w17,w3,w190,w39,w201],[w35,w17,w3,w4,w39,w201,w182],[w204,w35,w17,w3,w4,w39,w201],[w180,w3,w4,w190,w2,w201,w191],[w262,w180,w3,w4,w190,w2,w201],[w35,w180,w3,w190,w2,w201,w192],[w218,w35,w180,w3,w190,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 13 [17494425270637066736,18136786372592262920,162482205]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w35,w180,w3,w4,w2,w201,w182],[w187,w35,w180,w3,w4,w190,w201],[w35,w180,w3,w4,w2,w201,w199],[w78,w180,w3,w4,w2,w201,w191],[w262,w78,w180,w3,w4,w2,w201],[w78,w35,w180,w3,w2,w201,w192],[w218,w78,w35,w180,w3,w2,w201],[w187,w78,w35,w180,w3,w4,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 26 [8655342131859927503,1005375050481382095,12865528435661664867,17640366848391720744,2583113609]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w99,w3,w4,w2,w216,w8,w201],[w99,w35,w3,w2,w217,w8,w201],[w99,w3,w4,w190,w2,w216,w201],[w99,w224,w3,w4,w190,w2,w201],[w99,w3,w4,w190,w2,w201,w191],[w262,w99,w3,w4,w190,w2,w201],[w99,w35,w3,w190,w2,w217,w201],[w99,w35,w3,w190,w2,w201,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 13 [12249704882212831153,1045361781179711967]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w99,w35,w3,w4,w2,w201,w182],[w204,w99,w35,w3,w4,w2,w201],[w187,w99,w35,w3,w4,w190,w201],[w99,w35,w3,w4,w2,w201,w199],[w99,w78,w3,w4,w2,w201,w191],[w262,w99,w78,w3,w4,w2,w201],[w99,w78,w35,w3,w2,w201,w192],[w187,w99,w78,w35,w3,w4,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 25 [18411242522377224671,14409299986709691740,5415892950261410546,17481834186419217586,16077045105811370]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w187,w3,w4,w216,w8,w39,w201],[w220,w3,w4,w2,w216,w8,w201],[w3,w4,w2,w8,w39,w201,w219],[w222,w3,w4,w2,w8,w39,w201],[w187,w35,w3,w217,w8,w39,w201],[w35,w3,w2,w8,w39,w201,w221],[w35,w3,w2,w216,w217,w39,w201],[w215,w3,w4,w2,w216,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 24 [9005630224570732111,18109436364662562573,10511127278894596319,17039449096438]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w3,w4,w2,w216,w39,w201,w182],[w187,w3,w4,w190,w216,w39,w201],[w220,w3,w4,w190,w2,w216,w201],[w3,w4,w190,w2,w39,w201,w219],[w222,w3,w4,w190,w2,w39,w201],[w3,w4,w190,w2,w39,w201,w223],[w224,w3,w4,w2,w39,w201,w182],[w187,w224,w3,w4,w190,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 32 [9880324543165731295,2159144489006813115,16133035123144375193,16433067416084199825,10511326390332723679,2160513667096452603,196066233]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w215,w35,w3,w2,w217,w39,w201],[w35,w3,w2,w217,w39,w201,w182],[w187,w35,w3,w190,w217,w39,w201],[w35,w3,w190,w2,w39,w201,w221],[w35,w264,w3,w190,w2,w39,w201],[w17,w3,w4,w190,w157,w201],[w17,w3,w4,w190,w39,w265],[w3,w13,w2,w8,w39,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 51 [3180043604025110272,65616590113994959,7875541261452624880,13835235012044128269,3316176139133759494,3937402897]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w180,w3,w4,w190,w2,w265],[w78,w180,w3,w4,w2,w265],[w17,w3,w4,w266,w39,w201],[w180,w3,w4,w2,w266,w201],[w267,w180,w3,w4,w2,w8,w201],[w187,w180,w3,w4,w268,w8,w201],[w180,w3,w4,w268,w2,w201,w209],[w259,w180,w3,w4,w268,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 61 [16281041389156765215,5828219901640176117,6363831488274624533,12682313505139852624,13171356669289982977,17640684531716996865,1006342375161771277,766179]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w267,w99,w3,w4,w2,w8,w201],[w187,w99,w3,w4,w268,w8,w201],[w99,w3,w4,w268,w2,w201,w209],[w259,w99,w3,w4,w268,w2,w201],[w256,w3,w268,w2,w8,w39,w201],[w17,w3,w4,w190,w269,w201],[w17,w3,w4,w190,w39,w270],[w17,w3,w4,w271,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 53 [2449970063412781053,12682179245748912640,756499716451074,13406983179355226155,3110909967650139650,43]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w17,w180,w3,w4,w8,w201,w272],[w14,w180,w3,w4,w8,w201,w263],[w180,w3,w4,w190,w201,w263],[w225,w17,w180,w3,w4,w190,w201],[w17,w180,w3,w4,w190,w201,w192],[w218,w17,w180,w3,w4,w190,w201],[w17,w180,w3,w4,w201,w182],[w17,w3,w4,w273,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 54 [10343513801873317301,18415745579733884970,10316672663600223501,10312718414058037802,2452805909051153914,15479349223860544114,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w99,w17,w3,w4,w274,w201],[w99,w17,w3,w4,w275,w201],[w99,w17,w3,w4,w8,w201,w272],[w99,w14,w3,w4,w8,w201,w263],[w99,w3,w4,w190,w8,w201,w263],[w99,w17,w3,w4,w217,w8,w201],[w99,w17,w3,w4,w8,w201,w182],[w99,w17,w3,w4,w273,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 53 [4477354452890557218,1955162237184368428,18231182766672848674,16306251108782402304,3779162508023667]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w99,w3,w4,w190,w201,w263],[w202,w99,w3,w4,w190,w201],[w99,w17,w4,w190,w237,w201],[w99,w215,w17,w3,w4,w190,w201],[w99,w215,w17,w4,w190,w201],[w225,w99,w17,w3,w4,w190,w201],[w99,w17,w3,w4,w190,w217,w201],[w99,w17,w3,w4,w190,w201,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 69 [3183001822141639938,2449991361938596816,3182389003366617709,9584589863252674,12829948296922538016,5413938272480920756,11664087868194659568,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w99,w17,w3,w4,w201,w182],[w204,w99,w17,w3,w4,w201],[w276,w3,w4,w190,w39,w201],[w17,w200,w3,w4,w190,w39,w201],[w17,w256,w3,w4,w190,w39,w201],[w17,w3,w4,w277,w39,w201],[w3,w4,w217,w8,w39,w201,w263],[w17,w3,w4,w8,w39,w201,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 65 [2504695375463263266,11309316928836853548,3197028872459771692,490892515112415778,13213432819040976928,1955245777795910433,4424050150765]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w240,w17,w3,w4,w190,w39,w201],[w243,w17,w3,w4,w190,w201],[w240,w17,w4,w190,w237,w39,w201],[w243,w17,w4,w190,w237,w201],[w17,w3,w4,w227,w190,w39,w201],[w215,w17,w3,w4,w217,w39,w201],[w215,w17,w4,w227,w190,w39,w201],[w224,w215,w17,w4,w190,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 39 [151867983261994480,2405167541392638464,51499750794469376,69790438136990450]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w215,w17,w4,w217,w39,w201],[w17,w278,w3,w4,w190,w39,w201],[w17,w3,w4,w190,w279,w201],[w180,w3,w13,w2,w8,w201,w192],[w218,w180,w3,w13,w2,w8,w201],[w180,w3,w4,w2,w8,w201,w229],[w280,w180,w3,w4,w2,w8,w201],[w187,w180,w3,w4,w13,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 35 [16285054099937337823,15776702280473166529,13376217706040242722,14968309278878410449,12197371]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w180,w3,w4,w13,w2,w201,w209],[w259,w180,w3,w4,w13,w2,w201],[w99,w3,w13,w2,w8,w201,w192],[w99,w3,w4,w2,w8,w201,w229],[w280,w99,w3,w4,w2,w8,w201],[w187,w99,w3,w4,w13,w8,w201],[w99,w3,w4,w13,w2,w201,w209],[w259,w99,w3,w4,w13,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 6 [16130237952354803660,3659398305]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w99,w281,w19,w3,w4,w201],[w99,w3,w4,w2,w8,w201,w230],[w187,w99,w3,w4,w282,w8,w201],[w99,w3,w231,w2,w8,w201,w192],[w99,w3,w4,w2,w8,w201,w283],[w187,w99,w3,w4,w231,w8,w201],[w180,w3,w4,w2,w8,w201,w232],[w6,w180,w4,w2,w8,w201,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 25 [2171384990446002767,16869906050567860775,16139245186240651743,477046499049377]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w225,w6,w180,w4,w2,w8,w201],[w187,w6,w180,w3,w4,w8,w201],[w6,w180,w3,w4,w2,w201,w209],[w259,w6,w180,w3,w4,w2,w201],[w99,w3,w4,w2,w195],[w99,w3,w4,w2,w8,w201,w232],[w187,w99,w6,w3,w4,w8,w201],[w99,w6,w3,w4,w2,w201,w209]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 50 [2457590988499181499,8036375397463945426,8010792710434879272,17492675232591192552,14012706989484747549,2157918162739234546,920337271731648331]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w259,w99,w6,w3,w4,w2,w201],[w99,w3,w4,w2,w8,w201,w235],[w284,w99,w3,w4,w2,w8,w201],[w187,w99,w285,w3,w4,w8,w201],[w99,w240,w3,w4,w2,w8,w201],[w99,w3,w4,w227,w2,w8,w201],[w99,w3,w4,w2,w8,w201,w236],[w286,w99,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 7 [12817187824955994591,20259216887]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w187,w99,w215,w3,w4,w8,w201],[w187,w99,w3,w4,w217,w8,w201],[w99,w3,w4,w2,w8,w201,w221],[w99,w240,w3,w4,w190,w2,w201],[w99,w3,w4,w2,w237,w201,w182],[w187,w99,w3,w4,w190,w237,w201],[w238,w99,w3,w4,w190,w2,w201],[w99,w3,w4,w227,w190,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 28 [5419534580920213323,15186784023041651167,11237111970716688243,5416932373419833842]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w99,w3,w4,w190,w2,w201,w236],[w286,w99,w3,w4,w190,w2,w201],[w99,w215,w3,w4,w2,w217,w201],[w99,w215,w3,w4,w2,w201,w182],[w187,w99,w215,w3,w4,w190,w201],[w99,w3,w4,w2,w217,w201,w182],[w187,w99,w3,w4,w190,w217,w201],[w99,w3,w4,w190,w2,w201,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 30 [12847412603981181407,3174107410669022980,4457189214704808415,8015839017835606495,15042550500026401744,794099]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w287,w3,w288,w4,w8,w201],[w203,w200,w3,w4,w190,w39,w201],[w78,w289,w256,w3,w4,w39,w201],[w243,w240,w3,w4,w2,w8,w201],[w3,w4,w2,w8,w39,w201,w239],[w290,w3,w4,w2,w8,w39,w201],[w240,w3,w2,w8,w39,w201,w192],[w187,w240,w3,w4,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 26 [6577414532497870080,2662277338279407394,16930088591443164847,246239]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w3,w4,w2,w8,w39,w201,w241],[w245,w3,w4,w2,w8,w39,w201],[w187,w3,w4,w227,w8,w39,w201],[w3,w4,w2,w237,w39,w201,w236],[w286,w3,w4,w2,w237,w39,w201],[w215,w240,w3,w4,w2,w39,w201],[w187,w215,w3,w4,w237,w39,w201],[w238,w215,w3,w4,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 19 [12622424600114151903,6980346030356892671,193864978350666785]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w225,w3,w4,w2,w237,w39,w182],[w240,w3,w4,w190,w291,w39,w201],[w243,w240,w3,w4,w190,w2,w201],[w3,w4,w190,w2,w39,w201,w239],[w290,w3,w4,w190,w2,w39,w201],[w240,w3,w190,w2,w39,w201,w192],[w240,w3,w4,w2,w39,w201,w182],[w187,w240,w3,w4,w190,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 18 [5832653368743604930,13970090779599159775,18068968494484692473,12402343559925828637]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w187,w3,w4,w190,w237,w39,w192],[w238,w3,w4,w190,w2,w39,w192],[w187,w3,w4,w237,w39,w182],[w243,w3,w4,w2,w237,w201,w182],[w238,w3,w4,w2,w237,w39,w182],[w238,w3,w4,w2,w39,w182],[w243,w3,w4,w190,w291,w201],[w181,w3,w4,w190,w237,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 92 [17996911468347449131,2157790126486312205,2460479286297223868,11598351928979016607,2670402165971534303,11489459740995169211,18226837015852872396,3128995394681958847,3151318029005999906,12876568469509504975,156502414957825282,13911041713787510818,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w3,w4,w190,w242,w237,w39,w201],[w187,w243,w3,w4,w190,w237,w201],[w187,w3,w4,w190,w39,w179],[w238,w243,w3,w4,w190,w2,w201],[w244,w3,w4,w190,w2,w39,w201],[w3,w4,w292,w190,w2,w39,w201],[w286,w238,w3,w4,w2,w39,w201],[w215,w3,w227,w2,w217,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 43 [16077863936315109071,4623836850486717456,1005076506253067268,2161058227683339012,17487687551920815100,166429]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w3,w293,w4,w227,w190,w39,w201],[w3,w4,w190,w2,w39,w201,w241],[w245,w3,w4,w190,w2,w39,w201],[w3,w4,w227,w2,w39,w201,w182],[w187,w3,w4,w227,w190,w39,w201],[w286,w3,w4,w190,w2,w39,w236],[w215,w3,w4,w2,w39,w236,w182],[w187,w215,w3,w4,w190,w39,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 29 [3396226350833658356,18171781225685842876,6980345512914303977,13812368335212061369,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w225,w3,w4,w190,w2,w39,w236],[w3,w4,w2,w217,w39,w201,w236],[w247,w3,w4,w190,w2,w39,w201],[w3,w4,w2,w39,w236,w182],[w3,w4,w2,w39,w201,w236,w179],[w187,w3,w4,w190,w39,w236],[w215,w3,w4,w294,w2,w39,w201],[w3,w4,w295,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 58 [16121598369573483563,18041665942818305489,2794134760794016541,940441069740225067,13478133176855411643,1005502158324490027,2157295548770219190,16857735168695974875,4806104764863861215,270891]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w286,w3,w4,w294,w2,w39,w201],[w286,w3,w4,w2,w217,w39,w201],[w187,w215,w3,w4,w190,w39,w233],[w225,w215,w3,w4,w2,w39,w182],[w187,w215,w3,w4,w217,w39,w201],[w215,w3,w4,w2,w39,w201,w221],[w187,w215,w3,w4,w190,w39,w192],[w187,w215,w3,w4,w39,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 49 [15001402588458562604,2160055651778563571,16861370537192926029,2494182697660447247,12817984492285983247,16941964261348748043,3022032470060]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w215,w181,w3,w4,w190,w39,w201],[w248,w3,w190,w2,w217,w39,w201],[w249,w3,w4,w2,w217,w39,w201],[w187,w3,w4,w190,w217,w39,w233],[w250,w3,w4,w190,w2,w39,w201],[w3,w296,w190,w2,w217,w39,w201],[w3,w4,w190,w2,w297,w39,w201],[w225,w3,w4,w2,w217,w39,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 26 [7809487782334816146,2157414565612953074,16072170453814081213,2793533259170839761,27756]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w225,w3,w4,w190,w2,w39,w221],[w187,w3,w4,w217,w39,w182],[w181,w3,w4,w190,w217,w39,w201],[w187,w3,w4,w190,w39,w221],[w298,w3,w4,w190,w2,w39,w201],[w228,w3,w4,w190,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 149) (nx := stop_x_5) (decHints stop_P 67 [17662904630085885995,1007591742702149516,2504777523391230694,2157988086463314718,15122854190232231901,13732002281912656574,3410673541315058,14794570882067599147,13406982809767293634,17708103016548331953,7133454789800335901,15859487]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23))))) ++ ((((stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26)) ++ (stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29))) ++ ((stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32)) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)))) ++ (((stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38)) ++ (stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41))) ++ ((stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44)) ++ ((stop_d_6_45 ++ stop_d_6_46) ++ (stop_d_6_47 ++ stop_d_6_48))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26)) (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29))) (LevelN_append (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32)) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41))) (LevelN_append (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44)) (LevelN_append (LevelN_append stop_l_6_45 stop_l_6_46) (LevelN_append stop_l_6_47 stop_l_6_48))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 390 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w299,w180,w3,w4,w2,w8,w201],[w0,w180,w3,w1,w2,w8,w201],[w0,w180,w1,w2,w8,w201],[w0,w3,w185,w1,w2,w8,w201],[w0,w3,w1,w190,w2,w39,w201],[w78,w0,w3,w1,w2,w39,w201],[w0,w3,w268,w2,w8,w39,w201],[w0,w17,w180,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 224 [15616431587213571514,13030285591806970718,8133302034490772415,1048229225782172464,1157450663635136607,10089476583475765333,428775350114225157,6004231063867751221,12983597329055606267,1130931683032257007,14267321218616329599,6128990096022525936,3485508316585051519,6004450095742723,17310433651082657932,55731714143239059,5904333413970477504,1621080389480214556,1509883474958077968,3325735918093024,5787703817594186924,13046368400354504704,459091243506714808]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w17,w3,w4,w190,w39,w201],[w19,w0,w180,w3,w4,w2,w8,w201],[w0,w180,w3,w4,w190,w2,w201],[w78,w0,w180,w3,w4,w2,w201],[w3,w4,w128,w1,w2,w8,w39,w201],[w35,w180,w3,w4,w1,w2,w8,w201],[w35,w14,w3,w1,w2,w8,w39,w201],[w35,w155,w3,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 148 [2429342357424645186,15186623992797704626,1126173752127655646,1974255345158789898,6659874909043235692,18086703440786796619,13751944592112203311,16999764694270734843,17739506241170174896,17561276513391734117,7133455042292431857,17946648325073608685,887559924772891536,6282501188798992853,1438077597681414901,1172068284480422207,222213455330893019,566275496614888453]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w35,w3,w4,w33,w2,w8,w39,w201],[w35,w3,w4,w185,w1,w2,w8,w201],[w35,w3,w4,w1,w190,w2,w39,w201],[w78,w35,w3,w4,w1,w2,w39,w201],[w35,w22,w3,w1,w2,w8,w39,w201],[w35,w180,w3,w1,w2,w8,w201],[w99,w35,w3,w1,w2,w8,w201],[w35,w3,w300,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 77 [5779672966313033820,16210082744590643633,16109689571907667259,261240871248589696,1218980166072533763,720858735856070705,4416646672329472]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w35,w3,w185,w1,w2,w8,w201],[w184,w35,w3,w1,w2,w8,w201],[w35,w3,w1,w190,w2,w8,w39,w201],[w35,w3,w1,w190,w2,w39,w201],[w78,w35,w3,w1,w2,w39,w201],[w14,w17,w3,w4,w1,w8,w39,w201],[w17,w3,w1,w2,w8,w39,w75,w201],[w53,w17,w3,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 97 [14039252148510467,3472276484871159979,12321860331517251603,16208520024404460558,17500996900277140288,12101375580461686630,4619849986695168351,535661789820558288,8218500603734716480,2368687735458623996,175055096]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w184,w17,w3,w4,w2,w8,w201],[w17,w3,w4,w1,w190,w8,w39,w201],[w17,w3,w4,w1,w190,w39,w201],[w3,w4,w13,w1,w2,w8,w39,w201],[w3,w13,w1,w2,w8,w39,w201],[w19,w3,w1,w2,w8,w39,w75,w201],[w53,w19,w3,w1,w2,w8,w39,w201],[w184,w19,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 159 [4040742624280577,2235490760663280641,16568972467289394951,44208128680587264,17361904386941442822,4031531023211629008,14407061865344580608,17306223269715649024,361926662884487400,15014389785367092484,12889320826311826949,18163275338831560717,13912075687748942833,5425457357699162367,1179098701964555440,8210250140143906816,15381728]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w301,w3,w4,w1,w2,w8,w39,w201],[w99,w22,w3,w4,w1,w2,w8,w201],[w184,w22,w3,w4,w1,w2,w8,w201],[w3,w231,w1,w2,w8,w39,w201],[w14,w180,w3,w4,w1,w2,w8,w201],[w180,w3,w4,w33,w2,w8,w201],[w180,w3,w4,w1,w190,w2,w201],[w78,w180,w3,w4,w1,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 163 [17406143180378599573,13835085541730783107,12682155243454946822,1580968734295272975,10018457233613959519,2734352387564886833,12683696795217304074,15339172428687117064,803793427020548,1023144167104043995,1013096664039883696,10055140153632010491,12943074693467802544,17338187094565895936,72321206188873245,12682652586722939132,8285042075027572920,11935216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w3,w4,w302,w1,w2,w8,w201],[w99,w3,w4,w33,w2,w8,w201],[w99,w3,w4,w300,w1,w2,w8,w201],[w99,w3,w4,w1,w190,w2,w8,w201],[w99,w3,w4,w1,w190,w2,w201],[w99,w78,w3,w4,w1,w2,w201],[w14,w3,w4,w185,w1,w2,w8,w201],[w170,w4,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 191 [3715715250091216976,17330961738112646915,16771405393511336205,16915709638604760560,2254901192394736816,18234160557227813896,18437684101788979404,8722891964938152205,17323948414559760135,8722891997196791605,146401339066301243,5425435392318899359,18356394312972829648,1223872058441602845,243036061361369105,5031434833326559,16072438457082858315,1476899700851279217,288318681886920927,16211552042530586117,801828289204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w285,w3,w4,w1,w2,w8,w39,w201],[w285,w4,w1,w2,w8,w39,w201],[w200,w3,w1,w2,w8,w39,w201],[w200,w1,w2,w8,w39,w201],[w3,w33,w1,w2,w8,w39,w75,w201],[w255,w3,w1,w2,w8,w39,w75,w201],[w3,w1,w190,w2,w39,w75,w201],[w78,w3,w1,w2,w39,w75,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 226 [6137574068921818064,17343800921615441597,1204290589306171239,4827118902549962542,18111214356515124271,2304489720953942111,2247400744705524209,2247401195786142192,17510540842939384304,4824533358190072069,18428647758765211583,139645750613315845,8205350662621163807,432274875497316283,1293060992082621201,18125569577239674875,2304493011921297403,6916195255077257969,141159683560816560,6916176607165030395,9185639405367381776,10439263800740936722,4265747084158808511,795794887910078111,18353222583272732575,12392428341706877746,17346386969592054879,12911727748519443250,18429067175327364019,12616745432019918609,868345956927521048,17374640801729081537,4229037073]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w256,w3,w1,w2,w8,w39,w201],[w3,w257,w1,w2,w8,w39,w201],[w53,w3,w33,w1,w2,w8,w39,w201],[w53,w255,w3,w1,w2,w8,w39,w201],[w53,w3,w1,w190,w2,w39,w201],[w53,w78,w3,w1,w2,w39,w201],[w3,w4,w33,w185,w2,w8,w201],[w184,w3,w4,w33,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 183 [17370719757975428369,10370923773081760149,4134041756770285296,1376235696773135389,17204259754021408451,1594072086577358321,18306860853268373500,12804630096182450205,795794849264543473,12951999255169987279,13051427489394414078,17427645302199767536,6035882532891771164,16411329299639705541,6878110458252165121,45329192450008562,6847049165414461691,16085995852482535170,12398339409706809217,12685163145410633742,17296249221850468096,6700373140398841753,950751]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w3,w4,w33,w1,w190,w8,w39,w201],[w3,w4,w33,w1,w190,w39,w201],[w3,w4,w33,w190,w39,w201],[w255,w3,w4,w185,w2,w8,w201],[w184,w255,w3,w4,w2,w8,w201],[w3,w4,w1,w2,w8,w39,w201,w303],[w184,w3,w4,w300,w1,w2,w8,w201],[w3,w4,w185,w2,w8,w201,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 194 [11591999017252330756,11459514109204142581,17878710652898389239,12245762384971083522,17478996826636878528,4612812493593196829,198413410208063520,14029472356477444139,2499533115548143650,15271706672003015170,188869744537439728,18415464196344559099,9152951524094179597,17293924823781986308,12889427412009398368,1006168447157756394,15039384888988966250,5899803816389312441,12682682512094924277,10127502676650110473,37624938747]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w198,w3,w4,w185,w2,w8,w201],[w3,w4,w185,w1,w190,w2,w201],[w78,w3,w4,w185,w1,w2,w201],[w3,w4,w185,w1,w8,w201,w304],[w187,w3,w4,w185,w1,w2,w8,w201],[w187,w3,w4,w185,w1,w8,w201],[w3,w4,w185,w1,w2,w201,w209],[w259,w3,w4,w185,w1,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 265 [1415665170177655231,3022654203173575418,48286542238318843,10129455315235188959,265745966422685647,229417564461281118,17293857753660373039,16069037521122750535,16068888077434664849,5769948477521965072,1134940078499758160,389875760747314177,1005798074276811231,1007029514071215251,16165882316354088961,4292457148535326913,17992213713749281199,10511120790952640316,10511274592266952184,17339386301395942078,12361354813009566237,14607646157810106453,14497333060187584712,1008578578759290360,16772822037189887236,17379203177359190865,3430442130175921170,12830510110809723633,3022653203696880730,12767469776834969903,2157418558861062320,12733271919146502970,12325133375511770458,12686885345924796315,9658400803930]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w184,w3,w4,w2,w8,w201,w189],[w198,w184,w3,w4,w2,w8,w201],[w184,w3,w4,w1,w190,w2,w8,w201],[w184,w3,w4,w1,w190,w2,w201],[w184,w78,w3,w4,w1,w2,w201],[w184,w3,w4,w1,w8,w201,w304],[w187,w184,w3,w4,w1,w2,w8,w201],[w187,w184,w3,w4,w1,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 235 [10088309589359533824,14626200517077758944,12349134064173363680,1666051053403709200,17346370465846357931,1295007750144003936,16068859598295134495,16912883432419933088,17987103828553547441,4251504633772510082,121662318470967099,2429778975013694,11308658546243013279,16072167956035952880,1084258932161059745,18204076385929064454,17325896285657501792,1292548081937574429,139645982278283551,1004524878145024496,770240813296644113,16869904396441070382,1134062276886694385,13271970647906404342,16072680627427471370,13452729136926552241,5412750272448110074,13843803506874297088,13195454184381610184,18067774159719395834,1007317856417470989,773686385094667092,46082406175]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w184,w3,w4,w1,w2,w201,w209],[w259,w184,w3,w4,w1,w2,w8,w201],[w259,w184,w3,w4,w1,w2,w201],[w184,w3,w4,w190,w2,w201],[w184,w78,w3,w4,w2,w201],[w215,w3,w4,w1,w2,w8,w39,w201],[w3,w4,w2,w210,w8,w39,w201],[w212,w3,w4,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 241 [1014137981859648351,8213078217104422415,4674557170243657486,18066954201793302002,6565679511531556721,4674454987105547791,6985283199218794421,4674467767485853727,13118810852215995637,18064185156718162106,12392232652984265585,12758943008682836447,13455268183374787066,3390677587837584561,9436079921541730483,123516622932029184,17297867673136312379,1962174179004829826,1962192311836749579,5832953927652740973,9437344731356802315,1211397934321566991,17295528109474446353,2270647708059558240,2246734369822730679,12714210271226272519,9080049253072240873,2163017069668380875,1225166035227001003,840777901009472970,549965867859243259]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w212,w3,w4,w2,w8,w39,w201],[w215,w3,w4,w1,w190,w2,w39,w201],[w3,w4,w190,w2,w210,w39,w201],[w212,w3,w4,w1,w190,w2,w39,w201],[w212,w3,w4,w190,w2,w39,w201],[w35,w17,w3,w4,w128,w8,w39,w201],[w35,w180,w3,w4,w128,w2,w8,w201],[w99,w35,w3,w4,w128,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 151 [5279509302357243142,2161105573326666128,24472714134806395,796558656472002315,12731922003891695839,3253322980210104000,792827108778620896,289519624682970891,16950153721124949199,17338290924431470779,16071969442056044551,1133975488952281249,4907531563141107184,15789052665057558201,9151323177903632863,16190938322738810364,1004513487575780849,2142945739381268251,2305082056801468299,56568]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w78,w35,w3,w4,w128,w8,w39,w201],[w78,w35,w3,w4,w128,w39,w201],[w180,w3,w4,w128,w2,w8,w201],[w99,w3,w4,w128,w2,w8,w201],[w78,w3,w4,w128,w39,w201],[w3,w4,w161,w2,w8,w39,w201,w191],[w99,w35,w3,w4,w161,w2,w8,w201],[w35,w17,w180,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 178 [3223657994303835837,16085764940381278923,6662508104454042817,18082728917785846876,12620488977343786173,13970021037161569534,17676489953055088120,14462567877722880596,6631750324951300277,13813900014344683483,15784655705894297083,1568747610963817922,6772848149357597199,2255038974214097739,13223131317805188280,3229041083577824950,18301927392114714655,17447555198240592095,4478198868589633316,6638917364617064143,4477354624841741026,11367102205794771499,18103078467441491451,13081702770769619837,3387952568]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w99,w35,w17,w3,w4,w2,w8,w201],[w35,w14,w17,w3,w4,w8,w39,w201],[w35,w17,w3,w4,w190,w8,w39,w201],[w35,w17,w3,w4,w190,w39,w201],[w35,w19,w180,w3,w4,w2,w8,w201],[w99,w35,w19,w3,w4,w2,w8,w201],[w99,w35,w22,w3,w4,w2,w8,w201],[w35,w305,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 80 [349574396834527263,15809600747464880468,1955761710838568667,12836032019736690861,5556865597962985905,15122944393161235500,15122835761007500789,18001415312915823095,16126578808078707997,13098754622952963537,5805587384055017844]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w99,w35,w306,w3,w4,w2,w8,w201],[w35,w14,w180,w3,w4,w2,w8,w201],[w35,w180,w3,w4,w190,w2,w201],[w78,w35,w180,w3,w4,w2,w201],[w99,w35,w3,w4,w190,w2,w8,w201],[w99,w35,w3,w4,w190,w2,w201],[w99,w78,w35,w3,w4,w2,w201],[w35,w3,w170,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 193 [10018460461998071677,16212413212517605339,9293195401805642731,15123012079885966587,1117453526080822783,17711706510297129214,15195671938169573248,2158851564186235351,18306988987408797006,17657520249613671965,14893138484450295952,17861803261170233125,2158631948074950002,17847235314807070606,16102258416842423837,16941328975426165985,21140439920868879,13020521020339920370,4399768345807633700,17428792009243164699,16074278610627589041,6853907021282800625,8219382805521547537,3816503676503281522,15920476162202010801,10312671339962232050,17879037572304339404,1133515110156644125,1283908957383626232]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w35,w170,w4,w2,w8,w39,w201],[w35,w3,w4,w2,w216,w8,w39,w201],[w3,w4,w2,w216,w8,w39,w201],[w35,w3,w4,w2,w237,w8,w39,w201],[w215,w35,w3,w4,w2,w8,w39,w201],[w35,w3,w2,w217,w8,w39,w201],[w35,w3,w4,w190,w2,w216,w39,w201],[w3,w4,w190,w2,w216,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 183 [12745000011218054252,1006571812785274043,9294512298340043723,1217375699732246751,2071587517434809935,13699378388680880208,14648320403068204293,4957265950366650142,17428678392060437753,17230206964674109724,30623481864375260,2008523089907637373,14684950222940987228,14698357200782143739,13735787501733088763,1151529508772251340,13831081185273323000,17874728767179322300,3314571534421195533,18209106693864599568,1949140210660876333,1133976704006455536,18210656713201216690,18209342594104876928,3310636927435096109,17726977081482091344,12283949]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w224,w3,w4,w190,w2,w39,w201],[w35,w3,w4,w190,w2,w237,w39,w201],[w215,w35,w3,w4,w190,w2,w39,w201],[w35,w3,w190,w2,w217,w39,w201],[w29,w35,w3,w190,w2,w39,w201],[w180,w3,w307,w4,w2,w8,w201],[w3,w307,w4,w190,w39,w201],[w78,w3,w307,w4,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 288 [5317506447150378092,207090726328855444,16105150112128013304,14684989537145110241,14771944345423184607,4610308522351923036,18010493241577165753,1165869039043150559,15047138443637488587,15122999785293005504,17428790880219090105,207025930717162673,14844673406984305852,4308602343725592753,3440664017116667707,14676419689157079474,18211630138409596943,12901702415908733265,10039333407113981965,5570113618328245643,3292189626345458608,632972952815721216,2314885646271922180,144681093705216514,3099041701349724194,16297448615974936610,2472758847230321331,369924249513955666,4324864185949291806,5918785785394696277,348209354005]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w180,w3,w307,w4,w8,w201],[w3,w308,w307,w4,w39,w201],[w309,w3,w307,w4,w39,w201],[w17,w3,w4,w2,w8,w157,w201],[w19,w3,w4,w2,w8,w157,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 234 [868617886863569169,10113466126729212755,15783497469874013580,15781417193878110288,3338103373593052418,12709160348002098828,12694525512725314305,144645339480138242,3179013718092677634,1521688920854375211,5899805825392828753,383861843371889936,5860628131269902673,25843264981642833,17316358661681180685,939774902949250352,5764857176598254303,5404549092808347741,363302330097665201,258041640094494]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w3,w4,w190,w2,w157,w201],[w78,w3,w4,w2,w157,w201],[w17,w3,w4,w2,w8,w39,w265],[w19,w3,w4,w2,w8,w39,w265],[w180,w3,w4,w2,w8,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 251 [3310148818712113179,12803818656552124417,15111478562704616708,11597580172148114672,12803964380295163163,7866958765408440529,17892528980101105743,4547348213321240452,14122232149017096204,5838162556163594319,6462753478015717856,5769130798260491525,13620292996301908400,1216518309170769925,13839188293486571600,3943879490481654,369444813495557,16280513821412364111,15408468337194418399,1005236275536134149,5827377413291384636,240346613709464056,13897842501899088883,2257239442740479236,1004356790510362206,6128990096068894540,381415296140]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w3,w4,w190,w2,w39,w265],[w78,w3,w4,w2,w39,w265],[w11,w17,w3,w4,w190,w39,w201],[w11,w3,w13,w2,w8,w39,w201],[w11,w180,w3,w4,w190,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 252 [13898654443281333019,414576357099302913,3387746715010203167,16280995124320808706,12804773595670315035,17451196917990023667,5904714914439581684,5827391971847687711,13699669575552601864,1582153317656289777,14203810271956258641,17374330722018742755,5788598888244986157,360570674887332177,2480519997886012,153127965946544301,1080901293984051632,17293870037082385914,30401152921170162,13897827004248431387,12889474598148447753,4835673615969786,8722904859080190640,437657871569563648,842736142733291440,1998396469168439071,4540666364368260592,2301891308574146568,990991]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w78,w11,w180,w3,w4,w2,w201],[w3,w4,w2,w266,w39,w201],[w17,w3,w268,w2,w8,w39,w75,w201],[w53,w17,w3,w268,w2,w8,w39,w201],[w17,w3,w4,w268,w190,w39,w201],[w180,w3,w4,w268,w2,w8,w201],[w99,w3,w4,w268,w2,w8,w201],[w3,w268,w2,w8,w39,w75,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 280 [17506984153241825101,17655686199438693712,6157249744101660048,17300348664355754719,12804548501670135156,22849982084102915,16085452420041982175,5904396065126942226,13169007728467640752,11597245900794343857,2058641667896512283,1031870363658290096,5904719130261567168,1962192440853994604,15790200551623156721,9045545259640078,3182956428631475204,3099233196643058178,117285179742020594,3521533458416076976,5619094549409500670,3297516423196749,18019710873697260255,13897909458774442211,9363066108808710862,505727730306433024,3600981632532587,14849177010906600159,12555962239771623199,6914708495405415084,12458081778506527279,16427665553276403551,352421486815]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w53,w3,w268,w2,w8,w39,w201],[w17,w3,w4,w2,w8,w269,w201],[w17,w3,w4,w2,w8,w39,w270],[w16,w17,w3,w4,w190,w39,w201],[w14,w17,w180,w3,w4,w8,w201],[w17,w180,w3,w4,w190,w201],[w17,w3,w4,w190,w39,w98,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 259 [9159492588008562604,5912657171982354424,18062476027107811551,67377556922261493,13478693198420951120,12817335863469999536,613462269756600,13836654567641460976,74398312565890822,212208797350899461,1009633149580080832,2462890653596517376,2449960593646428672,194428845042903808,2306405967759278638,1654231750130451138,16097707350873398235,3311553482057429794,12785463107601292098,2315387536988152829,5921653106585948192,11458951572155932706,2512738726428410380,3312154394961764870,153846063318077314,2314885655067361792,2797298463237321184,29262367746]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w99,w17,w3,w4,w190,w39,w201],[w99,w17,w3,w4,w310,w8,w201],[w99,w17,w3,w4,w2,w108,w201],[w99,w17,w3,w4,w2,w311,w201],[w99,w14,w17,w3,w4,w8,w201],[w99,w17,w3,w4,w190,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 238 [2428036252753769538,1976284190503215839,16315699233221724972,2480689692001050627,14822952436700987931,1492017168591926714,13024360708784305329,3108292376449975492,3392812718302942647,14609992157075715505,17570630578739084570,12419799086477999408,16128992059744710866,6605766563011309823,16076384752134108599,4409291281972229776,3312163086903670647,12442446379601064626,18235092598480482671,15934544135047609600,18294235149444101311,15524146169571762173,144368832927723952,1143671171661083243,15523963849170514039,15524245325145141695,11391]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w99,w17,w3,w4,w190,w201],[w276,w3,w4,w2,w8,w39,w201],[w17,w200,w3,w4,w2,w8,w39,w201],[w17,w3,w4,w190,w39,w75,w201],[w312,w3,w4,w2,w8,w39,w201],[w17,w256,w3,w4,w2,w8,w39,w201],[w53,w17,w3,w4,w190,w39,w201],[w17,w3,w4,w217,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 281 [946285580103338754,15189272509975507679,12691179075578020278,3310764948465937190,3665650879228391491,17306215383155551733,3180026440043234093,3665697149493588703,12273435171385171755,365085120513721349,15036443892477132234,6561235526837546480,15799207067264349204,1221288235506687883,2800450477106530018,1023125372996269135,2429360092938641435,15110353121456581950,306427021470220998,14055468123560122875,17605860605620596237,17706110516351594797,3665648738204054317,12817812084831756847,16303296922333817889,2457595549917849297,7810973285877948850,17782957096604664027,6931848482861351145,15050867283010369158,2480397274561856648,2204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w17,w3,w4,w190,w237,w39,w201],[w17,w4,w190,w237,w39,w201],[w215,w17,w3,w4,w190,w39,w201],[w215,w17,w4,w190,w39,w201],[w17,w3,w4,w190,w217,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 220 [15122813504127509216,9603186350366727,121644480755609074,2450568572308827632,2317949458013090304,144680757961433120,16308710659544179202,16339325679209460417,2317949458549961223,8371613029733001534,3110628475527082687,7791984008583209516,2360152296974316415,3181567595760508734,2462105888965274411,4818733051444085314,3110628544448767690,14187099885566681644,7341477888438481586,11321476352084935906,489558510720442146,16292654092469273279,14042834013578773186,46314162]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w29,w17,w3,w4,w190,w39,w201],[w180,w3,w4,w13,w2,w8,w201],[w99,w3,w4,w13,w2,w8,w201],[w99,w19,w3,w4,w2,w108,w201],[w99,w19,w3,w4,w2,w311,w201],[w3,w252,w4,w2,w8,w39,w201],[w19,w200,w3,w4,w2,w8,w39,w201],[w253,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 291 [12838710163273359362,3179028152204767777,1955320774100003627,2171212324976382431,15273993131388513324,13334877932105739583,6655194747536716248,6698029115873680347,13545505301571865483,1034907714027803359,17605379312841806559,16560053525843631315,9364460591889297408,5971770896165641984,7743973967513384405,14362787787294164843,10749520920416518652,6610455220503335647,8484731109107689435,15267159990000773995,10520373363470719871,8607986055378593371,13166122400231052753,10439130158427225462,2268497956962465654,6754260472884072953,12989988443407634655,12802305535134769077,7061020928217303637,10516157683212033883,17706218121737392351,17921189751972518801,18016028111424674569,6606703274035725460,14492462645114650385,4581567993508338173,17448591062040163773,15277972]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w19,w256,w3,w4,w2,w8,w39,w201],[w99,w3,w4,w282,w2,w8,w201],[w99,w3,w4,w231,w2,w8,w201],[w180,w3,w4,w313,w2,w8,w201],[w314,w180,w3,w4,w2,w8,w201],[w180,w3,w315,w4,w2,w8,w201],[w6,w180,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 238 [11316239141809803611,17813410881500941581,5417391006749912838,8053894072199378763,13201736415084772544,5705235196825229264,2162659588796252275,8409547644872089463,14701718765004681495,16069251728677926775,10039931074500440288,15339172969226295472,1048212863614761732,13098915025456046394,14681652136630405304,14218741493767321800,1048228602472388037,2241373415530234287,18064179096100732934,6390760909606456208,12734777683394523056,4585009730312735674,10055224650865112519,7124619823531555821,2245313461996970481,18283979926497354230,3310408317781616173,112347576459078]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w3,w4,w190,w316,w39,w201],[w3,w4,w273,w2,w39,w201],[w99,w3,w4,w274,w2,w201],[w99,w3,w4,w275,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 263 [288300753519620123,3323703815814455330,10386077763428868608,144680208929007904,1962227050305561131,6590914897899584379,1103653291500141346,2483489804553139925,8729895497414900603,3246290178372217127,4261103604121785615,8874257806591899426,8193087532455539234,12880777425578305339,2512765012157903793,2505425608046180219,3178199022866407911,8247830298125345138,1967266498391536247,2826979026997924382,4268035021130775867,8629510353984868891,4261483934182003291,2581041646371545627,8231785331094724971,122745435]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w99,w317,w3,w4,w2,w311,w201],[w99,w281,w3,w4,w2,w201],[w99,w3,w315,w4,w2,w8,w201],[w99,w6,w3,w4,w2,w8,w201],[w99,w3,w170,w4,w2,w8,w201],[w99,w285,w3,w4,w2,w8,w201],[w99,w3,w4,w2,w237,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 256 [16623579588400473707,7718731163305449328,4421987233815281003,6777338989120644791,2823160094243807455,16247213355548417559,1290768732823975713,2877829812652044926,2877800333461927408,5405640066324541920,12325437847795431168,2952701165653983436,16480958008251219949,16126394892835244800,10876615091072923746,16115618865720798795,2020215361682274,30122976587067615,76566367763649520,12321862645174765232,8587679428054226859,104907389521015991,14799637367760929131,18330458823918033148,517175132590414605,12686467385244256078,5425441935186396342,8844166628939361024]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w99,w215,w3,w4,w2,w8,w201],[w99,w3,w4,w2,w217,w8,w201],[w99,w3,w4,w273,w2,w201],[w99,w3,w4,w190,w2,w237,w201],[w99,w215,w3,w4,w190,w2,w201],[w99,w3,w4,w190,w2,w217,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 279 [3310558536195088801,5434520162644094727,1670268958600030976,1006273554934821599,9129041872767018987,8337202202436228619,501873379526172475,1963138295285192432,8408584903117894583,1274882956970876791,16126272016970927179,13220068332725303264,15111496178022708145,8625185835449561526,17786322102869221211,12741162396665843536,12742602765402093425,15047950416095663990,177064645401958098,5993712624013944621,506486930100302304,337852894994199263,10893627220730703947,17416025783807977328,1004304636248565549,17569187883778487019,17437977186905601837,8277378015775843117,17811164223785367421,12804773566072294690,16129411129852949427,2814435165054400818,16076574629606646299,1742320532972531842,67100047761213]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w99,w318,w3,w4,w2,w201],[w3,w4,w319,w313,w2,w8,w201],[w3,w288,w170,w4,w8,w39,w201],[w287,w3,w170,w4,w2,w8,w201],[w203,w200,w3,w4,w2,w8,w39,w201],[w254,w200,w3,w4,w2,w8,w39,w201],[w200,w3,w4,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 235 [4408486984265329425,16247214937013161579,8494138110731165297,1004308558148770590,18094901457119630094,16771405393511328240,305688471989583872,9225729431667780352,17352377608312982543,13222428503090149421,17293959181812564106,3446973255437069,8070749629475685087,5171252439036922288,13094463166550764379,4936753725753392573,8133320448328728241,12893451755301108720,9430532547192814339,13030284479122063908,13046735687682798526,7130240270112352763,4317803447650743855,12949589803305745387,16939149457898927038,1106544015613169467,963509]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w78,w200,w3,w4,w2,w39,w201],[w172,w3,w4,w190,w2,w39,w201],[w78,w172,w3,w4,w2,w39,w201],[w3,w4,w190,w83,w39,w201],[w3,w320,w4,w190,w2,w39,w201],[w78,w3,w320,w4,w2,w39,w201],[w321,w256,w3,w4,w2,w8,w39,w201],[w289,w256,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 270 [13380545368973863273,5840619046668541209,6130508228447904834,1706655324614958860,1242730984792725679,13380497896308579227,9507115215859302169,5696686292885049264,364716035519055096,17301473006425714875,17330965236007624528,11212567658199869776,865888019620611328,17337523692774641936,1989194312201539649,4264387360279182139,3111070499110826690,2500591335503965227,3404160223846476654,3113536650677939,3386791912894891040,845358349937246968,822198650201133296,58476426920835504,13835269986219723805,11170087726435208223,13353080664777160116,15804522873469910461,24820331289885007]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w256,w3,w4,w190,w2,w39,w201],[w78,w256,w3,w4,w2,w39,w201],[w3,w4,w277,w2,w39,w201],[w240,w3,w4,w2,w237,w8,w39,w201],[w240,w3,w4,w2,w8,w39,w201],[w243,w3,w4,w2,w237,w8,w201],[w215,w3,w4,w227,w2,w8,w39,w201],[w3,w4,w227,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 290 [16212412203669383963,4826593228566031339,1097718276342812452,17418715061173337790,1122802801078647560,4287694842881630462,17425464052523339579,17768553273993203536,13182253098472443706,4920551069970452944,1283737832487486175,17672680988764736541,12813042004680069558,944413671916542745,16919746920435232045,17658452664002261536,1994234964932783440,7862054534447332130,15166851586690043794,17501671142179533520,12860915857410936748,14847801433953075287,652740597293905935,1274441315286011056,993187614140792266,9294550982787294448,1065977176735572703,13610123819002528479,32897881186807820,5621968980822323201,12730279425091268779,7769208538542185594,13536642296779071408,13375607052378566832,9430458652408025519,15577374688814349772,12509407]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w224,w215,w3,w4,w2,w8,w39,w201],[w215,w3,w4,w2,w237,w39,w201],[w225,w3,w4,w190,w2,w237,w39,w201],[w240,w3,w4,w190,w2,w237,w39,w201],[w240,w3,w4,w190,w2,w39,w201],[w3,w4,w190,w2,w237,w39,w201,w192],[w3,w4,w2,w237,w39,w201,w182],[w3,w4,w190,w291,w237,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 216 [3220579332473616069,9430293803547279600,16090811777221668350,1814370110927798418,213971500396310528,6200879115036207916,6065770061557199295,1138083792499695360,12686270774782799352,12807870396216687807,13227880698376601265,12917131911771238411,3313730917635162364,11037751005311343753,16114146349873613771,18127796985044056210,11600308229816188429,8872698345328029168,3182700431175807711,18131387589540896555,3110617087850241952,17488087756183645231,13236777679991265581,13486914257524698615,733509218948033467,13799837587142814651,2440986311838383026,144758599678608352,2450525545871584271,12107616325857792]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w187,w3,w4,w190,w237,w39,w201],[w243,w3,w4,w190,w2,w237,w201],[w243,w3,w4,w190,w2,w201],[w3,w4,w190,w2,w39,w201,w179],[w238,w3,w4,w190,w2,w237,w39,w201],[w238,w3,w4,w190,w2,w39,w201],[w215,w3,w4,w227,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 250 [16085219561781734898,17429521193003648352,18018846008498226989,10583215838362315053,16086345027846611489,3310902993897858210,176432084232973146,12817354687990735083,10583185377486303233,16070846787671228542,339747593485730978,2821289052888321312,4251876068280156672,13866587937929457696,3179543705363484418,8237355441482111803,17294307317649666087,3145216725753756205,5262836792950906894,12689994823376781385,3151115629221774003,18433000149068452575,13524322531647086363,12876274651072441841,3151160305471634363,12804224888461915170,18432999255715262478,3155103522923667227,3101341813801336606,13830006837547572254,441927408087739891]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w3,w4,w227,w190,w2,w39,w201],[w224,w215,w3,w4,w190,w2,w39,w201],[w215,w3,w4,w190,w2,w39,w201,w236],[w3,w4,w190,w2,w39,w201,w236],[w286,w215,w3,w4,w190,w2,w39,w201],[w286,w3,w4,w190,w2,w39,w201],[w215,w3,w4,w190,w2,w39,w201,w233],[w225,w215,w3,w4,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 174 [17817048334304100124,834288233715010363,2502363119162030878,13740676796188474356,17346666896984518139,11736165059127336763,17422526040902123967,16730303355880673037,13477916830385364779,7073798157149331243,16120087252251345631,2572363716031806048,17416181389345946555,17429693287729187373,8876015127290932013,2932651696766790587,2011784537985663531,17495271459745635307,18226841210736253741,17416196850472497887,3151162880494119725,13743091346736191787,9430303471753408945,14352393394384450239,3110865655478137567,13486923151089786624,16086121375271468027,12889068741709395296,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w215,w3,w4,w2,w217,w39,w201],[w215,w3,w4,w190,w2,w39,w201,w192],[w215,w3,w4,w2,w39,w201,w182],[w187,w215,w3,w4,w190,w39,w201],[w3,w4,w190,w2,w217,w39,w201,w233],[w225,w3,w4,w190,w2,w217,w39,w201],[w3,w4,w2,w217,w39,w201,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 250 [1004779675754371874,2466684088458838559,206915766857282271,7793677264599920123,8871578287365385216,16139544233360698235,18018708654988050626,14041990133540964909,11736276115759750944,3403915075882331646,18136694418165215116,12876555163970247469,12838561574820711355,12889068930466296450,877623320931992270,3108260956596253227,16078458829074313906,16301955270023443184,207159183258100322,16121530012835750138,13486921385862410930,17811158329585431227,3310984850835354335,7791838881161292572,7795156747364385503,16085494212002344034,17781949325478643906,12406839415349943341,3152570255687795423,17848267812426609096,3310914022201296941,14029489883529208523,3183801676897366726,12883723154394655791,13527453355323042594,13527453988368903211,135718749195672363]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w187,w3,w4,w190,w217,w39,w201],[w3,w4,w190,w2,w39,w201,w221],[w3,w322,w4,w190,w2,w39,w201],[w278,w3,w4,w190,w2,w39,w201],[w3,w4,w190,w2,w279,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 390) (nx := stop_x_6) (decHints stop_P 243 [3311587636344008178,14771350342929871568,1742315700753138399,14042963549919560415,2495260460801806834,1007596728316981938,13525069163329956838,12736988075694879179,2895239450843876850,10660297592413544235,14029210853058867888,5696473960114472642,17018524522989424171,7794354276694444361,153931675133390848,297237622914343152,16950153721124945988,5904234555032858811,16208731152747458571,13262859293729537970,18140133924900290238,18211626370095980369,13597409303082026029,4259088018548530972,15289142562392251195,12803965596825873839,2798159583893500849,8897742587371355003,2412564707598605090,8897746237221483131,15776913227732071346,13173511418849209775,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ stop_d_7_16) ++ (stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19))))) ++ ((((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ (stop_d_7_23 ++ stop_d_7_24))) ++ ((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)))) ++ (((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34))) ++ ((stop_d_7_35 ++ stop_d_7_36) ++ (stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 stop_l_7_16) (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_20 stop_l_7_21) (LevelN_append stop_l_7_22 (LevelN_append stop_l_7_23 stop_l_7_24))) (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34))) (LevelN_append (LevelN_append stop_l_7_35 stop_l_7_36) (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 291 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w299,w3,w4,w2,w8,w39,w201],[w0,w3,w1,w2,w8,w39,w201],[w0,w17,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 281 [1273864806527253723,13392405406547629293,15869738536630885533,14263146153167943199,16059512786366176707,2044407515570096858,14263145619231327025,2022610656957485331,3089138035901842145,15771283595637665261,12953215769186864634,14106946248852311549,2243341542376018707,1373910244271521810,2026058051602333971,3532615623105341424,7489517164390530096,17356595612900351792,17331524550072859319,1004368691946942311,9168317226502065791,7491721346200571382,4923642557039194428,12514659749884378284,17788052400651289668,17356715673851222816,9199734658260073161,17783265501025471168,16095496863742496656,15036582396026550768,15764410261697388250,9181904697216072394,16076296481497]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w19,w0,w3,w4,w2,w8,w39,w201],[w0,w180,w3,w4,w2,w8,w201],[w0,w3,w4,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 270 [6185084881135754684,14487957915913797855,18354913820622053046,6726619585670149411,7907677376030245052,17356779646958809615,11244908128397604315,13766929959302835693,12587820378267495773,17526579439534862911,17549217949591746002,3408539874277418437,1277706537642210662,12844088781940457137,10446398313258204894,3553117915056092719,10371206543328884319,10328495095121142523,10446397661410316771,9179168599472166447,18362844503100854522,17739460099590917688,4259052795370999608,7798856988609327663,13741235967152171730,11672976963180671422,4289102207626387387,12496393974446758670,12105318297623255423,13957194143009282843,16059513937190826438,3404336483613654714,11672962661157540601,18364025527652444990,11672971930455838369]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w78,w0,w3,w4,w2,w39,w201],[w35,w3,w4,w1,w2,w8,w39,w201],[w35,w3,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 261 [17946586787226949903,6417375548707245970,10444288414794840367,1080896866651009343,15082859720829407993,1437018888576517454,17660021642472060172,16058377567456391489,5854416854962141918,1580012503267541471,5859185173925721365,135087447051522367,2445755113287274720,2288032955865337600,3545405205253443521,6845528019546782992,4552633787593350973,14656109317224115007,3532213945157516669,71846435998342449,1089363063497816959,1584090724549086672,15663303807445639101,2165065735162688507,3524340894857628799,7052406164934037391,11470874930627829506,11461449584445795072,675262450931652593,6887675152145885955,17361164452169342769,246410731285]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w17,w3,w4,w1,w2,w8,w39,w201],[w19,w3,w4,w1,w2,w8,w39,w201],[w22,w3,w4,w1,w2,w8,w39,w201],[w306,w3,w4,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 281 [12686375168035979520,2157290196767382784,14695258537205694512,307371388035490271,15128170594639986928,16070830336855988992,16068850823038239489,61911984139985665,289511308276072497,18428733042466004224,13582299918114664625,342537460676291568,873453068127068228,16189045037200176560,12757533472555330225,788130717534461424,13115009042899663872,14285256149136688064,9209115703332674822,13420558268894330332,12736092571169298703,16086289614919638512,12672297284723930625,17420451175209115120,10808798058137059433,18428733042686353552,11335004734848938161,10879339905342819584,202855500494145936,15986947081806458941,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w180,w3,w4,w1,w2,w8,w201],[w99,w3,w4,w1,w2,w8,w201],[w14,w3,w4,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 283 [2251741675699290931,15699490160057785915,1509705317045223609,229737358137714163,17315197676606720798,827237381160382326,2157378396928843165,435641833700765831,5472079758840667469,935008178150289422,13807204131053439168,1376728417634611380,1729909709461467441,1374463413314327296,11465602869847716627,10318602925135585029,221541780591673375,10012978635898294143,921750313157749511,18212715351521165791,770316692667535225,2158173834499916255,3388430000320351888,18140511598542200587,5247974534849805345,18163575898981075729,1233246409200561212,132288581077621951,15277327980483785473,1737816455374230600,14105853686840750607,262512307326670]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w155,w3,w4,w1,w2,w8,w39,w201],[w3,w1,w2,w8,w39,w75,w201],[w53,w3,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 292 [16081493008623602443,13333294548380144769,1228057734320854543,2034514240927961596,14785526280678884593,11813136134724981839,13375085542089834342,4466213015376605375,859322063041457388,6887725601320066525,12997183949909239290,4156611088134307776,10324767262051996623,18041321114723881460,2304729504387369804,1273025504869552555,12762953167623139267,13887306048775096816,18041157597822824959,18429045296391151377,2253472242807804337,1467972202204710385,1233734647111875635,16083385555734303007,12768390021354822785,16073650265719517488,799140412010265185,3538457099608978031,9796964424994274556,2806427614734841983,14626619680402439179,8068231652079431363,14970281548982462194,18163576107040540659,2288900362863800124,508]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w3,w4,w33,w1,w2,w8,w39,w201],[w3,w4,w33,w2,w8,w39,w201],[w255,w3,w4,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 241 [751856977497164480,26167835033083376,4323754437194592260,1080873600029826544,10511161768258085884,17294649578443423745,30667105321934877,46989467908578800,1081018941981101316,9736204459510375420,16149327734243850944,638329945328732368,18283974842006425741,3435162374850633635,494144443927165632,11537572480581410233,13879209907270507739,10160838773988665565,705051731914444941,14824231336025109087,12404599741178946553,13783812785866195551,3530834244630757389,6702412511316016128,1045362110070322656,986468607431065840,17712664558045826544,16911545100976290077,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w3,w4,w300,w1,w2,w8,w39,w201],[w323,w3,w4,w1,w2,w8,w39,w201],[w3,w4,w185,w1,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 227 [11316937569005956124,15983709318864619200,1012145697056403641,18158525723478433181,17564241483400018961,12726571788570420899,13371714007178349423,15927857947976118992,14915935011446059183,996105376793304065,4326464670589256464,3314843599117354688,3372261651252987,13452780587155729675,18329429890400378320,3674993418808602811,770269472991785440,6916598787955433468,12790749608804287742,4090267027341513456,13817254535892106270,1809867113598418880,822221324808112112,632967610028453899,13312844036918907359,17333238751311215344,12684984283943659805,3034846369633211120,303]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w184,w3,w4,w1,w2,w8,w201],[w184,w3,w4,w2,w8,w201],[w3,w4,w1,w190,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 272 [3680304225628389425,3680391909500627743,1225261257346593073,770222121650352608,6985417278048383147,9435086427901735217,15677557489139745520,17337639400269811458,18000776714412309021,12323996886098799133,12735328319932341744,16125734382343250170,17501448931645652385,12768497923660296578,9438245054812625689,6986788558516123695,3567679504941620013,16081680350632304881,3457108606617452193,1124663018479876536,1870895767334606790,50066265037225836,8786717336246214271,15983469352264507341,1953982453927502013,8047997533889409503,10179416405805601247,8048101711145270027,12885002832801688331,709840021348219838,14776258648007057344,1139675540351720707,18292794703510057725,56784]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w3,w4,w1,w190,w2,w39,w201],[w78,w3,w4,w1,w2,w39,w201],[w35,w3,w4,w128,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 284 [4255197650979675963,21143540071080688,12753054153166554799,13254323436067490035,10163281975735481119,16085602173860154624,17303025400077811585,2340497376732470045,308725549867625712,12948043536807178994,16937653228733603315,15977365121186643215,17081927920977653518,1067617891866446035,15969162848431427824,15985207539563876765,18291897419440181501,17390352254856139037,18429257513812860727,1233406013649915916,14470066951093696496,13924039103304277791,904378833950736899,18022826790597234700,1013624308870922432,1287752141904822768,2260064978989744353,287047114211252466,14689576277684043100,11885596816346305871,2007429091080598047,2160541112542739548,16121871755485355931,15905548239674602257,5692815809246443479,16126529261037135098,65952816582425777]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w3,w4,w128,w2,w8,w39,w201],[w35,w3,w4,w161,w2,w8,w39,w201],[w35,w17,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 265 [14149216796205223773,13599846527588385003,15789045591702232011,16883806980917910877,14473923087835089857,15837756894468621771,6725270442326608859,13528883360074947151,6750252402139061100,5736702861292543409,13572771539841568186,5745569458227364540,14683366236168635845,13600233972829637067,17714152514116172237,15551125361343094100,15552895155750488983,2449871133466220507,17781250226182472159,15905830803460701473,13608947668548026620,14653689314978500092,1004319334419250621,1007888072656800571,1061932295181421371,48884402150988868,11294054926306819260,2375004154875461046,6655318550126524175,7274176227637862145,2094488061524954044,48414751471693839,16131038786046704812,6626412760387011521,16554966956055179196,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w35,w19,w3,w4,w2,w8,w39,w201],[w35,w22,w3,w4,w2,w8,w39,w201],[w35,w306,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 210 [5458374661989129007,6582891524954745796,13047455134957351439,14289664674383644106,3559235535809010875,1287749050570728689,7274949496470988021,10096498351682665564,16072991176712851935,9050490805953815825,15981015784820289945,13599069659793680075,1287816166916356975,14749708231469243894,6655417764078756337,17298076653105040331,2073897458186543389,2159493387982327148,15902709539293351324,13970108652084657340,14627853178334319354,940684955229080320,4427352855675878907,6655417673634119037,15902546507670080459,1138127704236688625,17860387565203359424,14635697262639046528,13608994852843801549,12]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w35,w180,w3,w4,w2,w8,w201],[w99,w35,w3,w4,w2,w8,w201],[w35,w14,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 289 [3720486971622357533,17816154357787718207,17992407775967927299,5583704314021403421,13487949912673839119,5706571240659079987,2124886506263134672,17527217129935460367,14253276231888703350,9293133679075007989,9295094676529999151,17569383475571555709,17858985424982978514,6633471254314573017,9066581746697885711,3539036781008757521,3545264275098374929,10877311247877083923,17633878750132703711,7725071488737468345,5750136815788405583,2074839692031800571,9364041214076096305,3817295325045848095,2238829217470870351,3581754866920264472,17532290142587067891,13040207583168634141,1059739336003034894,17601690501760406351,14684229985427623268,13115603355070055499,17022516911315840445,18099882197589507308,1568873484178038628,17424728072948014257,17383154659311283200,6635422101517650973,1025438893036]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w35,w155,w3,w4,w2,w8,w39,w201],[w35,w3,w4,w190,w2,w8,w39,w201],[w35,w3,w4,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 276 [13599067510716955581,13598175687458361711,12763121061560163551,3169614756412572639,15140857841624273375,1283838935810488279,5697070897135940049,1716214573533172164,14694343768939490429,15932039138883915213,15123029605809060797,5460328448100449237,11082683365650643908,18140130760231156683,7790130003214278449,12667355944558125003,16105150155566398415,12955483524229242817,15212933027850935484,68065343918426071,15913422829202305823,14835124487866141911,13606253865383890891,13623344872997122995,17960264183233765164,5027244427073797405,13695198234566259388,12951141841993675262,14644461288390899699,13816141907417158111,13591829572487595456,14636190806259135411,14698937691522850588,17560588346841652412,1081141935946801120,16209549209894695870,16365900940673268828,225145841208325568]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w78,w35,w3,w4,w2,w39,w201],[w3,w307,w4,w2,w8,w39,w201],[w3,w307,w4,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 301 [14807109731720419709,2291713287774129533,14992202748916732371,4175820990763172087,13566465282242952669,1207492130158457311,16145195688446926110,2004447027128254962,17374217887528279228,13933031001201384733,17366144110654722523,6629564531738676992,288543813566259215,702564847065501455,15781118934281817871,17006647934581858096,2022398828400083216,1198908136824047714,706430452104994833,13924865138289021404,3390995100004850705,14047007677689749276,1170671955635740153,1148682046490603537,14822405276861991375,4583559496366735817,14538113497386959091,14106172419318165961,2157718173067235022,1238988946413493326,2023188023772890051,3535822417168306625,3547777591256325180,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w3,w158,w4,w2,w39,w201],[w3,w4,w2,w8,w157,w201],[w3,w4,w2,w8,w39,w265],[w11,w17,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 275 [8866328072965679238,7499565191944778513,17043322009224112225,4329017940627242118,1425086402642972939,17892640919446032651,15870619059648323460,1853169440802282034,14042554712458467407,4594789693843675923,9579461763747683836,17371186066547560347,13382379049855196099,2157543024904739609,16275828793367650222,16275782344809705931,16074418882458366236,1373910282120926656,18294148473715671315,17371259996729200628,13902266531908967437,14902216815218332099,39688053652180673,15780784619265198800,495923015931265180,16275730808375812336,6615875843861311498,5769239700878420992,16916893129649750768,16154130456615283712,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w11,w19,w3,w4,w2,w8,w39,w201],[w11,w180,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 201 [2480516574216453,15780825231402467501,567980609969193116,13699381275555471600,2158860638467631872,486655872363462671,12348519294268604688,26279693800964176,135086058503203504,12899244189156504328,2157472570218862776,17642092109461677374,2159690819978355587,17532814322327434702,16068972058948660237,6359068376697208512,248809792814403468,1048218376042200862,2186567297136808021,17428916196075239487,17928600683948016898,363651]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w11,w3,w4,w190,w2,w39,w201],[w78,w11,w3,w4,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 233 [13982022331855336368,13169563520493274038,4252528685745309731,17560574804604362226,12753828770565099037,16005214935414143920,12698774067412345584,17294315615167968179,17428714018809380381,12691970732733438721,2013372923586393793,17429545301879503643,3403343748000005987,3387321554046088162,1735602545875681506,1249255219950344473,4346502655665726453,5842819153778388796,5972299913769533697,869499971910570252,6836991158472799500,13623671808585757009,360587239718198785,2184550458374247740,365166564418584833]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w17,w3,w4,w268,w2,w8,w39,w201],[w3,w4,w268,w2,w8,w39,w201],[w16,w17,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 270 [1108578468020224,12397916135316258832,14186409469849373120,16091112952133582859,19210724871435761,17319439055660805135,500426894736814192,17296068654187453440,73198682023010081,17428899705496055582,7998444653674212359,39843019964301069,16424820996917988749,4588919508280926124,7999231591506705102,435433887309532429,120489630605810121,15978787794237260538,15027677223426263256,14613687167802510600,17343317058186634234,48664362335837398,19210713604031629,6557388394641162396,17297515970126672351,508749459227795202,13865458025667499264,14402610290842709001,16099242970052336650,52349678652913]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w17,w3,w4,w2,w8,w39,w324,w201],[w17,w180,w3,w4,w2,w8,w201],[w17,w3,w4,w2,w8,w39,w98,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 210 [43910989731332352,17337627112639373147,48602813072465968,3526389164203364524,1082204280489619462,4447507743364026119,9159741364893170315,7389199693391085531,8001697752417154256,14780763380988181950,15128171492860174580,2377257191161249055,7421491423451488502,15782502003352067312,2158043017950324464,13308680536206456559,16642745384088598520,61896968011363979,720909095355329537,4468431789598113953,939774624844144731,7137928349631906527,17636179913902906112,3207280]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w99,w17,w3,w4,w2,w8,w39,w201],[w99,w17,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 218 [13442018127806862529,4955308440605276341,13388557063153277764,17704511537861387701,14213108407133227888,13911807067723361140,14713527231803162900,2259630489315527500,6583086155305431053,5497805541328366879,17823966459790576715,15129206464883920849,18073495836666448987,14611289924444168145,15501440446704698548,6575305996370980351,120487006138905359,17298468134576517599,15494282496819285075,16221402762106047695,5497491901341420736,3526596716145937995,14174170207850929648,16117392199541337588,206967998005300753,5497571660702690806,8412180804730112844,1143371006989164541]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w14,w17,w3,w4,w8,w39,w201],[w17,w3,w4,w2,w8,w39,w75,w201],[w53,w17,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 279 [2142604956962905051,11295306811753405659,14823754019473999004,13768031400631926202,13387444514823195085,12455705040400272077,15848481522428506075,12415331244138339484,12461211616753335736,2157275997156859820,10213521852954959857,13848476593884414319,9929796006536807162,13938548586481390047,18069833545283473658,18361420947793944349,12474701887920081680,1227729792096361242,1124633466842911067,1223511670985011443,206985065363726094,16554422629162834697,16072549662419788016,1099176559678269954,18281900229879869681,18239397463363620656,6563351528681200496,13388557039151623664,4679819849532043269,6587011500240815119,17370202920407768283,4680382890577694576,14612757883928911349,2805940548614877530,3527179812678447727,1004553472875830773,6583044675332808701,3310377363114933535,3994474460017360]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w17,w3,w4,w190,w8,w39,w201],[w17,w3,w4,w190,w39,w201],[w3,w4,w13,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 290 [11081219916916245572,7607294025877973385,14116268564831854008,9814461133425207286,8644775795078228072,17834078799840466815,9693591390952758896,9154988377280121288,17899671498832900343,7100038609895982704,2193519892872886315,3310672559453709380,8138691664314274450,18311056364882460459,1237909436453891570,207164611963785951,1093010227853274608,1359859685895401719,3111146077071208996,8138764161073084175,17713416482570596594,6705611311969845065,4592629008280864193,13387456474285196739,3311788212122276860,17932224441110839137,14680815990199860416,15410543643665996956,5718943689772749813,13566465355106010364,4570231804120189884,14722176193358028205,13572930896321758461,6682317911190428860,18209703341717437628,11296431651071773651,402988064063]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w3,w4,w2,w8,w107,w201],[w19,w180,w3,w4,w2,w8,w201],[w19,w3,w4,w2,w8,w39,w98,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 223 [14539673808258470705,8970215311241094009,3321144230129480091,5425795537360952083,14178673807542274892,8631086231948850359,17639296929485265788,3313346610868210881,13501663295005126737,18136108180401141256,2286621327056138165,18167452667218805244,18281833322960920352,10352404435667318304,16770102688179412747,2200864596800942178,12337315890171067830,7165186774903258763,17293840560721605487,12252781662649233426,698245978663158788,2163363919435946798,15780730399530961935,48143992454163371]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w99,w19,w3,w4,w2,w8,w39,w201],[w99,w19,w3,w4,w2,w8,w201],[w19,w3,w4,w2,w8,w39,w75,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 272 [6583518884379986779,13388557061810572381,12347623287772702133,5500004912858221387,1225283434129569463,18214034164213787679,13976283861207501651,2504553028688763648,6591333942174698316,2259588281494651383,17922269476159747516,14255500125043171265,13191852538200372404,12347623287907606389,17321176173191892555,4571237545174974291,2160246506100819637,2157327355139584034,8409558492733440140,5425513784895279056,15141629349874095948,14174170276367223477,15513530853463737524,1129033643682045439,18361420965664067825,1565576215545187088,1566143654113582865,10461287709348401409,17716808659011968923,16094670933650828557,1084905448762182162,12745485060708365746,17370173821563128261,10519764808272453521,13455664263909669151,6001141]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w53,w19,w3,w4,w2,w8,w39,w201],[w3,w4,w282,w2,w8,w39,w201],[w99,w22,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 276 [6562553884986159365,3310152031381336411,7210056574173141953,1106625860386741083,4680383141394904497,810929205491914197,2238594378575049327,1665757444495596204,13555569075741056861,17448591060023505125,17423813184936550208,7825529772445625377,16695044606729414273,7053518683252010480,821517281397205094,9807832957833649787,7393179533358679622,15883246669963704843,7908815480060763932,9693582631607327192,11342833108022074872,7744796607297455837,15334951046009824945,15505448345602675408,16100774278987829971,8410273805514538258,8368215309645739703,17996911163328154743,2440737091059050246,8279500571690540532,13216724631523811133,2191973332471935462,1719]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w3,w4,w231,w2,w8,w39,w201],[w3,w4,w2,w8,w325,w201],[w99,w306,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 277 [1639810322415950956,7522851741146863997,16072919409132820440,9684461386745298450,8866292980569768422,14322891432059997051,10941047262572741057,799302603416955261,2048102219111057098,6968983412263017500,9045028097778804840,827966123636742102,13152314193425927035,8952429973953275574,3320866726867975548,6994290793704209683,7740299653530814013,8186158560613676726,3246335616233590061,15264720500971482381,3312134104497246418,8091566311342567649,8098068030082692971,12889508970301422791,31713230286401654,15019331163088086711,16102346718102714035,7383559112225]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w180,w3,w18,w4,w2,w8,w201],[w14,w180,w3,w4,w2,w8,w201],[w180,w3,w4,w190,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 225 [6494462387519377681,16767836063923041107,6134176219116067681,6003336645516123955,10112511748593988915,6112340767784088972,13525775932827461197,14404959006948144104,11677649968579762360,13411983847370192415,6907134442114843645,10030053696917692923,13514289066409843558,4303400824448022047,3607320614045545667,1108465893201460335,17075309170507368178,13670147305290725555,12937588668256717933,10055474479856575208,10332823092588810110,12753829978994440389,16946688123910142735,18428632857706621106,17920521636041318345,13236676043815517981,886449496045554471,40635]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w78,w180,w3,w4,w2,w201],[w3,w4,w190,w2,w39,w98,w201],[w78,w3,w4,w2,w39,w98,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 214 [3408465960662539788,18293846814618608855,16767730306390216648,13251612236790526705,12930289762319105,13479251355162925824,8872289112312442547,13479186817697718907,17560013991579988414,16943363186150743731,18104232696972029986,1058925059775918771,4269447906839098290,5526181398445289508,4590292525405391931,17294591131677297595,2165303384349991242,11180671725716115601,16195258772661272987,1288241699450718642,288795390992515329,1207176472787166209,698357292623334604,1055]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w3,w4,w316,w2,w8,w39,w201],[w3,w4,w310,w2,w8,w39,w201],[w3,w4,w2,w311,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 316 [6557417256878342913,15129192977913351936,6557540657352694544,1374542391265155856,445030671504826669,12970667112214336953,2512375807483776457,6569910021321318189,15022982903563817232,13241383133006450962,5450957756898679225,14174158181999879364,1279573939166344388,6562197091024329548,5482205319043682651,11174296065699574065,8760164923790749969,5425449194561291462,14828585287210092980,1492016133464410916,8956617645219334929,13242690511272220491,7522842283907684793,14533312885184751723,3537041049075169223,13152314564935777041,1735688817347354896,12797993768020503403,25]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w99,w3,w4,w190,w2,w39,w201],[w99,w78,w3,w4,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 215 [1962192003332303851,16103530292634655547,5414033167511696418,1996207044593599668,13526231291040591291,16078549388442710961,13479250752894710018,16983354242705109246,2861952270578499437,4301213689926956210,1962192509651368719,13197713490233963117,13238245634667098366,12847621074270336206,1130683558541599940,1806993551574086587,13249887025971992673,2291219576539859780,16243119028094299332,869406994162543393,14000366475496311820,13020221859462648544,14703140149555760148,13889313509353589790,918981493997487084]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w99,w3,w4,w310,w2,w8,w201],[w99,w3,w4,w2,w108,w201],[w99,w3,w4,w2,w311,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 272 [5410425351838849883,6569930182084989198,6562643624229690225,206899830226990266,13258031556007867570,12760304891469481929,1662695507854299445,5921661057173134099,11202540706945788763,5497994213285845964,5497852036165422155,3718702771219155836,1635769128615862605,6570802370300858779,14394579622850387803,3560964880659583959,4404075555037033425,7745098905105103963,8174335488335153931,12784330789564255851,1039103252382170393,14394585428377265850,1689152711680267223,8345505970341197489,3344897666796964727,8631091996875277031,7740404520788413559]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w99,w3,w4,w2,w311,w201],[w99,w14,w3,w4,w2,w8,w201],[w99,w155,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 260 [13092369918480944763,3310483386540953830,2512845280552908608,3544739294339701623,17831196642858054001,8968653110712435245,2175541196602460028,8156886185175867787,1287889984297308947,9303862060403273208,18264085578078888671,1287973407453609323,2159495675056889336,13043232988650916993,2159473811375047860,1374918461201915586,13025752302936593175,5458958635436913860,18285210387028508631,1499892977836939025,15093446276095088430,17831917160091827474,5437172372113965613,8633996385746751863,16624874327953841351,1431337501760287697,1375481447320721175,2440702997609016125,28842027901]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w99,w3,w4,w190,w2,w8,w201],[w99,w3,w4,w190,w2,w201],[w99,w78,w3,w4,w2,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 212 [1673946233775655691,13025734710795530967,12957087935234993014,16102466260115094003,3311490970589035810,16624874524903164768,17804767013902433650,5497570561923478061,15254887370963990379,17855770750339167923,12891189671748925251,5423447502235157684,18090796337370412907,229106161804884912,5497570561304164155,17334138653809852219,8228884742627867625,17637438321133281100,13026445538192989763,12988165013397357748,4897457836104926902,5423447502235157567,16196833982337119921,7718831439412407824,14721259389654053150,5425731244173750590,14178656199688080459,2028]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w3,w4,w313,w2,w8,w39,w201],[w314,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 223 [14988134595592990737,3535064982311666120,17528252759255221184,3319646726768296192,14470136248729321788,11903822188276125793,17009466640050622730,10199818458590407851,1065339700744620240,14898416408286400796,1134024422371562435,14682962139976287248,1888920955101408443,15869593189602861854,14251020671862424337,2512793885748280267,6634874063489806608,14042728390234718652,6682423053600439315,17058716592908276156,14753451271940852572,320062414]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w3,w315,w4,w2,w8,w39,w201],[w6,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 239 [66198322876053712,13902824186970059760,2512756737808671199,12324857472135364353,4539915332298564080,3391294146785571059,692199317217653499,3397949471998286582,18067086066409145115,18378909639371715101,2879523865243917409,12349427835379316255,1085103562728472335,17365615245515493135,17473728998198419935,16293459547846912794,12803496223466004959,15324934638137181178,15343006167980187470,3428962911607978714,10310462556927827819,7058741174269779874,12896954381684112175,16058388034523099679,16112925172746083038,9158054598868005169,12474508015701208561,3414284621853879789,7057861216869245435,16058388056270568239,15771283595787688666,1725599856832731870,1034413691877519743,6740620860362652]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w3,w4,w326,w2,w8,w39,w201],[w327,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 221 [15016722997426794513,12322904322230760969,9223654557938944272,9240282263183808977,13117188633213812800,14108092163116672944,11315414739140209677,1065242307076337885,14544495778968967638,71175594903145235,15671795013799807121,14108101006605379223,1282735472778538701,8866292980569769576,1590842480834687761,13924054830177680664,14272201256219433059,15552755876865280099,1147088132204]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w3,w170,w4,w2,w8,w39,w201],[w285,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 239 [15122854391293527648,6945675627773439491,770311446779165451,17298491368474263723,9242653348509279021,12756837367169451654,3563242272030631856,16117014302977469344,3455094893911474737,3593621863306824559,49697028068520386,3424426979888728072,7367874655454965615,17755013870193996536,9804839488261910930,11029202302535222854,16114074608968797030,13478700355591982000,16081502353389844111,7522842898314949761,17359037586216030454,7522843054811365933,13886769945625295119,1121669426586609905,10342631341764809465,3427510418901366374,34634045238343785]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w200,w3,w4,w2,w8,w39,w201],[w172,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 243 [3580003959812911841,16088463549411831281,3096553456504785202,3535794254036493049,15896332831360265905,3311011264288370481,12637938463318694800,3535646759347759858,1563201100916190001,1235110781256904467,16096702565768699571,3437141460957985330,14247628572459269814,13741345734332625127,2214002753657383673,11575113132491931315,17728912790317494289,1376419800003751437,15855677581517189379,3688480847024913579,8426426277703185120,8937868531430506719,1936793112467766443,3312467461205268543,5696265039972790467,1679562181401313543,9509292205389083889,25628460948348]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w3,w4,w190,w2,w39,w75,w201],[w78,w3,w4,w2,w39,w75,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 203 [8873131076304714523,12830211054401167995,3665714503197044990,14064165164453966266,17370139802101474607,12950962658395206160,16937045280456635118,2861952001937386255,5976930868485666738,3364487035610903855,1090505596268835762,3397173527219081025,3452919110492443381,5979567428662416117,2441365455818111790,1216184156880566159,13380928533532578073,1220773608697753881,16263393192677859522,16195473256580591090,16195245092706847761,13380828985234099217,1207176957630585641,2241016977272409612,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w3,w4,w83,w2,w8,w39,w201],[w3,w320,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 218 [18162786793208615729,6570149165812952592,14396237475831292383,17412521558344473015,1355919049591164688,13356377769980400430,4687998808648723861,1142959362564414619,2382141411863506209,1223203452294848783,15824291267499228174,1160153660911267196,85287681911697438,12324575451212881916,702737467821591056,10461739204551312388,221539544189631584,2143850498590886330,18163575896625058560,3390984977987081153,13878687843829951985,13920516480161284327,558688435159223]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w256,w3,w4,w2,w8,w39,w201],[w3,w4,w84,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 237 [68642141347369233,17623985850253552177,12639369517511603348,11551483902003752851,16703228394175926554,17379736892397701553,18163826078069538861,356303405464137600,11203966978642489617,2125964259575829745,1712425146439029041,12626671973829769651,12813042039881215475,2094487853504173305,2133435741844516763,3340435463603294673,12885330764580846607,6582874826555448765,11620430125295500443,13925395116284003343,1842217513229823249,10788480853065969980,17429286865774154331,14535298415325721664,17586314717837803773,13899251509456134464,15550289266043181495,1765663160258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w3,w4,w2,w164,w39,w201],[w53,w3,w4,w190,w2,w39,w201],[w53,w78,w3,w4,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 277 [8866295218398827313,1592506011962356497,1842217512525502488,6994290909700010300,14438735115138401947,12948325683376535655,4818635251367751155,3312313652503178931,4679847113754639188,17667405494360490228,17560022799201844130,2861952055146969117,1147046693985857010,16695440454022574315,1147269070203187745,2587933625211073467,18027679176209778831,3364803248797184674,18355035608203852335,1249855658110479266,16073716793202530705,13984895176240317506,2256683523319860240,10314669593618583332,11180671737468330744,4680382548523282773,1538464934966452418,6464161766402034709,14239020524446288977,480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w3,w4,w2,w237,w8,w39,w201],[w215,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 247 [36942493012324380,9447980300201494536,12741296837625580384,2157243772210031370,9688419234087899163,3593621863306824552,649654365074403785,9259541618747278980,16107410251171700216,8867775111738988593,16072725545419817695,13289489813535897905,9829161022839786336,16073846688515324683,2448624350705613122,16106114184724971804,1709691397484352240,3384171237388366203,2052829924764359900,7507234464373171848,17347341156093725544,9435286988214771446,14947196523907844998,9693447790986196721,17897505079258708102,554144723804499725]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w3,w4,w2,w217,w8,w39,w201],[w3,w4,w190,w2,w237,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 245 [207032334167186540,1953983627914675822,2159625974851968796,860800991483705011,5907651648324236575,7185641097946228360,13961658850746020022,5086893401037468102,17908148878560487046,7582805598851744541,14324273761195106484,15860583241147609549,12906745231343750022,16069344507244624006,147566415531085009,2341871887286469343,12687535117073850912,2306450498200461058,3311184056438242076,17488176072037162980,4818603670727558445,1526142697132402732,10394468824606845826,5971535620005316672,17849929922340434435,3164629016652760365,3312207170382983355,2965593895045]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w215,w3,w4,w190,w2,w39,w201],[w3,w4,w190,w2,w217,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 211 [5971655655511147042,9489589992108142074,5087148991042044639,16943078079370249350,16128848202242702123,16076930567277248082,3312435033295156401,1359841977425887940,2534947043196175970,2499887978188239538,8872766538531614200,9379621667953881723,2501789600073854504,12860915312466495022,9398147235266545346,7363717383709712264,17421526305360079912,3310400478284397853,13214369886608994867,12962034957160032290,3110698835868590567,3109649929006161538,7576296070983475935,16944395772114644516,3310651169657986683,3109650584674528422]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w29,w3,w4,w190,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 291) (nx := stop_x_7) (decHints stop_P 110 [12948336436993276699,7577371803166060019,16103530296005698660,13479251123923041634,12876831151060220850,9375365354339152315,16695451188261155368,2462151734519866288,16695444590670914488,2500256155820567329,16297262965046043160,12147071152760930]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13)) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))) ++ ((stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)) ++ (stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22))))) ++ ((((stop_d_8_23 ++ (stop_d_8_24 ++ stop_d_8_25)) ++ (stop_d_8_26 ++ (stop_d_8_27 ++ stop_d_8_28))) ++ ((stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31)) ++ (stop_d_8_32 ++ (stop_d_8_33 ++ stop_d_8_34)))) ++ (((stop_d_8_35 ++ (stop_d_8_36 ++ stop_d_8_37)) ++ (stop_d_8_38 ++ (stop_d_8_39 ++ stop_d_8_40))) ++ ((stop_d_8_41 ++ (stop_d_8_42 ++ stop_d_8_43)) ++ (stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13)) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))) (LevelN_append (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_23 (LevelN_append stop_l_8_24 stop_l_8_25)) (LevelN_append stop_l_8_26 (LevelN_append stop_l_8_27 stop_l_8_28))) (LevelN_append (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31)) (LevelN_append stop_l_8_32 (LevelN_append stop_l_8_33 stop_l_8_34)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_35 (LevelN_append stop_l_8_36 stop_l_8_37)) (LevelN_append stop_l_8_38 (LevelN_append stop_l_8_39 stop_l_8_40))) (LevelN_append (LevelN_append stop_l_8_41 (LevelN_append stop_l_8_42 stop_l_8_43)) (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 126 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w3,w4,w2,w8,w39,w201],[w3,w4,w1,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 215 [3752814816329027379,11637804023779171423,3561207995408920881,6859319994337839647,10590547798023396054,2243904295947878172,1376643129674787834,3561207948692429103,9192683771134069279,18075794882582280912,2275145820483292779,17955688925515191034,17757466071941771681,18050301471357068183,3994607097099443656,5112834420329403891,15623998646493052175,6860010266693944568,18234862466691202878,4605199506636308279,2746626077997201651,3503575362200121848,16460617953179726239,15986998013169815793,15058017959642979519,4457191238468398989,1143085578491596765,3506118461]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w35,w3,w4,w2,w8,w39,w201],[w11,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 227 [17446741518854845235,17969889504701187101,16112993043499427357,18015790369338264417,3736862829879221248,13612115725896906351,18284559293740396476,17316084509665312516,13599797819308068608,3706990043306553823,18252875227840122654,11515085596304711424,13547104497222089670,14788924314114649423,67570550787854351,1382964570876740851,16103450822620475635,3587426699005401201,3544628620366576632,1977607916966756778,3611638625682076611,4547662551826104191,4337830081555358710,7201592190051347692,14105621552438514113,17364595263380850929,13902276764093182227,14899665945809195459,81935978177]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w17,w3,w4,w2,w8,w39,w201],[w19,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 192 [11249131509362836548,9818761170347114975,9358388901646551452,10366284664866577460,6907520145638070521,3743587469052852470,17568431083342121416,11022296007442397213,14540023073273346447,1139967744091692937,9358273802713143543,17914339210352155900,17802616045504678097,1100082342258118512,3745886479674720060,1124150052138529599,17524618029823920284,12264423421341857821,4593944020500990991,17775610935161665267,17914365503761282186,17478996927771750337,8932818628791712029,18167390921574728559,13797889544700809068,17914339085814871799,17541375380793444545,3778530492353]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w22,w3,w4,w2,w8,w39,w201],[w306,w3,w4,w2,w8,w39,w201],[w180,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 246 [7172095183294065049,8866363465730909288,9670387254558329734,7386401054414458312,8727396530806865560,4746569835526348555,829482044873645555,17420840210103237499,7523369494765978141,12734356658805923720,9880326414506897591,7604757082180827270,9275279507810123962,15891061519263057578,9909722503234555676,840235725997781737,17600594302394048991,13236274921382371869,2440700601943834807,17908148878555650198,8866347823463285789,6845751457680620299,13310863112170075896,13815771853831777016,17922280952319151096,17924251180210158522,2158584149076327307,13524565590374321129,1364216829965531]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w3,w4,w2,w8,w39,w98,w201],[w99,w3,w4,w2,w8,w39,w201],[w99,w3,w4,w2,w8,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 281 [1809872786027385649,16875527093993385851,17379772603015088562,3544668468754755914,17631584973284290865,16094491398910369610,8960926607243219361,12646549240624618254,12229462905240656788,11182961908530425658,3544668471103963516,9307284521039973425,4187776146736780139,16353101284218030650,14179444746899021004,16896216536382512628,2075649130214631986,4195853448487448908,13596221916664810666,11791772557141407414,13450787601404710090,3421577891275252646,12307399546797468878,7725540191230504506,11664193421210788319,18257378270647614665,10511203945898252061,14596693519742082547,14937397888122086140,16356171842801331003,13664448803598290479,3408323648730035894,14703939382768615662]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w3,w18,w4,w2,w8,w39,w201],[w14,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 173 [3533951266312811313,16084778265161765681,4886069985932286865,1880403585372603166,4337507662269387539,4336429955739280604,14106137720459772865,284062386290986697,17415946442793566687,4805867486156373763,17908849763823403806,18284684496955390467,4746516892768732189,3634931861506775280,14337381609742043636,16093890825250093999,3333584631615059777,16454169434311375304,11280513777309851131,8023434598455656927,3960636]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w3,w23,w4,w2,w8,w39,w201],[w155,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 191 [9316573206126917761,1707059875313881905,1844572510658235185,1707323410513925224,15869702038580107800,4329017940669727073,14449302842054404489,9827148041512413550,11067228707933762015,12734606935727687302,7512531453446502503,2033126718224260232,17359037566896670312,9520043509248932381,9909723281730585055,14898400937611670249,7521206994306473457,9649394757492770920,33029599417]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w3,w4,w2,w8,w39,w75,w201],[w53,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 215 [1085641972317577009,16896231431670033649,16083219686759545393,1229229500417030321,1362956720390246163,10347897518623496131,13416762123575326967,1124564065465781493,1764183031136970689,8898119977731160089,14536117916122389372,2158123467802260253,17517501558688002507,10340804733328168000,12660145783322024248,2146443612169028003,4680383135346833395,2208937068866287567,3549102156478716835,13955146348714100977,10307646596953872323,17992419551193565432,9870115679541034048,2107142601596]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w3,w4,w190,w2,w8,w39,w201],[w3,w4,w190,w2,w39,w201],[w78,w3,w4,w2,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 197 [15922623938895380252,16485459372051013112,2157478967700789393,9708447934088678346,10993819430509354488,6195740015485564974,8866362940417881439,13287131338239511430,10688721851828293067,11063542990627183000,17554845511514939323,5191524124715865885,10511275065224349135,6898301857637059327,13970021037295490549,2159953070605329544,5455371346529423116,6869673587461568585,13494296717087301509,16810043954315720031,7637189109086765555,2161325258351463279,16437871364590391050,2237421481322356289,136268266172465636]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w88,w3,w4,w2,w8,w39,w201],[w150,w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 179 [17442213835710795569,1487367864287564317,11230873855336747736,9359627030458216828,11754017500314616287,12111043496488238235,16475544691519695418,8973360451646277574,1892038591036648091,1734756782521127672,13915729877926176787,9309817606919145917,14396242407410538598,12295858456028912055,7616125861990347057,138090339395599496]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4))) ++ ((stop_d_9_5 ++ stop_d_9_6) ++ (stop_d_9_7 ++ (stop_d_9_8 ++ stop_d_9_9))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4))) (LevelN_append (LevelN_append stop_l_9_5 stop_l_9_6) (LevelN_append stop_l_9_7 (LevelN_append stop_l_9_8 stop_l_9_9))))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 23 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w8,w39,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 23) (nx := stop_x_9) (decHints stop_P 62 [5215016594535939167,10951178665961936628,10312922830427650959,18033813262205121613,4033957661768572838,14185299303644037012,17134468835174924525,3702377104]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12297791853056166169
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127267__k13

theorem PEqualNP.Outside.V_meta_127267__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791853056166169 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791853056166169 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127267__k13.upper, PEqualNP.Outside.V_meta_127267__k13.lower⟩
