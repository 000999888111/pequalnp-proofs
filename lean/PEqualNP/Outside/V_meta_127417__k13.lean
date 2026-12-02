import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127417__k13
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
def w0 : Nat := 0xff00
def w1 : Nat := 0x30303030
def w2 : Nat := 0xaaaaaaaa
def w3 : Nat := 0xc0f0c0f0
def w4 : Nat := 0xcccccccc
def w5 : Nat := 0xf0f0f0f0
def w6 : Nat := 0xff00ff00
def w7 : Nat := 0xffccffcc
def w8 : Nat := 0x330000003300
def w9 : Nat := 0x550000005500
def w10 : Nat := 0x55000000dd00
def w11 : Nat := 0xaa000000aa00
def w12 : Nat := 0xaa00aaaaaaaa
def w13 : Nat := 0xaaaa0000aaaa
def w14 : Nat := 0xcc000000cc00
def w15 : Nat := 0xcccc0000cccc
def w16 : Nat := 0xf0000000f000
def w17 : Nat := 0xf0f00000f0f0
def w18 : Nat := 0xff0000000000
def w19 : Nat := 0xff000000ff00
def w20 : Nat := 0xff000000ffaa
def w21 : Nat := 0xff000000ffcc
def w22 : Nat := 0xff000000fff0
def w23 : Nat := 0xff220000ff22
def w24 : Nat := 0xff2a0000ff2a
def w25 : Nat := 0xff300000ff30
def w26 : Nat := 0xff330000ff00
def w27 : Nat := 0xff880000ff88
def w28 : Nat := 0xffa00000ffa0
def w29 : Nat := 0xffaa0000ff00
def w30 : Nat := 0xffaa0000ff22
def w31 : Nat := 0xffc00000ffc0
def w32 : Nat := 0xffcc0000ff00
def w33 : Nat := 0xffcc0000ffcc
def w34 : Nat := 0xfff00000ff00
def w35 : Nat := 0xffff0000ff00
def w36 : Nat := 0x22002200220022
def w37 : Nat := 0x30003000300030
def w38 : Nat := 0x300030f0f0f0f0
def w39 : Nat := 0x33003300000000
def w40 : Nat := 0xa000a000a000a0
def w41 : Nat := 0xa000a0f0f0f0f0
def w42 : Nat := 0xaa00aa00000000
def w43 : Nat := 0xaa00aa00aa00aa
def w44 : Nat := 0xaa00aaaaaaaaaa
def w45 : Nat := 0xc000c0f0f0f0f0
def w46 : Nat := 0xcc00cc00cc00cc
def w47 : Nat := 0xcc00ccaaeeaaee
def w48 : Nat := 0xcc00cccccccccc
def w49 : Nat := 0xcc00ccf0fcf0fc
def w50 : Nat := 0xcc00ccffccffcc
def w51 : Nat := 0xf000f000000000
def w52 : Nat := 0xf000f000f000f0
def w53 : Nat := 0xf000f0f0f0f0f0
def w54 : Nat := 0xff000000ff0000
def w55 : Nat := 0xff00ff00000000
def w56 : Nat := 0xff00ff00cc00cc
def w57 : Nat := 0xff00ffff00ff00
def w58 : Nat := 0xa0a0a0aaaaaaaaa
def w59 : Nat := 0xa0aaaaa0a0aaaaa
def w60 : Nat := 0xaaa0aaa0aaa0aaa
def w61 : Nat := 0xc0c0c0c0c0c0c0c
def w62 : Nat := 0xc0c0c0ccccccccc
def w63 : Nat := 0xc0ccccc0c0ccccc
def w64 : Nat := 0xf000f00ff00ff00
def w65 : Nat := 0xf0c0f0cffccffcc
def w66 : Nat := 0xff00ff0ff00ff00
def w67 : Nat := 0xfff0fff00000000
def w68 : Nat := 0x2020202020202020
def w69 : Nat := 0x20202020f0f0f0f0
def w70 : Nat := 0x2020f0f02020f0f0
def w71 : Nat := 0x20f020f020f020f0
def w72 : Nat := 0x2200220022002200
def w73 : Nat := 0x2222222200000000
def w74 : Nat := 0x2222222222222222
def w75 : Nat := 0x22222222aaaaaaaa
def w76 : Nat := 0x22222222f2f2f2f2
def w77 : Nat := 0x22222222ff22ff22
def w78 : Nat := 0x2222aa222222aa22
def w79 : Nat := 0x2222aaaa2222aaaa
def w80 : Nat := 0x2222f2f22222f2f2
def w81 : Nat := 0x22aa22aa22aa22aa
def w82 : Nat := 0x2a0a2a0aaaaaaaaa
def w83 : Nat := 0x2a2a2a2a2a2a2a2a
def w84 : Nat := 0x2a2a2a2aaaaaaaaa
def w85 : Nat := 0x2a2a2a2aff2aff2a
def w86 : Nat := 0x2a2aaaaa2a2aaaaa
def w87 : Nat := 0x2aff2aff2a2a2a2a
def w88 : Nat := 0x3000300030003000
def w89 : Nat := 0x30003000b0a0b0a0
def w90 : Nat := 0x30003000f0f0f0f0
def w91 : Nat := 0x3030000030300000
def w92 : Nat := 0x3030303000000000
def w93 : Nat := 0x3030303030303030
def w94 : Nat := 0x30303030f0f0f0f0
def w95 : Nat := 0x30303030ff00ff00
def w96 : Nat := 0x3030f0f03030f0f0
def w97 : Nat := 0x30f030f030f030f0
def w98 : Nat := 0x3300330000000000
def w99 : Nat := 0x3300330033003300
def w100 : Nat := 0x33003300bbaabbaa
def w101 : Nat := 0x33003300f3f0f3f0
def w102 : Nat := 0x33003300ff00ff00
def w103 : Nat := 0x3330333033003300
def w104 : Nat := 0x3333000033330000
def w105 : Nat := 0x3333333300000000
def w106 : Nat := 0x3333333333003300
def w107 : Nat := 0x3333ff3300000000
def w108 : Nat := 0x33cc33cc33cc33cc
def w109 : Nat := 0x33ff33ff00000000
def w110 : Nat := 0x3b0a3b0abbaabbaa
def w111 : Nat := 0x3c3c3c3ccccccccc
def w112 : Nat := 0x3c3ccccc3c3ccccc
def w113 : Nat := 0x3f003f003f003f00
def w114 : Nat := 0x3f003f00bfaabfaa
def w115 : Nat := 0x3f303f30ff00ff00
def w116 : Nat := 0x3f3f00003f3f0000
def w117 : Nat := 0x3f3f3f3f00000000
def w118 : Nat := 0x3f3f3f3f3f003f00
def w119 : Nat := 0x40504050c0f0c0f0
def w120 : Nat := 0x4444444444444444
def w121 : Nat := 0x44444444cccccccc
def w122 : Nat := 0x4444cccc4444cccc
def w123 : Nat := 0x4c4c4c4c4c4c4c4c
def w124 : Nat := 0x50505050f0f0f0f0
def w125 : Nat := 0x5050f0f05050f0f0
def w126 : Nat := 0x50f050f050f050f0
def w127 : Nat := 0x5500550055005500
def w128 : Nat := 0x55005500dd00dd00
def w129 : Nat := 0x55005500ff00ff00
def w130 : Nat := 0x55445544ffccffcc
def w131 : Nat := 0x55ff55ff00000000
def w132 : Nat := 0x5f005f005f005f00
def w133 : Nat := 0x5f005f00dfccdfcc
def w134 : Nat := 0x5f00dfcc5f00dfcc
def w135 : Nat := 0x5f5f00005f5f0000
def w136 : Nat := 0x5f5f5f5f00000000
def w137 : Nat := 0x7070707070707070
def w138 : Nat := 0x7700770077007700
def w139 : Nat := 0x7777000077770000
def w140 : Nat := 0x7777777700000000
def w141 : Nat := 0x7f5f7f5f00000000
def w142 : Nat := 0x80808080f0f0f0f0
def w143 : Nat := 0x80a080a000000000
def w144 : Nat := 0x80a080a080a080a0
def w145 : Nat := 0x8888888888888888
def w146 : Nat := 0x88888888aaaaaaaa
def w147 : Nat := 0x88aa88aa88aa88aa
def w148 : Nat := 0x88ff88ff00000000
def w149 : Nat := 0x8a8a8a8a8a8a8a8a
def w150 : Nat := 0xa000a000a000a000
def w151 : Nat := 0xa0a00000a0a00000
def w152 : Nat := 0xa0a0a0a000000000
def w153 : Nat := 0xa0a0a0a0a0a0a0a0
def w154 : Nat := 0xa0a0ececa0a0ecec
def w155 : Nat := 0xa0ffa0ff00000000
def w156 : Nat := 0xaa00aa0000000000
def w157 : Nat := 0xaa00aa0000aa00aa
def w158 : Nat := 0xaa00aa00aa00aa00
def w159 : Nat := 0xaa00aa00aa22aa22
def w160 : Nat := 0xaa00aa00aaa0aaa0
def w161 : Nat := 0xaa00aa00aaaaaaaa
def w162 : Nat := 0xaa00aaaaaa00aaaa
def w163 : Nat := 0xaa0aaa0aaa0aaa0a
def w164 : Nat := 0xaa0aaa0aaaaaaaaa
def w165 : Nat := 0xaa20aa20aa20aa20
def w166 : Nat := 0xaa22aa2222222222
def w167 : Nat := 0xaa22aa22aa22aa22
def w168 : Nat := 0xaa88aa88aa88aa88
def w169 : Nat := 0xaa88aa88aaaaaaaa
def w170 : Nat := 0xaaaa0000aaaa0000
def w171 : Nat := 0xaaaa00aaaaaa00aa
def w172 : Nat := 0xaaaa0a0aaaaa0a0a
def w173 : Nat := 0xaaaa2020aaaa2020
def w174 : Nat := 0xaaaa2222aaaa2222
def w175 : Nat := 0xaaaaaaaa00000000
def w176 : Nat := 0xaaaaaaaa00220022
def w177 : Nat := 0xaaaaaaaa00aa00aa
def w178 : Nat := 0xaaaaaaaa0a0a0a0a
def w179 : Nat := 0xaaaaaaaa20202020
def w180 : Nat := 0xaaaaaaaa22222222
def w181 : Nat := 0xaaaaaaaa2a0a2a0a
def w182 : Nat := 0xaaaaaaaa88888888
def w183 : Nat := 0xaaaaaaaaaa00aa00
def w184 : Nat := 0xaaaaaaaaaaaa00aa
def w185 : Nat := 0xaaaaaaaaaaaaaaaa
def w186 : Nat := 0xaaeeaaee00cc00cc
def w187 : Nat := 0xaaffaaffaaaaaaaa
def w188 : Nat := 0xb0a0b0a030003000
def w189 : Nat := 0xb3a0b3a033003300
def w190 : Nat := 0xbbaabbaa33003300
def w191 : Nat := 0xbfaabfaa3f003f00
def w192 : Nat := 0xc000c000f0f0f0f0
def w193 : Nat := 0xc0c00000c0c00000
def w194 : Nat := 0xc0c0c0c000000000
def w195 : Nat := 0xc0c0c0c0c0c0c0c0
def w196 : Nat := 0xc0c0c0c0c0f0c0f0
def w197 : Nat := 0xc0c0c0c0e0e0e0e0
def w198 : Nat := 0xc0c0c0c0eaeaeaea
def w199 : Nat := 0xc0c0c0c0f0c0f0c0
def w200 : Nat := 0xc0c0c0c0f0f0f0f0
def w201 : Nat := 0xc0c0c0c0ff00ff00
def w202 : Nat := 0xc0c0c0c0ffc0ffc0
def w203 : Nat := 0xc0c0f0f0c0c0f0f0
def w204 : Nat := 0xc0e0c0e0c0e0c0e0
def w205 : Nat := 0xc0eac0eac0eac0ea
def w206 : Nat := 0xc0f0c0f000000000
def w207 : Nat := 0xc0f0c0f040504050
def w208 : Nat := 0xc0f0c0f0c0c0c0c0
def w209 : Nat := 0xc0f0c0f0c0f0c0f0
def w210 : Nat := 0xc0f0c0f0f0f0f0f0
def w211 : Nat := 0xc0ffc0ff00000000
def w212 : Nat := 0xc0ffc0ffc0c0c0c0
def w213 : Nat := 0xcc00cc00cc00cc00
def w214 : Nat := 0xcc00cc00ff00ff00
def w215 : Nat := 0xcc0ccc0ccc0ccc0c
def w216 : Nat := 0xcccc0000cccc0000
def w217 : Nat := 0xcccc00cccccc00cc
def w218 : Nat := 0xcccc4444cccc4444
def w219 : Nat := 0xcccccccc00000000
def w220 : Nat := 0xcccccccccccccccc
def w221 : Nat := 0xcccccccceeeeeeee
def w222 : Nat := 0xccccccccfcfcfcfc
def w223 : Nat := 0xccccccccffccffcc
def w224 : Nat := 0xccccffcc00000000
def w225 : Nat := 0xccccffccccccffcc
def w226 : Nat := 0xcceeccee00000000
def w227 : Nat := 0xcceecceecceeccee
def w228 : Nat := 0xccfcccfc00000000
def w229 : Nat := 0xccfcccfcccfcccfc
def w230 : Nat := 0xccff0000ccff0000
def w231 : Nat := 0xccffccff00000000
def w232 : Nat := 0xccffccffcccccccc
def w233 : Nat := 0xcf00cf00cf00cf00
def w234 : Nat := 0xcfcccfccffccffcc
def w235 : Nat := 0xcfcf0000cfcf0000
def w236 : Nat := 0xcfcfcfcf00000000
def w237 : Nat := 0xcfffcfff00000000
def w238 : Nat := 0xd0d00000d0d00000
def w239 : Nat := 0xd0d0d0d000000000
def w240 : Nat := 0xd0d0d0d0d0d0d0d0
def w241 : Nat := 0xd0f0d0f0d0f0d0f0
def w242 : Nat := 0xd500d500d500d500
def w243 : Nat := 0xd5c0d5c0d5c0d5c0
def w244 : Nat := 0xd5d50000d5d50000
def w245 : Nat := 0xd5d5d5d500000000
def w246 : Nat := 0xdd00dd00dd00dd00
def w247 : Nat := 0xdddd0000dddd0000
def w248 : Nat := 0xdddddddd00000000
def w249 : Nat := 0xddffddff00000000
def w250 : Nat := 0xdfccdfcc5f005f00
def w251 : Nat := 0xdfdfdfdf00000000
def w252 : Nat := 0xe0e0e0e0c0c0c0c0
def w253 : Nat := 0xeaeac0c0eaeac0c0
def w254 : Nat := 0xeaeaeaea00ea00ea
def w255 : Nat := 0xeaeaeaeac0c0c0c0
def w256 : Nat := 0xeaeaeaeac0eac0ea
def w257 : Nat := 0xeaeaeaeaeaeaeaea
def w258 : Nat := 0xeafaeafaaaaaaaaa
def w259 : Nat := 0xececa0a0ececa0a0
def w260 : Nat := 0xecececec00000000
def w261 : Nat := 0xecececececececec
def w262 : Nat := 0xeecceecc00000000
def w263 : Nat := 0xeecceecceecceecc
def w264 : Nat := 0xeeeeeeeecccccccc
def w265 : Nat := 0xeeeeeeeeeeeeeeee
def w266 : Nat := 0xf000f00000000000
def w267 : Nat := 0xf000f000f000f000
def w268 : Nat := 0xf000f000f0f0f0f0
def w269 : Nat := 0xf030f03000000000
def w270 : Nat := 0xf030f030f030f030
def w271 : Nat := 0xf050f050f050f050
def w272 : Nat := 0xf0c0f0c000000000
def w273 : Nat := 0xf0c0f0c0c0c0c0c0
def w274 : Nat := 0xf0c0f0c0f0c0f0c0
def w275 : Nat := 0xf0f00000f0f00000
def w276 : Nat := 0xf0f000f0f0f000f0
def w277 : Nat := 0xf0f03030f0f03030
def w278 : Nat := 0xf0f05050f0f05050
def w279 : Nat := 0xf0f0c0c0f0f0c0c0
def w280 : Nat := 0xf0f0c0f0f0f0c0f0
def w281 : Nat := 0xf0f0f0f000000000
def w282 : Nat := 0xf0f0f0f000f000f0
def w283 : Nat := 0xf0f0f0f030303030
def w284 : Nat := 0xf0f0f0f050505050
def w285 : Nat := 0xf0f0f0f0c0c0c0c0
def w286 : Nat := 0xf0f0f0f0f000f000
def w287 : Nat := 0xf0f0f0f0f0f0f0f0
def w288 : Nat := 0xf0fcf0fc00cc00cc
def w289 : Nat := 0xf2f22222f2f22222
def w290 : Nat := 0xf2f2f2f222222222
def w291 : Nat := 0xf3f0f3f033003300
def w292 : Nat := 0xf3f0f3f0f3f0f3f0
def w293 : Nat := 0xf3f3f3f3c0c0c0c0
def w294 : Nat := 0xfcccfccc00000000
def w295 : Nat := 0xfcccfcccfcccfccc
def w296 : Nat := 0xfcfcccccfcfccccc
def w297 : Nat := 0xfcfcfcfccccccccc
def w298 : Nat := 0xff000000ff000000
def w299 : Nat := 0xff003300ff003300
def w300 : Nat := 0xff005500ff005500
def w301 : Nat := 0xff00ff0000000000
def w302 : Nat := 0xff00ff000f000f00
def w303 : Nat := 0xff00ff0033003300
def w304 : Nat := 0xff00ff0055005500
def w305 : Nat := 0xff00ff00cc00cc00
def w306 : Nat := 0xff00ff00ff00ff00
def w307 : Nat := 0xff00ff00ffaaffaa
def w308 : Nat := 0xff00ff00ffccffcc
def w309 : Nat := 0xff00ff00fff0fff0
def w310 : Nat := 0xff00ffaaff00ffaa
def w311 : Nat := 0xff00ffccff00ffcc
def w312 : Nat := 0xff0cff0cff0cff0c
def w313 : Nat := 0xff0f0000ff0f0000
def w314 : Nat := 0xff0fff0f00000000
def w315 : Nat := 0xff22ff2200000000
def w316 : Nat := 0xff22ff2222222222
def w317 : Nat := 0xff22ff22ff22ff22
def w318 : Nat := 0xff2aff2aff2aff2a
def w319 : Nat := 0xff30ff3000000000
def w320 : Nat := 0xff30ff30ff30ff30
def w321 : Nat := 0xff330000ff330000
def w322 : Nat := 0xff33ff3300000000
def w323 : Nat := 0xff33ff33ff00ff00
def w324 : Nat := 0xff55ff5500000000
def w325 : Nat := 0xff5fff5f00000000
def w326 : Nat := 0xff88ff8800000000
def w327 : Nat := 0xff88ff88ff88ff88
def w328 : Nat := 0xffa0ffa000000000
def w329 : Nat := 0xffa0ffa0ffa0ffa0
def w330 : Nat := 0xffaaffaaff00ff00
def w331 : Nat := 0xffaaffaaff22ff22
def w332 : Nat := 0xffc0ffc000000000
def w333 : Nat := 0xffc0ffc0c0c0c0c0
def w334 : Nat := 0xffc0ffc0ffc0ffc0
def w335 : Nat := 0xffcc0000ffcc0000
def w336 : Nat := 0xffccffcc00000000
def w337 : Nat := 0xffccffcc00cc00cc
def w338 : Nat := 0xffccffcc0f0c0f0c
def w339 : Nat := 0xffccffcc55445544
def w340 : Nat := 0xffccffcccccccccc
def w341 : Nat := 0xffccffccff00ff00
def w342 : Nat := 0xffccffccffccffcc
def w343 : Nat := 0xffcfffcf00000000
def w344 : Nat := 0xffddffdd00000000
def w345 : Nat := 0xfff0fff0ff00ff00
def w346 : Nat := 0xffff0000ffff0000
def w347 : Nat := 0xffff0022ffff0022
def w348 : Nat := 0xffff0030ffff0030
def w349 : Nat := 0xffff0033ffff0000
def w350 : Nat := 0xffff00a0ffff00a0
def w351 : Nat := 0xffff00aaffff0000
def w352 : Nat := 0xffff00aaffff00aa
def w353 : Nat := 0xffff00ccffff00cc
def w354 : Nat := 0xffff00f0ffff0000
def w355 : Nat := 0xffff00f0ffff00f0
def w356 : Nat := 0xffff00ff00000000
def w357 : Nat := 0xffff00ffffff0000
def w358 : Nat := 0xffff00ffffff00cc
def w359 : Nat := 0xffff2222ffff0000
def w360 : Nat := 0xffff3030ffff3030
def w361 : Nat := 0xffff8888ffff8888
def w362 : Nat := 0xffffa0a0ffffa0a0
def w363 : Nat := 0xffffc0c0ffffc0c0
def w364 : Nat := 0xffffccccffffcccc
def w365 : Nat := 0xffffccff00000000
def w366 : Nat := 0xfffff0f0ffff0000
def w367 : Nat := 0xffffff00ffffff00
def w368 : Nat := 0xffffffff00000000
def w369 : Nat := 0xffffffff0000ff00
def w370 : Nat := 0xffffffff22222222
def w371 : Nat := 0xffffffff2a2a2a2a
def w372 : Nat := 0xffffffff30303030
def w373 : Nat := 0xffffffff33003300
def w374 : Nat := 0xffffffffc0c0c0c0
def w375 : Nat := 0xffffffffcccccccc
def w376 : Nat := 0xffffffffff00ff00
def w377 : Nat := 0xffffffffffff0000

def s0_T : Nat := 16348879061405328098
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 16493559407081481444
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 3315825821138300420
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s3_s_0
  · exact s3_s_1
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,9,10,11,13],[0,1,3,4,5,6,7,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[3,0,1,2]]
def s3_d_3 : List (List Nat) := [[w61,w185,w220,w306],[w158,w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [0x3210]) s3_cfg (s3_l_3) s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 1 = s3_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 327641872309421196
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,7,10],[0,1,4,5,6,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 17204013088962047680
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[6,7,9,10,11,13,14,15],[0,1,2,3,4,5,8,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7378697629483820646
def s6_R : List Nat := [0,1]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w185,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 16059518370053021406
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,6,7],[0,5])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x1e0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 5353172790017673802
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15414367879216944618
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,8,10,12,14,15],[0,2,4,9,11,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x2e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 5208492444341520456
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x1e0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8680820740569200760
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x2e0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 8391460049216894068
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 8397089634651763848
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (868082074056920076,3,[0,3],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(868082074056920076,3,[0,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,10,12,13,14],[0,1,2,4,5,6,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_5 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 7 [0x2ce01e17e0]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 17652128089577682168
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,6,7,10,12,13,14,15],[0,1,2,8,9,11])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x7e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 17614972825707541620
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,4,5,6,10,12,13,14,15],[0,1,3,7,8,9,11])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 17614977309653399688
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(11574427654092267680,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(4222189076152335,4,[0,1,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
  · exact s16_s_3
  · exact s16_s_4
  · exact s16_s_5
  · exact s16_s_6
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(0,[]),(1,[(0,0,1)]),(1,[]),(6,[]),(3,[]),(1,[(2,1,3)]),(1,[(0,1,3)]),(2,[]),(1,[(2,1,0)]),(2,[(0,1,3),(0,0,1)]),(2,[(0,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,7,11,12,13,14,15,18,20,21,22,26,28,29,30,31],[0,1,2,4,5,6,8,9,10,16,17,19,23,24,25,27])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 13 13 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,6,4,13,14,9,5,16,17,11,19,7,15],[18,8,12,10,20]]
def s16_d_4 : List (List Nat) := [[w139,w145,w216,w287,w306],[w145,w216,w287,w306,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0x1b]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 2 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w122,w185,w220,w287,w306,w346],[w139,w145,w220,w287,w306,w346],[w139,w185,w220,w287,w306,w346],[w145,w185,w216,w287,w306,w346],[w145,w216,w287,w306,w346],[w145,w220,w287,w306,w346,w361],[w185,w218,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 2) (nx := s16_x_4) (decHints s16_P 28 [0x1e123806237b0120,0x1721b1b3e01167,0x2]) s16_cfg (s16_l_4) s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 7 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w13,w185,w220,w287,w306,w346],[w15,w185,w220,w287,w306,w346],[w52,w185,w220,w287,w346],[w120,w220,w287,w306,w346],[w145,w185,w220,w287,w306,w346],[w145,w220,w287,w306,w346],[w170,w185,w220,w287,w306,w346],[w185,w216,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 7) (nx := s16_x_5) (decHints s16_P 137 [0x1138821e12b000e2,0x2e0421120e10e212,0x3b3b3e0441e01e3b,0xe0115e05e17e0ce9,0xe21e8b00fe09e12,0xe10e04b4421e32e0,0xe10e0a0e12121e34,0xb8e0725b21e31e00,0x1e16000e21e3be00,0x1211220e12113882,0xe6b1e044000b0a12,0x6b6b2e041e01]) s16_cfg (s16_l_5) s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 8 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w185,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 8) (nx := s16_x_6) (decHints s16_P 32 [0x2b1e51e1a1005b0b,0xe50709b1e51e0161,0x1e5090954b1]) s16_cfg (s16_l_6) s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 1 = s16_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 5642533481369980494
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_2 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 301182820765533230
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,10],[0,4,6,7,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,1,3]]
def s18_d_3 : List (List Nat) := [[w43,w185,w220,w287],[w61,w185,w220,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 4 [0x3210]) s18_cfg (s18_l_3) s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12442509728149187756
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_2 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 12395221210496281604
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,3,[0,2,3],true),(18374966859414961920,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,10,11,13,15],[0,1,3,4,5,6,7,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[3,0,1,2]]
def s20_d_3 : List (List Nat) := [[w61,w185,w287,w306],[w158,w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 4 [0x3210]) s20_cfg (s20_l_3) s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 18207205213455842476
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15],[0,1,4,6,8,9])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 18207195695808312324
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (14757395258967641292,5,[0,2,3,4],true) := mkSlice (w := 2) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,5,[0,2,3,4],true),(71777214294589695,5,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(93823560602965,3,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s22_s_0
  · exact s22_s_1
  · exact s22_s_2
  · exact s22_s_3
  · exact s22_s_4
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(2,[]),(0,[]),(3,[]),(1,[(2,1,2)]),(2,[(2,1,2)]),(1,[(2,0,3)]),(2,[(2,0,3)]),(1,[(0,0,3)]),(2,[(0,0,3)]),(1,[(0,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,10,12,13,14,15,18,19,21,23,26,27,28,29,30,31],[0,1,3,4,5,6,7,8,9,11,16,17,20,22,24,25])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 12 12 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,2,3,1,13,12,15,14,5,6,17,11,7,8,16,18],[9,10,4]]
def s22_d_4 : List (List Nat) := [[w13,w52,w185,w220,w287],[w13,w61,w185,w287,w306],[w52,w61,w185,w287,w346],[w52,w170,w185,w220,w287],[w52,w185,w215,w287,w346],[w61,w170,w185,w287,w306],[w61,w185,w287,w312,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0xb]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 7 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w13,w185,w220,w287,w306],[w52,w185,w220,w287,w346],[w61,w185,w287,w306,w346],[w170,w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 7) (nx := s22_x_4) (decHints s22_P 34 [0x13b852b41b0222e0,0xe0794a94b3378561,0x66ba5b0222]) s22_cfg (s22_l_4) s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 4 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w185,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 4) (nx := s22_x_5) (decHints s22_P 30 [0x500601e120201e3,0xb7b0141e16e371e3,0xe1007]) s22_cfg (s22_l_5) s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 1 = s22_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 3182967604875373612
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1e0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 14033993530586874562
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,3,[1,2],true) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,3,[1,2],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s24_s_0
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w185,w220,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x1e0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 15866986548180474930
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (723401728380766730,3,[1,3],true) := mkSlice (w := 1) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(17361641481138401520,4,[0,1,3],true),(723401728380766730,3,[1,3],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
  · exact s25_s_3
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,4,5,10,11,12,14,15],[0,2,3,6,7,8,9,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 4 4 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,3,4,2,6,5]]
def s25_d_4 : List (List Nat) := [[w74,w220,w287,w306],[w99,w185,w220,w287,w306],[w185,w220,w287,w306,w342]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 6 [0x112200]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 14 [0x615100e4ae031e0,0x1e]) s25_cfg (s25_l_4) s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 865267281339485186
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s26_s_0
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,10,11],[0,2,3,4,5,6,7,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 (Nat.pow 2 13 - 1) 3 13 (Nat.pow 2 13) (mkRep 13 3) (Nat.pow 2 39 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 1 = s26_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 926618037318844978
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (12297829382473034410,5,[1,2,3,4],true) := mkSlice (w := 1) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (723401728380766730,3,[1,4],true) := mkSlice (w := 1) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (11574427654092267680,4,[1,3,4],true) := mkSlice (w := 5) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(12297829382473034410,5,[1,2,3,4],true),(3689348814741910323,5,[0,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(723401728380766730,3,[1,4],true),(11574427654092267680,4,[1,3,4],true),(6148820867675914240,3,[1,2,3],false),(56294136361779,3,[0,2,3],false),(4222189076152335,4,[0,1,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
  · exact s27_s_3
  · exact s27_s_4
  · exact s27_s_5
  · exact s27_s_6
  · exact s27_s_7
  · exact s27_s_8
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(7,[]),(0,[]),(3,[]),(6,[]),(1,[]),(3,[(2,0,1)]),(8,[]),(3,[(2,3,1)]),(3,[(1,1,3)]),(3,[(1,0,1)]),(2,[(2,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,4,5,9,18,19,20,22,23,26,27],[0,2,3,6,7,8,10,11,12,13,14,15,16,17,21,24,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 14 14 (Nat.pow 2 21 - 1) 11 21 (Nat.pow 2 21) (mkRep 21 11) (Nat.pow 2 231 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[3,1,2,0,7,4,5,6,9,14,16,15,8,13,10,11],[12,18,17]]
def s27_d_5 : List (List Nat) := [[w52,w74,w220,w287,w346],[w52,w104,w185,w220,w287,w346],[w52,w185,w220,w287,w346,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 4 [0x311e3]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 3 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w52,w185,w220,w287,w346],[w74,w220,w287,w306,w346],[w104,w185,w220,w287,w306,w346],[w185,w220,w287,w306,w346,w364],[w220,w265,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 3) (nx := s27_x_5) (decHints s27_P 69 [0xb2ba2bae3901fe3,0x1e1b9e29e50e41e3,0x74400e1b007701b9,0x3b5e00e3b881100e,0x70a4b3e00e70e00b,0x19e20e5220e4b007,0x1e5b06fe]) s27_cfg (s27_l_5) s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 5 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w185,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 5) (nx := s27_x_6) (decHints s27_P 34 [0x5451e62e10b56b42,0xe6a27b20e6881124,0x1e61818691]) s27_cfg (s27_l_6) s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 1 = s27_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 3517364979706638544
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s28_s_0
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,6,7,12,13],[0,1,2,3,5,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x7e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 1 = s28_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 3039976134829681200
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s29_s_0
  · exact s29_s_1
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,9,11,13],[0,1,2,3,6,7,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[3,0,1,2]]
def s29_d_3 : List (List Nat) := [[w93,w185,w287,w306],[w158,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w185,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 4 [0x3210]) s29_cfg (s29_l_3) s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 3040141748768653520
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],true) := mkSlice (w := 4) s30_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (5787213827046133840,3,[1,3,4],true) := mkSlice (w := 4) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (11574427654092267680,3,[1,4],false) := mkSlice (w := 5) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (67555025218437360,4,[0,1,4],true) := mkSlice (w := 4) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s30_B s23_B s23_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],true),(18446462603027742720,5,[0,1,2,3],false),(9838263505978427528,4,[2,3,4],false),(5787213827046133840,3,[1,3,4],true),(11574427654092267680,3,[1,4],false),(47851476196393130,4,[1,2,4],false),(12249977906276641280,4,[1,2,4],false),(12297641735351828480,3,[1,2,3],false),(14699973487531969536,4,[0,2,4],false),(3689292520605548544,3,[0,2,3],false),(67555025218437360,4,[0,1,4],true),(17294086455919964160,4,[0,1,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
  · exact s30_s_4
  · exact s30_s_5
  · exact s30_s_6
  · exact s30_s_7
  · exact s30_s_8
  · exact s30_s_9
  · exact s30_s_10
  · exact s30_s_11
  · exact s30_s_12
  · exact s30_s_13
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(12,[]),(10,[]),(13,[]),(5,[]),(1,[]),(7,[]),(8,[]),(3,[]),(11,[]),(2,[]),(0,[]),(9,[]),(6,[]),(0,[(0,0,1)]),(8,[(0,0,1)]),(2,[(0,1,3)]),(2,[(2,3,1)]),(2,[(2,0,1)]),(1,[(0,0,3)]),(10,[(0,0,2)]),(0,[(0,1,3)]),(2,[(2,1,3)]),(2,[(1,1,3)]),(3,[(2,2,1)]),(2,[(2,3,0)]),(13,[(2,0,1)]),(12,[(2,0,1)]),(2,[(1,0,1)]),(2,[(1,0,3)]),(0,[(2,3,1)]),(1,[(2,1,2)]),(7,[(0,0,1)]),(2,[(0,0,1)]),(3,[(0,0,3)]),(4,[(2,1,0)]),(0,[(0,1,3),(0,0,1)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,6,7,14,15,20,21,25,27,29],[0,1,2,3,5,8,9,10,11,12,13,16,17,18,19,22,23,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 37 37 (Nat.pow 2 22 - 1) 10 22 (Nat.pow 2 22) (mkRep 22 10) (Nat.pow 2 220 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,4,1,2,5,8,3,9,6,7,10,12,11,14,16,21],[17,19,20,24,15,38,18,40,41,39,37,13,22,27,26,55],[64,23,63,43,42,44,69,54,56,58,31,51,61,46,70,47],[48,50,52,53,57,25,62,60,49,45,68,29,59,66,65,32],[30,82,34,73,71,35,72,67,28,80,83,84,86,89,90,92],[91,94,93,101,105,106,107,116,36,114,121,118,97,98,113,122],[117,96,95,88,119,87,110,111,109,104,108,103,33,75,123,77],[85,78,79,76,124,74,125,102,100,81,99,112,120,115]]
def s30_d_4 : List (List Nat) := [[w96,w132,w185,w220,w346],[w96,w153,w170,w220,w306],[w112,w185,w287,w306,w346],[w134,w185,w220,w287,w346],[w154,w170,w220,w287,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 5 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w13,w96,w185,w220,w287,w306],[w13,w158,w216,w220,w287,w306],[w15,w132,w185,w220,w287,w346],[w15,w153,w170,w220,w287,w306],[w52,w83,w195,w306,w346],[w52,w116,w185,w195,w306,w346],[w52,w185,w195,w306,w346,w363],[w63,w91,w185,w287,w306,w346],[w70,w185,w220,w287,w306,w346],[w80,w185,w220,w287,w306,w346],[w83,w195,w244,w287,w306,w346],[w83,w220,w244,w287,w306,w346],[w86,w220,w275,w287,w306,w346],[w93,w173,w287,w306,w346],[w93,w174,w287,w306,w346],[w96,w153,w185,w220,w306,w346],[w96,w170,w185,w220,w287,w306],[w96,w185,w220,w267,w306,w346],[w96,w185,w220,w275,w306,w346],[w113,w170,w185,w195,w287,w346],[w132,w185,w216,w220,w287,w346],[w153,w170,w216,w220,w287,w306],[w154,w185,w220,w287,w306,w346],[w170,w185,w195,w287,w334,w346],[w170,w185,w220,w277,w287,w306],[w170,w220,w287,w329,w346],[w174,w220,w267,w287,w306,w346],[w185,w193,w287,w296,w306,w346],[w185,w195,w244,w287,w306,w346],[w185,w195,w247,w287,w306,w346],[w185,w195,w253,w287,w306,w346],[w185,w195,w278,w306,w346],[w185,w220,w238,w287,w306,w346],[w185,w220,w240,w275,w306,w346],[w185,w220,w244,w287,w306,w346],[w185,w220,w259,w287,w306,w346],[w185,w220,w287,w289,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 5) (nx := s30_x_4) (decHints s30_P 68 [0x9bfcfc7bdb188cb7,0x32329b2cfcfc111e,0xbababfb0441177eb,0xdb299ab7bfb2036,0x14eb117b7b3e0c6b,0x4333e7d1f1770e6b,0x411]) s30_cfg (s30_l_4) s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5 : 37 = s30_d_5.length := by decide +kernel
def s30_d_6 : List (List Nat) := [[w13,w93,w185,w287,w306,w346],[w13,w158,w220,w287,w306,w346],[w13,w185,w195,w287,w306,w346],[w13,w185,w216,w220,w287,w306],[w13,w185,w220,w275,w287,w306],[w15,w93,w185,w287,w306,w346],[w15,w153,w185,w220,w287,w306,w346],[w15,w158,w185,w220,w287,w306,w346],[w15,w170,w185,w220,w287,w306],[w15,w185,w220,w267,w287,w306,w346],[w17,w74,w185,w220,w287,w306,w346],[w17,w170,w185,w220,w287,w306],[w43,w170,w220,w287,w306,w346],[w52,w185,w195,w306,w346],[w59,w185,w220,w275,w287,w306,w346],[w59,w185,w220,w287,w306,w346],[w63,w185,w220,w275,w287,w306,w346],[w74,w170,w220,w287,w306,w346],[w74,w185,w195,w287,w306,w346],[w74,w185,w220,w275,w287,w306,w346],[w79,w185,w220,w287,w306,w346],[w83,w185,w195,w287,w306,w346],[w83,w185,w220,w287,w306,w346],[w83,w195,w287,w306,w346],[w83,w220,w287,w306,w346],[w91,w185,w220,w275,w287,w306,w346],[w93,w170,w185,w287,w306,w346],[w93,w185,w195,w306,w346],[w93,w185,w216,w287,w306,w346],[w93,w185,w235,w287,w306,w346],[w93,w185,w287,w306,w346,w360],[w96,w185,w220,w287,w306,w346],[w104,w185,w195,w287,w306,w346],[w104,w185,w220,w275,w287,w306,w346],[w113,w185,w195,w287,w346],[w113,w185,w220,w287,w346],[w116,w185,w195,w287,w306,w346],[w116,w185,w220,w287,w306,w346],[w123,w153,w185,w220,w287,w306,w346],[w125,w185,w220,w287,w306,w346],[w132,w185,w220,w287,w346],[w135,w153,w185,w220,w287,w306,w346],[w135,w185,w220,w287,w306,w346],[w145,w185,w220,w275,w287,w306,w346],[w151,w185,w220,w275,w287,w306,w346],[w151,w185,w220,w287,w306,w346],[w153,w170,w220,w287,w306,w346],[w153,w185,w216,w220,w287,w306,w346],[w153,w185,w220,w287,w306,w346,w362],[w158,w185,w216,w220,w287,w306,w346],[w162,w220,w287,w306,w346],[w167,w220,w287,w306,w346],[w170,w185,w195,w220,w287,w306,w346],[w170,w185,w195,w287,w306,w346],[w170,w185,w216,w220,w287,w306],[w170,w185,w216,w220,w287,w306,w346],[w170,w185,w220,w275,w287,w306],[w170,w185,w220,w275,w287,w306,w346],[w171,w220,w287,w306,w346],[w172,w185,w220,w287,w306,w346],[w174,w185,w220,w287,w306,w346],[w174,w220,w287,w306,w346],[w185,w193,w220,w275,w287,w306,w346],[w185,w195,w287,w306,w346,w363],[w185,w195,w287,w306,w346,w364],[w185,w195,w287,w334,w346],[w185,w203,w220,w287,w306,w346],[w185,w209,w220,w306,w346],[w185,w216,w220,w267,w287,w306,w346],[w185,w216,w220,w275,w287,w306,w346],[w185,w216,w220,w287,w298,w306,w346],[w185,w220,w230,w287,w306,w346],[w185,w220,w235,w287,w306,w346],[w185,w220,w240,w287,w306,w346],[w185,w220,w247,w287,w306,w346],[w185,w220,w275,w287,w296,w306,w346],[w185,w220,w277,w287,w306,w346],[w185,w220,w278,w287,w306,w346],[w185,w220,w279,w287,w306,w346],[w185,w220,w287,w298,w342,w346],[w185,w220,w287,w299,w346],[w185,w220,w287,w300,w346],[w185,w220,w287,w306,w321,w346],[w185,w220,w287,w306,w335,w346],[w185,w220,w287,w310,w346],[w185,w220,w287,w311,w346],[w185,w220,w287,w329,w346],[w185,w220,w287,w334,w346],[w195,w257,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 37) (nx := s30_x_5) (decHints s30_P 1254 [0x10e02210e35e11e0,0x81e91100e10100,0xab001195e80e30e1,0xfd110e22e74e170f,0xe12b11e72210e611,0xe05119b9b1e70770,0x107fb0e70ab00552,0xb0e1220e10e00f0e,0xc0d043e045511774,0xb8b40e02242e31e1,0xeb326101410f4008,0x3e070f23188992cb,0xe00e0b6b6b1d1e6b,0x6687c806b7b00cb0,0xb4e0b110052d0232,0xe10b0e10b0b3e156,0xe82e12e82e7b0e80,0xe9b5e21e11e7b110,0x9cfc8cfc2de9bdba,0xe14b1100f00f32e2,0x1e4b22331e177001,0x11ac40114b14b1e1,0x1e1550e7b11e055,0x40e0110011001e2c,0xe10e020f771e32e1,0xc080f033440e0102,0x2332e13e41103d2b,0xe10e02e1010114e0,0x12e2b730f7712330,0x4002b7712b3c3c2e,0x332e12e41e19b9b4,0x10e02b0e090f5512,0xb02b2b77103c3c2e,0xd7712c3c3c2e10e2,0xbbdb1ebb7e4bb444,0x4ebb2b443c772c2e,0xebb75d7712c3c3c1,0x773c772c5ebb5e42,0x334e10014e0ac03b,0xe01e1007b7b11002,0x37e45e03e46e3223,0x31e3b3e0550e401e,0xb5e08b03b08b8b3e,0xb0e0773b3b3e31e3,0x8b8b6d8b0e08b08,0x14e328b23e1c0e,0x5b2332441e3b0e41,0x3b1e4fb8d3b7d00e,0x42e03b4c3bcc8b8b,0x30e7331e42e31e5b,0xe243e2400e70e5b3,0x4440f77dc1e23e47,0x43e20efe81e21e42,0x21e5b0e70011e21e,0x5b9c5b3e75b3e733,0x73322e5b4e70015b,0xc1105b5b1e75b1e,0x883320e1002e0b0c,0x10fe0c0b0b112e0b,0xf1e2a0feba0f9d,0x1e50f0e10c0c000f,0xd1e123321ead4004,0xbad260b0b04041ea,0x2210e31e14001e14,0xd911e02551e150f1,0xec110e83e155119b,0x2ec9d341b0f411cb,0x9201150f110c0c7d,0x8e600fe923ab1992,0x66e38e6de9ae63e3,0x12b104004410b45e,0xf0e16b6b06b6b89,0x12b0e40f332e141c,0xbdccd0e077112b0e,0xb5e055119b9b6b6,0xe6b7b00ec2e6b0b,0xe15510b0b3e06b8d,0xe14b114b23e10e20,0x4b4b55116b6b14b1,0x2de80e510b0b0ead,0xe14000e1be21e57e,0x15510b0e13e0b332,0x1e02e0b332e13e41,0x1e4112e0b7b7b2e1,0xd2e42e0b7b7b2e1,0xd4b5e517b7b7c5e4,0x7710e45c5b264c0d,0x23e6c8c6c5e76c40,0x6c333e73e01e4377,0xb77cd5e65e41e31e,0x1e0be61e40e20e39,0x3370e04e76e31e5b,0x22e303fe201fe077,0x5b0e3bcc2266231e,0x7e034022e3404c5b,0xe3b8b8e09e20022,0x3b3b3e31e3b08b00,0x2e2b102e1bbbb4e1,0xd31155bc6e3110e0,0xd22bc0e020f7e013,0x51d0101405c2e32e,0x21e51c1e41c1c2e4,0x14554b4e12e52233,0xe5223321e1fd1701,0xe06c6c001e6c4e02,0xe855331e51e31e50,0xe851e34e20e30e21,0x7e2de89e21e47e2d,0x64e30e61e9be21e5,0xce9be63e0663e0be,0x6de95e65e37e62e5,0x1e9bdce95e65e37e,0x39e6de95e65e37e6,0xb7e40e02b445e65e,0xf2ed0f9b1ed0fbe2,0x9b7740]) s30_cfg (s30_l_5) s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6 : 89 = s30_d_6.length := by decide +kernel
def s30_d_7 : List (List Nat) := [[w13,w185,w220,w287,w306,w346],[w15,w185,w220,w287,w306,w346],[w17,w185,w220,w287,w306,w346],[w19,w185,w220,w287,w306,w346],[w43,w185,w220,w287,w306,w346],[w46,w185,w220,w287,w306,w346],[w52,w185,w220,w287,w306,w346],[w54,w185,w220,w287,w306,w346],[w74,w185,w220,w287,w306,w346],[w93,w185,w220,w287,w306,w346],[w93,w185,w287,w306,w346],[w99,w185,w220,w287,w306,w346],[w104,w185,w220,w287,w306,w346],[w145,w185,w220,w287,w306,w346],[w153,w185,w220,w287,w306,w346],[w158,w185,w220,w287,w306,w346],[w170,w185,w220,w287,w306,w346],[w185,w195,w220,w287,w306,w346],[w185,w195,w287,w306,w346],[w185,w213,w220,w287,w306,w346],[w185,w216,w220,w287,w306,w346],[w185,w220,w267,w287,w306,w346],[w185,w220,w275,w287,w306,w346],[w185,w220,w287,w298,w306,w346],[w185,w220,w287,w306,w342,w346],[w185,w220,w287,w306,w346,w364],[w185,w220,w287,w306,w346,w367]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 89) (nx := s30_x_6) (decHints s30_P 944 [0x20e5450e00e51b55,0x1e5f1f31e5e1f0e5,0xe52e1bab9e1b02f2,0x998fb011eb71b1b1,0xe5db589981e5cb50,0x2f12f1e41b1b1e45,0x31e432f40e1c3e42,0x8c4e052f2443342f,0xbed0b0b30ac01c0,0x32d57e49c2e4550b,0xe562f0e508e51c3,0xe20e60e5a5540e50,0xb6621ea0b4d0b72,0x6623ea550b0b5d0b,0xe522aa1e52ea1e52,0x30e872f2e81b2e81,0xe57e2de83ae2420e,0x888e65e33e95de21,0x3e38e61e8ddee833,0x9982f2e91b2e9ae6,0x1e392f0e358e61e3,0x38e95e67e38e69e9,0x300fe9233224e64e,0xe938e26e36e26d23,0x65e30e9a2f2e91b2,0xe63e38e600fe927e,0xe0b2f00ebb6e05c,0xbb8e0c2f0e055e3,0x39e04c2e0cc02e30,0x34ae01e314d1dc1e,0xca04fe0d2f0e058e,0x39c0e330f6e32ea5,0x3a5ca1e01e31ea3e,0x3321ea20f3c0f2e,0xce032325ea0fb07c,0xf0e053e2e2f2e2aa,0x7e28e37e201fe0f2,0x30e003f00e5bbe03,0x1e35be0bcde0444e,0x3f444e01e35b553d,0x440e00e3440e00e1,0x86e01e403fe04400,0xe23778177e0f833,0x30c62e8423f1e041,0x60f143f20c26633f,0x5e1b73f63f51553f,0x1e1bf0f2e1b288aa,0xea08c001f06623ea,0xe20e90e03e862625,0xe83e28832e92299a,0xc011f00e95e28ab7,0x40b1e0410e5be20a,0xe92183f1212160f1,0xf1b1bcc1e1b2e81,0x1f0052e1bdd5e1bf,0x41f09987c01031f2,0xf61f89980ed5051f,0x400e4955815d5571,0xc02b2e41d410f41b,0x7021f03321ea404,0x2443393f31e402e4,0xa44a3f0e450e4b0f,0xe4220e60e45ca01e,0x2ea31eabc0e481f0,0x2bcdecb3f2b43772,0x2beb2b31f26621ea,0xf490f26c3f62a5ca,0x622ea6d1ea80f4d3,0x2338e21e408fe862,0xe45e2be33e2332,0x1f03b3b01f3e49d4,0x40cb5051f41f0301,0x40e30e4fd40e3b3e,0xe53e430f2e40e02,0xb53ba1f3b3391f00,0x21e60bfe8355b1f3,0x663e21e32d391f8e,0xdc4be0f61e2ae622,0x7d0d4b4b60fe3f4b,0x1f61f26621ea4b4b,0xd004f4f3f4bdb557,0x5a1f26623ea0bd48,0xe58e21e6220e53d5,0x6e208fe862551e20,0x5b1f0e2c1f1e2420,0x220e50e307fe235,0xfee600fe33e609fe,0x9fe050e614f2e6c1,0x2e53e33e57e081f0,0x6fe944ae322e524f,0xe33e5be6de37e60,0x22]) s30_cfg (s30_l_6) s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 27 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w185,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 27) (nx := s30_x_7) (decHints s30_P 42 [0xd1ba1b0d1bed1b6d,0xc1bfb1b8d1bdb1b7,0xd9c1ddc4d2daa4cc,0xfa8caecddabbd9d5,0xaccb7ccdaeba10]) s30_cfg (s30_l_7) s30_n_7 rfl (by decide +kernel)
def s30_x_8 := toC16 s30_d_8
theorem s30_n_8 : 1 = s30_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 18388478551653416912
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s31_B s14_B s14_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,6,7,8,9,10,11,12,13,14,15,20,21,24,25,26,27,28,29,30,31],[0,1,2,3,5,16,17,18,19,22,23])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w185,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0xfe0]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 1 = s31_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 18388243668481878576
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (5787213827046133840,3,[1,3,4],true) := mkSlice (w := 4) s32_B s2_B s2_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(281470681808895,5,[0,1,2,3],false),(1229782938247303441,3,[2,3,4],false),(5787213827046133840,3,[1,3,4],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
  · exact s32_s_3
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[]),(1,[(2,2,1)]),(1,[(2,3,0)]),(1,[(0,0,3)]),(1,[(0,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,9,11,13,20,21,24,25,26,27,28,29,30,31],[0,1,2,3,6,7,8,10,12,14,15,16,17,18,19,22,23])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 8 8 (Nat.pow 2 17 - 1) 15 17 (Nat.pow 2 17) (mkRep 17 15) (Nat.pow 2 255 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,2,1,3,6,5,8,12,11,13,10,15,16,17,9,4],[18,7,14,20,19]]
def s32_d_3 : List (List Nat) := [[w243,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 1 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w9,w19,w220,w287,w306],[w11,w19,w220,w287,w306],[w19,w93,w185,w287,w306],[w19,w127,w220,w287,w306],[w19,w158,w220,w287,w306],[w19,w185,w195,w287,w306],[w33,w185,w220,w287,w306],[w52,w185,w195,w306,w346],[w93,w127,w287,w306,w346],[w93,w185,w267,w306,w346],[w127,w195,w287,w306,w346],[w185,w209,w220,w306,w346],[w185,w220,w287,w306,w355]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 1) (nx := s32_x_3) (decHints s32_P 3 [0x654]) s32_cfg (s32_l_3) s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 13 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w19,w185,w220,w287,w306],[w52,w185,w220,w287,w306,w346],[w93,w185,w220,w287,w306,w346],[w93,w185,w287,w306,w346],[w99,w185,w220,w287,w306,w346],[w127,w220,w287,w306,w346],[w158,w220,w287,w306,w346],[w185,w195,w287,w306,w346],[w185,w220,w267,w287,w306,w346],[w185,w220,w287,w306,w342,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 13) (nx := s32_x_4) (decHints s32_P 60 [0xb28b03a9872263b,0x4b112b4b4b1b12e0,0x1b5b5502e39b1a4b,0xb5b0e07411443385,0x2302b96b0b1106b6,0x7b]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 10 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w185,w220,w287,w306,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 10) (nx := s32_x_5) (decHints s32_P 32 [0x3e293037b1e12e0,0xb0e20702b08a110b,0x265e213b11]) s32_cfg (s32_l_5) s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 1 = s32_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def stop_T : Nat := 18388243668492402896
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12),(4,8,24),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,1,3,4,5],true) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,9,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,3,4,5],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,3,4,5],true) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (93823560602965,4,[1,2,3,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,2,3,5],false) := mkSlice (w := 17) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3472328296227680304,5,[0,3,4,5],true) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,1,3,5],true) := mkSlice (w := 20) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (71776119077928960,5,[0,1,2,5],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (281470681743360,5,[0,1,2,3],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (9799982325021313024,4,[2,4,5],false) := mkSlice (w := 11) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1229782937960972288,3,[2,3,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (45036683478958240,3,[1,5],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11529390970613309440,4,[1,4,5],false) := mkSlice (w := 13) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (5787213825698693120,3,[1,3,4],true) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (730144440490,4,[1,2,5],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (186916976765440,4,[1,2,5],false) := mkSlice (w := 9) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (187647121162240,3,[1,2,3],false) := mkSlice (w := 33) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (808464432,3,[0,3,4],true) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (224300372118528,4,[0,2,5],false) := mkSlice (w := 10) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (56294136348672,3,[0,2,3],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1030792151280,4,[0,1,5],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (67553994426286080,4,[0,1,5],true) := mkSlice (w := 20) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (263882790727680,4,[0,1,5],false) := mkSlice (w := 12) stop_B s23_B s23_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,8,[1,2,3,4,5],false),(3689348814741910323,7,[0,2,3,4,5],false),(17361641481138401520,8,[0,1,3,4,5],true),(281470681808895,9,[0,1,2,3,5],false),(18446462603027742720,6,[0,1,2,3,5],false),(18446744069414584320,7,[0,1,2,3,4],false),(2459565876494606882,4,[2,3,4,5],false),(5787213827046133840,5,[1,3,4,5],true),(93823560602965,4,[1,2,3,5],false),(12297641735351828480,5,[1,2,3,5],false),(3472328296227680304,5,[0,3,4,5],true),(17361376567555522560,5,[0,1,3,5],true),(71776119077928960,5,[0,1,2,5],false),(281470681743360,5,[0,1,2,3],false),(9799982325021313024,4,[2,4,5],false),(286331153,3,[2,3,4],false),(1229782937960972288,3,[2,3,4],false),(45036683478958240,3,[1,5],false),(11529390970613309440,4,[1,4,5],false),(5787213825698693120,3,[1,3,4],true),(730144440490,4,[1,2,5],false),(186916976765440,4,[1,2,5],false),(187647121162240,3,[1,2,3],false),(808464432,3,[0,3,4],true),(224300372118528,4,[0,2,5],false),(56294136348672,3,[0,2,3],false),(1030792151280,4,[0,1,5],true),(67553994426286080,4,[0,1,5],true),(263882790727680,4,[0,1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(18,[]),(26,[]),(7,[]),(24,[]),(23,[]),(28,[]),(15,[]),(21,[]),(20,[]),(17,[]),(10,[]),(1,[]),(5,[]),(19,[]),(25,[]),(16,[]),(1,[(2,2,3)]),(2,[]),(5,[(2,3,4)]),(7,[(2,1,2)]),(0,[]),(2,[(2,4,1)]),(5,[(2,2,1)]),(2,[(1,1,4)]),(5,[(0,1,2)]),(1,[(2,1,2)]),(1,[(0,0,4)]),(22,[]),(26,[(2,0,1)]),(0,[(0,0,1)]),(0,[(0,0,4)]),(3,[(0,1,2),(2,0,5)]),(2,[(2,2,3)]),(0,[(2,2,3)]),(24,[(0,0,2)]),(1,[(2,0,4)]),(3,[(2,2,1)]),(0,[(0,1,4)]),(2,[(2,0,1)]),(3,[(0,2,4),(0,0,4)]),(0,[(2,1,4)]),(5,[(1,1,3)]),(3,[(0,0,1),(2,2,5)]),(6,[]),(2,[(0,1,4),(2,2,3)]),(7,[(0,0,3)]),(3,[(0,1,2)]),(0,[(2,1,0)]),(2,[(2,0,1),(2,2,3)]),(5,[(2,3,1)]),(0,[(2,0,4)]),(4,[]),(24,[(2,0,1)]),(1,[(0,0,4),(2,2,3)]),(3,[(0,1,4),(0,0,4)]),(12,[]),(3,[(0,1,2),(0,0,4)]),(11,[]),(5,[(2,3,1),(2,2,5)]),(3,[(1,1,3)]),(3,[(2,2,1),(2,4,5)]),(5,[(0,2,3)]),(3,[(2,2,1),(2,0,4)]),(5,[(0,0,3)]),(5,[(0,1,2),(2,3,4)]),(3,[(0,3,4)]),(3,[(1,1,3),(0,4,5)]),(2,[(2,4,1),(2,2,3)]),(3,[(0,1,2),(2,4,5)]),(3,[(2,4,3)]),(3,[(0,2,4)]),(3,[(2,4,1)]),(3,[(2,0,4)]),(3,[(0,0,2)]),(3,[(2,3,1),(2,4,5)]),(3,[(2,2,1),(0,0,4)]),(0,[(0,0,1),(2,4,5)]),(2,[(2,2,3),(1,1,4)]),(3,[(2,1,3)]),(3,[(0,1,4)]),(3,[(0,0,4)]),(3,[(0,0,1)]),(3,[(2,0,4),(0,0,3)]),(3,[(2,0,1)]),(3,[(0,2,4),(2,0,4)]),(3,[]),(3,[(1,3,4)]),(3,[(2,2,4)]),(3,[(2,2,3)]),(3,[(2,0,3)]),(2,[(2,2,3),(2,1,4)]),(3,[(2,1,4),(2,0,5)]),(3,[(0,1,2),(1,1,4)]),(3,[(0,0,2),(0,0,4)]),(3,[(2,1,4)]),(3,[(2,3,1)]),(3,[(0,0,2),(2,1,4)]),(2,[(0,1,4)]),(3,[(0,0,3)]),(13,[]),(3,[(0,1,4),(2,2,1)]),(1,[(2,2,3),(2,0,4)]),(1,[(2,1,2),(1,3,5)]),(3,[(2,3,4)]),(3,[(0,1,3)]),(3,[(2,4,3),(2,0,5)]),(3,[(2,2,4),(0,0,4)]),(3,[(0,1,2),(2,2,3)]),(5,[(1,1,3),(2,5,4)]),(3,[(0,2,3)]),(3,[(2,3,1),(2,2,5)]),(0,[(0,0,4),(2,1,5)]),(3,[(0,1,4),(2,2,5)]),(3,[(0,1,2),(2,0,1)]),(3,[(2,0,3),(0,0,4)]),(3,[(2,0,1),(0,0,4)]),(5,[(2,3,4),(2,2,1)]),(26,[(2,0,2)]),(3,[(0,2,4),(2,0,5)]),(3,[(0,0,2),(0,4,5)]),(3,[(0,1,4),(2,0,4)]),(2,[(1,0,1)]),(3,[(2,0,4),(2,2,5)]),(0,[(0,1,4),(0,0,1)]),(3,[(1,1,4)]),(3,[(0,1,4),(2,0,5)]),(3,[(2,1,3),(2,4,5)]),(3,[(0,1,2),(2,0,4)]),(3,[(0,1,2),(2,4,1)]),(3,[(0,1,2),(2,2,1)]),(3,[(2,0,1),(2,4,5)]),(5,[(0,1,2),(2,2,3)]),(2,[(1,1,4),(0,2,3)]),(27,[(2,0,1)]),(3,[(2,0,1),(2,2,4)]),(3,[(2,2,4),(2,0,5)]),(3,[(0,1,4),(0,0,2)]),(3,[(0,1,2),(1,0,5)]),(3,[(0,0,4),(2,2,5)]),(3,[(0,0,1),(2,2,4)]),(5,[(2,3,0)]),(3,[(0,2,4),(2,0,1)]),(3,[(0,2,4),(0,0,1)]),(3,[(0,0,4),(2,1,4)]),(3,[(0,1,4),(2,2,5),(0,0,2)]),(3,[(2,1,3),(2,0,5)]),(3,[(0,1,2),(1,3,5)]),(3,[(0,0,2),(2,4,5)]),(3,[(2,0,1),(2,2,5)]),(28,[(2,0,1)]),(7,[(0,1,2)]),(3,[(0,2,4),(2,5,1)]),(3,[(0,0,2),(2,4,1)]),(3,[(0,1,2),(2,3,5)]),(3,[(2,0,4),(2,2,5),(0,1,2)]),(5,[(0,3,4),(2,2,1)]),(2,[(0,2,3),(2,1,4)]),(3,[(0,1,2),(1,0,5),(2,2,3)]),(3,[(0,1,4),(2,2,5),(0,2,4)]),(4,[(0,1,2)]),(11,[(2,0,1)]),(3,[(2,3,4),(2,0,5)]),(3,[(0,1,4),(0,3,4)]),(3,[(2,4,1),(0,2,4)]),(3,[(0,1,4),(0,2,4)]),(3,[(2,1,4),(0,2,3)]),(3,[(0,1,4),(0,2,3)]),(3,[(2,4,1),(2,2,5)]),(3,[(2,2,1),(2,1,4)]),(0,[(2,0,4),(2,1,5)]),(3,[(2,1,4),(2,2,5)]),(3,[(1,1,4),(0,2,5)]),(0,[(0,0,1),(1,4,5)]),(3,[(0,0,1),(2,4,5)]),(1,[(2,0,4),(2,1,2)]),(1,[(0,0,4),(2,1,2)]),(3,[(2,1,4),(2,0,5),(0,2,3)]),(3,[(2,1,4),(2,0,5),(2,2,1)]),(9,[]),(3,[(2,4,1),(0,0,4)]),(3,[(0,0,3),(2,1,4)]),(3,[(2,1,4),(2,3,5)]),(3,[(2,1,4),(1,3,5)]),(3,[(1,1,4),(0,0,2)]),(3,[(0,0,3),(0,1,4)]),(3,[(0,0,1),(2,2,1)]),(3,[(2,0,4),(2,3,5)]),(3,[(2,0,4),(1,3,5)]),(3,[(0,0,2),(2,3,5)]),(3,[(0,0,2),(1,3,5)]),(3,[(0,1,2),(1,0,5),(0,3,4)]),(3,[(0,1,4),(0,0,4),(0,0,2)]),(3,[(0,1,2),(2,2,3),(2,0,4)]),(3,[(0,1,2),(2,2,3),(0,0,4)]),(3,[(0,1,4),(2,2,5),(0,2,3)]),(3,[(0,1,2),(2,2,1),(0,0,4)]),(2,[(0,2,3)]),(0,[(0,2,3)]),(1,[(2,1,2),(2,2,3)]),(1,[(2,2,3),(2,1,5)]),(2,[(2,4,1),(0,2,3)]),(5,[(0,2,3),(2,2,1)]),(3,[(0,1,4),(2,2,5),(2,0,4)]),(3,[(0,0,4),(0,1,4),(2,2,6)]),(1,[(0,2,3),(0,0,4)]),(3,[(2,4,3),(1,0,5)]),(5,[(2,2,3)]),(3,[(1,1,3),(0,3,4)]),(3,[(2,3,2)]),(3,[(2,3,0)]),(3,[(2,0,3),(2,2,4)]),(3,[(0,2,4),(1,1,5)]),(3,[(2,1,4),(2,3,2)]),(3,[(0,1,4),(2,3,2)]),(3,[(0,1,4),(2,3,0)]),(3,[(2,0,4),(2,3,0)]),(0,[(0,1,4),(1,3,4)]),(3,[(0,2,4),(0,1,2),(2,4,6)]),(3,[(0,2,4),(2,0,1),(2,2,6)]),(3,[(0,0,4),(0,0,2),(2,1,4)]),(3,[(2,1,4),(2,2,5),(0,0,4)]),(3,[(0,0,2),(2,3,5),(2,1,4)]),(3,[(0,1,4),(0,0,2),(2,3,6)]),(3,[(2,0,1),(2,4,5),(0,1,2)]),(3,[(0,0,2),(1,3,5),(0,0,4)]),(20,[(0,0,1)]),(2,[(2,0,1),(0,2,3)]),(3,[(2,1,4),(2,0,5),(2,3,2)]),(8,[]),(3,[(0,1,4),(2,2,5),(2,3,2)]),(3,[(0,1,4),(2,0,4),(2,3,0)]),(3,[(0,0,4),(0,0,2),(0,1,4),(2,2,7)]),(3,[(0,0,2),(2,3,5),(0,1,4),(2,2,7)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,7,14,15,20,22,23,24,25,26,27,28,29,30,31,36,37,41,43,45,52,53,56,57,58,59,60,61,62,63],[0,1,2,3,5,8,9,10,11,12,13,16,17,18,19,21,32,33,34,35,38,39,40,42,44,46,47,48,49,50,51,54,55])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 234 234 (Nat.pow 2 33 - 1) 31 33 (Nat.pow 2 33) (mkRep 33 31) (Nat.pow 2 1023 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,3,5,4,7,12,13,6,9,14,11,8,17,20],[18,19,10,16,21,15,23,30,43,28,25,22,32,26,27,33],[40,52,34,38,35,29,45,37,50,42,31,44,24,48,53,59],[46,56,54,238,58,65,68,36,51,41,55,236,240,235,64,39],[47,234,49,237,243,117,244,62,77,67,60,109,239,242,91,342],[250,266,270,100,365,315,346,106,97,394,75,57,102,78,275,248],[262,245,247,249,251,252,277,263,264,265,268,273,253,319,290,66],[83,70,111,61,72,274,280,305,112,350,354,241,271,272,103,369],[254,330,283,256,257,255,258,282,261,267,278,269,260,295,300,301],[314,331,353,356,321,329,335,327,336,363,141,357,326,63,96,79],[399,461,151,351,355,337,338,291,287,284,276,259,246,279,292,294],[293,320,132,306,299,304,307,310,311,323,334,328,343,344,345,364],[367,341,388,324,140,573,108,422,76,469,496,69,92,73,88,90],[89,84,74,81,80,71,86,118,281,381,370,349,285,150,145,286],[347,298,134,296,297,303,302,309,312,313,339,340,333,316,352,317],[318,322,288,289,156,358,373,361,362,366,371,375,325,85,105,104],[391,478,413,527,474,454,462,463,101,113,494]]
def stop_d_5 : List (List Nat) := [[w19,w94,w153,w175,w220,w306],[w19,w111,w185,w287,w306,w368],[w111,w185,w287,w298,w306,w368],[w133,w185,w220,w287,w298,w368],[w185,w195,w207,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 5 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w2,w4,w11,w19,w220,w287,w306],[w2,w11,w19,w219,w220,w287,w306],[w2,w19,w94,w185,w220,w287,w306],[w2,w52,w113,w185,w195,w346,w368],[w2,w90,w185,w220,w287,w306,w346],[w2,w94,w185,w220,w267,w306,w346],[w2,w185,w195,w209,w306,w346,w368],[w2,w185,w206,w209,w220,w306,w346],[w2,w185,w209,w220,w281,w306,w346],[w3,w175,w185,w209,w220,w306,w346],[w4,w19,w153,w175,w220,w287,w306],[w5,w175,w185,w209,w220,w306,w346],[w10,w19,w180,w220,w287,w306,w368],[w16,w19,w94,w185,w220,w306,w368],[w16,w19,w180,w220,w287,w306,w368],[w19,w52,w83,w195,w306,w368],[w19,w52,w117,w185,w195,w306,w368],[w19,w52,w185,w195,w306,w368,w374],[w19,w62,w92,w185,w287,w306,w368],[w19,w69,w185,w220,w287,w306,w368],[w19,w76,w185,w220,w287,w306,w368],[w19,w83,w195,w245,w287,w306,w368],[w19,w83,w195,w276,w306,w368],[w19,w83,w195,w287,w306,w368,w371],[w19,w83,w220,w245,w287,w306,w368],[w19,w83,w220,w287,w306,w368,w371],[w19,w84,w220,w281,w287,w306,w368],[w19,w93,w179,w287,w306,w368],[w19,w93,w180,w287,w306,w368],[w19,w94,w153,w185,w220,w306,w368],[w19,w94,w175,w185,w220,w287,w306],[w19,w94,w185,w220,w267,w306,w368],[w19,w94,w185,w220,w281,w306,w368],[w19,w117,w185,w195,w276,w306,w368],[w19,w124,w185,w220,w281,w306,w368],[w19,w128,w180,w220,w287,w306,w368],[w19,w153,w175,w219,w220,w287,w306],[w19,w175,w185,w220,w283,w287,w306],[w19,w180,w220,w267,w287,w306,w368],[w19,w185,w194,w287,w297,w306,w368],[w19,w185,w195,w198,w287,w306,w368],[w19,w185,w195,w220,w284,w306,w368],[w19,w185,w195,w245,w287,w306,w368],[w19,w185,w195,w248,w287,w306,w368],[w19,w185,w195,w255,w287,w306,w368],[w19,w185,w195,w276,w306,w368,w374],[w19,w185,w195,w284,w306,w368],[w19,w185,w198,w220,w287,w306,w368],[w19,w185,w200,w220,w281,w306,w368],[w19,w185,w220,w239,w287,w306,w368],[w19,w185,w220,w240,w281,w306,w368],[w19,w185,w220,w245,w287,w306,w368],[w19,w185,w220,w255,w287,w306,w368],[w19,w185,w220,w287,w290,w306,w368],[w24,w83,w195,w287,w306,w368],[w24,w83,w220,w287,w306,w368],[w30,w180,w220,w287,w306,w368],[w33,w176,w220,w287,w306,w368],[w34,w185,w194,w220,w287,w306,w368],[w35,w83,w195,w287,w306,w368],[w35,w83,w220,w287,w306,w368],[w38,w185,w195,w306,w346,w368],[w52,w83,w195,w245,w306,w346,w368],[w52,w83,w195,w298,w306,w368],[w52,w83,w195,w306,w313,w368],[w52,w83,w195,w306,w346,w368,w371],[w52,w83,w195,w306,w355,w368],[w52,w113,w175,w185,w195,w346,w368],[w52,w117,w185,w195,w298,w306,w368],[w52,w117,w185,w195,w306,w313,w368],[w52,w117,w185,w195,w306,w355,w368],[w52,w185,w195,w198,w306,w346,w368],[w52,w185,w195,w245,w306,w346,w368],[w52,w185,w195,w255,w306,w346,w368],[w52,w185,w195,w298,w306,w368,w374],[w52,w185,w195,w306,w313,w368,w374],[w52,w185,w195,w306,w355,w368,w374],[w53,w83,w195,w306,w346,w368],[w53,w83,w220,w306,w346,w368],[w53,w185,w195,w334,w346,w368],[w53,w185,w220,w240,w306,w346,w368],[w53,w195,w257,w306,w346,w368],[w57,w157,w220,w287,w306,w346],[w58,w185,w209,w220,w306,w346,w368],[w62,w92,w185,w287,w298,w306,w368],[w64,w94,w185,w220,w306,w346,w368],[w66,w185,w220,w287,w346,w368],[w69,w185,w220,w287,w298,w306,w368],[w71,w83,w195,w306,w346,w368],[w76,w185,w220,w287,w298,w306,w368],[w82,w185,w209,w220,w306,w346,w368],[w82,w206,w209,w220,w306,w346,w368],[w82,w209,w220,w306,w346,w368],[w83,w106,w287,w306,w346,w368],[w83,w118,w287,w306,w346,w368],[w83,w195,w245,w287,w298,w306,w368],[w83,w195,w282,w306,w346,w368],[w83,w195,w287,w306,w357,w368],[w83,w220,w245,w287,w298,w306,w368],[w83,w220,w287,w306,w357,w368],[w83,w287,w306,w333,w346,w368],[w83,w287,w306,w340,w346,w368],[w84,w220,w281,w287,w298,w306,w368],[w85,w195,w287,w306,w346,w368],[w85,w220,w287,w306,w346,w368],[w87,w195,w287,w306,w346,w368],[w87,w220,w287,w306,w346,w368],[w89,w185,w220,w287,w306,w346,w368],[w93,w177,w195,w306,w346,w368],[w93,w179,w287,w298,w306,w368],[w94,w132,w185,w220,w306,w346,w368],[w94,w153,w175,w220,w306,w346],[w94,w175,w185,w220,w267,w306,w346],[w94,w185,w220,w271,w306,w346,w368],[w94,w185,w220,w287,w306,w352,w368],[w95,w185,w220,w281,w287,w306,w346],[w99,w185,w195,w284,w306,w346,w368],[w100,w185,w195,w287,w306,w346,w368],[w110,w185,w220,w287,w306,w346,w368],[w111,w185,w287,w306,w346,w368],[w113,w185,w195,w284,w306,w346,w368],[w114,w185,w195,w287,w306,w346,w368],[w115,w185,w220,w287,w306,w346,w368],[w119,w185,w209,w220,w306,w346,w368],[w124,w185,w209,w220,w306,w346,w368],[w133,w185,w220,w287,w306,w346,w368],[w141,w185,w209,w220,w306,w346,w368],[w143,w185,w209,w220,w306,w346,w368],[w144,w175,w209,w220,w306,w346,w368],[w152,w185,w209,w220,w306,w346,w368],[w153,w175,w209,w220,w306,w346,w368],[w175,w185,w195,w209,w306,w346,w368],[w175,w185,w206,w209,w220,w306,w346],[w175,w185,w209,w220,w281,w306,w346],[w178,w185,w209,w220,w306,w346,w368],[w180,w220,w287,w306,w355,w368],[w181,w185,w209,w220,w306,w346,w368],[w185,w188,w220,w287,w306,w346,w368],[w185,w189,w220,w287,w306,w346,w368],[w185,w190,w195,w287,w306,w346,w368],[w185,w191,w195,w287,w306,w346,w368],[w185,w194,w287,w297,w298,w306,w368],[w185,w195,w245,w287,w298,w306,w368],[w185,w195,w255,w287,w298,w306,w368],[w185,w195,w276,w306,w346,w368,w374],[w185,w201,w220,w281,w287,w306,w346],[w185,w207,w209,w220,w306,w346,w368],[w185,w207,w220,w287,w306,w346,w368],[w185,w209,w220,w284,w306,w346,w368],[w185,w220,w239,w287,w298,w306,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 5) (nx := stop_x_5) (decHints stop_P 310 [0x8d10112f7e0dfeb0,0xdf6e0df55e0df20,0xe7b3e0df7b7b4e,0xf580df9c0df7b3e,0x4b0e9c0e05e7b3d2,0xd60f60f03b0e9c0e,0x4b20f7d060f0e07,0x7d7d04b3b1e0112f,0x1e00ead24b4b4e7b,0x4b3b4b4b3b0ad22,0x3e21e01e27d7d1,0x1e01e20b03e24b4b,0xb007b223e61e03e2,0x7b7b00e7b1e070f7,0x2e7b1e07b03e7b0,0xe7b00e7b1e05e7b,0xdffa0df030101bd,0xf0b0df0b0df033fa,0x7b7b442202e40122,0x21e14427b7b4244,0xe21e0223e61e0440,0xf00eac3e021100f3,0x8b8b2244be23ec9,0xeac205e23e07b7b0,0x20e044207b7b0e42,0xe13e203e406eac8b,0xf76f3e9cab0e0661,0x3e4009e0df1e9c76,0xd3605d0660f8e0df,0x32320f00f4438d18,0xf80f07b8d337b08d,0xf0e04b4b00101c9,0xc0dfdc0df076fab0,0xab028d38dc9f3d]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w185,w220,w245,w287,w298,w306,w368],[w185,w220,w250,w287,w306,w346,w368],[w185,w220,w287,w290,w298,w306,w368],[w195,w254,w287,w306,w346,w368],[w195,w256,w287,w306,w346,w368],[w195,w257,w282,w306,w346,w368],[w206,w209,w220,w258,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 5) (nx := stop_x_5) (decHints stop_P 26 [0x36636337e20033ab,0x3e8b7b7b332e0df,0xc9f220]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 157 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w2,w11,w19,w220,w287,w306,w368],[w2,w19,w93,w185,w287,w306,w368],[w2,w19,w158,w220,w287,w306,w368],[w2,w19,w185,w195,w220,w287,w306,w368],[w2,w19,w185,w195,w287,w306,w368],[w2,w19,w185,w219,w220,w287,w306],[w2,w19,w185,w220,w281,w287,w306],[w2,w33,w185,w220,w287,w306,w368],[w2,w52,w185,w195,w306,w346,w368],[w2,w93,w185,w195,w306,w346,w368],[w2,w93,w185,w219,w287,w306,w346],[w2,w93,w185,w236,w287,w306,w346],[w2,w94,w185,w220,w287,w306,w346],[w2,w99,w185,w195,w287,w306,w346,w368],[w2,w99,w185,w220,w281,w287,w306,w346],[w2,w113,w185,w195,w287,w306,w346,w368],[w2,w158,w219,w220,w287,w306,w346],[w2,w185,w209,w220,w287,w306,w346,w368],[w2,w185,w209,w220,w306,w346,w368],[w2,w185,w219,w220,w267,w287,w306,w346],[w2,w185,w220,w231,w287,w306,w346],[w2,w185,w220,w236,w287,w306,w346],[w2,w185,w220,w287,w306,w336,w346],[w2,w185,w220,w287,w306,w353,w368],[w2,w185,w220,w287,w306,w355,w368],[w3,w185,w209,w220,w306,w346,w368],[w4,w11,w19,w185,w220,w287,w306,w368],[w4,w16,w19,w185,w220,w287,w306,w368],[w4,w19,w93,w185,w287,w306,w368],[w4,w19,w153,w185,w220,w287,w306,w368],[w4,w19,w175,w185,w220,w287,w306],[w4,w19,w185,w220,w267,w287,w306,w368],[w4,w43,w175,w220,w287,w306,w346],[w4,w93,w175,w185,w287,w306,w346],[w4,w132,w185,w220,w287,w306,w346,w368],[w4,w153,w175,w220,w287,w306,w346],[w4,w175,w185,w220,w267,w287,w306,w346],[w4,w185,w220,w287,w306,w352,w368],[w4,w185,w220,w287,w306,w355,w368],[w5,w19,w74,w185,w220,w287,w306,w368],[w5,w19,w145,w185,w220,w287,w306,w368],[w5,w19,w175,w185,w220,w287,w306],[w5,w33,w185,w220,w287,w306,w368],[w5,w74,w185,w220,w287,w301,w306,w346],[w5,w99,w175,w185,w220,w287,w306,w346],[w5,w167,w220,w287,w306,w346,w368],[w5,w185,w209,w220,w306,w346,w368],[w5,w185,w220,w270,w306,w346,w368],[w5,w185,w220,w287,w306,w322,w346],[w5,w185,w220,w287,w306,w324,w346],[w5,w185,w220,w287,w306,w336,w346],[w5,w185,w220,w287,w306,w352,w368],[w5,w185,w220,w287,w306,w353,w368],[w6,w83,w195,w287,w306,w346,w368],[w6,w83,w220,w287,w306,w346,w368],[w6,w92,w185,w220,w281,w287,w306,w346],[w6,w93,w185,w195,w306,w346,w368],[w6,w167,w220,w287,w306,w346,w368],[w6,w185,w194,w220,w281,w287,w306,w346],[w6,w195,w257,w287,w306,w346,w368],[w7,w33,w185,w220,w287,w306,w368],[w11,w19,w185,w219,w220,w287,w306,w368],[w12,w19,w220,w287,w306,w368],[w16,w19,w185,w219,w220,w287,w306,w368],[w18,w19,w185,w219,w220,w287,w306,w368],[w19,w43,w175,w220,w287,w306,w368],[w19,w52,w185,w195,w306,w368],[w19,w58,w185,w220,w281,w287,w306,w368],[w19,w58,w185,w220,w287,w306,w368],[w19,w62,w185,w220,w281,w287,w306,w368],[w19,w74,w175,w220,w287,w306,w368],[w19,w74,w185,w195,w287,w306,w368],[w19,w74,w185,w220,w281,w287,w306,w368],[w19,w75,w185,w220,w287,w306,w368],[w19,w78,w220,w287,w306,w368],[w19,w83,w185,w195,w287,w306,w368],[w19,w83,w185,w220,w287,w306,w368],[w19,w83,w195,w287,w306,w368],[w19,w83,w220,w287,w306,w368],[w19,w92,w185,w220,w281,w287,w306,w368],[w19,w93,w175,w185,w287,w306,w368],[w19,w93,w185,w195,w306,w368],[w19,w93,w185,w219,w287,w306,w368],[w19,w93,w185,w236,w287,w306,w368],[w19,w93,w185,w287,w306,w368,w372],[w19,w94,w185,w220,w287,w306,w368],[w19,w105,w185,w195,w287,w306,w368],[w19,w105,w185,w220,w281,w287,w306,w368],[w19,w107,w185,w220,w287,w306,w368],[w19,w117,w185,w195,w287,w306,w368],[w19,w117,w185,w220,w287,w306,w368],[w19,w121,w175,w185,w220,w287,w306,w368],[w19,w124,w185,w220,w287,w306,w368],[w19,w145,w185,w220,w281,w287,w306,w368],[w19,w152,w185,w220,w281,w287,w306,w368],[w19,w152,w185,w220,w287,w306,w368],[w19,w153,w175,w220,w287,w306,w368],[w19,w153,w185,w219,w220,w287,w306,w368],[w19,w161,w220,w287,w306,w368],[w19,w167,w220,w287,w306,w368],[w19,w171,w175,w220,w287,w306,w368],[w19,w175,w185,w195,w220,w287,w306,w368],[w19,w175,w185,w195,w287,w306,w368],[w19,w175,w185,w219,w220,w287,w306],[w19,w175,w185,w219,w220,w287,w306,w368],[w19,w175,w185,w220,w281,w287,w306],[w19,w175,w185,w220,w281,w287,w306,w368],[w19,w177,w220,w287,w306,w368],[w19,w178,w185,w220,w287,w306,w368],[w19,w180,w185,w220,w287,w306,w368],[w19,w180,w220,w287,w306,w368],[w19,w184,w220,w287,w306,w368],[w19,w185,w194,w220,w281,w287,w306,w368],[w19,w185,w195,w276,w306,w368],[w19,w185,w195,w287,w306,w346,w368,w374],[w19,w185,w195,w287,w306,w368,w374],[w19,w185,w195,w287,w306,w368,w375],[w19,w185,w200,w220,w287,w306,w368],[w19,w185,w209,w220,w306,w368],[w19,w185,w219,w220,w267,w287,w306,w368],[w19,w185,w219,w220,w281,w287,w306,w368],[w19,w185,w219,w220,w287,w301,w306,w368],[w19,w185,w220,w224,w287,w306,w368],[w19,w185,w220,w231,w287,w306,w368],[w19,w185,w220,w236,w287,w306,w368],[w19,w185,w220,w240,w287,w306,w368],[w19,w185,w220,w248,w287,w306,w368],[w19,w185,w220,w280,w306,w368],[w19,w185,w220,w281,w287,w297,w306,w368],[w19,w185,w220,w283,w287,w306,w368],[w19,w185,w220,w284,w287,w306,w368],[w19,w185,w220,w285,w287,w306,w368],[w19,w185,w220,w287,w306,w322,w368],[w19,w185,w220,w287,w306,w336,w368],[w19,w185,w220,w287,w306,w365,w368],[w19,w195,w257,w287,w306,w368],[w20,w185,w220,w287,w306,w368],[w21,w185,w220,w287,w306,w368],[w22,w185,w220,w287,w306,w368],[w23,w185,w220,w287,w306,w368],[w25,w93,w185,w287,w306,w368],[w25,w185,w220,w287,w306,w368],[w26,w185,w220,w287,w306,w368],[w27,w185,w220,w287,w306,w368],[w28,w185,w220,w287,w306,w368],[w29,w175,w185,w220,w287,w306,w368],[w29,w185,w220,w287,w306,w368],[w31,w185,w195,w287,w306,w368],[w31,w185,w220,w287,w306,w368],[w32,w185,w220,w287,w306,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 157) (nx := stop_x_6) (decHints stop_P 2123 [0x7e7b00a0e2ba1e2b,0x7b7b0e2b0ea8d0df,0xe015517b7b60f20f,0xe0201e7b2e04e4b1,0x200a3e2b2200e4b1,0x9f3b22002209ea2e,0x32f13b003b3b6bd,0x112f12f012f12f4b,0xe23b4ba3f0e4b155,0x4b9e7b4bb3f4b4b2,0x12f12f0020e4b24b,0xbab020f2e06b2200,0x12f00f0e12f1e0a,0x12f12fae7b0e4b11,0x2e001f1e2b6b6b22,0x20001f01f3e2b7e2,0xe30e01103022002,0xe1c0df11e01b3c3f,0xe300333e010f1e00,0xfa0dffa0df80f001,0x4e60e01b1b030e0,0x330e01e22eab10e,0xecd0e044004e60,0xd5d00441e00e5d2e,0xe5d001e5d00b05,0xf5d1e61ebb3e5d1e,0x11fbb1ecd5dd3fd3,0xfbc0dfbc0df5d5d,0xb10f2e3f10386f00,0x11396f121f260b60,0xf60b10f22312f3f,0xe5d1e6008e67b8,0xe71df114de9f1130,0xd4d21f010f0b6330,0xea5e0c71df114d04,0xf004d4da00ec9f4,0x4e611f3e04d04f01,0xd4e6008d606006ea,0xe600bb603e6001e5,0x1e20e06601e64e22,0xe02e67e2b4e24e6,0xfe7b0e00e4b1e2,0x4d1e2002200e4b,0x4d1b1b001b14df9f,0x2e16d6d14d1e10e0,0x2b8e14d4d114d90f,0x2199160feb4b012b,0xe03b0e515d0df42f,0xe031f113b52f03b3,0x223b00a0f03b0e53,0xf1e7d3e0b0f4b04b,0x1e06b6bebeb9c014,0x22124f007d0e0b0f,0xe0b0e60e0aa661,0x4000e0b1e00b0b0e,0xf11e04405e40e02e,0xd0df40103224761d,0xdf1e41e08e42266e,0x63662e0600b0fcd0,0xe0b006e50b0b110e,0xe34f44f034f6e01,0x31f31f007e531f11,0xb006b54f1e00e34f,0x24b4b223b003b4b4,0x22e4b4e7b6b7d6b2,0x3b1e21e91e20e4b2,0xf1e2996e201f3b00,0x33ebeb431e201f01,0x41e27e93e41e262f,0x71df004d991e21e,0xe0411b001b142e1,0x1b8e14114d62f5e1,0x993e21eab6e2443e,0x22990e22e44e22e4,0x20e4002299ae20e4,0xbce7b2e8b1e299ae,0xe93e41e2991e11e0,0xb0b3991e11e41e27,0xe33e8b30e0ba6f0,0xe23eac0b64f0b0b,0xbb6f0b0b347eac8b,0xe0b07eac2e8b30e0,0xb0108b60af42eac3,0x1e8b141f015e01b1,0xe01e1abab02e23e1,0x4e28eac1e030b0b3,0xbbb0b2b71df600ea,0x381df8b8b224e8b0,0x4581df28b0e28b8b,0xb20045e20024eab4,0x9e21e0c6f001f6e2,0xb12b11e200221e2b,0xfe2b20f4b07d0df2,0xf91915e95e57e911,0x5ab3b2e572f16d0d,0xe04ea6c0df2b2b51,0x22003e7b1e0a1e22,0xae005fe15c0df110,0xf92f7c0df1be082f,0xb24b222e051f7c0d,0xae23b000e4b5e7b4,0xa2f3b00e24b21e4b,0xe04b1e00e6b4e9c,0xb1e02204b0e06b6b,0x8e28e54b4b004b4,0xb02e4b0e0b2fadad,0xe6f174f0d6f3e04,0xe70df04b51514b4b,0x7e02e4b3e3be70df,0xfe2b4b4b04b04b4b,0xb9e7b5e95e57e911,0xbf6fadad4b6e20e4,0xb1e024b24b9e24b4,0x6b6b4bae21e4b7e7,0x4b5e20e020e01af,0x3b4b7b2af7b2204b,0x7b0e1c84f2e70f1e,0x22e4b0e22af7b2af,0xb3ba4f4b94f4b7b2,0x70f70f225e3b70f3,0x7b27b27b2e70f82f,0x1c1c2e7b2e3d7b3d,0xe70f00e23d7b3d7b,0x4f4b07f4b7b007b3,0x1e21e3b1e03e70fb,0xc4f3b07b07b1e70f,0x24e05e7ba2f0bc12,0xfe51e4b8e24e4b00,0x3b9e03b3bae01109,0x6b6b0e3b4e51e01e,0xa0f4e53e01ebc3e0,0xe01ebc5e0a0f0bc0,0xa0f0e0ad4e5bcbc3,0xa0fd4fa0f0e0a0f0,0x513e03e31f0e0a0f,0x4b3af3afbc72f51,0x13b3b1ebc0e3b4b0,0xfd2fbcc2f0110100,0x2fa0fa0fbc1e3b00,0x3b1e06e5bc61fbce,0xb6b01e3b2e0bd110,0x3b0c4fbcbc110e06,0x1e9559e910019e2b,0x4bababe4fbd5151,0x1001bd110adad4b0,0xbd3b3bad3bbd2e3b,0xbabab5151bdbd51f,0xe3b0adad4b4b004,0x3bbd0e3b10010110,0x6b00bdbd3b3bad,0x4b003b7e7b7d0e4b,0x3b03b2f2f9e20e,0xe4b3e7b4b22f2f,0x4b6e7b4e20e4b3b0,0x1f2e24e4b223e04b,0x271f24b23b22b0f7,0x25e07e211fe2bc2f,0xe25e07e211fe2b5e,0xa2e9c3ea2b2b1005,0x7b9c9c7b7b3e2b2e,0xb003b3b4b4af3b7b,0x7d7d07d7d4b24b03,0x23b4bf4f0e4b7e7b,0xd004b4b1e20e4b8e,0xf0c0df9c022007d7,0xd007d5e06b6b0c0d,0xd2f0e7d0e071f1e7,0x116b6b4b03b3e07d,0x4b4b4e20e4b0e7b2,0xd7d221e4b24b4b22,0x4b2f2f2e26b6b227,0x11e6b1bfe7b6b6b2,0xe23b000e4b5e7bbe,0x51510e4b0e20e4ba,0x4b1e01e81f4b004b,0x1e6b0e02e4b8e02e,0x42f2e9c17f9c0e4b,0x6b81f81f9c9c4b9c,0xb05f002e4b1e3b1e,0x4f5e3b52f2e3b1e6,0xb1bfe7b5e6b4b002,0xbd61f015f2be11e6,0xe7b9e1553e13b03f,0xdf1e1000fe7b84f1,0xe1e4f8c0df27f8c0,0xad1ab5154a71df4b,0xbab27f22f0a0dfad,0xb04b04b3b3b5151a,0x2fad3bad0e3b22f3,0xb3b01013e22f92f2,0x3badad3e03b05e53,0x53b3b1e01e22f0e0,0xebc6e01ebd1e05e,0xbdc4f00ad1e00ebd,0x2f112215e027fe7b,0x2e03b061f100ebce,0x991e0be2b03b01,0x9e100111e0beabe9,0xbcbc0a0f8e03e5,0xbbcbc3e01ebc0a0f,0x7e24b3e20e70fde7,0xf04b4b6b6b74f6e0,0xf0e0b2f7e03e52e6,0xffe7b2e0113f1174,0x1513b003f5e15e01,0x14f04b04b81f81f5,0x1e3b31f31f2e3b6b,0xb100110011e6b31f,0x3b03b6b6bde7b6b6,0xe26b6b22b3f232f0,0x1e22f4e05e56b6,0x1e01e6b0e022f22f,0x29e2b6b6b000e6b1,0x3e022be2bbe23e02,0xe7b9e13e0de7bbe2,0x1e3b1e200223b04f,0xe07e216fe2b0afe2,0x5e07e216fe2b5e25,0x25e07e214fe2b5e2,0xe25e07e214fe2b5e,0xb02fe2ae1b0afe55,0x2b1e004fe1b14fe2,0xe2b5e25e07e214fe,0xfe2b5e25e07e214f,0xb5e2b5e25e07e216,0xe4b3e208e20e00e4,0xe07e214fe2b22001,0x3b3b1e208fe95e25,0xbbe21e3b1e200ae2,0x2b5e25e07e216fe2,0x5e25e07e214fe]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w33,w93,w185,w287,w306,w368],[w33,w175,w185,w220,w287,w306,w368],[w33,w185,w195,w287,w306,w368],[w33,w185,w220,w281,w287,w306,w368],[w33,w185,w220,w287,w306,w336,w368],[w34,w185,w220,w281,w287,w306,w368],[w34,w185,w220,w287,w306,w368],[w35,w93,w185,w287,w306,w368],[w35,w185,w195,w220,w287,w306,w368],[w35,w185,w195,w287,w306,w368],[w37,w185,w195,w306,w346,w368],[w37,w185,w209,w306,w346,w368],[w38,w185,w220,w287,w306,w346,w368],[w41,w185,w220,w287,w306,w346,w368],[w43,w94,w185,w220,w287,w306,w346,w368],[w43,w175,w219,w220,w287,w306,w346],[w45,w185,w220,w287,w306,w346,w368],[w46,w177,w220,w287,w306,w346,w368],[w46,w185,w209,w306,w346,w368],[w47,w185,w220,w287,w306,w346,w368],[w49,w185,w220,w287,w306,w346,w368],[w50,w185,w220,w287,w306,w346,w368],[w51,w64,w185,w220,w287,w346,w368],[w52,w83,w185,w195,w306,w346,w368],[w52,w83,w195,w306,w346,w368],[w52,w113,w185,w195,w346,w368],[w52,w117,w185,w195,w306,w346,w368],[w52,w175,w185,w195,w306,w346,w368],[w52,w180,w220,w287,w306,w346,w368],[w52,w185,w195,w306,w346,w368,w374],[w52,w185,w195,w306,w355,w368],[w52,w185,w195,w334,w346,w368],[w52,w195,w257,w306,w346,w368],[w53,w74,w185,w220,w287,w306,w346,w368],[w53,w153,w185,w220,w306,w346,w368],[w53,w185,w195,w220,w306,w346,w368],[w53,w185,w195,w306,w346,w368],[w53,w185,w220,w281,w306,w346,w368],[w55,w64,w185,w220,w287,w346,w368],[w55,w83,w195,w287,w306,w346,w368],[w55,w83,w220,w287,w306,w346,w368],[w55,w102,w185,w220,w287,w346,w368],[w55,w113,w185,w195,w287,w346,w368],[w55,w113,w185,w220,w287,w346,w368],[w55,w129,w185,w220,w287,w346,w368],[w57,w185,w220,w287,w306,w346],[w58,w99,w185,w220,w287,w306,w346,w368],[w58,w185,w220,w281,w287,w298,w306,w368],[w62,w92,w185,w287,w306,w346,w368],[w62,w185,w220,w281,w287,w298,w306,w368],[w64,w92,w185,w220,w287,w306,w346,w368],[w64,w105,w185,w220,w287,w306,w346,w368],[w64,w185,w194,w220,w287,w306,w346,w368],[w64,w185,w219,w220,w287,w306,w346,w368],[w65,w185,w220,w287,w306,w346,w368],[w69,w185,w220,w287,w306,w346,w368],[w74,w129,w220,w287,w306,w346,w368],[w76,w185,w220,w287,w306,w346,w368],[w77,w185,w220,w287,w306,w346,w368],[w83,w195,w242,w287,w306,w346,w368],[w83,w195,w245,w287,w306,w346,w368],[w83,w195,w287,w301,w306,w346,w368],[w83,w195,w287,w306,w318,w346,w368],[w83,w195,w287,w306,w346,w368,w371],[w83,w195,w287,w306,w346,w368,w376],[w83,w220,w242,w287,w306,w346,w368],[w83,w220,w245,w287,w306,w346,w368],[w83,w220,w287,w301,w306,w346,w368],[w83,w220,w287,w306,w318,w346,w368],[w83,w220,w287,w306,w346,w368,w371],[w83,w220,w287,w306,w346,w368,w376],[w84,w220,w281,w287,w306,w346,w368],[w90,w185,w220,w287,w306,w346,w368],[w92,w185,w285,w287,w306,w346,w368],[w93,w161,w287,w306,w346,w368],[w93,w165,w287,w306,w346,w368],[w93,w167,w287,w306,w346,w368],[w93,w175,w185,w195,w306,w346,w368],[w93,w175,w185,w219,w287,w306,w346],[w93,w175,w185,w236,w287,w306,w346],[w93,w175,w185,w287,w306,w346,w372],[w93,w177,w220,w287,w306,w346,w368],[w93,w177,w287,w306,w346,w368],[w93,w179,w287,w306,w346,w368],[w93,w180,w287,w306,w346,w368],[w93,w185,w195,w301,w306,w346,w368],[w93,w185,w200,w306,w346,w368],[w93,w185,w209,w306,w346,w368],[w93,w185,w231,w287,w306,w346,w368],[w93,w185,w237,w287,w306,w346,w368],[w93,w185,w240,w306,w346,w368],[w93,w185,w248,w287,w306,w346,w368],[w93,w185,w251,w287,w306,w346,w368],[w93,w185,w268,w306,w346,w368],[w93,w185,w274,w306,w346,w368],[w93,w185,w285,w306,w346,w368],[w93,w185,w287,w298,w306,w368,w372],[w93,w185,w287,w306,w319,w346,w368],[w93,w185,w287,w306,w322,w346,w368],[w93,w185,w287,w306,w324,w346,w368],[w93,w185,w287,w306,w336,w346,w368],[w93,w185,w287,w306,w343,w346,w368],[w93,w185,w287,w306,w348,w368],[w93,w185,w287,w306,w352,w368],[w93,w185,w287,w306,w353,w368],[w93,w185,w287,w306,w357,w368],[w94,w153,w185,w220,w306,w346,w368],[w94,w158,w185,w220,w287,w306,w346,w368],[w94,w175,w185,w220,w287,w306,w346],[w94,w185,w220,w267,w306,w346,w368],[w94,w185,w220,w281,w306,w346,w368],[w99,w124,w185,w220,w287,w306,w346,w368],[w99,w152,w185,w220,w287,w306,w346,w368],[w99,w153,w175,w220,w287,w306,w346,w368],[w99,w175,w185,w195,w287,w306,w346,w368],[w99,w175,w185,w220,w281,w287,w306,w346],[w99,w178,w185,w220,w287,w306,w346,w368],[w99,w185,w220,w284,w287,w306,w346,w368],[w100,w185,w220,w287,w306,w346,w368],[w101,w185,w220,w287,w306,w346,w368],[w103,w185,w220,w281,w287,w306,w346,w368],[w105,w185,w287,w293,w306,w346,w368],[w106,w185,w195,w287,w306,w346,w368],[w108,w185,w287,w306,w346,w368],[w113,w175,w185,w195,w287,w306,w346,w368],[w118,w185,w195,w287,w306,w346,w368],[w118,w185,w220,w287,w306,w346,w368],[w124,w185,w220,w281,w306,w346,w368],[w126,w185,w195,w306,w346,w368],[w128,w180,w220,w287,w306,w346,w368],[w129,w175,w185,w219,w220,w287,w306,w346],[w129,w185,w219,w220,w287,w306,w346,w368],[w130,w185,w220,w287,w306,w346,w368],[w132,w185,w219,w220,w287,w306,w346,w368],[w142,w185,w220,w287,w306,w346,w368],[w144,w185,w209,w220,w306,w346,w368],[w148,w185,w220,w287,w306,w346,w368],[w152,w185,w220,w281,w287,w298,w306,w368],[w153,w175,w219,w220,w287,w306,w346],[w153,w185,w209,w220,w306,w346,w368],[w155,w185,w220,w287,w306,w346,w368],[w159,w220,w287,w306,w346,w368],[w160,w220,w287,w306,w346,w368],[w161,w195,w220,w287,w306,w346,w368],[w161,w195,w287,w306,w346,w368],[w161,w219,w220,w287,w306,w346,w368],[w161,w220,w281,w287,w306,w346,w368],[w161,w220,w287,w301,w306,w346,w368],[w161,w220,w287,w306,w357,w368],[w164,w220,w281,w287,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 157) (nx := stop_x_6) (decHints stop_P 2069 [0x5e202fe02e20afe5,0x8e21e001f01f5e2b,0xe9220022001f3e20,0x200ae23b3b1e206f,0xb3e25e9be21e3b1e,0x5e201f01f2203b03,0x23e022be2b0e101f,0x200b037f3e25e9be,0x2b110b0b5e20b0b2,0xfe55e25e07e214fe,0x7e55e202fe02e20a,0xb2e05e8b47f8b2e0,0xe9001e8b4e0102e8,0xe200be257f1e204f,0xcee013e0be21e8b1,0xe517e05e2cde02c2,0x4fe10efe0113e00,0x5f441e29e93e41e2,0x93e43e24490e2442,0xaf4a44022441e29e,0xd7e65d03afc51df5,0x2000e5d3e63e05d5,0xea002244be93e41e,0x6d6d11e03e13300,0x18e02e13e01e6011,0xe62e004fe10efe01,0xe20e00e69e2b4e24,0xb8b2e0224ce95e45,0x4e267f12de9de138,0xe31e02c2c5e00e1,0x77f77f319d9d12e0,0x30303035e03387f,0x2e2c030ac0e02c0,0xd6af3d3d35f3d033,0xacac0030e0ac0ac3,0x8af397f33d7af7af,0x82f3d3d9af3dbe2c,0xf3d7af3d0ac0ac3d,0x13e2c5e1009fe17a,0xe2c1e1080f045f1e,0x7f442c2c10101e11,0x177f77f3003aafa,0xc77f4e2c19d9d110,0x91f3e051fbaf2c2,0xf11e01b3b7f0e32e,0x331e030e00e2c0d,0xe00b0df0b0df45f,0x44f9c000e32e00e3,0xc3040b0b081f0e9c,0xc2c0e9c0e30e02c2,0xc2c1010cafc7f442,0x7f0c77f2e2c03032,0x7f1010192f431df7,0x113e01b1b9d77f7,0xfe035f1e02e14e,0x1a7f34fc7f34f2e1,0xe1ae02c2c0cfe0be,0xe517e01e2c2e50,0xc3e02c00fe01e2c0,0x1ee90df06fe06e2,0xea6655f1063000d1,0xe10e60e10e60e15,0xe60e1002e102e144,0x4e10e40e16e6daf1,0x6a1f66ce107e11e4,0x1eaf12e64e166d7f,0xe15e64e4ee11e44e,0x30e6faf6229e4128,0xe2af65f2af0e26e4,0xaf43e244202e61c0,0xe030e60bf6007af7,0x1c0e3d1bf3d4e22,0x4e0103d3d43e01e6,0xe41002e16e4122e4,0xe45e11e22e010113,0xe10e031e010111,0xe02bf2e00e40e21e,0xf000fe108fe29e11,0x76f2204bf223033b,0xf5bf5e475f4476f2,0x8b8b085f5bfab0a2,0x23f1400123f0b200,0xe8b3e2de940041e2,0xe33e40b41100136,0x302ea013f95f44,0x1e300ea1e300ebeb,0x110013006e8b4400,0x4fe7f440e33e40b4,0xe50b0b114e8b2e05,0x1e2002e0b00eac0a,0xd32e0d30d3320e3,0x4eac6bfacac0e31e,0xd32e60eac340b0b,0xa0dfacac225e47e6,0xa5f8af1e0b1a0df1,0x4744f7f1e44e6a4f,0xb27eac44d7f4433e,0xd2320e3000e427b7,0x8e22e0d200d0d330,0x427bf1a0df221c1c,0x635e60d0d66320b2,0x2694fab1e397f33e,0x2402e8b003eab20b,0xe0b6e208f8b8b227,0xfabab221c1eab220,0x330033022abab57,0xb0b9eac2e0d30d33,0x37e60d34e67b7b40,0xdf1a0dfacac0042e,0x6b4fc41df0e0b1a0,0x30e40744b5f1e44e,0xb7b03eac1e4daf44,0x3d3d0301e300e407,0x1c1c6e22e00d0d3,0xe300b043d8bf3d0,0xab3302e66e0b0d0d,0xe0b03eab00b0607f,0xe0b4e2c5f1e07004,0xfabab001c1eab000,0xb40b1e48e6abab47,0x415fd5f4e0b40b40,0xd49e14e400340b0b,0xb0fb401403e11e48,0x6fe06e95e04405e0,0xfe205fe1b04fe90,0x510fe205fe1b1e51,0xe04e6000e24e01e,0x41e030e00e4c0df1,0x4001e45e06e4001e,0x3e01e41e00e40e04,0xe44e044001e40044,0x4401e0b003e401,0x1e30ebb06e103e3,0x301e11ebb8e141f1,0xe30ebb05e1341f1e,0x8fe305fe1bbe10cf,0xb9cd4f9c9c18f9c0,0x9c06fe305fe1b5eb,0xb2b0df52f0e2b0df,0x9e64e01b101105eb,0xe06eab1afe0118e5,0x110fe00e18e01e56,0x2fe13e012e004fe,0xafe004fe15e012e0,0x5e32e04e32e04e30,0x9e58e32e01e57e0,0x337e51e32e01e42e,0x91afe008fe91afe0,0x1e41e51afe004fe,0xf09bf2e5ab01e57e,0x9bf18f9bf0e0509b,0x53ed90df550e09bf,0x5ee26e44e019bf6e,0x23e403e5ee26e43e,0x501fe26e43e501fe,0x3e03e501fe26e43e,0x3e004fe906fe06e9,0xe1b04fe906fe06e9,0xe93e01e510fe205f,0xe1b04fe906fe06,0xf3af28f64e1b0044,0x8f0e6d3fd3f0e63a,0x31001c2f3af1e63,0x4e400e42265d0e60,0xd3f4438f46442e5d,0xdf44b1f43c3c445d,0x2e1bd2fcc0dfcc0,0xf6611fb1f6640044,0x3c0df44ac0dfac0d,0x4e2f3c0df443c0df,0x90df23f7e64e401e,0x61ff90df44f90dff,0xabf2eb3304bbbb4,0x8f332e5f330471df,0x1f33230bbf0140b4,0xb0058f440b3240b9,0xf330071df3323ebe,0x8f5e0e3fe71df3e9,0x6fdcdccea1e9f116,0xe144005e40030e08,0x441103e14411dc49,0x401e4010e400b08b,0xc5f8b07eabbe2004,0xbe21e00b0b0e08b,0x31671df05fe10afe,0xe27b45f40b91f332,0xe08b08f8b27eabb,0xb01fe24422000b0b,0xe2441e00b02e26ea,0xeeb4f2febbe0b0,0x65e1be302fe0113e,0xeb2e32e0d00be11e,0xb33ebeb3300e306e,0xe00e600f5f6005fe,0xe033ebeb1e0f5f32,0xe2eb2e206e2b5e20,0xdf28f141181df13,0xe01e4005eabbe0fd,0xcbf1e17e01100440,0x11e0100861df4d4d,0xae14e62e03e10dbf,0x676f2212eb05e100,0xdf4438f9e40e06e,0x5f1e17e04e171f0c,0x248f11e010e24d2e,0xcfe203fe14e69e,0x99e00cfe204fe99e,0x1e53e08e32e004fe,0x20e02e41e52e06e4,0x91e45e90003fe31e,0x3e46e54e43e00afe,0x48e90e428e6551e0,0x48e5ce43e0991e24,0xe604fe99e00cfe24,0x991e2448e90e428]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w164,w220,w287,w306,w346,w368],[w165,w220,w287,w306,w346,w368],[w166,w220,w287,w301,w306,w346,w368],[w167,w220,w281,w287,w306,w346,w368],[w167,w220,w287,w301,w306,w346,w368],[w169,w220,w287,w306,w346,w368],[w175,w185,w209,w220,w287,w306,w346,w368],[w175,w185,w209,w220,w306,w346,w368],[w175,w185,w219,w220,w267,w287,w306,w346],[w175,w185,w219,w264,w287,w306,w346],[w175,w185,w220,w231,w287,w306,w346],[w175,w185,w220,w236,w287,w306,w346],[w175,w185,w220,w283,w287,w306,w346],[w175,w185,w220,w287,w306,w336,w346],[w175,w185,w220,w287,w306,w353,w368],[w175,w185,w220,w287,w306,w355,w368],[w175,w185,w220,w287,w306,w357,w368],[w175,w220,w227,w287,w306,w346,w368],[w175,w220,w261,w287,w306,w346,w368],[w175,w220,w287,w306,w317,w346,w368],[w175,w220,w287,w306,w329,w346,w368],[w176,w220,w287,w306,w342,w346,w368],[w177,w195,w220,w287,w306,w346,w368],[w177,w195,w287,w306,w346,w368],[w177,w220,w281,w287,w306,w346],[w177,w220,w287,w306,w342,w346,w368],[w180,w220,w267,w287,w306,w346,w368],[w180,w220,w287,w306,w331,w346,w368],[w185,w186,w220,w287,w306,w346,w368],[w185,w190,w220,w287,w306,w346,w368],[w185,w192,w220,w287,w306,w346,w368],[w185,w194,w220,w281,w287,w298,w306,w368],[w185,w194,w220,w281,w287,w306,w346,w377],[w185,w194,w220,w287,w306,w345,w346,w368],[w185,w194,w220,w287,w306,w346,w366,w368],[w185,w194,w287,w297,w306,w346,w368],[w185,w195,w198,w287,w306,w346,w368],[w185,w195,w202,w287,w306,w346,w368],[w185,w195,w205,w287,w306,w346,w368],[w185,w195,w209,w306,w346,w368],[w185,w195,w211,w287,w306,w346,w368],[w185,w195,w212,w287,w306,w346,w368],[w185,w195,w220,w282,w306,w346,w368],[w185,w195,w220,w284,w306,w346,w368],[w185,w195,w220,w287,w306,w352,w368],[w185,w195,w220,w287,w306,w357,w368],[w185,w195,w221,w287,w306,w346,w368],[w185,w195,w223,w287,w306,w346,w368],[w185,w195,w227,w287,w306,w346,w368],[w185,w195,w231,w287,w306,w346,w368],[w185,w195,w232,w287,w306,w346,w368],[w185,w195,w245,w287,w306,w346,w368],[w185,w195,w248,w287,w306,w346,w368],[w185,w195,w255,w287,w306,w346,w368],[w185,w195,w264,w287,w306,w346,w368],[w185,w195,w282,w306,w346,w368],[w185,w195,w284,w306,w346,w368],[w185,w195,w287,w298,w306,w368,w374],[w185,w195,w287,w301,w334,w346,w368],[w185,w195,w287,w306,w324,w346,w368],[w185,w195,w287,w306,w332,w346,w368],[w185,w195,w287,w306,w333,w346,w368],[w185,w195,w287,w306,w336,w346,w368],[w185,w195,w287,w306,w340,w346,w368],[w185,w195,w287,w306,w346,w367,w368,w374],[w185,w195,w287,w306,w352,w368],[w185,w195,w287,w306,w357,w368],[w185,w195,w306,w320,w346,w368],[w185,w196,w220,w287,w306,w346,w368],[w185,w197,w220,w287,w306,w346,w368],[w185,w198,w220,w287,w306,w346,w368],[w185,w199,w220,w287,w306,w346,w368],[w185,w200,w220,w281,w306,w346,w368],[w185,w202,w220,w287,w306,w346,w368],[w185,w204,w220,w287,w306,w346,w368],[w185,w206,w209,w220,w306,w346,w368],[w185,w206,w220,w287,w306,w346,w368],[w185,w208,w220,w287,w306,w346,w368],[w185,w209,w220,w231,w306,w346,w368],[w185,w209,w220,w281,w306,w346,w368],[w185,w209,w220,w306,w346,w368,w373],[w185,w209,w306,w342,w346,w368],[w185,w210,w220,w306,w346,w368],[w185,w211,w220,w287,w306,w346,w368],[w185,w212,w220,w287,w306,w346,w368],[w185,w213,w220,w284,w287,w306,w346,w368],[w185,w219,w220,w271,w287,w306,w346,w368],[w185,w219,w220,w287,w306,w352,w368],[w185,w219,w220,w287,w306,w355,w368],[w185,w219,w220,w287,w306,w357,w368],[w185,w219,w232,w287,w306,w346,w368],[w185,w219,w264,w287,w306,w346,w368],[w185,w219,w287,w297,w306,w346,w368],[w185,w219,w287,w306,w340,w346,w368],[w185,w220,w226,w287,w306,w346,w368],[w185,w220,w228,w287,w306,w346,w368],[w185,w220,w231,w292,w306,w346,w368],[w185,w220,w234,w281,w287,w306,w346,w368],[w185,w220,w237,w287,w306,w346,w368],[w185,w220,w239,w287,w306,w346,w368],[w185,w220,w240,w281,w306,w346,w368],[w185,w220,w240,w287,w301,w306,w346,w368],[w185,w220,w241,w306,w346,w368],[w185,w220,w245,w287,w306,w346,w368],[w185,w220,w248,w267,w287,w306,w346,w368],[w185,w220,w249,w287,w306,w346,w368],[w185,w220,w251,w287,w306,w346,w368],[w185,w220,w252,w287,w306,w346,w368],[w185,w220,w255,w287,w306,w346,w368],[w185,w220,w260,w287,w306,w346,w368],[w185,w220,w262,w287,w306,w346,w368],[w185,w220,w266,w287,w345,w346,w368],[w185,w220,w268,w281,w306,w346,w368],[w185,w220,w269,w287,w306,w346,w368],[w185,w220,w272,w287,w306,w346,w368],[w185,w220,w273,w287,w306,w346,w368],[w185,w220,w281,w287,w301,w345,w346],[w185,w220,w281,w287,w306,w322,w346],[w185,w220,w281,w287,w306,w324,w346],[w185,w220,w281,w287,w306,w336,w346],[w185,w220,w281,w287,w306,w352,w368],[w185,w220,w281,w287,w306,w353,w368],[w185,w220,w281,w287,w306,w354,w368],[w185,w220,w281,w287,w306,w357,w368],[w185,w220,w287,w288,w306,w346,w368],[w185,w220,w287,w290,w306,w346,w368],[w185,w220,w287,w291,w306,w346,w368],[w185,w220,w287,w294,w306,w346,w368],[w185,w220,w287,w301,w323,w346,w368],[w185,w220,w287,w301,w330,w346,w368],[w185,w220,w287,w301,w334,w346,w368],[w185,w220,w287,w301,w341,w346,w368],[w185,w220,w287,w301,w345,w346,w368],[w185,w220,w287,w302,w342,w346,w368],[w185,w220,w287,w306,w315,w346,w368],[w185,w220,w287,w306,w316,w346,w368],[w185,w220,w287,w306,w319,w346,w368],[w185,w220,w287,w306,w325,w346,w368],[w185,w220,w287,w306,w326,w346,w368],[w185,w220,w287,w306,w328,w346,w368],[w185,w220,w287,w306,w332,w346,w368],[w185,w220,w287,w306,w333,w346,w368],[w185,w220,w287,w306,w337,w346,w368],[w185,w220,w287,w306,w338,w346,w368],[w185,w220,w287,w306,w339,w346,w368],[w185,w220,w287,w306,w343,w346,w368],[w185,w220,w287,w306,w344,w346,w368],[w185,w220,w287,w306,w347,w368],[w185,w220,w287,w306,w348,w368],[w185,w220,w287,w306,w349,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 157) (nx := stop_x_6) (decHints stop_P 1962 [0xfe204fe99e00cfe2,0xe61e57e002fe1b0c,0xe60e40ea03ea9e42,0x991e2448e90e428,0xcfe2448e5ae41e,0x1e5feb11304fe99e,0x1f0b42048f03abf1,0x1cbf4d4d62f58f09,0xaadbf3ea5e006f1,0x90febf091f04d2e,0xeeb00e43e6b1f65e,0xe03e6003e4002e40,0x1e41e01e40e00ea2,0x1e40e00e4001e600,0xe0b002e42e01e400,0xbaa0df440401e43,0xfdd0df0e43c3c3e4,0x5e43e206e22e614,0x43e204e2b4e24e60,0xce7b0e00e4b005e,0x1e2001e4b1e2b1e2,0xe43e204e2b4e24e6,0xe033001ea0330e05,0x1e30e033882e0331,0x842e03e41e09c9c0,0x21e2bf5f031e01e2,0xf031e00b8e22e00e,0xb6e20e00e21e2bf5,0xeb0030b2e01e0df2,0x81f2b8e22b4e022,0xa6331eec2bc6f2b0,0xf10112e65e1007e3,0x78f333e11e65e141,0x11e65e1341f02fe3,0x8be12e602fe30cfe,0x12e01e11ea04fe18,0xec6d6d100e11e05e,0xfab33003e1b1e31e,0xf30331ec0f0e1b0d,0x33eeb00e324f1b0d,0x81fab0e03e31e03,0x42e01eeb9c33f9c0,0x3e48e2b7e40e03e,0xbbf9eaeb11fbf9e,0x2111e0442e07e1ee,0x9c0df12f90df0d5f,0xdfbb0b9d0dfab0cf,0x37fab85f0b00bad0,0xe45f90df0b3b0df4,0xb403f0cf3e475f3,0xe30ed0f0e31e640b,0xfb1e633e6d0fd0f0,0x425eab110010063e,0x22e8ba3fab33c3f3,0x4efb2e18b11038b3,0x244e11e8b5e1008b,0x3e6220e30e21e30e,0xe13e2c22001e6ce9,0x2c7e11e010f091f9,0xe634322e609fe12e,0xe034222e6ee15e45,0x202e40e911004e45,0x1e8b1e100e16e8b2,0x11001e8b5e101011,0x3e6c70dfc70df6e6,0xf226030331e600e3,0x2e032fab005eabe3,0xe0102e61e53e06e3,0x441bf46e01e61e54,0xe06e41e53e0110e0,0x6004e33e02e41e52,0x26eab4e0101e603e,0x1e8b110e05e8b3e0,0x34e01e8b1e14e010,0x1e01e6ce93e6004e,0x40e06e6ee15e4ae6,0x60e02e455010e04e,0x1005e47e60d1e34e,0xf0e310a0df0a0df1,0x5e4ae6f6f871df87,0xf0e0df2e540b1100,0xdf2e3240e31e6b2,0x3e43c3c0e43e6da,0x3c10a0df0a0df110,0x4f971df33b7f303e,0x2e50e06e45e30e0f,0xdf8b8b0e00e40022,0xb8e18b8b64f8b581,0xafe11e8b5e1015ef,0x8e3c70dfc70df330,0x32efb4e32ec70df,0xe301e35eabf3f226,0xb90dfb3f1eb90df6,0xb0ab076f1eab5efb,0xf580df9eab580dfa,0xb3bab3e580df431d,0xe14e4abab01013ea,0x6e645e90e101eaf4,0x25e46e603fe92e40,0xf1e6ae91e425f43e,0x43e10e44e12e6f7,0x2e25e46e60e42ae1,0x5f40e0ae91e425f4,0x2e10e41e14e04b,0x1e201013b44028e1,0xfe91e65e90001fe3,0x90000fe265f1e20a,0xb1b1e00afe91e45e,0x104fe0de1b05fe01,0x2e08eab3e0ae20e5,0x2e33e00eab000b,0xe08eab3e02e32e6,0xfd0f3e306331e06,0x5eab110016e32e6d,0xd9fab33fb1e63660,0xeab3e04e1038b2e0,0x12e8b1e00b012e08,0xab4c4fab44009e41,0x1fe1038b308b030e,0x42e10b0b2e12e8b0,0xe02e22e6004e32e0,0xf0cbf5e04e60e513,0xf016f1cf88f0681d,0xb1b001b4d4d04feb,0x34304036e14dae11,0x2342e03e14be15e6,0x40e05e40e513e07e,0x6fe55e15e04200e,0xe121f58f04bf0e5f,0x101b01b10b1100b4,0x4fe57e13e000fe,0x1e103fe0ce107fe,0xa1e1be007fe103fe,0x42e003fe15e6342e,0xe40e05e40e51de23,0x1a2245d601010e00,0xc51df110e63e05af,0x34f5e0660e066e51,0xf00bcbc7e5bc110e,0xe46e54e45e034f34,0x1e03e41e01e41e03,0x1e4551e0be41e055,0xe400551e01e400bb,0x7e040e0441e54400,0xce16e47e0ce56e4,0x402040b0ee16e47e,0x1e32e6ee16e47e02,0xdf3316c6c11006e4,0xfc70df6e0b74ff71,0xb33001e0b2e3c70d,0xb6e6fbd0df2204e0,0xd30d0d001e460b0,0xe1de008fe3655f21,0xe37e60d1e34e604f,0x1df3316c6c110012,0xe47e01221301af08,0x336e56e47e0ce16,0x510e02e40e0ae36e,0x40e31e60e02e40e,0xc3c444e32e6eb2e3,0x3e402eeb11003e43,0xe26e56e47e04afeb,0x13e26e56e47e0553,0xe4110e05e267f22e,0x426e6991e20e4004,0x90e428e62247e90e,0xe13e43e05e14e08e,0x2e21e14e40e02e44,0xe2990e20e46e23e4,0xe2990e20e46e2443,0xe20e46e24422001,0x1669e90b0b28e699,0x448e90e428e6991e,0x48e90e428e6991e1,0x8e90e428e6991e14,0xae98e43e2991e144,0x302e64e0b0d0d2e3,0xf100116c6c110013,0x104045e0bd6f281d,0xe43e000fe11e0b2e,0x20013e0400228e5a,0xe53e11e01e13e042,0x5e05e13e04002245,0x41e041e23e1441e1,0x1e62e0360e0ae5ce,0x41e0ae5110d162e0,0xe0ae5ae43e0ae5ce,0xae5ce43e0ae5ae41,0x49e14e6ae5ce43e0,0x6fe15e20e406e16e,0x1e0ae96e45e21e00,0x43e05e2b9e21e022,0xe2ae5ce43e0ae5ce,0xcfe204fe99e00cf,0x9e00cfe204fe99e0,0x4fe9]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w185,w220,w287,w306,w350,w368],[w185,w220,w287,w306,w351,w368],[w185,w220,w287,w306,w354,w368],[w185,w220,w287,w306,w358,w368],[w185,w220,w287,w306,w359,w368],[w185,w220,w292,w306,w346,w368,w373],[w187,w220,w287,w306,w357,w368],[w195,w257,w287,w301,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 157) (nx := stop_x_6) (decHints stop_P 70 [0xfe204fe99e00cfe2,0xcfe204fe99e00c,0x99e00cfe204fe99e,0x5e3de008fe304fe,0xfe13e0113e01e57e,0x604fe99e00cfe204,0x2044a1f47e25e40e,0x443e20efb0df4242]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ stop_d_7_3)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 stop_l_7_3)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 458 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w19,w185,w220,w287,w306,w368],[w1,w93,w185,w287,w306,w346,w368],[w2,w19,w185,w220,w287,w306,w368],[w2,w46,w185,w220,w287,w306,w346,w368],[w2,w52,w185,w220,w287,w306,w346,w368],[w2,w93,w185,w220,w287,w306,w346,w368],[w2,w93,w185,w287,w306,w346,w368],[w2,w99,w185,w220,w287,w306,w346,w368],[w2,w158,w220,w287,w306,w346,w368],[w2,w185,w195,w220,w287,w306,w346,w368],[w2,w185,w195,w287,w306,w346,w368],[w2,w185,w213,w220,w287,w306,w346,w368],[w2,w185,w219,w220,w287,w306,w346],[w2,w185,w220,w267,w287,w306,w346,w368],[w2,w185,w220,w281,w287,w306,w346],[w2,w185,w220,w287,w306,w342,w346,w368],[w4,w19,w185,w220,w287,w306,w368],[w4,w43,w185,w220,w287,w306,w346,w368],[w4,w52,w185,w220,w287,w306,w346,w368],[w4,w93,w185,w287,w306,w346,w368],[w4,w153,w185,w220,w287,w306,w346,w368],[w4,w158,w185,w220,w287,w306,w346,w368],[w4,w175,w185,w220,w287,w306,w346],[w4,w185,w220,w267,w287,w306,w346,w368],[w5,w19,w185,w220,w287,w306,w368],[w5,w43,w185,w220,w287,w306,w346,w368],[w5,w46,w185,w220,w287,w306,w346,w368],[w5,w74,w185,w220,w287,w306,w346,w368],[w5,w99,w185,w220,w287,w306,w346,w368],[w5,w145,w185,w220,w287,w306,w346,w368],[w5,w158,w185,w220,w287,w306,w346,w368],[w5,w175,w185,w220,w287,w306,w346],[w5,w185,w213,w220,w287,w306,w346,w368],[w5,w185,w220,w287,w301,w306,w346],[w5,w185,w220,w287,w306,w342,w346,w368],[w6,w19,w185,w220,w287,w306,w368],[w6,w46,w185,w220,w287,w306,w346,w368],[w6,w55,w185,w220,w287,w306,w346],[w6,w74,w185,w220,w287,w306,w346,w368],[w6,w93,w185,w220,w287,w306,w346,w368],[w6,w93,w185,w287,w306,w346,w368],[w6,w145,w185,w220,w287,w306,w346,w368],[w6,w153,w185,w220,w287,w306,w346,w368],[w6,w185,w195,w220,w287,w306,w346,w368],[w6,w185,w195,w287,w306,w346,w368],[w6,w185,w220,w281,w287,w306,w346],[w6,w185,w220,w287,w306,w342,w346,w368],[w7,w185,w220,w287,w306,w342,w346,w368],[w8,w19,w185,w220,w287,w306,w368],[w11,w19,w185,w220,w287,w306,w368],[w14,w19,w185,w220,w287,w306,w368],[w16,w19,w185,w220,w287,w306,w368],[w18,w19,w185,w220,w287,w306,w368],[w19,w43,w185,w220,w287,w306,w368],[w19,w46,w185,w220,w287,w306,w368],[w19,w52,w185,w220,w287,w306,w368],[w19,w55,w185,w220,w287,w306,w368],[w19,w74,w185,w220,w287,w306,w368],[w19,w93,w185,w220,w287,w306,w368],[w19,w93,w185,w287,w306,w368],[w19,w99,w185,w220,w287,w306,w368],[w19,w105,w185,w220,w287,w306,w368],[w19,w145,w185,w220,w287,w306,w368],[w19,w153,w185,w220,w287,w306,w368],[w19,w158,w185,w220,w287,w306,w368],[w19,w171,w185,w220,w287,w306,w368],[w19,w175,w185,w220,w287,w306,w368],[w19,w185,w195,w220,w287,w306,w368],[w19,w185,w195,w287,w306,w368],[w19,w185,w213,w220,w287,w306,w368],[w19,w185,w217,w220,w287,w306,w368],[w19,w185,w219,w220,w287,w306,w368],[w19,w185,w220,w225,w287,w306,w368],[w19,w185,w220,w267,w287,w306,w368],[w19,w185,w220,w276,w287,w306,w368],[w19,w185,w220,w281,w287,w306,w368],[w19,w185,w220,w287,w301,w306,w368],[w19,w185,w220,w287,w306,w342,w368],[w19,w185,w220,w287,w306,w356,w368],[w19,w185,w220,w287,w306,w368,w369],[w19,w185,w220,w287,w306,w368,w375],[w19,w185,w220,w287,w306,w368,w376],[w33,w185,w220,w287,w306,w342,w368],[w33,w185,w220,w287,w306,w368],[w35,w185,w220,w287,w306,w368],[w36,w185,w220,w287,w306,w346,w368],[w37,w93,w185,w287,w306,w346,w368],[w37,w185,w220,w287,w306,w346,w368],[w39,w185,w220,w287,w306,w346,w368],[w40,w185,w220,w287,w306,w346,w368],[w42,w185,w220,w287,w306,w346,w368],[w43,w93,w185,w287,w306,w346,w368],[w43,w158,w220,w287,w306,w346,w368],[w43,w175,w220,w287,w306,w346,w368],[w43,w185,w195,w220,w287,w306,w346,w368],[w43,w185,w195,w287,w306,w346,w368],[w43,w185,w219,w220,w287,w306,w346,w368],[w43,w185,w220,w281,w287,w306,w346,w368],[w43,w185,w220,w287,w306,w352,w368],[w44,w185,w220,w287,w306,w346,w368],[w46,w93,w185,w287,w306,w346,w368],[w46,w99,w185,w287,w306,w346,w368],[w46,w175,w185,w220,w287,w306,w346,w368],[w46,w185,w220,w281,w287,w306,w346,w368],[w46,w185,w220,w287,w301,w306,w346,w368],[w48,w185,w220,w287,w301,w306,w346,w368],[w51,w185,w220,w281,w287,w306,w346,w368],[w51,w185,w220,w287,w306,w346,w368],[w52,w175,w185,w220,w287,w306,w346,w368],[w52,w185,w195,w220,w306,w346,w368],[w52,w185,w195,w306,w346,w368],[w52,w185,w219,w220,w287,w306,w346,w368],[w52,w185,w220,w267,w306,w346,w368],[w52,w185,w220,w287,w306,w355,w368],[w53,w185,w220,w287,w306,w346,w368],[w55,w93,w185,w287,w306,w346,w368],[w55,w161,w220,w287,w306,w346,w368],[w55,w175,w185,w220,w287,w306,w346,w368],[w55,w185,w195,w220,w287,w306,w346,w368],[w55,w185,w195,w287,w306,w346,w368],[w55,w185,w219,w220,w287,w306,w346,w368],[w55,w185,w220,w281,w287,w306,w346,w368],[w55,w185,w220,w287,w301,w306,w346],[w55,w185,w220,w287,w301,w306,w346,w368],[w55,w185,w220,w287,w306,w357,w368],[w55,w187,w220,w287,w306,w346,w368],[w56,w185,w220,w287,w306,w346,w368],[w58,w185,w220,w281,w287,w306,w346,w368],[w58,w185,w220,w287,w306,w346,w368],[w60,w185,w220,w287,w306,w346,w368],[w62,w185,w220,w281,w287,w306,w346,w368],[w64,w185,w220,w281,w287,w306,w346,w368],[w64,w185,w220,w287,w306,w346,w368],[w67,w185,w220,w287,w306,w346,w368],[w68,w93,w185,w287,w306,w346,w368],[w68,w185,w220,w287,w306,w346,w368],[w72,w185,w220,w287,w306,w346,w368],[w73,w185,w220,w287,w306,w346,w368],[w74,w93,w185,w287,w306,w346,w368],[w74,w158,w220,w287,w306,w346,w368],[w74,w175,w220,w287,w306,w346,w368],[w74,w185,w195,w287,w306,w346,w368],[w74,w185,w220,w248,w287,w306,w346,w368],[w74,w185,w220,w267,w287,w306,w346,w368],[w74,w185,w220,w281,w287,w306,w346,w368],[w74,w185,w220,w287,w301,w306,w346,w368],[w74,w185,w220,w287,w306,w346,w368,w370],[w75,w185,w220,w287,w306,w346,w368],[w81,w185,w220,w287,w306,w346,w368],[w83,w185,w195,w287,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 458) (nx := stop_x_7) (decHints stop_P 5528 [0xea38fa1e17c04e1,0x4e2b43f8e13b0e10,0x11e6b08fe7b6bee1,0xfe5fd1df1dae0de,0xfe0bbbe0fb3e01b0,0x2baa1e57e05e1d02,0xe00e6b7c6b6baa1e,0x8f6b0e20e6b3b6b0,0xaa60f3ea0e00e6b4,0x53f2e7b2b00a7c7c,0xf2e21e01e6b53f,0xf6b01e6b7c7c0e2,0x1f6b1e020f0208d8,0xe6b10f6b1e21e6b1,0xe0366391df660e05,0x9b9b6e2b4e24e60,0xe2b94f2b4e20e030,0x3e03e6001e6053f0,0x1e31030e00e21e6,0x9b6e2b5e20e00e30,0xb4f2b2e22e03009b,0xe060b0b053f0e2b,0xe21e02221f2001e3,0x1e31b030e01e22b0,0xe02e37032e03e300,0x6f2e036e00e26f10,0x4e0a4f600e8000e2,0xf1e00e390f3001e3,0x332ebbb0fbb01e26,0xe0be300e31b31e0,0xf34e02e26f0e313,0xf1ebb00e26f2e039,0xe3bb5e32e2d6e362,0x5ebb26f20f1e26fb,0xe03036f1df0dc0e0,0x15f1df11dc2e0dc0,0xa2f92f00e30e0bea,0xe054f600e82ea0e0,0x2f4e072f00dcdca0,0x1e300c1f1e300dc4,0x22e05e30e07e30e0,0xf4e31e53f339b32e,0x1f61e53f1e03e330,0xe53fbe330f30f665,0x63e35e30f53f00f1,0xf032ecd3366c52df,0x1b1b0e3741e3442d,0x3eab11003142df33,0x5e6cbcb5e30ecb0,0x2efbcd2eabaa00a,0xeab72f22690f3022,0x80fab33002efbcd3,0xb2e370e3a32df3e3,0x30e20e3e42df2e35,0x330e22e080df0e31,0xfb5e32ecb8e3cbcb,0xd2eab82f226390f3,0xdf8e321f1e31efbc,0x5efb080df8d1e080,0xdf1164ecd3e011e6,0xb0e0204e6eea1b62,0x3c880abab64e06ea,0x1fcefc9e83ecd0e0,0xd970df970df5efc5,0xecdb0faecd17f5ec,0xf5e970df5d0013f5,0xe31b000e3970df11,0xe3bea5e20ea2e21,0xa00c0f13f22020a2,0x318e326e36e2a24e,0x32e8c01fe31e2cf3,0x2262e366cd66cd63,0xb2268831e2cf42f,0x10f1e2cf5e31e2cf,0xe03035e22e0ec2cf,0xe037e2b6a2df0ec3,0xe02200ecec2b09b1,0xb0053f2b8e2002b4,0xec0084f62b2b04f2,0x1e3b13b0e50e3b0e,0xb28f18f3b3b007c0,0xe3be5f0e3b13e3,0x2e50015f0e013b0e,0xbd1fd1f5531f5d4f,0x2e031f0c2f1e01e6,0x52f2e3b1e6bd2f6b,0x6b31f00e2f6b7e3b,0x665e0a66a660e05e,0x3e07e50b0b110e63,0x1f0e514f50e01e0b,0xe661f0e6003e60d,0x1e1b101b2e01e60,0xe54e1bc91df01b4e,0xe524f5000e1b5e07,0xe2c0e040b0b0d1f0,0xe50e1b0e00e1b00,0xd1df377002d04e1b,0x79d755170e08e1b4,0xe0b2ebbce1b2e50e,0xbb0e4f400b050e02,0x2f0e9a0df59e1b0e,0x221e1b5ebb9a0df5,0x1b36622660e31e1b,0x606e60ed1f11004e,0xd6e0b0ed1f5f2f00,0x1e1b0e605f0e6ddd,0x62e01e30fc2fd1f6,0xb0b110e63662e016,0xb5e00e5b0df10e00,0xf65e04e6060502e0,0xc9b00e84e01e0b30,0xc0e85e3c222df9e3,0x3c002eeb002e43e3,0x61f2edd04005f61e,0xf5e3ce4f2e3c2edd,0xf3e090df4eb40071,0x31b2201b3090dfd2,0x11e1b223e1b032df,0x16d6d11002e1b1,0xf6e1bc0f71f0606,0xc0f0e6a0df54400c,0x11e2f6a0df40041e,0x1f6b2200e6b111e9,0x6b6b3b0e6b00e6b4,0x7b7b223e11e2114c,0xe6b1198f98f3e919,0x32f6b6e203f2a3f1,0x1e6b12213e4c1e6b,0x11216b6b12e6b1e1,0xe35e2a0b0ba241e2,0xe21e8b229e92e8b0,0x8223d0df0e91af94,0xe22e32e274f420e,0xdf440e2991e21e0b,0x29e93e44e2844491,0x5b0e21227f22eded,0xe94af91e2d9f225b,0x24c4f420e82298f0,0xe3993e21eab142e,0xd1e380b0b9b1df34,0xaa00a32e8b0e31ee,0x222e322e30e780df,0xe35e8b0e780df11,0x780df4e0b2e3eded,0x1780df0b0bb2f03f,0xc001edc7f1df140e,0x11dc70074f1df00d,0xb0e1223227e10e04,0xf0edc4e1b3f115b5,0x5e1dcdc141e1dcf4,0xa3e44e30440440e3,0x1223e4333eabaa00,0x3fab2e44e8b4eab1,0x24e33e20e10eab4a,0x4e212129e12e8b1e,0x33e21e32211224e1,0x82e30e23e11e0b1e,0x331ce38e83833c5e,0x7e3eded331eb60df,0xdff4f2249e3eded,0x2f1eb60df5e31eb6,0x4404413e8bb60df3,0xe15e8b8e13e40e10,0x7e83e11e40e13e47,0x12e2b2f247e12211,0xc70071e226fe131e,0x21eecb92df143e2e,0x45e23e95a2df242e,0x16e2ecec3e9110e2,0x2e6f499f6f92298f,0x11007c09e191eec2,0xae13b10e00ea68fa,0x6bde11e6b1dfe7b0,0x91df012e0591df01,0x6f00aa1e08e11e01,0x1106d6d14e20e0c,0xdf01005e13e01e8b,0x1cfe205fea2e0da1,0xb1df0b0b0e000fe1,0xb1e03aa5e010b0ba,0xb0b111e05e52e0,0xb00eac04e8b1e51e,0x11b011e00ea004e0,0x1e11d1df014e01e,0xb06e15e08e17012e,0xebb8e133f12e00eb,0xe100e11b10e04e11,0xe12d1df311002d01,0xbb06e133f12e003f,0xbb08fe11e0b9e10e,0xe0330b0b3e01012e,0x4eab02e0b1e03aa1,0xe05eab0e02e0b0e0,0xe21e100ea001e0b1,0x160013211e20e312,0x6e0b6e12e8b1108e,0xcb01122e13e0b0e1,0xdf8b1e1c22df31cb,0xf01e174118b8bf52,0x1b1b0e1741e1542d,0xa0e8b04e1042df11,0x8b6e15e8b7bf8b8b,0x1e8b5e133f10112e,0xdf31e1cb21e146e1,0x170e1b32df0e1d22,0x2ae1d42df2e15b2e,0x8b8bd6f8b57f8b8b,0x8b6e133f11e0b8e1,0xf34e12efb0afe11e,0xb20bce123e1e22d,0xf0b0b37f4e16e0b2,0x12e006fe188ce18b,0x2df04e11e0f22df0,0x5e12e01e17e2b4a,0x6d6d100e1000e10e,0xb22df0ec2e01eec,0x2be0fe0f0ec5e21e,0x1f5ae20e54e0228e,0xa0e01eec547f5008,0x1cbf11e04c12e0ae,0x1df0e06b0e03cf0e,0xe006fe7bee56e007,0x10e01ea110e05e15,0xb0e12d0df7e12b2b,0xee7b509fe2b112b2,0x1015f025f8e7b60f,0xe136f7e155aea9e,0x506fe7b09fe51155,0xf4e90e10bea5e15e,0x5fe911990e11d0d,0xe15d4f59af08fe7b,0x4cf8e13b0e10beab,0xafe7b0e6bae14e2b,0xdf550de156b56af0,0xa8e25e009fe2b6c0,0x7e21ea97feea00a,0x7fe5f0f5505e25e,0xb8e23e01bf2e07c0,0x7e07e2ee0ebf0e06,0xefe2b5c0df1105e2,0xfe7b00114e24e00,0x7e16e06e135f100,0x7c007fe5750df55,0xe217e28e0c41df2e,0xdfe56b7e25e008f,0xb8e0761df00e24e0,0x70f8e0861df0e06,0x7fde0c3f2e0a7f5e,0xe010fe51e0203f28,0xe0abf0e06b8e03b7,0xf6e02e4ca1f4c04f,0x1e4c3e052f0e02b,0x151cccc6e7b0e52e,0xf2e04ca1f4c0e055,0x20f255f5e24bf05b,0x15fea01011e4c2e2,0x3e13bf11e04c12e0,0xe07e1ee006f0e06b,0xe018e00cfe55e17,0x67fde03b3b7e086f,0xd6b6b95f1e06bbe0,0xb1e02e2b2e012e0b,0x1e01e5a5adbdb2e7,0x3b3b8e01003b3b,0xae01e3b03fe03b3b,0xffe7b1e02a3f2c5f,0xb0e2a5fbe21e03b0,0x65fbe264f02fe26,0x17e00dfe19e20c2f,0x200fde25e01100ae,0xe00dfe2b5e15e08e,0xdea55aa5501fe7b0,0xa5e95e57e91eaf7f,0xf0e7c1e2baa2b2ba,0xa5c5c2e7b2b00af7,0x1e03b4b0e6b2ba2b,0xb0e24ba5f4b3b1cf,0xc002ea1e014b16f4,0xe7c64f7c7ca7f7c7,0xfb5f006b2e7c97f5,0x6fb6f1e055f020d5,0xaf0bf1e20d2f6b0a,0x3e7b0a0a232f6b2f,0x51e9109010e51155,0xe3b51511c1c5511,0xbdaf3bc7f3b7c3b0,0x2b5f6e20c3f022e3,0x111e0110e01e280f,0xb3b88f0e3b6b0e3b,0x1e210a1f4c000e13,0x67f0e3be3f0e3b10,0x2101011e4c10e011,0xaf0e4c0e9197b7b2,0x44f23b91911c1c15,0x28d2d5f6e2d7fcaf,0xaf3b12214ca1f4c,0x4c35f4c4c11e7f3b,0xae10025fea21212e,0x55e1be03e1001100,0x31df0e2b7c500afe,0x56b01fe9102fe2b4,0xf5e95e58e956bf0e,0x3e513b50e3b50025,0x56affdfd55bc59af,0xe3bb7f3b00e3b56b,0xa6fb6f2e0bc065f3,0xe3b13e3b011f6b0,0xe013b0e00e3b23f,0xe6b3e3b2bf2e3b,0xc6bbcf3fbc0075f0,0xfe00cfe506b096fb,0xe985fde92e08e905,0xe11e226feabe96b0,0x223e11e0e2f075f8,0xf16e520fe7bde211,0x511557e13e56e15a,0x9119197b7b22de15,0x9119115c5c4e9119,0x22a5f08f287f2c5f,0x2faf0bf7e2baf45f,0xf0dbf3bb1f210f6b,0x12213e4c0eaf3baa,0x110e6b95f6b6bf3f,0x1121e10e6b8e11e2,0x6f3e03b102cfe7b2,0xe6b0e005fe106b09,0xafe2b46f02fe5000,0x8f01fe200fe04e20,0xb6b06fe5006b0e25,0x3e2b8af0e2b7cee2,0xbee5107fe9de5ae9,0x9de57e908fe2b3e6,0x3fe00dfe51109fe,0xe6b3e03e6b7e0e3f,0x3b3bae012e6b91f2,0xde010fe263f06fe5,0x5fe5110e03e6bbe2,0xfe04e20afe2bdb0,0x247f0e278f01fe20,0x5004c2e91e51e2b2,0xdf5e21e056c56cdb,0x281df3b204f2181,0x3b03b1e0081df02,0x6d2f6f2381df1e2,0x4c2e91e51e2b06d,0x1e85e21e01e8db50,0x5cf020981df881df,0x26e05e81e21e81e0,0xe0db2e59a2df59e,0xe300fe08a2df0e08,0x2ae004fe99e08e24,0xc2e56e1df54e26cf,0xe05e1df0e0bb0e0c,0x14fe29e52e2e1f23,0xaa2df55e2ae00e51,0xa2df0e080e0db2e5,0xfe58e2e1f204fe07,0xf2e09b2e000fe900,0xba2df59e23e0b12d,0xcfe2e0f00db2e5,0xdf55e2ae004fe99e,0xf0e080e0db2e5ca2,0x8e24e300fe0f92d,0x8e0c1f0e004fe99e,0xdb2e5da2df59e2,0xe004fe99e00cfe2a,0xcc2e57e1df59e2b,0x93e03e1df0e0bb0e,0x105fe24e301fe06e,0xaa9e28e070e00e5,0x4fe19e08e24e1ee,0x8e3722df3e380e30,0xdf33101fe386e39b,0x9c1e03e30e01e370,0xfbe3661f6656f61e,0xa370df97f1e370d,0xa63e00e370df2b0a,0x642df02200a41e0,0xe5242df55e270220,0xe6007e3003e601c0,0x4e0102e60e512e03,0x2df3e21e01e65501,0x9752df9ce270e2c3,0x52df220fb2201c2e,0x224e32e29e31e21,0x63e00afe91e65e90,0x62df441e00e71e0a,0xdf0e5d62df51e0c,0x2e656f0e6008e698,0x60e066e51e81df11,0x2a41e2a6205e6006,0x8225c0e9e82df95e,0x62e36e2c82df420e,0x91e2669e90b0b23e,0xaa0e0db57e2be09,0x99e08e21e305fea0,0x7e30ea0e03e304fe,0xe304fea0e30e0bea,0x31e6aa011e03e3a1,0x1df2e02d5e0beabe,0xe58e1df59e20e0cc,0x2e1df0e0bb0e0cc2,0x4fe906fe0ae93e0,0x6fe28e0bf1df0e0,0x8fe207fe1291df10,0x44232df41e01e10,0xe03009b9b000e30,0x5c0e2b422df2b4e2,0xe43e204e2b4e28e6,0x28c8c0e2002e4004,0x92df41e212912df2,0xe22e4782df420442,0xe8225c0e9f82df90,0x40e27e64b82df420,0x991e2448e90e4991,0x20e0a12df00aa0e0,0x6d6d11e04a2df11e,0x12e0be17e06e6110,0xe10e6812df662ea1,0x1001e18e65e10e00,0x20e40e103e16e43e,0xe42512df228c8c0e,0x2df91e2682df2212,0x2e48e60e15c0e909,0x2444e91691df1400,0x12df2e09b2e0991e,0x2e5ea2df55e27e06,0xfe99e00cfe2100db,0xb003e31e0131e008,0x2b522df2b2e23e09,0xe00e340b0b05c0e,0xf20333e204e2b5e2,0xe22b0e21e022b91d,0xe1f9e073f2c4e01,0x1e100fe02e2c01fe,0xcbe54e2c4e52c1e0,0xe518e02c2c002c2,0xb5b11e1f0a8f12e0,0x10b8f11e91df105,0xdf791df0a1df02c1,0xdfb8fb8f012e0891,0xf91df01021f0b91,0xcf2c0eb8f1991df1,0x5f0eb8f1a91df2c7,0xe00eb8f10101b8f3,0xe1b03e1b1e011b5,0x880fd0e5e62df500,0xe2c7e54e1b3e04,0xe50e1b001b1b0e,0x8fe11ffe01e5b17e,0x110e0db4e100fe00,0x1e91df1004fe7b00,0xe11e2309fe16e0ae,0x80e1004fe100e170,0x2a1df221a1df2411,0xdf12fc0df247e122,0x11e4ae14a1df13a1,0xdae000fe15a1dfae,0x5b11e0ac1df2e02,0xe1df54e2dd1df21e,0x6e93e0100cc2e59,0xe03e5bb02fe206fe,0x5412df59e28e09b0,0x3fe0312df00c1f2e,0x530f02fe25e0ae90,0xe31e09b41e03e,0xf2b4e22e03009b9b,0x5e26e65c0e2b622d,0x43e204e2bca1df04,0xbcb0e02b2b42e05e,0x4a62df41e08cf00c,0x842df0220074004,0xe5342df55e270220,0x448a1df42e0101c0,0xba1df040e03e40e0,0xe455012e06e40e51,0xf2e2cb2e25543e02,0x70e2f32df0e2012d,0xe11c2e9852df9ce2,0xfe27a1df1e20,0x21e40e91aa1df2e2,0xfcfc0e03e9fb08fe,0xe0f1f41e0112df00,0x70e0072df000e71,0xd0e5f62df50e01e4,0xdf040e00e4118e6f,0x25542e03e43e59a1,0xe42212df228c8c0e,0x5b5b0e23e15b4202,0x192df91e2682df22,0xe02e48e60e15c0e9,0x42e2444e91c8f140,0xefe21e8100fe299,0x12df00aa0e015fe1,0xa6d6d10082e22e03,0x10e04e18001fe48e,0x2df2e02b2df2e03e,0x26d00db57e28e041,0xe56b02fe29e00cfe,0xdf59e28e0c1f0e03,0xe2a00ec0df2e52b2,0xe5f5f02fe29e00cf,0xe0d02df2e09b2e03,0xdb2e5fa2df59e28,0xfe2ae00dfe22e80e,0x11222e305e63e800,0xe32e60e31e219d9d,0xe62e38c8c0e38c40,0xb60b60b2260b0b33,0xb0b645ffa1df4e0,0x32208e370e303e36,0xe8c1e210e36c0e31,0x3e38c4e32e8cae35,0xe770df6ea1df226,0xbaf1e770df9e31e6,0x770df620b26770df,0x8fe9aa20e03e20e,0x4e32e2ae32ea22aa,0x608fe91e6aa018e2,0x119d9d11222e405e,0x4e40b1df40e1b8e6,0x1df4e0b40b40b40b,0x1322140b0b4aaf1b,0xe12ae10e241772df,0xdf0b0b4b1df4e0b0,0x91df140e12e0b2b1,0xea1143e10b0b7e16,0xb0e1004fe170e108,0xb5b1dfbe102fea5,0x1c8f07fe13b1df0b,0x108fe970e208e21e,0xefe91e40e910cfe2,0xbbde50e39cf35e00,0x3de036e0cd1df0e0,0xe05e32e04e32e04e,0xe08de51e35e01e57,0x32e04e37e0082df0,0x7e05e3de02e3004e,0x2df11e05b17e01e5,0xe0f72df0e08be1c7,0xe004fe15e0ae103f,0x2e50b2df56e05e36,0xfe008fe3fc00db,0xe40f2e01e57e05e3,0xde50e39cf3e37e00,0xe037e0bd1df0e0bb,0x5e32e04e32e04e3d,0x1e39e071e01e57e0,0x32e01e3ce030f8e0,0x7e05e3de02e3004e,0x5e39b3e370e301e5,0x8e378e387e3922df,0xe01e470df338b1df,0x403c41e9c1e03e30,0xa7f1e470dfbe303c,0x470df400b04470df,0x100e28e321e300e,0x30fb3302e270df31,0xbe30ecb0e3a42df3,0x39e70e0cb4e32ecb,0x3f0e270df56e301e,0x70df500b06270dfc,0x67e51e30862e00e2,0x300330e02e33e00e,0x9e51e300332e02e,0xf1e505e21102e25e,0x3e36e0e72dfc0fc0,0xa2a1e53e22e03300,0x66392df6303e64e2,0x35b5b0e3972df430,0xe80df11223a72df3,0x2e38c8c4e308e60e,0xdfaa00a0b0b33e6,0xfe80df6630e20ee8,0x2df112e060b0b687,0xea1e0d92dfa1e0b7,0x1e65e030e605e67,0x2f621a1df2a07a3e,0xae51e32e0aa8e56b,0x2e300332e0fc0e6,0xe51e33e033002e30,0xc0e3130e08e38e79,0x3fcfc0e31e010e36,0x4e32efc4e32efc1e,0xe70df9e39e73e3fc,0x600b06e70dfb7f1e,0xde55e3be00ee70df,0x32e04e36e0aa00aa,0x7e05e3de02e3004e,0x130e28e322e30e51,0x42df0e3fb0e35e1c,0x3cbcb7e33ecb1e39,0xcbcb0e34e1ccbcb3,0x1df1e39e7373cb33,0x261ccaf1e1c6e379,0x1e1c20b]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w83,w185,w220,w287,w306,w346,w368],[w83,w195,w287,w306,w346,w368],[w83,w220,w287,w306,w346,w368],[w88,w93,w185,w287,w306,w346,w368],[w88,w185,w220,w287,w306,w346,w368],[w92,w93,w185,w287,w306,w346,w368],[w92,w185,w220,w281,w287,w306,w346,w368],[w92,w185,w220,w287,w306,w346,w368],[w93,w99,w185,w287,w306,w346,w368],[w93,w105,w185,w287,w306,w346,w368],[w93,w145,w185,w287,w306,w346,w368],[w93,w149,w185,w287,w306,w346,w368],[w93,w158,w185,w287,w306,w346,w368],[w93,w175,w185,w220,w287,w306,w346,w368],[w93,w175,w185,w287,w306,w346,w368],[w93,w185,w195,w306,w346,w368],[w93,w185,w213,w287,w306,w346,w368],[w93,w185,w219,w287,w306,w346,w368],[w93,w185,w220,w287,w301,w306,w346,w368],[w93,w185,w233,w287,w306,w346,w368],[w93,w185,w236,w287,w306,w346,w368],[w93,w185,w287,w301,w306,w346,w368],[w93,w185,w287,w306,w320,w346,w368],[w93,w185,w287,w306,w342,w346,w368],[w93,w185,w287,w306,w346,w368,w372],[w93,w185,w287,w306,w346,w368,w375],[w93,w185,w287,w306,w346,w368,w376],[w94,w185,w220,w287,w306,w346,w368],[w97,w185,w220,w287,w306,w346,w368],[w98,w185,w220,w287,w306,w346,w368],[w99,w153,w185,w220,w287,w306,w346,w368],[w99,w175,w185,w220,w287,w306,w346,w368],[w99,w185,w195,w287,w306,w346,w368],[w99,w185,w209,w220,w306,w346,w368],[w99,w185,w220,w231,w287,w306,w346,w368],[w99,w185,w220,w281,w287,w306,w346,w368],[w99,w185,w220,w287,w306,w346,w368,w373],[w99,w185,w220,w292,w306,w346,w368],[w99,w185,w287,w306,w342,w346,w368],[w102,w185,w220,w287,w306,w346,w368],[w105,w153,w185,w220,w287,w306,w346,w368],[w105,w175,w185,w220,w287,w306,w346,w368],[w105,w185,w195,w287,w306,w346,w368],[w105,w185,w200,w220,w287,w306,w346,w368],[w105,w185,w220,w267,w287,w306,w346,w368],[w105,w185,w220,w281,w287,w306,w346,w368],[w105,w185,w220,w287,w301,w306,w346,w368],[w106,w185,w220,w287,w306,w346,w368],[w109,w185,w220,w287,w306,w346,w368],[w113,w185,w195,w287,w306,w346,w368],[w113,w185,w220,w287,w306,w346,w368],[w117,w185,w195,w287,w306,w346,w368],[w117,w185,w220,w287,w306,w346,w368],[w121,w175,w185,w220,w287,w306,w346,w368],[w124,w185,w220,w287,w306,w346,w368],[w126,w185,w220,w287,w306,w346,w368],[w129,w175,w185,w220,w287,w306,w346,w368],[w129,w185,w220,w287,w306,w346,w368],[w131,w185,w220,w287,w306,w346,w368],[w132,w185,w220,w287,w306,w346,w368],[w136,w185,w220,w287,w306,w346,w368],[w137,w185,w220,w287,w306,w346,w368],[w138,w185,w220,w287,w306,w346,w368],[w140,w185,w220,w287,w306,w346,w368],[w145,w185,w220,w267,w287,w306,w346,w368],[w145,w185,w220,w281,w287,w306,w346,w368],[w145,w185,w220,w287,w301,w306,w346,w368],[w146,w185,w220,w287,w306,w346,w368],[w147,w185,w220,w287,w306,w346,w368],[w149,w185,w220,w287,w306,w346,w368],[w150,w185,w220,w287,w306,w346,w368],[w152,w185,w220,w281,w287,w306,w346,w368],[w152,w185,w220,w287,w306,w346,w368],[w153,w158,w220,w287,w306,w346,w368],[w153,w175,w220,w287,w306,w346,w368],[w153,w185,w213,w220,w287,w306,w346,w368],[w153,w185,w219,w220,w287,w306,w346,w368],[w153,w185,w220,w287,w301,w306,w346,w368],[w153,w185,w220,w287,w306,w346,w368,w375],[w156,w185,w220,w287,w306,w346,w368],[w158,w185,w195,w220,w287,w306,w346,w368],[w158,w185,w195,w287,w306,w346,w368],[w158,w185,w219,w220,w287,w306,w346,w368],[w158,w185,w220,w281,w287,w306,w346,w368],[w161,w185,w220,w287,w306,w346,w368],[w161,w220,w287,w306,w346,w368],[w163,w185,w220,w287,w306,w346,w368],[w167,w185,w220,w287,w306,w346,w368],[w167,w220,w287,w306,w346,w368],[w168,w185,w220,w287,w306,w346,w368],[w175,w185,w195,w220,w287,w306,w346,w368],[w175,w185,w195,w287,w306,w346,w368],[w175,w185,w213,w220,w287,w306,w346,w368],[w175,w185,w219,w220,w287,w306,w346],[w175,w185,w219,w220,w287,w306,w346,w368],[w175,w185,w220,w264,w287,w306,w346,w368],[w175,w185,w220,w267,w287,w306,w346,w368],[w175,w185,w220,w281,w287,w306,w346],[w175,w185,w220,w281,w287,w306,w346,w368],[w175,w185,w220,w287,w301,w306,w346,w368],[w175,w185,w220,w287,w306,w330,w346,w368],[w175,w185,w220,w287,w306,w342,w346,w368],[w177,w185,w220,w287,w306,w346,w368],[w177,w220,w287,w306,w346,w368],[w178,w185,w220,w287,w306,w346,w368],[w180,w185,w220,w287,w306,w346,w368],[w180,w220,w287,w306,w346,w368],[w182,w185,w220,w287,w306,w346,w368],[w183,w185,w220,w287,w306,w346,w368],[w185,w194,w220,w281,w287,w306,w346,w368],[w185,w195,w220,w287,w301,w306,w346,w368],[w185,w195,w220,w287,w306,w346,w368,w376],[w185,w195,w287,w301,w306,w346,w368],[w185,w195,w287,w306,w334,w346,w368],[w185,w195,w287,w306,w342,w346,w368],[w185,w195,w287,w306,w346,w368,w374],[w185,w195,w287,w306,w346,w368,w375],[w185,w195,w287,w306,w346,w368,w376],[w185,w200,w220,w287,w306,w346,w368],[w185,w209,w220,w287,w306,w346,w368],[w185,w209,w220,w306,w346,w368],[w185,w213,w220,w281,w287,w306,w346,w368],[w185,w213,w287,w306,w342,w346,w368],[w185,w214,w220,w287,w306,w346,w368],[w185,w219,w220,w267,w287,w306,w346,w368],[w185,w219,w220,w281,w287,w306,w346,w368],[w185,w219,w220,w287,w301,w306,w346,w368],[w185,w220,w221,w287,w306,w346,w368],[w185,w220,w222,w287,w306,w346,w368],[w185,w220,w223,w287,w306,w346,w368],[w185,w220,w227,w287,w306,w346,w368],[w185,w220,w229,w287,w306,w346,w368],[w185,w220,w231,w287,w306,w346,w368],[w185,w220,w232,w287,w306,w346,w368],[w185,w220,w233,w287,w306,w346,w368],[w185,w220,w236,w287,w306,w346,w368],[w185,w220,w240,w287,w306,w346,w368],[w185,w220,w246,w287,w306,w346,w368],[w185,w220,w248,w287,w306,w346,w368],[w185,w220,w261,w287,w306,w346,w368],[w185,w220,w263,w287,w306,w346,w368],[w185,w220,w264,w287,w306,w346,w368],[w185,w220,w266,w281,w287,w306,w346,w368],[w185,w220,w266,w287,w306,w346,w368],[w185,w220,w267,w287,w306,w346,w368,w375],[w185,w220,w268,w287,w306,w346,w368],[w185,w220,w270,w287,w306,w346,w368],[w185,w220,w271,w287,w306,w346,w368],[w185,w220,w274,w287,w306,w346,w368],[w185,w220,w281,w287,w297,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 458) (nx := stop_x_7) (decHints stop_P 5539 [0xe00e39e40f0e04e3,0xdf0e380e35e1c130,0xbcb0e30ecb1e3d72,0x1ccbcb33cbcb7e3c,0xecb33cbcb0e34e,0xc7f1e1c9e39e70e3,0x30ecb1e1c00b061c,0x1c3bb1df3eb1df2e,0x77cb1df3fb1df30e,0x891df1e40f9e740f,0xdf1cd7f1e1c6e40f,0x7a1dfd6f0c1dfdb1,0xf34e40fcbcb31e1c,0x30e1c31c1df34c1d,0xf2e72c1df35c1df,0xdaf1e1c9e40f9e74,0x1df7bfacf3c1df1c,0x17d1df1ae01e1c8a,0x13e09d1df0e0bbbe,0xf1ae004fe110fe01,0xe0872df0e08be173,0xe004fe15e0ce103f,0x1b00fe56d1df0ca,0x4fe00ebb7e00c3e,0x4475e61e57e05e0c,0x419d9d11224e52df,0xe40b1df4406e61b4,0xe890df52b1df004,0xf8bf4eaf890df3e4,0xe50cae0890df890d,0x2e0c02fe01b1b00f,0x57e05e0c2e0bb9e0,0xfe00e18e05b2e01e,0xbbbe17d1df3e108,0x4fe102fe08d1df0e,0xebb8e078e082e00,0xe56d1df0c1e01be0,0x7e05e0c02fe0700f,0x3e09e3ce1b8e01e5,0xe033003300330e01,0xeab0df57e05e303f,0x13e09e3ce1b9e00,0xe30033003300330e,0x1de040b0b57e00bf,0xe2110003fe15e06e,0x1b31e0be1be304f,0x30e02d2d003e31e,0x122df40881e4042e,0xe02e37032e01e304,0x302d2d2e00ed8f10,0xe01e466f1e41e01e,0x4f0e4bcf401ed8f0,0xd3e3001b31e00e4e,0xe4042e0366f32d2,0xe0be3ccf440d1df,0x5e30e02ed8f0e313,0x8fde30ebb5e32d2d,0xf400b04d8f55f1ed,0x2df000e5b1e00ed8,0x1b01b1e500e1f095,0x280df051e01e701b,0x9e7090f066f280df,0x280dfa1f0e280df5,0xe280df5033f0e8f,0x3fe10bfe08e16e0,0xfe1b04fe12e01100,0x1e1b003701e1b804,0xbcf4dcfdcf051e0,0x5170e08e1b0b0fbb,0xf59e1b0e02edcf75,0x50bb04dcf2bf0edc,0x1b101e14e00edcf,0xe8f15e01e407e11e,0xe58e48e1711e03e1,0xe111fe03e16e0118,0x1b09fe100110003f,0x31b00e1bbb06fe,0x483f83f051e01e1b,0xe08e1b062fbb0ccf,0xbe1b0e05e83f11b0,0xbb0483f4bf0e83f5,0xe1e8f11e00e83f50,0x4e10e407e1001b1,0x11fe10bb047e131,0xdf23e03e10ebb5e1,0xc1df8e001fe52952,0xe0cc11bfe22d4e0b,0x51e1df0e5671df51,0x4e23e00e5100bb0e,0xf220bfe07e55b9e0,0xdf51e0cc10cfe26c,0xbb0e54e1df0e5081,0x1b3ebbee1b0e5100,0xd1df400b051e03e,0xe1b3d1df1b31ebb0,0x1df504fe1b2d1b02,0xb0012ebb55bf550e,0x9d2e1b12ebb00e1,0xe1d6e0bbbbce076e,0xfd1df07e1d06fe02,0xe93e0770efe512e0,0x53ebb06fe216fe06,0xb1155cf552e0cc8e,0xe1b5b7e1b1ed3f31,0xe1b10e1b00e1b13,0x1b3e260df00e1b6c,0xbe1df1e1bae1df2e,0x3f3afd3fe81dfd3f,0xbbbce1df4ecfecfd,0xebb8e1b4e74417fb,0xecf5e1bde1df1b40,0xeecf1b0e4fcf4ecf,0xcf44bbbb4ecf23f1,0x10004fe15bde00ee,0xe52e71be06e1b001,0xe05b1ce000fe109f,0xfe0f1fae1862df11,0x1e004fe15e0ae103,0x2df107e20e302e2,0xe17e01160b0b4e1b,0x1f1df15e2dc2f8f1,0xe0332dfeb5e01e10,0x1e03009b9b000e31,0xe0d12dfc12df00e3,0xdc022df400e82ea0,0x1fe1df11f8f1e0dc,0xf0dc2e01f1df07ea,0xf4f3f1df4e02f1d,0xb2e10e2300e2110e,0xf110fbbe1a8f2e15,0x2f1df9e13e7742d,0xafe11e77e11e072f,0x762df0e05b17e00,0x2df0e1662df5e13e,0xfe004fe1ee01e146,0xf100dcdc4e01e102,0xc6e1462df0e1672d,0x203fe11e01e1ae0d,0xe1492df0b1e12232,0x115b5b0e1262df41,0xf8f40b0b4e1562df,0x742f3f1df0ea1df0,0xc9e1dcdc141e1070,0xe11b2df15e04e1d,0xf1fdc0dc9e1662df,0xe002fe15e01e13e0,0xe11b2dfbe173f1a,0xbe07e103fe0672df,0xe1762df18e004fe1,0x8ea17fe910fea702,0x1f0e1004fe1710e0,0x5fe17e77e102feaf,0xe0221e01e19a1df0,0xdf2e08b113e00e31,0x90df52e06e60e990,0x1e6000e602e60e9,0xe31e0743e061e,0xe044220e03009b9b,0xc0e8b3b0df3b0df1,0x50e02e4744002e63,0x41e0441e00e4b0df,0x1df430202030e07e,0x102020104e0c079f,0xe0c6e72e180df510,0xe70e01e606051e01,0xf56e0c02e0c0efb7,0x4180df67f0e180d,0xb00142e00eab508b,0xe8b1e53e00e40e0f,0x42e08eab7e00c0c4,0x10111e0229e04404,0xc5e01b1e52e00c1,0x41e54400c0f0e00c,0xe0c05e6004004488,0x2df445b5b0e47443,0x8e619d9d11224e5,0xdf53b1df007e4744,0x95f4a0df3e40e4a0,0x74000e4114e04884,0xe0692df000e11e0,0x9e4743e03e61e511,0x52df00e2be0448e5,0xf05fe02e85e58e0a,0xe51e08800fe0af1d,0x101fe01e57e01e81,0x14e58e0432df00e,0x41e101fe01e703fe,0x2310e20e100fe51e,0xbe1a8f2e15b2e10e,0x9e13e7e32df0e1fb,0x73e171282f2cf1df,0xdf9e1991df4e17e,0xa1e1aa1df5e10ea9,0x173f7e177110e09e,0x2fea962df0e18be,0xa90df01fe18e78e1,0xf341e1ba1df5e10e,0x45e0cfbfb4361ed0,0xe75e09f18b2428b1,0x9fd0f6d0f61e0c6,0xfbfb8e70c741e61e,0xf8e0ca91df1e0c77,0x48b8b409fe7f1e09,0xe7361ed0f340eab4,0x408b14be0cfbfb0,0x718b6c46c8b1418b,0xf6d0f6d0f61e0c4e,0xb8e72e0c2e6ab6d0,0xe09fabbe0c0e7fbf,0xab448b8b409f88f0,0x46e31edd30e00e,0xe3dddd44002eebaa,0xeb1e37eeb005e302,0xfeb0e43c3c0e43e6,0xe213e300e376e31c,0x2200e36c0e310e31,0xe1df2243e308feed,0xf6e31e40eb80df4f,0x6f1eb80df1e3ff1d,0x1eeb20b24b80df1,0x300110000fe100fe,0xe0ae1002df1006fe,0x9b9b0ea0e006fe17,0x5f7eeb3e340040e3,0x3ea1e304e3eb003f,0xdf330eeb330ea1e3,0x187ea40ea33eb202,0xe1004fe1710e00e,0x7e1aa8b1dfaa009b,0x302dfbe10f5f8ea,0x1e1ca1df07fe10eb,0x4e2bde28e0c1f7e0,0x8e230f03fe24e01,0xe08e23e2b02fe29e,0x2df0e1804fe1710,0xf0502df1e10efe2c,0x8e10edb0dfee10f2,0x26c01fe270e208e2,0x90df40dfe21e310e,0x490df06fe21e40e4,0x7e033000e2dde01e,0x8fe300330e010033,0xdb7e007fe1b3e700,0xe0801fe101fe01e,0xbe06e107fe0802df,0xdf0e0101fe004fe1,0xe70010e06c8e0602,0xdf01fe01e701fe04,0x1eab7e01e41eea0,0x15e20e0221e0112e,0x22ea3e2ae0303030,0x41e304333e64e2a,0xe60ef80df11222e3,0xef80dfaa001e401f,0x4c5ff80df0e40e20,0x41e013e41e040b0b,0x743e0ae6aa014e03,0x39e0442e02ea05e4,0x3300330e013e07e,0x2e3004e303fe0330,0xeab57e05e300fe0,0x330033bea7e39e0,0x3de02e3004e303fe,0x1b5b5e00ea17e05e,0x3300330e013e0de,0x6fe1b05fe37e0330,0xe03e340b0b57e00,0x10dfe211227e16e2,0x3305e608fe11e61e,0x219d9d11223ff1df,0xb226e42e38c8c41e,0x8f902df4e0b40b40,0x370e303e340b0b40,0x10e36c0e3132203e,0xf4f8f22408fe30e2,0x70df9e31e40e870d,0x20b24870dfa5f1e8,0x5e25b1e20e870df4,0x18e29e1de3ae25e3,0xe381e308fe11e61e,0xe3a22df5e3822df3,0xee50df33103fe387,0xf1f1df2243e30e21,0x5f44a02df41ee50d,0xf64f1ee50dfbe340,0xee50df420b24e50d,0x1e17e00e13e02e10,0x20107e13e63e26e6,0xb3632622e1b0e02e,0xdf5502df006004e1,0xfcfc60446e60e980,0x1b0e23e6a02df0e6,0xdf11001bae1df1b,0xdf0e60e1b000e98,0x311e21e14e665f98,0x615e2111e22e68e1,0xa1df11e20e60110e,0x52e04e6112e27e12,0x23e033e60e8b0df,0x21e032e6000e6002,0x13e01003e600b0b,0x3fe1710e03e30e60,0x31ea5e17e3aa0e00,0xe00afe11e45e15e,0x20111e00e10e00e1,0xe10e00e102e21102,0x3e32202e33e0102,0x102e61e13e00e31e,0x23e31e01e61e14e0,0x2df2e15b3e2112,0xae27e32e21122be1,0xafe11e65e1000e3,0x4064e0161e0140e0,0xe036004e606050e0,0xdf110e651f65e060,0xe9b0df10e01be1,0xe2115e600660e060,0xe611224e15e20e10,0xb12e6333e24e303,0xde29e03e1669e10b,0xde27e0330e015e2b,0x9e08e23300335e2b,0xb5e21e01e2b00fe2,0x12df8cf03031e2,0x2df1e51e0ac1df02,0x9212df5e9030f511,0xfc41df0ec1f5230f,0xc1f5030f0312dfc1,0xe0110008fe19e00e,0x4fe1de05e301fe25,0x300335e2bde29e00,0x300335e2bde27e03,0x1e2b00fe29e08e23,0xe703031e2b5e21e0,0x12df5e99e7cc1df2,0xbf0e290df9927f99,0xc6f0a12df290df1,0x2bde29e00e290df5,0x1fe25e03300335e,0x31e2b00fe2de05e3,0x2e3c3344282df43e,0x2e3741e3c42df03,0xbcb433000e02f110,0xe6cb2e3cbcb42e3c,0x3c440e02faa00405,0x1df22466f3e480e4,0x3c0e43c441e02f2f,0xdf3e3b5f02f33044,0x3130e28e370e3b42,0xcbcb330e22e02f0e,0x220efb5e3cbcb7e3,0x2fcf1df224366f3,0x1df1e343c443c41e,0x2fd5f1e02f8e3b9,0x11e60e02f420b24,0x9b9ea2e44e3c3e,0x2ea06e41e0440e03,0xfc0e800442e02e40,0x40e0f12df441e02e,0xefd4202df002e43c,0xa02df66e3c2efc0,0xf5e3c2efc56f4efc,0xf5e3cbcfae3cce1d,0xfda6f5efd400e12d,0xdf0e43e09b4431e6,0x2df002e470e4172,0x40342efc000efd53,0xdaa005e482e6fc1e,0xd1e43c3c3e4000ef,0x5e30efd40804b6ff,0x306eeb0e02e37030,0x5e41e01e3009b00e,0xb3eeb0e04e4f12df,0xe30033dddd4009,0xa5e20ea2e21e31b0,0x331e23e39b20e34e,0xe271fe12df220204,0x5b5b7e36e2a22ea1,0xe38c8c333e5c1ee3,0x43e38c8c8e38c8c2,0xdf2242e3443c443c,0xc0b2248831e5c3f1,0x65cfaf1e5c5e31e5,0xb5b0e33e25b4335e,0xe5c11223ff1df335,0x8338c2e38c8c4e60,0x2e30e5caa00be42e,0xe5c20b240bf5c284,0xe09b4410e4114e61,0x1e47ea0792df0413,0xeaee41ea03439b40,0xe30e00e30e40ea03,0xe33e203e2b1ea07,0x23e01e300e3009b0,0x1df2b005c2b0447e,0x21e0ecec1eeb2bb7,0x402df0eb3e03035e,0xe03009b4e204e2b,0xb8e2002b4e0220ec,0x2b2b181df2b005c2,0xe03e308800322df4,0x3304e8bea7e30ea0,0x34e8bea7e3aa33aa,0xabe31e6aa011e03e,0xf1e84ea2e3a3a3be,0x1d1df11d22dfc22d,0x191dff22df12d1df,0xdf85e11e816d6d11,0x8f0e2a0df11e8e22,0xe303e35e82a0df6,0xe36c0e3132208e37,0xed7e3eded335e810,0xdf2243e31e85e3ed,0xe31e40e880df44f1,0x880df41f1e880df9,0xe3130e08e38e75e8,0xe34e705e810e36c0,0xddd33dddd33dddd8,0x9e73e34e8dddd33d,0x19f18f0e19feb9e3,0xf3132df2e31e75e8,0x2e71e80e19f3102d,0xdf3032df9e74d1df,0xe19f1e81e19f3c91,0x7e39e05e819f28f1,0xe04e800330e013e0,0x300fe05e39e04e34,0x2bde29e01e87e05e,0x5e301fe24e04e85e,0xc4231e2b00fe2de0,0x4406e6447c1df438,0xc4419d9d11224fcf,0xe41e1b44932df440,0x2df44b1df4732df2,0xb1f532df3e4ab483,0x66a0e64632df37f4,0x2df441e19e63c1df,0x892df041e17443a,0xdf10144e8f6e44e1,0x111b4e48e1744552,0xe40e109e13a1df,0xab2e09e8bacf8b2e,0xbef1df8b8b3e077e,0x3e277eab4e0108,0xe51e044e200af1df,0x6611881df55001c1,0x3e166db1df63b2df,0x1e1e8f11e67e1312,0x1052df1e171352df,0x1df0e15b1e12e44e,0x10efb5e120dfe14a,0x710007fe2771e23e,0xdf4e21e72e92e12e,0xe2e1f2205b3e2f91,0x52df1e21e390dfc,0xe9e9f91e21c13e2,0xe22e90fb0e9252df,0xe14e20007fe2771,0x7fe2e1fbe21e72e9,0xe9281df91e21c10,0xe72e90fb0e9452df,0xda0df6da0df2e0b3,0xefb32e6ab6da0df6,0xfb7fbfbbe7bb7422,0xfab01fe1d7cf1e1d,0xafc51df652dff42d,0xeab22efb12efbab0,0x2e0b6e79d2efb12,0x20302032e606050e,0xe1dfb7fbfbae70e0,0x3f0ed50df5ee1d01,0x102012efbd50dfe,0xdf1e20e79ed50df2,0xe8b5e90008fe20c1,0xb0cfe2df1df2e272,0x1df992e21c8e93ef,0xc3e0340038b11998,0xc2e8b08b051e01e0,0x18b0e014fbfb02e0,0x556c8b6c455141e0,0x6d1df0c07e0c1e1b,0xe0c00efb441e51e0,0x51e0ce52df3e0c01,0x48a0df86f0e8a0df,0xe02e1310eab508b0,0x1e12e02e1b02df12,0xe07711092f0c12df,0xe1262df02fe11e20,0x102e1a8f12c0e180,0xe101b01b7e17d1df,0xfde1b3f0e1562dfe,0x2dfaa016e010702d,0xdf00a8f2caa2fad1,0x107f1162df6e1b81,0x10291df0762df01,0xbf0e73f102c02c55,0xe60e73f1010173f3,0x7e48e1041e10411b,0xe23e1448e10e40e1,0xe11e0bf1df2e00df,0x13fe01e103fe008f,0xe04e100110003fe1,0x603031e1001fe1d,0x223e1b13fe12df06,0xb1b2e260df111e1b,0x9d9d11001bde1df1,0xe0c0fc0f4e1b001,0x448840e7a0df544,0xb1bbe675f7a0df40,0xb5b0e4041e1b5b41,0x19d9d11224fcf445,0xe42e1b44272df2e4,0xe5a0df55b1df003,0x64884f3f5a0df3e4,0x3e0e0f4410e411ae,0x7af0e140992df041,0x44372df2e40017af,0xdfabab5e40e8007,0x4096f3a0df000e3a,0x2df06e8550afe00e,0xb52df08800fe044,0xe51e06e802fe510e,0xc0efe01e57e01e81,0xee54e0c0889e02e0,0x1e57e05e0c1e04e8,0x3e5be0542df0efe0,0x1fe510e0d52df088,0xe517e01e85e14e80,0xe0722df0550afe00,0x62df01fe0642df5,0xe5472df01fe510e0,0x7e028b261e53e080,0xf13e0de10ffe01e5,0x80e1572df06fe173,0x3600341e00afe1,0x22df4aa012e0106,0xf400740076654f60,0xe048d1df0e4742d,0x262df40440445501,0x11e0148c1df40e14,0x1f11e48e13ef1f1e,0x1011011f1f06f0ef,0x842df0efe02ef1f,0x362df2e0072dfce,0x70e0f1f01fe510e,0xe01e57e01e41e53e,0x3fe1be0be1b5b0ff,0xb1e009fe10011000,0x51e01e1b003600e1,0x66a4f60122df4060,0xebb04fe1b5b1e1b,0x6c1b5511b0e0ae1b,0x83f5be1b0e010e1b,0x3f50bb0483fabf0e,0xcb9e31e40fbe30e8,0x3e32e24ecb4e32e,0xb01b1e51e09cf3,0x6c0e310e31e0131e,0x3e380e3972df0e3,0x90df51e3a72df3e3,0x2df590df761df0e5,0xe00e590df500b0b7,0x3fe1ae04e115f,0x10fefc04fe12e011,0x1df0e4a42df40074,0x40440441e50e04bd,0x47b1df43314972df,0x6c46c0b5510b1e01,0xdf35355e72df2e5,0x380df51e4380df38,0xb04380df861df0e,0x550cfe20e380df50,0x26e06e25e0822df0,0xe280e5382df5e5de,0xe58e210fe01e506f,0x80e5482df5e5de28,0xdf10fe00e5106fe2,0xdf3e0172dfbe0c42,0x9b9b02fe510e0182,0x7e01e41e53e071e0,0xdf11221101fe61e5,0x82df10e4224e15a1,0x100dfea3e1449e15,0xfe16e9ce12e4de17,0xec0f01d1d9e000,0x1011ec0f1e5441e,0x13e02e1d0e02023e,0x2e270bfe21b1b500,0x11e2dd1df203e20,0x2820e101fe92e455,0xfe23e9de2682dfae,0x95e75b200e21e10b,0xe9782dfde95e1bae,0x20e918e2d9fde280,0x901e2aa224e30afe,0xfea1e00b0c62dfbe,0xbfe20bfe9aa2201,0x26cf204e202e2727,0xee91e01b01b3e93e,0xe60cfe980e9882df,0x477e400e6932df9,0x112218e0b40b50b0,0xdbf4d0df1e419d9d,0x40b0b4]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w185,w220,w281,w287,w301,w306,w346],[w185,w220,w281,w287,w301,w306,w346,w368],[w185,w220,w281,w287,w306,w342,w346,w368],[w185,w220,w281,w287,w306,w345,w346,w368],[w185,w220,w282,w287,w306,w346,w368],[w185,w220,w283,w287,w306,w346,w368],[w185,w220,w284,w287,w306,w346,w368],[w185,w220,w285,w287,w306,w346,w368],[w185,w220,w286,w287,w306,w346,w368],[w185,w220,w287,w295,w306,w346,w368],[w185,w220,w287,w297,w306,w346,w368],[w185,w220,w287,w301,w306,w340,w346,w368],[w185,w220,w287,w301,w306,w342,w346,w368],[w185,w220,w287,w301,w306,w346,w376],[w185,w220,w287,w302,w306,w346,w368],[w185,w220,w287,w303,w306,w346,w368],[w185,w220,w287,w304,w306,w346,w368],[w185,w220,w287,w305,w306,w346,w368],[w185,w220,w287,w306,w307,w346,w368],[w185,w220,w287,w306,w308,w346,w368],[w185,w220,w287,w306,w309,w346,w368],[w185,w220,w287,w306,w314,w346,w368],[w185,w220,w287,w306,w317,w346,w368],[w185,w220,w287,w306,w320,w346,w368],[w185,w220,w287,w306,w322,w346,w368],[w185,w220,w287,w306,w323,w346,w368],[w185,w220,w287,w306,w324,w346,w368],[w185,w220,w287,w306,w327,w346,w368],[w185,w220,w287,w306,w329,w346,w368],[w185,w220,w287,w306,w330,w346,w368],[w185,w220,w287,w306,w334,w346,w368],[w185,w220,w287,w306,w336,w342,w346,w368],[w185,w220,w287,w306,w336,w346,w368],[w185,w220,w287,w306,w340,w346,w368],[w185,w220,w287,w306,w341,w346,w368],[w185,w220,w287,w306,w345,w346,w368],[w185,w220,w287,w306,w352,w368],[w185,w220,w287,w306,w353,w368],[w185,w220,w287,w306,w355,w368],[w185,w220,w287,w306,w357,w368],[w195,w257,w287,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 458) (nx := stop_x_7) (decHints stop_P 1357 [0xfe12e46e134e16e6,0xdf3e15b15b118800,0x41ae4ee616fe1a82,0x10a92df0413e25b4,0x841e15a1df115b9e,0x7e22e11e80e125e1,0xec99110e24220707,0xb3e2882df241e2ec,0x15e2ec9e96b1df20,0x2df499381df9225c,0x32df7e29928822d8,0xb8f1df2242200b07,0x91e11e2582df10e0,0x2a82df42e20b0bae,0x499581df9225c10e,0x120b20b990e1225b,0x711e0b1e16e22e13,0xd42df1042df102e1,0x8de14e8ee14e8ae1,0xb02e1b32e1bbe18,0xbaa0df0baa0df2e,0x222df481f0baa0df,0xbe1b5e75b7e1b1e8,0x10e1b00e1b11b1e8,0xe1b4e80e1b6c0e1b,0xe5f0eba0df81f889,0xe8c05fe35e8ba0df,0x42df302e37384e32,0x2b62df2e3e42df31,0xb70dfb90df5f1df2,0xe310e31e2134e80e,0x889e35e80eb70df0,0x8b70df48f1eb70df,0xe1d003600341e05e,0x4e1d2e606052e02,0x1df1d03e1d9c1df0,0x1e0146e81e51e0fd,0xe8556c46c0b5510b,0xdf5886e1d01e1d5,0x25e8ca0df91f0eca,0x94e8be902e270bfe,0x200fe988be24e8ee,0xdf12fe901fe511fe,0xe00e519e080e9592,0x272df9e02e1d0bf,0xe1dee501fe1d2e,0x2e17e01e57e00e1b,0x3e1be57010be46e0,0xde17e00e15e01e4,0x1e00d0df7e5591df,0xfe208046d6d103e1,0xda1df00bfe1de00c,0xe17106e10afeace0,0x1fe12e44e1b92df1,0x10afea5e85e12e81,0x12e812fe101fe76e,0xa5e82e10e6b0df0e,0x1e87e17106e10cfe,0xbb0df0e12e812fe1,0x5e10bfe05e82e10e,0xe011000ffe102fe0,0x58e0c1f01fe03e18,0xfe202fe08e22e805,0x884e00ecb0df502,0xe80e5f9f51e0db10,0x4fe208fe011fe28,0x100884e00e7b0df5,0x8e80e5fbf51e0db,0x1fe29b4e0e02dfce,0x1008812fe200fe00,0xe81e5471df51e0db,0xe63e13108e11e05b,0xfe11e43e17109e12,0x58e0701fe01e1022,0xfe07e22e0922df05,0xbf51e0db10cfe204,0x50080e5c92df0e5b,0x9b4e0712dfce01e,0x5b9e08e2952df27e,0xf51e0db112fe28e5,0x80e5e92df0e50c,0x3600345e21e00e51,0xe1df1e72e61e2b00,0x4782df41e204fe72,0x2df41e914091df41,0x18b00144c4f44b8,0x70dfebf0ef70df50,0xef70df55008b004f,0xe015fe20eab50e03,0x3e2692df07fe204f,0x70e5871df51e0db1,0xf40cfea1e50010e0,0xe043e1df0e4152d,0xe21e41e5007400ea,0x1ea14d81df410ea1,0xfea4474f44c82df4,0x8fe013fe21ea00b,0x71df51e0db10cfe2,0x50080e50a2df0e59,0xf0558e05b01fe01e,0xfe2de07e22e0a22d,0xdb16e00eeb0df508,0xa2df0e5a71df51e0,0x17fe20e510080e51,0x2792df07fe202fe0,0xe5c71df51e0db13e,0x1fe21e50010e09b0,0x508fe29e54e77e01,0x892df1e00e390df,0xe5e71df51e0db13e,0xe510080e52a2df0,0x2fe20e58e0227e0,0xf50e0fe0f5e50eec,0x345e24e0ec1e578,0x322df41e2b00360,0xdf020452df6684f6,0xe5007400741e04e1,0x882df41e20440441,0xdf41e914c81df414,0xcec00144e6f44d82,0x4e0f58f0ee0f500e,0xe03ee0f5500ec00,0x552df0dfe00ee0f5,0xdf6e5372df0e5ee0,0x8fe52e42e12e5982,0xe20e510070e0e0f0,0x2df07fe208fe011f,0x71df51e0db13e299,0x1e50010e0e0f0e5f,0x2df0efe2de015fe2,0x81df51e0db14e2a9,0xe51e11e05b5b1e56,0x52df242df02fe7c2,0xf1e51e07e1df0207,0x82df5e9514f5d62d,0xa7c7c50db991af9e,0xe2b5e21e0a5a50a0,0x2e72b94f2b422df1,0xf82df5e99e78e1df,0x6d04c50db994af9,0xb5e21e06c56c506d,0xc2bb4f2b522df1e2,0xf5e62df1e51e03e4,0xc10db11e4c5e1524,0xe21e0151501014c4,0xf06b2b622df1e2b5,0xe1df020852df342d,0x6b5f62df1e51e09,0xdb526b9192df5e9,0xc6b6b506b06d04c5,0xfecb9e72d77cb776,0xdfa70dfa70df2200,0xfe90df6ea70df0a1,0xdfa80df44f0ea80d,0x1ea80df257f23b2]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 341 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w2,w185,w220,w287,w306,w346,w368],[w4,w185,w220,w287,w306,w346,w368],[w5,w185,w220,w287,w306,w346,w368],[w6,w185,w220,w287,w306,w346,w368],[w19,w185,w220,w287,w306,w368],[w43,w185,w220,w287,w306,w346,w368],[w46,w185,w220,w287,w306,w346,w368],[w52,w185,w220,w287,w306,w346,w368],[w55,w185,w220,w287,w306,w346,w368],[w74,w185,w220,w287,w306,w346,w368],[w93,w185,w220,w287,w306,w346,w368],[w93,w185,w287,w306,w346,w368],[w99,w185,w220,w287,w306,w346,w368],[w105,w185,w220,w287,w306,w346,w368],[w145,w185,w220,w287,w306,w346,w368],[w153,w185,w220,w287,w306,w346,w368],[w158,w185,w220,w287,w306,w346,w368],[w175,w185,w220,w287,w306,w346,w368],[w185,w195,w220,w287,w306,w346,w368],[w185,w195,w287,w306,w346,w368],[w185,w213,w220,w287,w306,w346,w368],[w185,w219,w220,w287,w306,w346,w368],[w185,w220,w267,w287,w306,w346,w368],[w185,w220,w281,w287,w306,w346,w368],[w185,w220,w287,w301,w306,w346,w368],[w185,w220,w287,w306,w342,w346,w368],[w185,w220,w287,w306,w346,w368,w375],[w185,w220,w287,w306,w346,w368,w376]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 341) (nx := stop_x_8) (decHints stop_P 2121 [0x70e8ff1df8839b83,0xe8c12df8835b883,0xe8622df0e8822df,0x5e9b21f9e9b2e29f,0x90f9b9b2e829f29f,0x2f62f10f11f33b0f,0x17f81e29f04f80f8,0x81e29f38d372f1e8,0x9f00f1e29f1e842f,0xdf1e79b9b1e75e82,0xe75b3e7ae1df9e1,0xe7922df0e7b12df,0x82ef50df0e7522df,0x4fdd1b1b54f1e70e,0xf50dfd1fdd92fdda,0x713f2e71e884f80e,0xd1f1ba2f1b94f8be,0xdfd1f1e80ef50df,0xd8e8f50df51f0ef5,0x2df0e88e1df80ee,0x22df0e85b8870e80,0xe39f0e8422df0e8a,0x5bedd4fedc2f0e82,0xf98fed07fedd2f1e,0xf3e5b1e8e2f80e39,0x9f98f52f15ff2f61,0xb5b1e86e5b1e80e3,0x839fb4f0e39f98f5,0xb9b0e8139f6e8e4f,0x87e1df6e1df0e819,0x5b88170e8102df0e,0x88143f88a12df881,0xa24fa32f0e82e4cf,0x4fb2f1e86ea1af6f,0x71fb3f1a3f03f11f,0x7f85e11e80e4cf11,0x4cf05f0e4cf11e82,0xc7c74f2e814f1e81,0xa7fc4f87fe6f97f7,0xecc431df4c4c1af,0xc8afdaf60feaf4af,0xf7c4c7c9af7cc6f7,0xf7c35f7cd6f7c6a,0x37f4c4cbaf45f7c0,0xf47f7bfd7faaf57f,0x4cb7f25f51f55fc3,0xf4cb4f4ccaf4c8bf,0xb16f033f05fa1fc7,0x7023f0202df0709,0x2312df25b05b2e7f,0x49fc41df5db09b9b,0x8a88f03e49fa32df,0x6f2e21e0032dfa80,0xc5f349f49f5e9b21,0xcf020a5f08f9b030,0x9592f564f1e51e01,0xe49f9907f965f5e,0xe49f50a0a49fd6f,0xd1df0e709b9b0e70,0xdf7705b3e78d1df7,0xf46f0e70f0f77212,0x77087703e46fb32d,0xf1e2b5e21e7e22df,0x7f7f2e72b80f2bd5,0x91e71e46f77b5f3e,0xe46f9915f9a6f5e,0xf5071f0b6f46f7bf,0xf09b09b0e7f00e46,0x95f0302df0706d1d,0xaf1db01e5bb1f170,0xf03e59fc32df59f5,0x21e0b22df1808168,0xb8d2b41f2b2b015e,0x2e5b28f5b18f5b2,0xf15a2f538f55011e,0xe5b59f59f5e5b1b1,0x10159f8bf0e59f11,0x61df088f00e59f10,0xd1dfe3f09b09b9b7,0x6bf0502df070e8f4,0x2df25b05b268f070,0xf63fabf5db088211,0x43f85f06f3e63fa8,0x82b86f1e2b5e21e0,0x1e00af02075f3bf0,0x996f5e9085f3f1e5,0x6f63f33f0e63f528,0x3e63f814f88085f0,0x40f344f09b9b0770,0x2df0f9f3802df30e,0xfdb0902df023f0c2,0x808c71dffbf03e69,0xe9b070a02df871df,0x2e9b0e0bbf0040f5,0xb030671df369f69f,0x1e0471df0300cf79,0x5300971df07071e5,0xd4f3a71df69f69f3,0x1df69fc6f0e69f53,0x4f00e69f5024f0b7,0xe5b05c1df00e2d04,0x5f0d22df078f0770,0x5cf04ecc0602df09,0x1f1b702df1b8081b,0xe5b2d0471df02d0e,0xd81dfcccc051e01,0x2e5b56f5b77011f,0xf7f0791df0091df,0x191df75ecc881df,0xb981df013f7991df,0x1dfcc37f0ecc59e5,0x71df0ecc5003f029,0xb56f5bb81df2d2d0,0xdf67f691df381df5,0x91df581df1ecc391,0x1df1e5b491df20f8,0x1df1ecc2d1cf2dc8,0xecc9e5b2d10f2de8,0xa91df591dfcc57f1,0xb0f9f01ecc0afa3f,0xfc8f04c1df09b09,0x5b5b5a1df178f0f,0x1df7f1df1a1df15b,0xf02e36f1db07718f,0xf2a1df8084a1df7c,0xe010e91df1e0402d,0x7a04faf91dfaa012,0x70881df0100a1df,0x7075507b5f70c8f,0x6f1152f13a1df5e1,0x6f1010136f47f0e3,0xdf09b09b0fbf00e3,0xdf1e0c5cf08803c1,0x2df07cf06f1dfba1,0xfdb0bf1df06bf0f2,0x8a1df0e01e73e93,0x1df93f93f052e00c,0xdf070aa1df70809a,0x87880771e51e0981,0xf0e93f50c00ca1df,0x5f0e93f50c88da1d,0x93f5080ea1df93f2,0x7735b7731e9b700e,0xe7132df0e7db1df,0x32e250df0e7eb1df,0xe9b7fb1df773877,0x9e7e1f2e7de9b0e7,0xf1e250df3000c1df,0x1e250df3c2f31c1d,0x2f02c1df250df8af,0x735b5b21e250df03,0xb9b27244f3b02df2,0x2e7f2232df2acf29,0xf32e79f2db3bb1df,0x9bcb1df283828c1d,0xb9c1df9b9b5b5b5e,0x2ac1df379f79f5e9,0xf22bc1df3e5b9b23,0xcfcc1df1e79fe91d,0x79f9e5b8a1df54fb,0x2f6f266f79f9af1e,0xdf0709b16f01e79f,0x5b1acf170f9f0c02,0xb19b9b07b1df05b1,0x180ccf12e360df0d,0xbbf9b9b00ab1df08,0x16f5e9b9c1df9b9b,0xdf0d1df9b21f7e9b,0x11e0c81df0101d1,0x2d1df360df360df,0xd2f13d1df5e10a4f,0x60df6af0e360df11,0x8830e360df101013,0xfbf3d02dffd1df73,0x35b38c1df375b1df,0xe1dfccf36b1df35b,0xf8b1df88f3332df4,0x4e9b3e89fdb39b1d,0x9bac1df9b9b671df,0xcf9b9b86e9bc5f5e,0x1dfd81df33bd1df9,0xfd5f5e1dfcd1dfe8,0xdf6cf0e89f5cf91d,0x1df9a1df84f88dd1,0x89f89f35c341f30e,0x3e2f831e1df2e1df,0x1df89f35f0e89f5c,0xe70e89f5c86f883e,0x1df7081df79b79b0,0xe5b770cf7cb2e728,0xb1ccb08fcb0d1df1,0xb90fcb9cf50f50fc,0xe7432df0e75b2e7c,0xe72e50f0e72b1df0,0x1e5b774b1df0e780,0xe72f1df0e756f5b7,0xe72e50f0e70a1df0,0x5baa1df0e74f1df0,0x5f1e50f6e5b18f1e,0xfb2ffe1dffcf50f4,0xfe32dfcb71e50f3b,0xf1e5bcb181dff71d,0x1e50fcba5fcb1d1d,0x6f5bcbb0fcbbd1df,0x71b1df71f1df75b5,0xb1df73f1df70e50f,0xe50f6e5b28f1e5b3,0xf5f1dff8f50fbaf1,0x9b7701e50f75ff4,0x10bc1df2e70e71df,0x62facd1dfaa012e0,0x7c91df7715b2e70a,0x87712e3cf77136f7,0x91df2e70b1df771,0x1df5e19e7af1df77,0xaaf0e3cf1161f19f,0xe70e3cf101013cf,0x1bcc1df3e7e9f79b,0xfc64ffc2d1dffc1b,0x1df6cf99f99ffcfd,0x60df3e7fc17f88dd,0x32df0e7b91df70e2,0xe99f0e77a1df0e78,0xe7191df2e793f772,0x38f1bcf1df770e87,0x88df1df0e99ffd1b,0xf99fc3f0e99ffd1b,0xdf1e99ff3f88ef1d,0xb2acf22971df20c1,0xfaa215e29b2e5f29,0x12df27aa72fa0e1d,0x112213e5b78f172f,0xf012dfcf1df16d6d,0x11e5bb1f1ca1df94,0x828cf12ee60df1db,0x5bb1f0e5b258f281,0xdfb7f0ee60df17e,0xdf0ee60df12121e6,0xc1df8ca71df8c1c1,0xdbfcbf8c8c8c1df7,0xf8c3d1df1e5b8c8c,0xdfa9fa9f8c5c8c65,0xf8c42f881e1df2e1,0xf022df512df7de1d,0xf3e5b5cf681df748,0xa1dfa6f812df9f1d,0xf88df1df0ea9f5c3,0xf8cfe02df0e8da1d,0xf68f0bf932df912d,0x5b3ea9f5c5cebf91,0xaf0ea9f5c5b5b8ce,0x88612df712dfa9fc,0x1df2ea9f5c96f27f,0xaa1a66fab71dfa2c,0x5ea9ba1bfa9baccf,0x11f8ffcfa8a3e1df,0x22df71591df291df,0xf17cf17faf732df1,0xdf0e43f11b6f222d,0xb18cf1ea1df88ef1,0x2df5e15b1c51df15,0x8811e4f81612df71,0xf163f85f06f5e43f,0x322df843fc7f0e43,0xe43f185f06f0e8,0x3f09b29d1df6e21e,0xf2b5e1df1e2b9b02,0x1df0202f1df72b82,0xc8f077af1df7079,0x7071ef0f55c8f36f,0x95f05b2412df2e20,0x9f2f9812df1e95b2,0xff0fd7f0ef0f5779,0xbf4ef0f0b3f0222d,0x2dff0ff0f4bff0f2,0xbf08d9f80632df53,0x1d0bcf1e00ef0f56,0x8d70dfd70df052e0,0x1df79b2e8be1df2e,0x1e51e0991df0704f,0x12df893f3e877,0x2df2e80ed70df51d,0xf0ed70df55b2e8d1,0x8722df2e8d70df55,0x1e80db2e8861df2e,0x2b5e21e00e7d70df,0xf9b2e8ce1df2e81e,0x91df0205f1dffe1d,0xf1e8072e81e51e0a,0x8e12df2e85e9fa1d,0xfa1f0e750df55b2e,0x63f3e8322df8750d,0xe85bf88e750df3e8,0x0]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w185,w220,w287,w306,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 59 [0xb9b82f9b90f9b42f,0xbcc9b11f9b51f9b5,0xb60f9b92fb9fb9f9,0x2fb0f5b5b13fa2f9,0xfcc17f10f07f54f6,0x72f20f15fa4f0eb9,0xeb9fcc5b04f5b84f,0xb9fcc5b00f5b94f0,0x80fd4fb4fb9f8d0e,0x1eb9f21f]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18388243668492402896
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 7) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127417__k13

theorem PEqualNP.Outside.V_meta_127417__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388243668492402896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388243668492402896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127417__k13.upper, PEqualNP.Outside.V_meta_127417__k13.lower⟩
