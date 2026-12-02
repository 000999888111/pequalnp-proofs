import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127486__k13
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

def w0 : Nat := 0xb0b0b0b0b0b0b0b0
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0x8c8c8c8c8c8c8c8c
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0x8888888888888888
def w5 : Nat := 0x4444444444444444
def w6 : Nat := 0xa0a0a0a0a0a0a0a0
def w7 : Nat := 0x5050505050505050
def w8 : Nat := 0xaaaaaaaaaaaaaaaa
def w9 : Nat := 0xf4f4f4f4f4f4f4f4
def w10 : Nat := 0xaeaeaeaeaeaeaeae
def w11 : Nat := 0xeeeeeeeeeeeeeeee
def w12 : Nat := 0xfcfcfcfcfcfcfcfc
def w13 : Nat := 0xc0c0c0c0c0c0c0c
def w14 : Nat := 0xecececececececec
def w15 : Nat := 0x8a8a8a8a8a8a8a8a
def w16 : Nat := 0xa0a0a0a0a0a0a0a
def w17 : Nat := 0x3030303030303030
def w18 : Nat := 0xf2f2f2f2f2f2f2f2
def w19 : Nat := 0xcececececececece
def w20 : Nat := 0x2222222222222222
def w21 : Nat := 0xfafafafafafafafa
def w22 : Nat := 0xc4c4c4c4c4c4c4c4
def w23 : Nat := 0xa2a2a2a2a2a2a2a2
def w24 : Nat := 0xc0c0c0c0c0c0c0c0
def w25 : Nat := 0x4c4c4c4c4c4c4c4c
def w26 : Nat := 0x2a2a2a2a2a2a2a2a
def w27 : Nat := 0xa8a8a8a8a8a8a8a8
def w28 : Nat := 0xff00ff00ff00ff00
def w29 : Nat := 0xf0fcf0fcf0fcf0fc
def w30 : Nat := 0xcc00cc00cc00cc00
def w31 : Nat := 0xffccffccffccffcc
def w32 : Nat := 0xcc00cc00cc00cc
def w33 : Nat := 0x3300330033003300
def w34 : Nat := 0xaa00aa00aa00aa00
def w35 : Nat := 0x54fc54fc54fc54fc
def w36 : Nat := 0xfc54fc54fc54fc54
def w37 : Nat := 0xe0e0e0e0e0e0e0e
def w38 : Nat := 0x202020202020202
def w39 : Nat := 0xaa00aa00aa00aa
def w40 : Nat := 0x3232323232323232
def w41 : Nat := 0xfc00fc00fc00fc00
def w42 : Nat := 0xfc00fc00fc00fc
def w43 : Nat := 0xcc88cc88cc88cc88
def w44 : Nat := 0xcc44cc44cc44cc44
def w45 : Nat := 0xf030f030f030f030
def w46 : Nat := 0xf0b8f0b8f0b8f0b8
def w47 : Nat := 0xffaaffaaffaaffaa
def w48 : Nat := 0x44004400440044
def w49 : Nat := 0x88008800880088
def w50 : Nat := 0xfff0fff0fff0fff0
def w51 : Nat := 0xf000f000f000f0
def w52 : Nat := 0xfa00fa00fa00fa00
def w53 : Nat := 0xeeaaeeaaeeaaeeaa
def w54 : Nat := 0xbbaabbaabbaabbaa
def w55 : Nat := 0xfaaafaaafaaafaaa
def w56 : Nat := 0xee00ee00ee00ee00
def w57 : Nat := 0xee00ee00ee00ee
def w58 : Nat := 0x1100110011001100
def w59 : Nat := 0xbb00bb00bb00bb00
def w60 : Nat := 0xc8c8c8c8c8c8c8c8
def w61 : Nat := 0xfa00fa00fa00fa
def w62 : Nat := 0xddccddccddccddcc
def w63 : Nat := 0x5500550055005500
def w64 : Nat := 0x5454545454545454
def w65 : Nat := 0xf300f300f300f300
def w66 : Nat := 0xafaaafaaafaaafaa
def w67 : Nat := 0xcfcccfcccfcccfcc
def w68 : Nat := 0xf000f000f000f00
def w69 : Nat := 0xaaa0aaa0aaa0aaa
def w70 : Nat := 0xaa0aaa0aaa0aaa0a
def w71 : Nat := 0x4cec4cec4cec4cec
def w72 : Nat := 0xf000f000f000f000
def w73 : Nat := 0xa000a000a000a000
def w74 : Nat := 0xa000a000a000a0
def w75 : Nat := 0xffff0000ffff0000
def w76 : Nat := 0xe0e0e0e0e0e0e0e0
def w77 : Nat := 0xeeee0000eeee0000
def w78 : Nat := 0xeeee0000eeee
def w79 : Nat := 0x3333000033330000
def w80 : Nat := 0xfafa0000fafa0000
def w81 : Nat := 0xfefefefefefefefe
def w82 : Nat := 0xdcdcdcdcdcdcdcdc
def w83 : Nat := 0xbabababababababa
def w84 : Nat := 0xf0c0f0c0f0c0f0c
def w85 : Nat := 0xfcfcf0f0fcfcf0f0
def w86 : Nat := 0xffccff00ffccff00
def w87 : Nat := 0xffffffff00000000
def w88 : Nat := 0xfcfcf0f000000000
def w89 : Nat := 0xf0c0f000f0c0f00
def w90 : Nat := 0xf0f0fcfcf0f0fcfc
def w91 : Nat := 0x7744770077447700
def w92 : Nat := 0xffcc770000000000
def w93 : Nat := 0xf3f0f3f0f3f0f3f0
def w94 : Nat := 0xf8f8f8f800000000
def w95 : Nat := 0xf8f8f8f888888888
def w96 : Nat := 0xffcc7700ffcc7700
def w97 : Nat := 0x3030fcfc3030fcfc
def w98 : Nat := 0xcccc0000cccc0000
def w99 : Nat := 0xf0f0f0f000000000
def w100 : Nat := 0xf0f0f0f00000000
def w101 : Nat := 0xcccccccc00000000
def w102 : Nat := 0x3300ff003300ff00
def w103 : Nat := 0xf7f4f7f4f7f4f7f4
def w104 : Nat := 0xffcc0000ffcc0000
def w105 : Nat := 0xffccffcc00000000
def w106 : Nat := 0xffffff00ffffff00
def w107 : Nat := 0xff000000ff00
def w108 : Nat := 0xf0c0ffccf0c0ffcc
def w109 : Nat := 0xf0f00000f0f0000
def w110 : Nat := 0xffff000000000000
def w111 : Nat := 0xf0c0f0c0ffccffcc
def w112 : Nat := 0xffcc000000000000
def w113 : Nat := 0xcccc0000cccc
def w114 : Nat := 0xf8f8000088880000
def w115 : Nat := 0xf8f800008888
def w116 : Nat := 0xffccff0000000000
def w117 : Nat := 0xf3f0fff0f3f0fff0
def w118 : Nat := 0xaaaaaaaaaaaa
def w119 : Nat := 0xfffcfffcfffcfffc
def w120 : Nat := 0x3300ffcc3300ffcc
def w121 : Nat := 0xf0c03000f0c0300
def w122 : Nat := 0xf0c0f0cffccffcc
def w123 : Nat := 0xffcc3300ffcc3300
def w124 : Nat := 0xf0f0fff0f0f0fff0
def w125 : Nat := 0xaa88aa00aa88aa00
def w126 : Nat := 0x3000f00ffccff00
def w127 : Nat := 0x3330333033303330
def w128 : Nat := 0xf800f800f800f8
def w129 : Nat := 0xf8f80000f8f80000
def w130 : Nat := 0xf8f8f8f8f8f8f8f8
def w131 : Nat := 0x3030f8f83030f8f8
def w132 : Nat := 0xf8f83030f8f83030
def w133 : Nat := 0xfff8fff800000000
def w134 : Nat := 0xf8f80000f8f8
def w135 : Nat := 0xfff8fff8ff00ff00
def w136 : Nat := 0xf7f0f7f0f7f0f7f0
def w137 : Nat := 0x3f3f3f3f00000000
def w138 : Nat := 0xfcfcfcfc00000000
def w139 : Nat := 0xff0cff0cff0cff0c
def w140 : Nat := 0xff33ff33ff00ff00
def w141 : Nat := 0x88ff88ff88888888
def w142 : Nat := 0xff30ff30ff30ff30
def w143 : Nat := 0xcfcfcfcf00000000
def w144 : Nat := 0x7744774477447744
def w145 : Nat := 0xf3f0f3f00000000
def w146 : Nat := 0xf0c0f0c0f0c0f0c0
def w147 : Nat := 0xf0c0f0c00000000
def w148 : Nat := 0xfff0ff00fff0ff00
def w149 : Nat := 0xff0fff00ff0fff00
def w150 : Nat := 0xffcc0000ffcc
def w151 : Nat := 0xffff888888888888
def w152 : Nat := 0xf3f3f3f3f0f0f0f0
def w153 : Nat := 0xf0fcf0fc00000000
def w154 : Nat := 0xfcf0fcf00000000
def w155 : Nat := 0xfff3fff3f0f0f0f0
def w156 : Nat := 0x3330fff03330fff0
def w157 : Nat := 0xfcccf000fcccf000
def w158 : Nat := 0xcfcc0f00cfcc0f00
def w159 : Nat := 0xfff0fff000000000
def w160 : Nat := 0xff0fff0f00000000
def w161 : Nat := 0xf0c0f0c0f000f00
def w162 : Nat := 0x888f888f88888888
def w163 : Nat := 0xf800f800880088
def w164 : Nat := 0x30fc30fc30fc30fc
def w165 : Nat := 0xfc30fc30fc30fc30
def w166 : Nat := 0xc0c0c0cfcfcfcfc
def w167 : Nat := 0xfcfc0000fcfc0000
def w168 : Nat := 0xfcfc0000fcfc
def w169 : Nat := 0xfcfcfcfcfcfc
def w170 : Nat := 0xc0c0c0c00000000
def w171 : Nat := 0xf3f0f3f0fff0fff0
def w172 : Nat := 0xfcf0fcf0fcf0fcf0
def w173 : Nat := 0x33cc33cc33cc33cc
def w174 : Nat := 0xaa88aa88aa88aa88
def w175 : Nat := 0xffcc330000000000
def w176 : Nat := 0xaa00aa00aaaaaaaa
def w177 : Nat := 0xcccccccccccc
def w178 : Nat := 0xffccffccffcc
def w179 : Nat := 0x22aaaaaaaaaaaa
def w180 : Nat := 0xc000cf0fcf0fc
def w181 : Nat := 0xccfcccfcccfcccfc
def w182 : Nat := 0xfffcf3f0fffcf3f0
def w183 : Nat := 0xf0000000f00
def w184 : Nat := 0x3000f0003000f00
def w185 : Nat := 0xfcccf0000cccc
def w186 : Nat := 0x333c333c333c333c
def w187 : Nat := 0xf0c0f0cfffcfffc
def w188 : Nat := 0xf0fcf0fc000c000c
def w189 : Nat := 0xc000ccccccccc
def w190 : Nat := 0xfff0333033303330
def w191 : Nat := 0xf0f0fcfcfcfcfcfc
def w192 : Nat := 0xfff8fff8fff8fff8
def w193 : Nat := 0xff70ff70ff70ff70
def w194 : Nat := 0x7070707070707070
def w195 : Nat := 0xff88ff88ff88ff88
def w196 : Nat := 0x88ff000088ff0000
def w197 : Nat := 0x7700770077007700
def w198 : Nat := 0xffc0ffc0ffc0ffc0
def w199 : Nat := 0xf3f3f3f300000000
def w200 : Nat := 0x3333333300000000
def w201 : Nat := 0xff00ff0000000000
def w202 : Nat := 0xff00ff00000000
def w203 : Nat := 0xcfcf0000cfcf0000
def w204 : Nat := 0xf0f00000f0f00000
def w205 : Nat := 0xffccffcc
def w206 : Nat := 0xff33ff3300000000
def w207 : Nat := 0xccff0000ccff0000
def w208 : Nat := 0x3030f0f03030f0f0
def w209 : Nat := 0xfcfcfcfcf0f0f0f0
def w210 : Nat := 0xffccffccff00ff00
def w211 : Nat := 0xcccc0000ffff0000
def w212 : Nat := 0xfcccfcccfcccfccc
def w213 : Nat := 0xccc0ccc0ccc0ccc
def w214 : Nat := 0xfff00000fff0000
def w215 : Nat := 0x7770777077707770
def w216 : Nat := 0xfff00000fff00000
def w217 : Nat := 0xf000f00000000
def w218 : Nat := 0x88f888f888f888f8
def w219 : Nat := 0xc0ccc0ccc0ccc0cc
def w220 : Nat := 0xfff0fff0ff00ff00
def w221 : Nat := 0xff0fff0fff00ff00
def w222 : Nat := 0xffccccccffcccccc
def w223 : Nat := 0xcccccc00cccccc
def w224 : Nat := 0xfff0f0f0fff0f0f0
def w225 : Nat := 0xffccffcccccccccc
def w226 : Nat := 0xcc00cccccccccc
def w227 : Nat := 0xfff0fff0f0f0f0f0
def w228 : Nat := 0x3c3c3c3c3c3c3c3c
def w229 : Nat := 0x3f0c3f0c3f0c3f0c
def w230 : Nat := 0xf3c0f3c0f3c0f3c0
def w231 : Nat := 0xfcfc3030fcfc3030
def w232 : Nat := 0xccc0ccc0ccc0ccc0
def w233 : Nat := 0xc0c0ccccc0c0cccc
def w234 : Nat := 0xfffcfffc00000000
def w235 : Nat := 0xfcfcfcfc
def w236 : Nat := 0xfffcfffcff00ff00
def w237 : Nat := 0x3000300ff00ff00
def w238 : Nat := 0xff03ff03ff00ff00
def w239 : Nat := 0xfcfcfc00fcfcfc
def w240 : Nat := 0xfc00fcfcfcfcfc
def w241 : Nat := 0xff0cff0c00000000
def w242 : Nat := 0xff0cff0cff00ff00
def w243 : Nat := 0xfff3fff3ff00ff00
def w244 : Nat := 0xff0cff0c0c0c0c0c
def w245 : Nat := 0xfcf0fcf000000000
def w246 : Nat := 0xfcf0fcf0cc00cc00
def w247 : Nat := 0xcc0ccc0ccc0ccc0c
def w248 : Nat := 0xf0cffcc0f0cffcc
def w249 : Nat := 0xa0a0a0aaaaaaaaa
def w250 : Nat := 0xc0c0c0ccccccccc
def w251 : Nat := 0xaa88aa8800000000
def w252 : Nat := 0xfffff0f0f0f0f0f0
def w253 : Nat := 0xffffff00ff00ff00
def w254 : Nat := 0xf0fcf0fc00cc00cc
def w255 : Nat := 0xfcfcfcfccccccccc
def w256 : Nat := 0x88aa88aa88aa88aa
def w257 : Nat := 0xf3f0f3f033003300
def w258 : Nat := 0xfffcfff0fffcfff0
def w259 : Nat := 0xff30fff0ff30fff0
def w260 : Nat := 0x88888888aaaaaaaa
def w261 : Nat := 0xf0fff0fff0f0f0f0
def w262 : Nat := 0x8888aaaa8888aaaa
def w263 : Nat := 0xf030f000f030f00
def w264 : Nat := 0xfffcfffcfff0fff0
def w265 : Nat := 0x33303330fff0fff0
def w266 : Nat := 0xcfcccfcc0f000f00
def w267 : Nat := 0xffff3333ffff0000
def w268 : Nat := 0xfff3fff3fff0fff0
def w269 : Nat := 0xf030f030f000f00
def w270 : Nat := 0xcc00cc00ff00ff00
def w271 : Nat := 0xccc0ccc0fff0fff0
def w272 : Nat := 0x3f333f330f000f00
def w273 : Nat := 0xfcccfccc00000000
def w274 : Nat := 0xaaa8aaa8aaa8aaa8
def w275 : Nat := 0xfffc0000fffc0000
def w276 : Nat := 0xc000c000c000c
def w277 : Nat := 0x888a888a888a888a
def w278 : Nat := 0xcccf0000cccf0000
def w279 : Nat := 0xaaa0aaa0aaa0aaa0
def w280 : Nat := 0xaaa0aaa0aaaaaaaa
def w281 : Nat := 0xfff00000ffff0000
def w282 : Nat := 0xfff0fff0fff0
def w283 : Nat := 0xff0cffccff0cffcc
def w284 : Nat := 0xffc0ffccffc0ffcc
def w285 : Nat := 0xfc00fc00cc00cc
def w286 : Nat := 0xff0cff0cffccffcc
def w287 : Nat := 0xcf00cf00cc00cc
def w288 : Nat := 0xffc0ffc0ffccffcc
def w289 : Nat := 0xf0fcfcfcf0fcfcfc
def w290 : Nat := 0xf0c0f0c0c0c0c0c
def w291 : Nat := 0xf0fcf0fcfcfcfcfc
def w292 : Nat := 0x44cc44cc44444444
def w293 : Nat := 0xc0f0c0f0c0c0c0c
def w294 : Nat := 0xfcf0fcf0fcfcfcfc
def w295 : Nat := 0xff00ffccffccffcc
def w296 : Nat := 0xf0f0f000f000f00
def w297 : Nat := 0x7777000077770000
def w298 : Nat := 0xff000000ff000000
def w299 : Nat := 0xff000000ff0000
def w300 : Nat := 0x303030300000000
def w301 : Nat := 0x33ff33ff00000000
def w302 : Nat := 0x33003300000000
def w303 : Nat := 0xcc00cc00000000
def w304 : Nat := 0xccffccff00000000
def w305 : Nat := 0xf3f3f0f0f3f3f0f0
def w306 : Nat := 0xff33ff00ff33ff00
def w307 : Nat := 0x33003300ff00ff00
def w308 : Nat := 0xfff0fff00000000
def w309 : Nat := 0xf0000000f0000
def w310 : Nat := 0xf0fff0ff00000000
def w311 : Nat := 0xfcfcccccfcfccccc
def w312 : Nat := 0xc0ccccc0c0ccccc
def w313 : Nat := 0xcfcfcccccfcfcccc
def w314 : Nat := 0xcfcfcfcfcccccccc
def w315 : Nat := 0xc0c0c0c0cccccccc
def w316 : Nat := 0xccffccffcccccccc
def w317 : Nat := 0xcc00cc00cccccccc
def w318 : Nat := 0xffffcccccccccccc

def s0_T : Nat := 0x7c7c7c7c7c7c7c7c
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x8,0x10,0x20,0x40]
def s0_QM : List Nat := [0x1,0x2,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w1,w3],[w5,w1,w3],[w6,w1,w3],[w7,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [0x10]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x3210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x5e5e5e5e5e5e5e5e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s1_QM : List Nat := [0x1,0x20,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w8,w9],[w10,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w11,w3],[w5,w8,w3],[w8,w3,w12],[w13,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x7474747474747474
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x4,0x10,0x20,0x40]
def s2_QM : List Nat := [0x1,0x2,0x8,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x4e4e4e4e4e4e4e4e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x4,0x8,0x40]
def s3_QM : List Nat := [0x1,0x10,0x20,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x4646464646464646
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x40]
def s4_QM : List Nat := [0x1,0x8,0x10,0x20,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w8,w14],[w15,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w6,w8,w1],[w16,w8,w1],[w8,w1,w12],[w17,w8,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x3e3e3e3e3e3e3e3e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x4,0x8,0x10,0x20]
def s5_QM : List Nat := [0x1,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w1,w18],[w19,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w1,w11,w3],[w20,w1,w3],[w1,w3,w21],[w16,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [0x10]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x3210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x1e1e1e1e1e1e1e1e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x4,0x8,0x10]
def s6_QM : List Nat := [0x1,0x20,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1 : List (List Nat) := [[w11,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w8,w11,w3],[w1,w11,w3],[w11,w3],[w20,w1,w3],[w5,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0x0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [0x43210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x3636363636363636
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x4,0x10,0x20]
def s7_QM : List Nat := [0x1,0x8,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1 : List (List Nat) := [[w1,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w8,w1,w21],[w1,w3,w21],[w1,w21],[w16,w1,w3],[w7,w8,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0x0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [0x43210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x6e6e6e6e6e6e6e6e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s8_QM : List Nat := [0x1,0x10,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w8,w22],[w23,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w6,w8,w1],[w16,w8,w1],[w8,w24,w1],[w13,w8,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xe6e6e6e6e6e6e6e6
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,5,6,7],[0,3,4])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x4,0x20,0x40,0x80]
def s9_QM : List Nat := [0x1,0x8,0x10]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w25,w8],[w26,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w6,w8,w1],[w16,w8,w1],[w8,w24,w1],[w13,w8,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0xacacacacacacacac
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x4,0x8,0x20,0x80]
def s10_QM : List Nat := [0x1,0x2,0x10,0x40]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_2 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 0xcacacacacacacaca
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x8,0x40,0x80]
def s11_QM : List Nat := [0x1,0x4,0x10,0x20]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_2 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 0x6464646464646464
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x4,0x20,0x40]
def s12_QM : List Nat := [0x1,0x2,0x8,0x10,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 31 3 5 32 1057 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w8,w19],[w27,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w6,w8,w1],[w16,w8,w1],[w8,w1,w12],[w17,w8,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [0x10]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0xe4e4e4e4e4e4e4e4
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x4,0x20,0x40,0x80]
def s13_QM : List Nat := [0x1,0x2,0x8,0x10]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_2 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s14_T : Nat := 0x2e2e2e2e2e2e2e2e
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x4,0x8,0x20]
def s14_QM : List Nat := [0x1,0x10,0x40,0x80]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_2 : List (List Nat) := [[w8,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 0x77fc77fc77fc77fc
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,7,8,9,10,12,13,14],[0,1,11,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s15_QM : List Nat := [0x1,0x2,0x800,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 12 4 16 18764998447377 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x5e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0x7774777477747774
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,4,5,6,8,9,10,12,13,14],[0,1,3,7,11,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s16_QM : List Nat := [0x1,0x2,0x8,0x80,0x800,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0x74fc74fc74fc74fc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,6,7,10,12,13,14],[0,1,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x1000,0x2000,0x4000]
def s17_QM : List Nat := [0x1,0x2,0x100,0x200,0x800,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0x747c747c747c747c
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11)]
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
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,10,12,13,14],[0,1,7,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x400,0x1000,0x2000,0x4000]
def s18_QM : List Nat := [0x1,0x2,0x80,0x100,0x200,0x800,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 0x545e545e545e545e
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,6,10,12,14],[0,5,7,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x4,0x8,0x10,0x40,0x400,0x1000,0x4000]
def s19_QM : List Nat := [0x1,0x20,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x5e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0x7fc07fc07fc07fc
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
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
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(2,[(1,0,1)]),(1,[(2,0,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,7,8,9,10],[0,1,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400]
def s20_QM : List Nat := [0x1,0x2,0x800,0x1000,0x2000,0x4000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s20_d_2 : List (List Nat) := [[w4,w29,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0x4]) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w8,w1,w29,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decHints s20_P 1 [0x3]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w8,w30,w1,w3,w28],[w8,w1,w3,w28,w31],[w32,w8,w1,w3,w28],[w33,w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 12 [0x126031221521]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 4 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (decHints s20_P 16 [0x733e022e13e022e1,0x1e098]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 0xfc7cfc7cfc7cfc7c
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,6,10,11,12,13,14,15],[0,1,7,8,9])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s21_QM : List Nat := [0x1,0x2,0x80,0x100,0x200]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0xae0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0xcce0cce0cce0cce0
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,6,7,10,11,14,15],[0,1,2,3,4,8,9,12,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x20,0x40,0x80,0x400,0x800,0x4000,0x8000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x200,0x1000,0x2000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 0x363e363e363e363e
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(1,[(1,0,2)]),(0,[(2,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5,9,10,12,13],[0,6,7,8,11,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x200,0x400,0x1000,0x2000]
def s23_QM : List Nat := [0x1,0x40,0x80,0x100,0x800,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,1,6,4,3,5,7,8,9]]
def s23_d_2 : List (List Nat) := [[w34,w1,w18]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0x4]) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 1 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w8,w1,w18,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 1) (nx := s23_x_2) (decHints s23_P 1 [0x3]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w4,w8,w1,w3,w28],[w8,w1,w11,w3,w28],[w20,w8,w1,w3,w28],[w5,w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 12 [0x26021320520]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 4 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 4) (nx := s23_x_4) (decHints s23_P 20 [0x1e1021e03e19873,0xe020e021e]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 0x361e361e361e361e
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],true) := mkSlice (w := 1) s24_B s10_B s10_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],true)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(2,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(3,[(0,0,2)]),(2,[(0,0,2)]),(3,[(2,0,2)]),(2,[(2,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,9,10,12,13],[0,5,6,7,8,11,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x4,0x8,0x10,0x200,0x400,0x1000,0x2000]
def s24_QM : List Nat := [0x1,0x20,0x40,0x80,0x100,0x800,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 13 13 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[4,0,1,2,3,5,7,6,8,13,14,17,18,19,9,11],[15,16,20,21,22,23,26,27,28,10,29,12,30,24,25,31],[32,33]]
def s24_d_3 : List (List Nat) := [[w35,w8,w1,w3],[w8,w1,w3,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w16,w1,w11,w3,w28],[w34,w1,w11,w3],[w37,w8,w1,w3,w28],[w8,w1,w3,w18,w28],[w38,w8,w1,w3,w28],[w20,w1,w3,w21,w28],[w16,w20,w1,w3,w28],[w20,w34,w8,w1,w3],[w20,w34,w1,w3],[w39,w20,w8,w1,w3],[w39,w1,w3,w21],[w40,w8,w1,w3,w28],[w8,w1,w19,w3,w28],[w16,w34,w8,w1,w3],[w39,w16,w8,w1,w3],[w39,w16,w1,w3],[w34,w8,w1,w3,w12],[w39,w8,w1,w3,w12],[w27,w8,w1,w3,w28],[w8,w1,w3,w41,w12],[w42,w8,w1,w3,w12]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 40 [0x2203612067700e75,0x511050502e82e600,0x1221a291001e]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 21 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w8,w1,w11,w3,w28],[w20,w8,w1,w3,w28],[w8,w1,w3,w21,w28],[w16,w8,w1,w3,w28],[w34,w8,w1,w3],[w39,w8,w1,w3],[w8,w1,w3,w12,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 21) (nx := s24_x_4) (decHints s24_P 158 [0x40400a70900e4044,0x441220211035b037,0x4404122130b6b340,0x31b069b8b67b2b1b,0x2c404ab80e00e303,0xc433122021103803,0x3032b912213040b3,0xb7e1211db5cb5bb3,0x3b0bb0eb08b7ba03,0xb04b7e20e1eb3bfb,0x1c4b0dbcbab00c09,0x331cfb00b04c0c4b,0x1226c2115c41e34]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 7 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 7) (nx := s24_x_5) (decHints s24_P 26 [0xb220b136b5b34a94,0x12211221342b311]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 0x3efe3efe3efe3efe
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s25_QM : List Nat := [0x1,0x100,0x4000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 12 4 16 18764998447377 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x5e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 0x1e5e1e5e1e5e1e5e
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(2,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,6,9,10,11,12],[0,5,7,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x4,0x8,0x10,0x40,0x200,0x400,0x800,0x1000]
def s26_QM : List Nat := [0x1,0x20,0x80,0x100,0x2000,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,1,6,4,3,5,7,8,9]]
def s26_d_2 : List (List Nat) := [[w10,w30,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x4]) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w10,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 1) (nx := s26_x_2) (decHints s26_P 1 [0x3]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w8,w24,w1,w3,w28],[w8,w1,w3,w12,w28],[w13,w8,w1,w3,w28],[w17,w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 12 [0x26021320520]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 4 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 4) (nx := s26_x_4) (decHints s26_P 18 [0x1e098730e02007e1,0x22e02]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 0x3c743c743c743c74
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s27_B s11_B s11_L (by decide +kernel)
def s27_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false),(0xcccccccccccccccc,3,[0,2,3],true)]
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
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,2)]),(0,[(2,0,2)]),(1,[(1,1,2)]),(0,[(2,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,4,5,6,10,11,12,13],[0,1,3,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x4,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000]
def s27_QM : List Nat := [0x1,0x2,0x8,0x80,0x100,0x200,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,2,3,8,9,10,11,1,4,5,6,7,12,13,14]]
def s27_d_1 : List (List Nat) := [[w43,w29],[w44,w45],[w1,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 3 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w1,w29,w47],[w39,w1,w45],[w48,w1,w29],[w49,w1,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 3) (nx := s27_x_1) (decHints s27_P 6 [0x545343]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w8,w1,w29,w28],[w8,w1,w45,w28],[w32,w8,w1,w29],[w32,w8,w1,w45]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [0x6543]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 4 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w8,w24,w1,w3,w28],[w13,w8,w1,w3,w28],[w8,w30,w1,w3],[w32,w8,w1,w3,w28],[w32,w8,w1,w3],[w8,w1,w3,w28,w50],[w51,w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 4) (nx := s27_x_3) (decHints s27_P 23 [0x1891984370212211,0xba22651]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 7 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 7) (nx := s27_x_4) (decHints s27_P 22 [0x124230e073e072e0,0x13b2b111b625]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 0xf088f088f088f088
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s28_B s11_B s11_L (by decide +kernel)
def s28_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,7,12,13,14,15],[0,1,2,4,5,6,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x8,0x80,0x1000,0x2000,0x4000,0x8000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x800]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0x0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 0xfc74fc74fc74fc74
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,4,5,6,10,11,12,13,14,15],[0,1,3,7,8,9])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x4,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_QM : List Nat := [0x1,0x2,0x8,0x80,0x100,0x200]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0xfc88fc88fc88fc88
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,10,11,12,13,14,15],[0,1,2,4,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x36fe36fe36fe36fe
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s31_B s7_B s7_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,4,5,6,7,9,10,12,13],[0,8,11,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x2000]
def s31_QM : List Nat := [0x1,0x100,0x800,0x4000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x4e0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0x3654365436543654
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],true) := mkSlice (w := 4) s32_B s11_B s11_L (by decide +kernel)
def s32_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],true)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,0,2)]),(0,[(1,0,2)]),(1,[(0,0,2)]),(0,[(3,0,2)]),(1,[(3,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,4,6,9,10,12,13],[0,1,3,5,7,8,11,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x4,0x10,0x40,0x200,0x400,0x1000,0x2000]
def s32_QM : List Nat := [0x1,0x2,0x8,0x20,0x80,0x100,0x800,0x4000,0x8000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,2,0,4,3,6,5,10,11,7,12,16,13,8,9,18],[14,15,17,19,20,24,25,29,30,32,34,35,40,21,22,23],[26,27,28,31,33,36,37,38,39,41,42,43,44]]
def s32_d_3 : List (List Nat) := [[w40,w8,w1,w52],[w1,w53,w21,w28],[w54,w1,w21,w28],[w1,w52,w55,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0x5]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 4 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w8,w30,w11,w3,w28],[w33,w8,w11,w3,w28],[w8,w1,w56,w11,w3],[w8,w1,w56,w3,w28],[w8,w1,w56,w3],[w57,w8,w1,w11,w3],[w58,w8,w1,w3,w28],[w8,w59,w1,w3,w28],[w33,w5,w8,w3,w28],[w40,w8,w1,w3,w28],[w8,w1,w3,w52,w28],[w8,w1,w3,w52],[w8,w60,w1,w21,w28],[w40,w8,w1,w21,w28],[w8,w30,w1,w21,w28],[w33,w8,w1,w21,w28],[w8,w1,w52,w21,w28],[w8,w1,w52,w21],[w61,w8,w1,w21],[w7,w8,w30,w1,w28],[w33,w7,w8,w1,w28],[w8,w1,w62,w3,w28],[w33,w63,w8,w1,w3],[w64,w8,w1,w3,w28],[w8,w30,w3,w12,w28],[w33,w8,w3,w12,w28],[w8,w1,w3,w41,w28],[w8,w10,w1,w3,w28],[w8,w1,w3,w65,w28],[w8,w1,w3,w65],[w13,w33,w8,w3,w28],[w8,w1,w53,w3,w28],[w8,w54,w1,w3,w28],[w8,w66,w1,w3,w28],[w8,w1,w67,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 4) (nx := s32_x_3) (decHints s32_P 59 [0x35993515011e60e2,0xe51051a61873539,0x32b32e535733951b,0x682443b3033b2301,0x3a]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 35 = s32_d_4.length := by decide +kernel
def s32_d_5 : List (List Nat) := [[w8,w1,w11,w3,w28],[w5,w8,w1,w3,w28],[w8,w1,w3,w21,w28],[w8,w1,w21,w28],[w7,w8,w1,w28],[w63,w8,w1,w3,w28],[w8,w1,w3,w12,w28],[w13,w8,w1,w3,w28],[w8,w30,w1,w3,w28],[w33,w8,w1,w3,w28],[w68,w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 35) (nx := s32_x_4) (decHints s32_P 228 [0xa0330871e14140e1,0xe140b226b25b1b,0x4b41e1417b224043,0xb4340330152e0100,0x22322c9b33030108,0x33c0e15110e01e13,0xc536c5cbb55ab4c3,0xb2bcb5e15e010037,0x1033040b8c422db2,0x9c13103eb1e20e12,0xac30400cfb0e0400,0xe244040014bc1322,0x11c4004003dccc40,0x300e26cbab4741ec,0xbfc140e24fb2404,0xdbbb4b8240330221,0xd123b0e241c0ceb2,0x3032022431d4130,0xe20]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 11 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 11) (nx := s32_x_5) (decHints s32_P 26 [0xb2215b011ba08171,0x2208b224b07b0b06,0x9b]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 0xc0a0c0a0c0a0c0a0
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[5,7,14,15],[0,1,2,3,4,6,8,9,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x20,0x80,0x4000,0x8000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 4095 4 12 4096 68736258049 281474976710655 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 0x6eee6eee6eee6eee
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s34_B s8_B s8_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000]
def s34_QM : List Nat := [0x1,0x10,0x100,0x1000,0x8000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0xae0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 0x6e4e6e4e6e4e6e4e
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s35_B s8_B s8_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,6,9,10,11,13,14],[0,4,5,7,8,12,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x2,0x4,0x8,0x40,0x200,0x400,0x800,0x2000,0x4000]
def s35_QM : List Nat := [0x1,0x10,0x20,0x80,0x100,0x1000,0x8000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x5e0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 0xceaaceaaceaaceaa
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,5,7,9,10,11,14,15],[0,2,4,6,8,12,13])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x400,0x800,0x4000,0x8000]
def s36_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x1000,0x2000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 0x8a808a808a808a8
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x8,0x20,0x80,0x800]
def s37_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 4095 4 12 4096 68736258049 281474976710655 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T : Nat := 0xe646e646e646e646
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s38_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],true) := mkSlice (w := 1) s38_B s14_B s14_L (by decide +kernel)
def s38_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],true)]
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
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(0,[(3,1,2)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,6,9,10,13,14,15],[0,3,4,5,7,8,11,12])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x2,0x4,0x40,0x200,0x400,0x2000,0x4000,0x8000]
def s38_QM : List Nat := [0x1,0x8,0x10,0x20,0x80,0x100,0x800,0x1000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,2,3,8,9,10,11,1,4,5,6,7,12,13,14]]
def s38_d_1 : List (List Nat) := [[w69,w14],[w25,w70],[w71,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_1 : LevelN true s38_T 1 s38_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 0) rfl rfl (by decide +kernel)
def s38_x_1 := toC16 s38_d_1
theorem s38_n_1 : 3 = s38_d_1.length := rfl
def s38_d_2 : List (List Nat) := [[w8,w14,w72],[w51,w25,w8],[w73,w8,w14],[w74,w25,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_2 : LevelN true s38_T 2 s38_d_2 := levelStep_fast (nl := 3) (nx := s38_x_1) (decHints s38_P 6 [0x455343]) s38_cfg s38_l_1 s38_n_1 rfl (by decide +kernel)
def s38_x_2 := toC16 s38_d_2
theorem s38_n_2 : 4 = s38_d_2.length := rfl
def s38_d_3 : List (List Nat) := [[w8,w14,w3,w28],[w25,w8,w3,w28],[w6,w8,w14,w28],[w25,w6,w8,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 4) (nx := s38_x_2) (decHints s38_P 4 [0x6543]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 4 = s38_d_3.length := rfl
def s38_d_4 : List (List Nat) := [[w4,w8,w1,w3,w28],[w20,w8,w1,w3,w28],[w6,w8,w1,w3,w28],[w6,w8,w1,w28],[w16,w8,w1,w28],[w8,w24,w1,w3,w28],[w17,w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 4) (nx := s38_x_3) (decHints s38_P 23 [0x1229865119817043,0xba22112]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 7 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 7) (nx := s38_x_4) (decHints s38_P 22 [0x71e021b11652423,0x75e03b112b]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T : Nat := 0xeca8eca8eca8eca8
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceD := []
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := fun _ h => by cases h
def s39_C : List (Nat × List (Nat × Nat × Nat)) := []
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[3,5,7,10,11,13,14,15],[0,1,2,4,6,8,9,12])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x8,0x20,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x100,0x200,0x1000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 0xacfcacfcacfcacfc
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s40_B s10_B s10_L (by decide +kernel)
def s40_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def s40_QM : List Nat := [0x1,0x2,0x100,0x200,0x1000,0x4000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_3 : List (List Nat) := [[w8,w1,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 1 [0x0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def s41_T : Nat := 0x777477fc777477fc
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s41_B s15_B s15_L (by decide +kernel)
def s41_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[2,3,4,5,6,7,8,9,10,12,13,14,18,20,21,22,24,25,26,28,29,30],[0,1,11,15,16,17,19,23,27,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s41_QM : List Nat := [0x1,0x2,0x800,0x8000,0x10000,0x20000,0x80000,0x800000,0x8000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_5 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x9e0]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 0xf3c07fc0f3c07fc
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) s42_B s24_B s24_L (by decide +kernel)
def s42_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,3,4,5,6,7,8,9,10,18,19,20,21,24,25,26,27],[0,1,11,12,13,14,15,16,17,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000]
def s42_QM : List Nat := [0x1,0x2,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_7 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0x20fe0]) s42_cfg (LevelN_nil true s42_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def s43_T : Nat := 0x7fc77fc07fc77fc
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s43_B s20_B s20_L (by decide +kernel)
def s43_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[2,3,4,5,6,7,8,9,10,12,13,14,18,19,20,21,22,23,24,25,26],[0,1,11,15,16,17,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def s43_QM : List Nat := [0x1,0x2,0x800,0x8000,0x10000,0x20000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_6 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x1efe0]) s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 7 := lowSearch s43_B s43_l_6 (by decide +kernel)

def s44_T : Nat := 0xf3c77740f3c7774
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) s44_B s32_B s32_L (by decide +kernel)
def s44_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[2,4,5,6,8,9,10,12,13,14,18,19,20,21,24,25,26,27],[0,1,3,7,11,15,16,17,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000]
def s44_QM : List Nat := [0x1,0x2,0x8,0x80,0x800,0x8000,0x10000,0x20000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_7 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_7 : LevelN true s44_T 7 s44_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0x1cfe0]) s44_cfg (LevelN_nil true s44_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 8 := lowSearch s44_B s44_l_7 (by decide +kernel)

def s45_T : Nat := 0x3cfc74fc3cfc74fc
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s45_B s27_B s27_L (by decide +kernel)
def s45_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[2,3,4,5,6,7,10,12,13,14,18,19,20,21,22,23,26,27,28,29],[0,1,8,9,11,15,16,17,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def s45_QM : List Nat := [0x1,0x2,0x100,0x200,0x800,0x8000,0x10000,0x20000,0x1000000,0x2000000,0x40000000,0x80000000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0]]
def s45_d_6 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_6 : LevelN true s45_T 6 s45_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 2 [0x22fe0]) s45_cfg (LevelN_nil true s45_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 7 := lowSearch s45_B s45_l_6 (by decide +kernel)

def s46_T : Nat := 0xf0f88888f0f88888
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,19,27),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s46_B s28_B s28_L (by decide +kernel)
def s46_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[3,7,11,15,19,20,21,22,23,28,29,30,31],[0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,24,25,26,27])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x8,0x80,0x800,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000]
def s46_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x8000000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0]]
def s46_d_4 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 1 [0x0]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 5 := lowSearch s46_B s46_l_4 (by decide +kernel)

def s47_T : Nat := 0xfc7c747cfc7c747c
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s47_B s38_B s38_L (by decide +kernel)
def s47_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[2,3,4,5,6,10,12,13,14,18,19,20,21,22,26,27,28,29,30,31],[0,1,7,8,9,11,15,16,17,23,24,25])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s47_QM : List Nat := [0x1,0x2,0x80,0x100,0x200,0x800,0x8000,0x10000,0x20000,0x800000,0x1000000,0x2000000]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_6 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [0x22fe0]) s47_cfg (LevelN_nil true s47_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def s48_T : Nat := 0xfcf08880fcf08880
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
def s48_Z : List SliceD := []
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := fun _ h => by cases h
def s48_C : List (Nat × List (Nat × Nat × Nat)) := []
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[7,11,15,20,21,22,23,26,27,28,29,30,31],[0,1,2,3,4,5,6,8,9,10,12,13,14,16,17,18,19,24,25])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [0x80,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s48_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 0 0 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[0]]
def s48_d_4 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_4 : LevelN true s48_T 4 s48_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 0 []) s48_cfg (LevelN_nil true s48_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 5 := lowSearch s48_B s48_l_4 (by decide +kernel)

def s49_T : Nat := 0xcce0aaa0cce0aaa0
def s49_R : List Nat := [0,1,2,3,4]
def s49_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s49_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_1 : SliceProp true s49_R s49_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s49_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_2 : SliceProp true s49_R s49_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s49_B s36_B s36_L (by decide +kernel)
def s49_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  unfold s49_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_2
  exact absurd hs (by simp)
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[5,7,9,11,13,15,21,22,23,26,27,30,31],[0,1,2,3,4,6,8,10,12,14,16,17,18,19,20,24,25,28,29])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := [0x20,0x80,0x200,0x800,0x2000,0x8000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x40000000,0x80000000]
def s49_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x2000000,0x10000000,0x20000000]
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0,2,1]]
def s49_d_5 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_5 : LevelN true s49_T 5 s49_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 4 [0x2100]) s49_cfg (LevelN_nil true s49_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 6 := lowSearch s49_B s49_l_5 (by decide +kernel)

def s50_T : Nat := 0x363efefe363efefe
def s50_R : List Nat := [0,1,2,3,4]
def s50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,19,27),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s50_s_0 : SliceProp true s50_R s50_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s50_B s23_B s23_L (by decide +kernel)
def s50_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s50_Z_ok : ∀ s ∈ s50_Z, SliceProp true s50_R s50_T s := by
  intro s hs
  unfold s50_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_0
  exact absurd hs (by simp)
def s50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s50_t : Tabs := (s50_C.map (mkCut true s50_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,25,26,28,29],[0,8,16,22,23,24,27,30,31])
set_option maxHeartbeats 0 in
theorem s50_tp : TabsP true s50_R s50_T s50_t := mkTabsP (cutsGood s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x2000000,0x4000000,0x10000000,0x20000000]
def s50_QM : List Nat := [0x1,0x100,0x10000,0x400000,0x800000,0x1000000,0x8000000,0x40000000,0x80000000]
def s50_C16 := toC16 s50_t.cuts
def s50_K16 := toC16 (s50_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_cfg : DagCfg true s50_R s50_T s50_E s50_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s50_PM s50_QM s50_C16 s50_K16 := mkDagCfg s50_B s50_tp (by decide +kernel)
def s50_P : List (List Nat) := [[0]]
def s50_d_6 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_6 : LevelN true s50_T 6 s50_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s50_P 2 [0x22fe0]) s50_cfg (LevelN_nil true s50_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_L : LowN true s50_R s50_T 7 := lowSearch s50_B s50_l_6 (by decide +kernel)

def s51_T : Nat := 0x361e545e361e545e
def s51_R : List Nat := [0,1,2,3,4]
def s51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s51_s_0 : SliceProp true s51_R s51_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s51_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_1 : SliceProp true s51_R s51_T (0xff00ff00ff00ff00,7,[0,1,2,4],false) := mkSlice (w := 8) s51_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_2 : SliceProp true s51_R s51_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s51_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_3 : SliceProp true s51_R s51_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s51_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_4 : SliceProp true s51_R s51_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s51_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_5 : SliceProp true s51_R s51_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s51_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_6 : SliceProp true s51_R s51_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) s51_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_7 : SliceProp true s51_R s51_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s51_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_8 : SliceProp true s51_R s51_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s51_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_9 : SliceProp true s51_R s51_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s51_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_10 : SliceProp true s51_R s51_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s51_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_11 : SliceProp true s51_R s51_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s51_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_12 : SliceProp true s51_R s51_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s51_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_13 : SliceProp true s51_R s51_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s51_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_14 : SliceProp true s51_R s51_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s51_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_15 : SliceProp true s51_R s51_T (0x333300003333,4,[0,2,3],false) := mkSlice (w := 0) s51_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_16 : SliceProp true s51_R s51_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s51_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_17 : SliceProp true s51_R s51_T (0x2222222222222222,3,[2,3,4],true) := mkSlice (w := 1) s51_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_18 : SliceProp true s51_R s51_T (0xf0f00000f0f,3,[0,1,3],false) := mkSlice (w := 0) s51_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_19 : SliceProp true s51_R s51_T (0xaaaa0000aaaa0000,3,[1,2,3],true) := mkSlice (w := 17) s51_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_s_20 : SliceProp true s51_R s51_T (0xf000f000f000f000,3,[0,1,4],true) := mkSlice (w := 12) s51_B s11_B s11_L (by decide +kernel)
def s51_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false),(0xff00ff00ff00ff00,7,[0,1,2,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x3333333333333333,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true),(0xcccccccccccccccc,4,[0,2,3,4],true),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xff000000ff,4,[0,1,2],false),(0xf000f000f000f00,4,[0,1,4],false),(0x5500550055005500,4,[1,2,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3333000033330000,4,[0,2,3],false),(0x333300003333,4,[0,2,3],false),(0x55005500550055,4,[1,2,4],false),(0x2222222222222222,3,[2,3,4],true),(0xf0f00000f0f,3,[0,1,3],false),(0xaaaa0000aaaa0000,3,[1,2,3],true),(0xf000f000f000f000,3,[0,1,4],true)]
theorem s51_Z_ok : ∀ s ∈ s51_Z, SliceProp true s51_R s51_T s := by
  intro s hs
  unfold s51_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_20
  exact absurd hs (by simp)
def s51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(1,[(3,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(3,[(2,0,1)]),(11,[(0,0,2)]),(1,[(1,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(3,[(0,0,2)]),(2,[(1,1,2)]),(0,[(0,0,3),(1,1,2)]),(2,[(3,1,2)]),(1,[(1,1,2)]),(0,[(1,1,2)])]
def s51_t : Tabs := (s51_C.map (mkCut true s51_Z),[],[[]],[1,2,3,4,6,10,12,14,17,18,19,20,25,26,28,29],[0,5,7,8,9,11,13,15,16,21,22,23,24,27,30,31])
set_option maxHeartbeats 0 in
theorem s51_tp : TabsP true s51_R s51_T s51_t := mkTabsP (cutsGood s51_Z_ok (by decide +kernel)) (by decide +kernel)
def s51_PM : List Nat := [0x2,0x4,0x8,0x10,0x40,0x400,0x1000,0x4000,0x20000,0x40000,0x80000,0x100000,0x2000000,0x4000000,0x10000000,0x20000000]
def s51_QM : List Nat := [0x1,0x20,0x80,0x100,0x200,0x800,0x2000,0x8000,0x10000,0x200000,0x400000,0x800000,0x1000000,0x8000000,0x40000000,0x80000000]
def s51_C16 := toC16 s51_t.cuts
def s51_K16 := toC16 (s51_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s51_cfg : DagCfg true s51_R s51_T s51_E s51_t 35 35 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s51_PM s51_QM s51_C16 s51_K16 := mkDagCfg s51_B s51_tp (by decide +kernel)
def s51_P : List (List Nat) := [[4,3,11,6,8,10,7,5,2,1,0,9,13,17,12,15],[14,16,30,20,37,19,35,26,29,36,38,25,18,39,24,40],[41,42,43,44,32,22,23,45,27,52,53,54,21,31,46,47],[48,49,50,28,51,55,56,57,33,34,58]]
def s51_d_5 : List (List Nat) := [[w37,w34,w8,w1,w3,w75],[w8,w1,w76,w56,w3,w75],[w37,w8,w1,w56,w3,w75],[w37,w8,w1,w77,w3,w28],[w78,w37,w8,w1,w3,w28],[w37,w79,w8,w3,w28,w75],[w57,w8,w1,w77,w3],[w39,w8,w1,w77,w3],[w61,w8,w1,w3,w80],[w39,w8,w1,w3,w80]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s51_l_5 : LevelN true s51_T 5 s51_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s51_P 23 [0xb2b0c40b2b644a44,0xbab2b8b40b440ba,0xb4]) s51_cfg (LevelN_nil true s51_T 4) rfl rfl (by decide +kernel)
def s51_x_5 := toC16 s51_d_5
theorem s51_n_5 : 10 = s51_d_5.length := rfl
def s51_d_6 : List (List Nat) := [[w34,w8,w1,w11,w3,w75],[w8,w1,w76,w11,w3,w28,w75],[w8,w1,w3,w81,w28,w75],[w37,w8,w1,w11,w3,w28,w75],[w37,w8,w1,w3,w28,w75],[w8,w1,w56,w11,w3,w75],[w8,w1,w77,w11,w3,w28],[w8,w1,w77,w3,w28],[w8,w1,w3,w18,w28,w75],[w8,w1,w14,w3,w28,w75],[w34,w8,w1,w3,w21,w75],[w40,w8,w1,w3,w28,w75],[w8,w1,w3,w52,w21,w75],[w8,w1,w3,w80,w21,w28],[w8,w1,w3,w80,w28],[w8,w1,w19,w3,w28,w75],[w8,w1,w82,w3,w28,w75],[w7,w34,w8,w1,w3,w75],[w34,w8,w1,w3,w12,w75],[w17,w34,w8,w1,w3,w75],[w27,w8,w1,w3,w12,w28,w75],[w64,w8,w1,w3,w12,w28,w75],[w64,w8,w1,w3,w28,w75],[w8,w83,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s51_l_6 : LevelN true s51_T 6 s51_d_6 := levelStep_fast (nl := 10) (nx := s51_x_5) (decHints s51_P 549 [0x21e424221d40e242,0xb44bb45ab2b42244,0x5eb06343b3b440b0,0xe362b3644341b1c,0x7aa3a7738993988,0x6101102cfb8b9b63,0xbb437aa789983313,0x60e40e644c3c638b,0x9b6eb96262b0e66b,0xe6463b3b660b0b66,0x65b64b0e64b44640,0xc660b0b66fb61ca,0xc41c1e74665b65c,0x5b1e746c0b40b0b4,0xe0b5e760b60b65b6,0x3613163220101321,0x27aa3a773899820e,0x61b651e05213126,0x522457aa78998011,0x4422b442b1e45454,0x3100143b3b440b0b,0xb467aa7899813313,0x32b30e40e34332b2,0x30b0b393533232b3,0x4b44340e3433b3b3,0xb3a31b8b0e32b33,0xb44b44b37c8b330b,0x8c0b40b0b1e74331,0xe71e0b1e71b331b4,0x1010621e730b30b1,0x98133163c621e322,0x52b4131467aa789,0xaa78998011061b1e,0x4542b42b0e4cb247,0xe50e42452450b43b,0xb42427b87b87b7b0,0xb2b2b2ddb0e52b52,0x2445859c80b3b3b0,0x9c550b53b0b55db5,0x1e37b5233452b0e5,0x8840e94801101001,0xab2b4433667aa7,0x8410011631440066,0x7aa7899498]) s51_cfg s51_l_5 s51_n_5 rfl (by decide +kernel)
def s51_x_6 := toC16 s51_d_6
theorem s51_n_6 : 24 = s51_d_6.length := rfl
def s51_d_7 : List (List Nat) := [[w8,w1,w11,w3,w28,w75],[w20,w8,w1,w3,w28,w75],[w6,w8,w1,w3,w28,w75],[w8,w1,w3,w21,w28,w75],[w16,w8,w1,w3,w28,w75],[w7,w8,w1,w3,w28,w75],[w34,w8,w1,w3,w75],[w8,w1,w3,w12,w28,w75],[w17,w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s51_l_7 : LevelN true s51_T 7 s51_d_7 := levelStep_fast (nl := 24) (nx := s51_x_6) (decHints s51_P 511 [0x24bb242422e121e1,0x16b6e121142424ac,0x62cfb9b60ebbc2e,0xb8699ac296884c6b,0x76aabc5ba66c75c4,0x4b4b5b5b4b6b226b,0x267c206121e125b2,0xa6a2768296928602,0x29e1be20e120e172,0x2001e24b5b5b4b1e,0x9081e010e08c010,0x201e270a0a0e0809,0xe51e01e21e5252e0,0x42421e55e01e1b1,0x24cb54cc22e02302,0xb139b312b0330424,0xc1b1b2b6b556b3d2,0x6b3030320230223d,0xdab8399cb593884d,0x6b73aadc1ba36d75,0x12237d2130e051b5,0xa27382939583cb23,0x2202023001e272a3,0xb3c255203303e255,0x252303030308d1b1,0xe010e09d010cb005,0xa0e0880090990081,0xec5022e0424270a0,0x1b1e51e042424554,0xe80e91e54e05001e,0xb0bec2cc2db2bb2b,0x3b0b0ddbfcdb0b23,0x1e10b3b3b0b0b3b,0xbcdbd239b32ad033,0xb1b1b4b7bdd55fc7,0xe1ed6e101103e14,0x3959388b30303030,0x1b54b73a1ba374b8,0x1e10120e0fd0e05,0x170a0a0e08090908,0x11e1b1e50d51e01e,0x1e55e08e100e]) s51_cfg s51_l_6 s51_n_6 rfl (by decide +kernel)
def s51_x_7 := toC16 s51_d_7
theorem s51_n_7 : 9 = s51_d_7.length := rfl
def s51_d_8 : List (List Nat) := [[w8,w1,w3,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s51_l_8 : LevelN true s51_T 8 s51_d_8 := levelStep_fast (nl := 9) (nx := s51_x_7) (decHints s51_P 26 [0xc94c2cfb9b1ebbb1,0x1e97c16c11ea1e95,0x5ea1e91ea]) s51_cfg s51_l_7 s51_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s51_L : LowN true s51_R s51_T 9 := lowSearch s51_B s51_l_8 (by decide +kernel)

def stop_T : Nat := 0xf3c07fc777477fc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,3,19),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,9,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s51_B s51_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s50_B s50_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xffff0000ffff,7,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,7,[1,2,3,5],false) := mkSlice (w := 17) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,7,[1,2,3,4],false) := mkSlice (w := 33) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xffffffff,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,3,4,5],false) := mkSlice (w := 1) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xff000000ff0000,6,[0,1,2,5],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x5555555500000000,6,[1,2,3,4],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,6,[1,2,3,5],false) := mkSlice (w := 1) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xffff00000000,6,[0,1,2,3],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],true) := mkSlice (w := 4) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,5,[0,1,2,4,5],true) := mkSlice (w := 8) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xffff,5,[0,1,2,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x5555000055550000,5,[1,2,3,5],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x555500005555,5,[1,2,3,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x55005500550055,5,[1,2,4,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[1,2,4,5],false) := mkSlice (w := 1) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,4,[0,2,4,5],true) := mkSlice (w := 10) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,4,[1,2,4,5],true) := mkSlice (w := 9) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[0,3,4,5],true) := mkSlice (w := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,2,3,4],true) := mkSlice (w := 34) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],true) := mkSlice (w := 5) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[0,2,4,5],true) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x8888888888888888,4,[2,3,4,5],true) := mkSlice (w := 3) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xff000000ff000000,4,[0,1,2,5],true) := mkSlice (w := 24) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[0,1,3,5],true) := mkSlice (w := 20) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x555500000000,4,[1,2,3],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xaaaa00000000,4,[1,2,3],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x111100001111,4,[2,3,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x222200002222,4,[2,3,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xaaaa,4,[1,2,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x5555000000000000,4,[1,2,3],false) := mkSlice (w := 48) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xaaaa000000000000,4,[1,2,3],false) := mkSlice (w := 49) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x55000000550000,4,[1,2,5],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0xaa000000aa0000,4,[1,2,5],false) := mkSlice (w := 17) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x55005500000000,4,[1,2,4],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xaa00aa00000000,4,[1,2,4],false) := mkSlice (w := 33) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,3,4],false) := mkSlice (w := 33) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xf0f,4,[0,1,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0x1111000011110000,4,[2,3,5],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xa0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0xf0f00000000,4,[0,1,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (0xf0f0000,3,[0,1,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,9,[1,2,3,4,5],false),(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xffffffff00000000,8,[0,1,2,3,4],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0x5555555555555555,7,[1,2,3,4,5],false),(0xffff0000ffff,7,[0,1,2,3,5],false),(0xaaaa0000aaaa0000,7,[1,2,3,5],false),(0xaaaaaaaa00000000,7,[1,2,3,4],false),(0xffffffff,6,[0,1,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4,5],true),(0xa0a0a0a0a0a0a0a,6,[1,3,4,5],false),(0xff000000ff0000,6,[0,1,2,5],false),(0x5555555500000000,6,[1,2,3,4],false),(0xaaaa0000aaaa,6,[1,2,3,5],false),(0xffff00000000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],true),(0xff00ff00ff00ff00,5,[0,1,2,4,5],true),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xffff,5,[0,1,2,3],false),(0x5555000055550000,5,[1,2,3,5],false),(0xf0f0f0f,5,[0,1,3,4],false),(0x555500005555,5,[1,2,3,5],false),(0x55005500550055,5,[1,2,4,5],false),(0xaa00aa00aa00aa,5,[1,2,4,5],false),(0xcc00cc00cc00cc00,4,[0,2,4,5],true),(0xaa00aa00aa00aa00,4,[1,2,4,5],true),(0xffff0000,4,[0,1,2,3],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4,5],true),(0xcccccccc00000000,4,[0,2,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],true),(0xcc00cc00cc00cc,4,[0,2,4,5],true),(0x8888888888888888,4,[2,3,4,5],true),(0xff000000ff000000,4,[0,1,2,5],true),(0xf0f00000f0f0000,4,[0,1,3,5],false),(0xf0f00000f0f00000,4,[0,1,3,5],true),(0x555500000000,4,[1,2,3],false),(0xaaaa00000000,4,[1,2,3],false),(0x111100001111,4,[2,3,5],false),(0x222200002222,4,[2,3,5],false),(0xaaaa,4,[1,2,3],false),(0x5555000000000000,4,[1,2,3],false),(0xaaaa000000000000,4,[1,2,3],false),(0x55000000550000,4,[1,2,5],false),(0xaa000000aa0000,4,[1,2,5],false),(0x55005500000000,4,[1,2,4],false),(0xaa00aa00000000,4,[1,2,4],false),(0xa0a0a0a00000000,4,[1,3,4],false),(0xf0f,4,[0,1,3],false),(0x1111000011110000,4,[2,3,5],false),(0xa0a0a0a,4,[1,3,4],false),(0xf0f00000000,4,[0,1,3],false),(0xf0f0000,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(21,[(0,1,3),(1,0,2)]),(4,[(2,1,2),(0,0,1)]),(40,[(0,0,2)]),(45,[(0,1,2)]),(11,[(0,0,2)]),(0,[(1,0,1),(0,0,3)]),(0,[(1,0,2)]),(35,[(0,0,1)]),(15,[(0,0,1),(1,1,2)]),(50,[(0,0,1)]),(13,[(1,0,1)]),(2,[(2,1,2),(0,0,1),(0,1,4)]),(2,[(2,1,2),(0,0,1)]),(0,[(1,0,1)]),(0,[(3,1,4),(1,0,1)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(51,[(0,0,2)]),(1,[(0,0,1),(1,1,3)]),(15,[(0,0,1),(1,1,3)]),(0,[(0,0,3),(3,0,2)]),(12,[(0,0,1),(2,1,3)]),(11,[(3,0,1)]),(43,[(1,0,2)]),(2,[(2,1,3),(0,0,1),(0,1,4)]),(2,[(2,1,4),(2,1,3),(0,0,1)]),(0,[(0,1,4),(1,5,0),(2,0,2)]),(47,[(0,0,2)]),(0,[(0,0,3)]),(47,[(2,0,2)]),(0,[(1,1,2)]),(47,[(0,1,2)]),(11,[(2,0,2)]),(0,[(2,0,1)]),(3,[(2,1,2)]),(2,[(2,1,2)]),(4,[(2,1,2)]),(4,[(0,1,2)]),(2,[(2,1,3)]),(1,[(3,1,2)]),(1,[(1,1,2)]),(0,[(3,1,4),(0,0,3),(1,0,1)]),(1,[(0,2,4),(1,1,2)]),(2,[(2,1,4)]),(2,[(1,1,2)]),(2,[(1,2,3)]),(0,[(2,0,2),(1,5,1)]),(40,[(2,0,2)]),(0,[(1,0,1),(1,5,2),(0,1,4)]),(11,[(2,0,1)]),(2,[(1,1,2),(2,5,3)]),(1,[(3,2,4)]),(0,[(1,0,1),(2,5,2)]),(12,[(1,1,2)]),(0,[(1,0,1),(1,5,2)]),(0,[(1,0,2),(2,5,1)]),(0,[(1,0,1),(0,5,4)]),(1,[(1,1,2),(0,5,4)]),(0,[(2,0,1),(1,5,2)]),(2,[(2,1,2),(1,5,3)]),(12,[(2,1,2)]),(2,[(2,1,4),(2,1,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,5,1)]),(12,[(0,2,3)]),(12,[(3,2,3)]),(40,[(0,1,2)]),(1,[(1,1,3)]),(15,[(1,1,3)]),(0,[(0,0,3),(1,0,2)]),(12,[(2,1,3)]),(2,[(2,1,4),(1,1,3)]),(2,[(1,1,3)]),(2,[(2,1,2),(2,5,3)]),(11,[(1,0,1)]),(3,[(0,1,2)]),(2,[(1,1,3),(2,5,2)]),(1,[(0,2,4),(1,1,3)]),(1,[(0,2,4)]),(0,[(3,1,4),(1,0,2)]),(1,[(3,2,4),(1,1,3)]),(1,[(1,1,3),(0,5,4)]),(45,[(0,0,2)]),(8,[(1,0,2)]),(51,[(0,1,2)]),(0,[(1,0,2),(0,5,4)]),(3,[(0,1,4)]),(2,[(2,1,3),(1,5,2)]),(2,[(2,1,3),(0,1,4)]),(2,[(2,1,4),(2,1,3)]),(0,[(2,0,2),(3,1,4)]),(0,[(3,0,2),(1,5,1)]),(15,[(3,1,3)]),(50,[(0,0,2)]),(14,[(3,1,2)]),(0,[(0,0,3),(1,1,2)]),(14,[(1,1,2)]),(1,[(1,2,3),(2,5,1)]),(0,[(3,1,4),(0,0,3),(1,1,2)]),(0,[(3,1,2),(0,0,3)]),(12,[(0,1,3)]),(0,[(2,0,3),(1,1,2)]),(2,[(2,1,4),(1,2,3)]),(0,[(2,0,3),(3,1,4),(1,1,2)]),(0,[(2,0,3),(3,1,4)]),(0,[(2,0,3),(3,2,4)]),(0,[(3,2,4),(1,5,1),(2,0,3)]),(0,[(3,0,4),(1,5,2)]),(1,[(3,1,4)]),(2,[(1,2,3),(0,5,1)]),(0,[(1,1,2),(2,5,0)]),(0,[(3,1,4),(1,1,2)]),(0,[(3,1,2)]),(12,[(0,1,2)]),(1,[(2,0,4),(0,2,4)]),(12,[(1,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,6,7,8,9,10,12,13,14,18,20,21,22,24,25,26,28,29,30,34,35,36,37,38,39,40,41,42,50,51,52,53,56,57,58,59],[0,1,11,15,16,17,19,23,27,31,32,33,43,44,45,46,47,48,49,54,55,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def stop_QM : List Nat := [0x1,0x2,0x800,0x8000,0x10000,0x20000,0x80000,0x800000,0x8000000,0x80000000,0x100000000,0x200000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x40000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 171 171 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,26,40,9,12,29,3,4,11,6,15,24,14,16,20,33],[17,7,22,8,30,2,18,19,1,5,50,23,21,13,47,38],[34,0,45,37,27,28,31,25,43,35,42,32,57,51,91,64],[87,39,52,36,53,46,61,78,127,41,148,100,63,99,89,95],[56,59,136,119,122,105,93,62,140,176,219,68,98,110,171,49],[193,214,149,226,227,73,85,106,172,174,195,196,197,201,209,211],[215,216,223,151,92,123,83,173,82,175,179,186,187,192,198,202],[203,204,207,210,212,217,218,225,313,107,111,133,188,189,194,199],[200,222,224,228,229,48,283,284,286,405,72,177,178,180,181,183],[185,191,205,206,220,263,264,324,337,54,358,131,396,90,150,182],[184,190,208,221,241,242,243,244,251,265,266,273,287,298,307,308],[97,349,112,353,354,356,121,364,414,141,74,213,69,239,245,246],[248,249,252,254,255,258,259,260,261,262,269,270,280,285,288,289],[294,295,296,297,299,303,306,309,311,314,321,323,325,329,330,331],[104,340,345,346,347,355,357,360,369,371,373,385,395,399,401,408],[70,76,230,232,236,238,240,250,256,257,267,271,272,276,277,278],[281,282,290,291,292,304,316,317,320,322,326]]
def stop_d_4 : List (List Nat) := [[w84,w4,w85,w86,w87],[w4,w3,w88,w86,w31],[w89,w4,w90,w86,w87],[w91,w1,w3,w88,w86],[w91,w1,w3,w92,w86],[w8,w1,w93,w88,w86]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [0xfc6d6bf]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 6 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w32,w3,w94,w95,w28,w75],[w4,w1,w3,w28,w92,w96],[w97,w4,w3,w86,w87],[w42,w4,w98,w99,w28,w87],[w42,w100,w4,w98,w28,w87],[w42,w4,w101,w99,w28,w75],[w4,w3,w88,w28,w31,w75],[w84,w4,w3,w86,w75,w87],[w4,w3,w85,w86,w31,w87],[w84,w4,w98,w85,w28,w87],[w4,w98,w3,w88,w28,w31],[w84,w4,w98,w3,w86,w87],[w84,w102,w4,w98,w3,w87],[w4,w3,w103,w28,w104,w87],[w4,w3,w103,w28,w105,w75],[w84,w4,w3,w105,w75,w106],[w107,w84,w4,w3,w104,w87],[w107,w84,w4,w3,w105,w75],[w84,w4,w3,w104,w86,w87],[w4,w108,w3,w31,w106,w87],[w109,w4,w3,w105,w31,w106],[w3,w95,w28,w31,w110,w75],[w4,w111,w3,w28,w105,w75],[w4,w3,w112,w105,w31,w106],[w4,w98,w99,w29,w28,w87],[w100,w4,w98,w29,w28,w87],[w32,w98,w3,w95,w28,w87],[w113,w32,w3,w95,w28,w87],[w32,w3,w114,w95,w28,w87],[w115,w32,w3,w95,w28,w87],[w113,w89,w4,w3,w86,w87],[w113,w4,w3,w116,w86],[w4,w1,w3,w88,w28,w86],[w91,w1,w3,w85,w86,w87],[w89,w4,w1,w85,w86,w87],[w4,w1,w3,w88,w86],[w4,w1,w3,w117,w86,w87],[w91,w1,w3,w96,w86,w87],[w118,w1,w99,w28,w119,w75],[w118,w42,w1,w99,w28,w75],[w84,w8,w1,w85,w86,w87],[w8,w1,w3,w88,w86,w31],[w120,w8,w1,w3,w88,w28],[w121,w8,w1,w3,w86,w87],[w118,w122,w1,w3,w28,w75],[w8,w1,w93,w85,w86,w87],[w8,w98,w1,w93,w88,w28],[w8,w1,w3,w88,w28,w123],[w33,w8,w1,w3,w88,w86],[w89,w8,w1,w124,w86,w87],[w89,w8,w1,w90,w86,w87],[w125,w1,w3,w88,w28,w86],[w89,w125,w1,w85,w86,w87],[w125,w1,w3,w88,w86],[w126,w8,w1,w3,w86],[w125,w1,w3,w117,w86,w87],[w102,w125,w1,w3,w116],[w89,w8,w1,w117,w86,w87],[w118,w127,w1,w99,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 104 [0x10f10f1e1224cc0f,0xfd1f7c31f7cf4f11,0xf7c31f7c6bfd1f31,0x4dc2fcd3c9bcd2c0,0x21b1dd1f14c11c0f,0x1f4c4cfc6d4ce1f2,0xfc1dd1ffcfc1d4de,0x1f31fe2f20c22d2f,0xf8bd70df3b6d4cd,0x2ffbe0f4c6dae0fe,0xd4c4cfc1d4cfdfcc,0xd2ffcd2fd2f0efc6,0xfcd2ffcd2f3b3bfb,0x1d2ffdfd1bfdfbfb,0x1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 59 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w128,w4,w3,w31,w75,w87],[w4,w3,w129,w28,w31,w87],[w4,w3,w94,w28,w31,w75],[w32,w4,w3,w94,w130,w28,w75],[w32,w4,w3,w94,w28,w75],[w131,w4,w1,w3,w28,w87],[w4,w98,w1,w3,w94,w28],[w4,w1,w3,w132,w28,w87],[w113,w4,w1,w3,w94,w28],[w4,w1,w3,w129,w28,w50,w87],[w4,w1,w3,w94,w28,w50,w75],[w4,w1,w3,w28,w133,w75],[w128,w4,w1,w3,w129,w28,w87],[w128,w4,w1,w3,w94,w28,w75],[w4,w1,w3,w129,w94,w28],[w134,w4,w1,w3,w94,w28],[w1,w3,w94,w95,w28,w75],[w4,w1,w3,w94,w28,w135,w75],[w4,w98,w1,w3,w136,w28,w87],[w4,w1,w3,w28,w96,w87],[w137,w4,w3,w28,w31,w75,w87],[w32,w4,w99,w12,w28,w75,w87],[w32,w100,w4,w12,w28,w75,w87],[w32,w4,w3,w138,w28,w75,w87],[w32,w4,w3,w138,w28,w75],[w4,w3,w12,w86,w75,w87],[w42,w4,w98,w3,w28,w75,w87],[w97,w4,w98,w3,w28,w87],[w4,w98,w3,w12,w86,w87],[w102,w4,w98,w3,w12,w87],[w4,w98,w99,w12,w28,w87],[w100,w4,w98,w12,w28,w87],[w42,w4,w98,w3,w28,w87],[w4,w101,w99,w12,w28,w75],[w42,w4,w101,w3,w28,w75,w87],[w42,w4,w1,w99,w28,w75,w87],[w42,w100,w4,w1,w28,w75,w87],[w4,w98,w3,w28,w139,w87],[w13,w4,w3,w28,w105,w75],[w13,w4,w98,w3,w28,w50,w87],[w13,w68,w4,w98,w3,w28,w87],[w13,w4,w3,w28,w140,w75,w87],[w13,w141,w1,w3,w28,w75,w87],[w100,w4,w1,w28,w142,w75,w87],[w32,w4,w143,w3,w28,w75,w87],[w32,w100,w17,w4,w28,w75,w87],[w32,w84,w4,w3,w28,w75,w87],[w32,w4,w3,w28,w105,w75],[w32,w100,w4,w3,w31,w75,w87],[w4,w3,w85,w28,w31,w75,w87],[w84,w4,w98,w3,w28,w75,w87],[w4,w98,w3,w85,w28,w31,w87],[w4,w98,w3,w86,w31,w87],[w102,w4,w98,w3,w31,w87],[w84,w4,w98,w3,w28,w87],[w100,w4,w98,w3,w28,w31,w87],[w113,w100,w4,w3,w28,w31,w87],[w84,w4,w101,w3,w28,w75,w87],[w4,w3,w103,w28,w31,w75,w87],[w84,w144,w4,w3,w28,w75,w87],[w144,w4,w3,w28,w104,w87],[w144,w4,w3,w28,w105,w75],[w145,w4,w3,w28,w31,w75,w87],[w4,w146,w3,w31,w75,w106,w87],[w107,w4,w146,w3,w31,w75,w87],[w147,w4,w3,w28,w31,w75,w87],[w84,w4,w3,w31,w75,w106,w87],[w107,w84,w4,w3,w31,w75,w87],[w84,w4,w3,w28,w104,w75,w87],[w84,w4,w3,w28,w104,w87],[w84,w4,w3,w28,w105,w75,w87],[w84,w4,w3,w28,w105,w75],[w4,w3,w31,w148,w75,w87],[w4,w3,w149,w31,w75,w87],[w4,w108,w3,w28,w31,w75,w87],[w109,w4,w3,w28,w105,w31,w75],[w3,w95,w28,w31,w75,w87],[w4,w99,w3,w28,w31,w110,w75],[w4,w111,w3,w28,w31,w75,w87],[w100,w4,w3,w28,w104,w31,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 59) (nx := stop_x_5) (decHints stop_P 549 [0x13c3c0e10b17ccc1,0xe5c25c5c225c5c1e,0x730df5c3c1e5c3c1,0xba30df1d3c5c5c3c,0x5c5c3c31f5c5ccbc,0xc5c0e0c6b6b25c6b,0xc4c4c25c20e5c0c5,0xd5c4c4c5c4c4c0e5,0xb0e5c1c1d5cfc5c1,0xdc5c4cdcdc25c6b6,0x5c1c1d5cdc0e5cdc,0xc0d0d5c5c1e1cbcb,0xcdc5c5c1d0e5c4c5,0xcdc5c0d0d4cdcfc5,0x5ccbcb5ccba30df5,0xc4ccb1e2c5c5c31f,0xc5c0e0c4b0c205c5,0xb4b6b21e4b24b0c5,0xcb23c4cd1f0c0c26,0xe10e20e124b100cb,0x7c22e110f10f22d0,0xb005c5c16b2d23e1,0x2f1224d5c5c116b6,0xd0e10e210f10f21c,0x1210f214bc2f1224,0x24b4b5e110f10f0e,0x4b10f10f4b24b24b,0x510f9b1d560f554b,0x59b0e59b1d10f10f,0x9b60f559b9b55e1f,0xb10f10f9b10f4d9b,0x4b14b14b9b9be2f9,0xfe1f4b14b14b1001,0x59b7d59b541f55e2,0xfe1f5e0f155e0f0e,0x21215c112e2f9be0,0xb51100cbcb110051,0xb4d81510510155c9,0x19b0014bcbcb10b9,0xd9b05f09b14b14b1,0x7c025ff2f15f6b52,0xb2f2f1211229b35f,0xe146f1f7f27c1214,0x45f4b4b24b24b4b5,0x5c11007c55c54b4b,0x59b1145f46f525f5,0xb55f56f0bd40df0,0x5c21b1b5c56f00cc,0xc55f000e25c1125c,0xd9b9b119b9bcbcb5,0x5f7c24b127c9b3cc,0x15f7c514f13f03f1,0x55c7c511005c513f,0x59b513f24f5c0f11,0x9b1155c9b511005c,0x3e155221214f03f5,0xb1e10b0b0e120b0b,0xc5565f4b1266f010,0xcd53c1e5ccccc5c5,0xc3c23f3c23f1e53c,0x9b51f9b09bcd7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w150,w100,w4,w3,w28,w31,w87],[w100,w4,w3,w28,w105,w31,w75],[w4,w3,w104,w86,w31,w87],[w4,w3,w28,w105,w31,w110,w75],[w147,w4,w3,w28,w105,w31,w75],[w4,w3,w105,w31,w75,w106],[w107,w4,w3,w105,w31,w75],[w4,w3,w28,w112,w105,w31,w75],[w3,w28,w31,w75,w151,w87],[w4,w98,w3,w29,w28,w87],[w4,w1,w99,w29,w28,w75,w87],[w100,w4,w1,w29,w28,w75,w87],[w32,w4,w98,w99,w3,w28,w87],[w32,w100,w4,w98,w3,w28,w87],[w113,w32,w4,w99,w3,w28,w87],[w113,w32,w100,w4,w3,w28,w87],[w32,w4,w3,w152,w28,w75,w87],[w32,w1,w3,w95,w28,w75,w87],[w32,w4,w99,w29,w28,w75,w87],[w32,w100,w4,w29,w28,w75,w87],[w32,w4,w3,w153,w28,w75,w87],[w32,w154,w4,w3,w28,w75,w87],[w32,w100,w4,w45,w28,w75,w87],[w32,w4,w3,w28,w155,w75,w87],[w32,w3,w95,w28,w75,w87],[w4,w1,w3,w88,w28,w75],[w89,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w28,w116,w75],[w91,w1,w3,w86,w75,w87],[w89,w4,w1,w3,w86,w75,w87],[w4,w1,w3,w116,w86,w75],[w156,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w85,w28,w86,w87],[w4,w1,w3,w85,w86,w87],[w4,w98,w1,w3,w88,w28],[w102,w4,w1,w3,w86,w87],[w68,w4,w98,w1,w3,w86,w87],[w89,w4,w98,w1,w3,w28,w87],[w4,w98,w1,w3,w28,w116],[w91,w98,w1,w3,w86,w87],[w89,w4,w98,w1,w3,w86,w87],[w4,w98,w1,w3,w116,w86],[w4,w98,w1,w3,w117,w28,w87],[w102,w4,w98,w1,w3,w50,w87],[w102,w4,w98,w1,w3,w117,w87],[w4,w1,w3,w157,w28,w87],[w156,w4,w98,w1,w3,w28,w87],[w4,w98,w1,w99,w28,w50,w87],[w100,w4,w98,w1,w28,w50,w87],[w4,w98,w1,w158,w3,w28,w87],[w98,w1,w3,w95,w28,w87],[w141,w98,w1,w3,w28,w87],[w113,w4,w1,w99,w28,w50,w87],[w113,w100,w4,w1,w28,w50,w87],[w113,w4,w1,w3,w28,w159,w87],[w113,w4,w1,w3,w28,w160,w87],[w113,w51,w100,w4,w1,w28,w87],[w113,w1,w3,w95,w28,w87],[w113,w141,w1,w3,w28,w87],[w161,w4,w1,w3,w28,w75,w87],[w4,w101,w1,w99,w28,w50,w75],[w101,w1,w3,w95,w28,w75],[w4,w1,w99,w28,w50,w110,w75],[w100,w4,w1,w28,w159,w50,w75],[w162,w1,w3,w28,w75,w87],[w1,w3,w28,w50,w75,w151,w87],[w163,w1,w3,w95,w28,w75,w87],[w1,w3,w114,w95,w28,w87],[w115,w1,w3,w95,w28,w87],[w1,w3,w95,w28,w110,w75],[w42,w27,w1,w99,w28,w75,w87],[w42,w100,w27,w1,w28,w75,w87],[w100,w164,w8,w1,w28,w75,w87],[w8,w30,w98,w99,w12,w28,w87],[w100,w8,w30,w98,w12,w28,w87],[w100,w8,w1,w165,w28,w75,w87],[w97,w8,w1,w3,w86,w87],[w97,w102,w8,w1,w3,w87],[w100,w97,w8,w1,w28,w87],[w42,w8,w98,w1,w99,w28,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 59) (nx := stop_x_5) (decHints stop_P 548 [0x2c0f1211229b51f0,0x1c0f27c1214b24f1,0x1fcd0cd4b13c5c3e,0x3f0e13c3c1cd9b5,0x1c0f34f13c65fc0f,0xb4b3c114b4b14b3e,0xb13c5c0e4b3c14f4,0xc5c5c225c2cd34f4,0x24b225c4b1e5cccc,0xf20002ff1f1e14b2,0xf1f14b02f8b21df1,0x2f5cc233f02f212f,0x150df0e13c1d33f1,0xf54f44f50f3c550b,0xd05f1ecb3c1d3c31,0xbcb1b04cf4f1d4c1,0x11cbcb117d14c4cc,0xc0c1b1b211bcbcb,0xc10c0c1e1210cad,0xc0c110c10e0cadad,0xe19c22f14b1b214,0xf4c2e1fc14d14c4c,0xb11fc4c14c4c4d43,0x53f54b2f2f2201b6,0xe24d263f0e0c1b1b,0x4d1b1b2f2f0e24d1,0xf4c4d4b4d4c4c75f,0xfc6d4c4c4d4c4c85,0x4c85f53f4c1d4c4c,0xc1d35ffcfc1d4d4c,0x1b4b73f214b110c0,0x12110c1b1b4c4b1b,0xe4c11b207c214b3e,0xfc0e14d14c114c10,0x1b1b211b0c76f4c1,0xc10c0c63fad10e0c,0x2f214b1b3e1214c0,0xf14c0e10e4c175f2,0x4d114cfc4c4c4d43,0xb1b2073f14c11fc1,0x56b0e57c24b73f24,0xd4d4b4d554b57c6b,0x4b7c9b9b511b6b04,0x1e4c5c5c54c1b6b0,0x1e512f55c6b56b55,0xd14c114c6b6b1e5c,0xc5c5c5dc54c9b114,0x5c1e533f56b6bdcd,0xc2c50116b6b14c1e,0x51d54ccb5ccbcb52,0x5c1e16c6c3c5c5c5,0xc5c5c44f5c1b1b0e,0x650df4c4c5c4cfc4,0x4c4cdcfc5cfc2e5c,0xc54f5c6b6bdcdc5c,0xf1c5c1c5c5ddc5c5,0xcbdcdc4cdccb1d23,0x2c4cdcdc4ccbdc0e,0x23b3b1e4990c0c2c,0x11fbfb1126e1c2f1,0xb9bfbfb1e4b9914b,0xe1f59b9b559]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w42,w100,w8,w98,w1,w28,w87],[w42,w4,w8,w98,w3,w28,w87],[w113,w42,w8,w1,w99,w28,w87],[w113,w42,w100,w8,w1,w28,w87],[w42,w8,w101,w1,w99,w28,w75],[w166,w8,w1,w138,w28,w75],[w8,w1,w99,w28,w119,w110,w75],[w42,w8,w1,w99,w167,w28,w87],[w168,w42,w8,w1,w99,w28,w87],[w42,w8,w1,w99,w138,w28,w75],[w42,w8,w1,w99,w28,w110,w75],[w118,w1,w99,w12,w28,w75],[w169,w8,w1,w99,w12,w28,w75],[w42,w100,w64,w1,w28,w75,w87],[w42,w100,w8,w1,w167,w28,w87],[w168,w42,w100,w8,w1,w28,w87],[w42,w100,w8,w1,w138,w28,w75],[w42,w100,w5,w1,w28,w75,w87],[w118,w1,w3,w28,w119,w75,w87],[w42,w170,w8,w1,w138,w28,w75],[w118,w42,w1,w3,w28,w75,w87],[w8,w1,w171,w138,w28,w75],[w113,w100,w8,w1,w28,w142,w87],[w8,w98,w1,w99,w172,w28,w87],[w100,w8,w98,w1,w172,w28,w87],[w100,w173,w8,w1,w3,w75,w87],[w145,w174,w1,w3,w28,w75,w87],[w147,w174,w1,w3,w28,w75,w87],[w174,w1,w111,w3,w28,w75,w87],[w100,w174,w1,w3,w28,w105,w75],[w147,w174,w1,w3,w28,w105,w75],[w8,w1,w3,w88,w28,w31,w75],[w84,w8,w1,w3,w86,w75,w87],[w8,w1,w3,w85,w86,w31,w87],[w84,w8,w98,w1,w85,w28,w87],[w8,w98,w1,w3,w88,w28,w31],[w84,w8,w98,w1,w3,w86,w87],[w84,w102,w8,w98,w1,w3,w87],[w84,w4,w8,w98,w3,w28,w87],[w121,w8,w1,w3,w28,w123,w87],[w100,w8,w1,w3,w28,w123,w87],[w8,w1,w3,w28,w175,w123,w87],[w122,w8,w1,w28,w50,w75,w87],[w84,w8,w1,w3,w105,w75,w106],[w107,w84,w8,w1,w3,w104,w87],[w107,w84,w8,w1,w3,w105,w75],[w84,w4,w8,w3,w28,w104,w87],[w84,w8,w1,w3,w104,w86,w87],[w84,w4,w8,w3,w28,w105,w75],[w84,w176,w1,w3,w28,w75,w87],[w118,w84,w1,w3,w28,w75,w87],[w8,w1,w108,w3,w31,w106,w87],[w109,w8,w1,w3,w105,w31,w106],[w122,w8,w1,w3,w28,w110,w75],[w118,w1,w99,w3,w28,w31,w75],[w177,w8,w99,w3,w28,w31,w75],[w150,w8,w1,w111,w3,w28,w87],[w8,w1,w111,w3,w28,w105,w75],[w118,w1,w3,w28,w105,w31,w75],[w177,w8,w3,w28,w105,w31,w75],[w178,w8,w1,w3,w28,w105,w75],[w179,w1,w3,w28,w105,w31,w75],[w8,w98,w1,w99,w29,w28,w87],[w100,w8,w98,w1,w29,w28,w87],[w113,w8,w1,w99,w29,w28,w87],[w8,w1,w29,w28,w159,w75,w87],[w8,w1,w29,w28,w160,w75,w87],[w180,w8,w1,w29,w28,w75,w87],[w32,w127,w8,w99,w28,w75,w87],[w32,w100,w127,w8,w28,w75,w87],[w32,w100,w8,w181,w28,w75,w87],[w8,w98,w1,w93,w85,w28,w87],[w8,w98,w1,w3,w28,w182,w87],[w8,w98,w1,w3,w93,w86,w87],[w100,w8,w98,w1,w93,w28,w87],[w8,w1,w3,w85,w28,w123,w87],[w121,w8,w98,w1,w3,w28,w87],[w33,w8,w1,w3,w85,w86,w87],[w33,w8,w98,w1,w3,w88,w28],[w89,w125,w1,w3,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 59) (nx := stop_x_5) (decHints stop_P 201 [0xe5e0f4b6b4be2f9b,0xb7b7d1d83fdc32f3,0xf7b1dfb7b7b7d1d7,0xff4ffb83f32f660d,0xcfbc20dfdc1dfbf4,0xb98b36b932f1bebd,0x5f002c421e9b83f6,0x9acaf4f6bf3cb4c0,0x42ffb1b0cf2f15f4,0x42f25fdba3b93f44,0xf3b08f93f6d4c35f,0xb45f42f46f49d70d,0xb3b412025c61f416,0x4f491b14f13f03fa,0xb70f266f38bcbec2,0xf3cb2c3c52fecab3,0xf3cacaf4f7b32f52,0xc3cab9b51f09baf4,0x3cac3b8bb80dfcb3,0x33cb3cac3bcdcbcd,0xdfcb3c3ccdcd0ab,0x2fa2f1fac3b2cb8,0x62fa3beca3fdb62f,0x1f99099bb3f009ec,0x42fbecfb62f0c1b6,0xffba3fb3f4c6df0f,0x1bf0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w125,w1,w3,w28,w116,w75],[w107,w89,w8,w1,w3,w86,w87],[w89,w125,w1,w3,w86,w75,w87],[w125,w1,w3,w116,w86,w75],[w183,w89,w8,w1,w3,w86,w87],[w113,w89,w8,w1,w3,w86,w87],[w125,w1,w3,w85,w28,w86,w87],[w89,w8,w1,w85,w28,w86,w87],[w8,w1,w3,w88,w28,w86],[w125,w1,w3,w85,w86,w87],[w89,w8,w1,w85,w86,w87],[w8,w1,w3,w88,w86],[w102,w125,w1,w3,w86,w87],[w68,w125,w98,w1,w3,w86,w87],[w89,w125,w98,w1,w3,w28,w87],[w125,w98,w1,w3,w28,w116],[w8,w1,w3,w117,w86,w87],[w89,w102,w8,w1,w3,w86,w87],[w102,w8,w1,w3,w116,w86],[w156,w8,w1,w3,w86,w87],[w89,w125,w98,w1,w3,w86,w87],[w125,w98,w1,w3,w116,w86],[w184,w89,w8,w1,w3,w86,w87],[w113,w8,w101,w1,w99,w28,w50],[w185,w8,w1,w3,w28,w87],[w186,w8,w3,w28,w75,w87],[w187,w8,w1,w28,w50,w75,w87],[w8,w1,w188,w28,w50,w75,w87],[w100,w127,w8,w1,w28,w159,w75],[w189,w127,w8,w3,w28,w75,w87],[w127,w8,w1,w99,w28,w110,w75],[w118,w127,w1,w3,w28,w75,w87],[w118,w1,w99,w28,w50,w75],[w177,w8,w1,w99,w28,w50,w75],[w8,w1,w3,w28,w190,w75,w87],[w8,w1,w99,w191,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 59) (nx := stop_x_5) (decHints stop_P 324 [0xf5b0e15b0e9c5b11,0x5b5b4c5b4cec980d,0x1fdec1b95f94ec4c,0x5b0e15b9c9c5b9c1,0x5bec4c5b4c4cecfd,0x6f61f4fbfb95f95b,0xffd64f7c7cfd22f8,0x6d4c6d4c3b3bfc53,0x1d93f1d3b3bfc64f,0xf2e3b1efbac1df0f,0x21b1b0c0c20caad2,0xc4c72ffd1b1bec0e,0x4c4c74f4cfd7cfd4,0x3b3bfbfb99224cfd,0x2efb71f72f71f75f,0xcfc6d4c6d85f4c9d,0x74f4c3e3b6d4c6d4,0x3e3b1efbfc6d4c6d,0xefb1eaf0f1d93f1d,0x1f111b1bc3f2e3b1,0x1b10c4c4c1b1b7c8,0xc1191f4c11fd111b,0xec4c0e14c4c1bfd7,0xc4c91f14c114cfd1,0xc82f73f4c1fd0e1f,0xffb442282f81f0c0,0x9dfb3b3b99fbfb84,0xafbfb114c4c84f94,0xcaa1e191f14c111e,0xb3e13b3b991e40c0,0x4cfd72f7c1b11fbf,0x4c4cfd1ec14c114c,0x14cfd0e191f14cfc,0xb94f1199fbfb84f9,0xb7b7d3c94f96beb1,0x7ba30dffb94f32f7,0x6cfb3cbcbc7b7b3c,0x2b2b7b7b0ddcdbeb,0xfb8c0e2b7b8cfb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 276 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w4,w3,w130,w28,w31,w75,w87],[w32,w4,w3,w130,w28,w75,w87],[w4,w98,w1,w3,w130,w28,w87],[w113,w4,w1,w3,w130,w28,w87],[w4,w1,w3,w130,w28,w50,w75,w87],[w4,w1,w3,w28,w192,w75,w87],[w128,w4,w1,w3,w130,w28,w75,w87],[w128,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w129,w130,w28,w87],[w4,w1,w3,w129,w28,w87],[w134,w4,w1,w3,w130,w28,w87],[w4,w1,w3,w94,w130,w28,w75],[w4,w1,w3,w94,w28,w75],[w4,w1,w3,w28,w193,w75,w87],[w194,w4,w3,w28,w31,w75,w87],[w32,w194,w4,w3,w28,w75,w87],[w194,w4,w98,w1,w3,w28,w87],[w113,w194,w4,w1,w3,w28,w87],[w32,w4,w3,w195,w75,w87],[w4,w98,w1,w3,w28,w195,w87],[w4,w1,w3,w136,w28,w75,w87],[w4,w196,w1,w3,w28,w87],[w32,w197,w4,w3,w75,w87],[w197,w4,w98,w1,w3,w28,w87],[w4,w1,w3,w28,w198,w75,w87],[w137,w4,w1,w3,w28,w75,w87],[w4,w24,w3,w28,w31,w75,w87],[w32,w4,w3,w12,w28,w75,w87],[w4,w98,w3,w12,w28,w75,w87],[w4,w98,w3,w12,w28,w87],[w4,w101,w3,w12,w28,w75,w87],[w4,w1,w99,w12,w28,w75,w87],[w100,w4,w1,w3,w12,w28,w75,w87],[w100,w4,w1,w12,w28,w75,w87],[w42,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w167,w28,w87],[w4,w1,w3,w138,w28,w75,w87],[w4,w1,w3,w138,w28,w75],[w4,w1,w3,w28,w139,w75,w87],[w4,w1,w3,w199,w28,w75,w87],[w13,w4,w3,w28,w31,w75,w87],[w13,w4,w98,w3,w28,w87],[w13,w200,w4,w3,w28,w75,w87],[w13,w4,w1,w3,w28,w50,w75,w87],[w13,w68,w4,w1,w3,w28,w75,w87],[w13,w100,w4,w1,w3,w28,w75,w87],[w13,w4,w1,w3,w201,w28,w75,w87],[w202,w13,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w28,w142,w75,w87],[w4,w1,w203,w3,w28,w87],[w4,w1,w143,w3,w28,w75,w87],[w32,w17,w4,w3,w28,w75,w87],[w100,w17,w4,w1,w28,w75,w87],[w4,w1,w3,w172,w28,w75,w87],[w32,w4,w3,w28,w31,w75,w87],[w32,w4,w3,w31,w75,w87],[w4,w98,w3,w28,w31,w75,w87],[w4,w98,w3,w28,w31,w87],[w113,w4,w3,w28,w31,w87],[w4,w101,w3,w28,w31,w75,w87],[w84,w4,w1,w3,w28,w75,w87],[w100,w4,w1,w3,w28,w31,w75,w87],[w4,w1,w3,w28,w104,w87],[w4,w1,w3,w28,w105,w75,w87],[w4,w1,w3,w28,w105,w75],[w144,w4,w3,w28,w31,w75,w87],[w144,w3,w28,w31,w75,w87],[w4,w3,w28,w31,w50,w75,w87],[w51,w4,w3,w28,w31,w75,w87],[w4,w146,w3,w28,w31,w75,w87],[w84,w4,w3,w28,w31,w75,w87],[w4,w204,w3,w28,w31,w75,w87],[w109,w4,w3,w28,w31,w75,w87],[w4,w99,w3,w28,w31,w75,w87],[w100,w4,w3,w28,w31,w75,w87],[w4,w3,w28,w104,w31,w75,w87],[w4,w3,w28,w104,w31,w87],[w150,w4,w3,w28,w31,w87],[w4,w3,w28,w105,w31,w75,w87],[w4,w3,w28,w105,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 2996 [0xb5c5c0b50b50e0b,0x1e0b3c3c225c5c0e,0xccc005c0b31f0b5c,0xc5c7c7c5c5cd1f25,0x5c3c9b5c9bc2f3c5,0xb1881e5c0b7c5c0b,0xb50f1e0b5c4bcc4,0xc220e0b3c0b0b50f,0x27c27c1e21e0b3c3,0x5c0c2e3ce2f3ce1f,0x1c0c5c50c51c0c1c,0x6b0c6b0c6b0c0c1c,0x20e5c0c0ce0f5c0c,0x5c06b5c6b05c06b2,0xc4b114b4c4c1c1c2,0x5c4c9b5c9b05f4c5,0x1c6b1c6b1c1c0c1c,0xe1c5c1c15f5c1c6b,0x6b5c5c1c5c51c50,0x4bdcdc1c1c25c06b,0xb5c9bf2fdc5c4b11,0xbeb10b5ceb5cdc9,0xb3c35f7c25f0beb,0x1106c06c0b0b10b1,0x1b1b110b3c3c0b0b,0xb46fcb11b6b6b16b,0xf0b15c0bcb8b8b18,0x1eb88eb3c56f7c45,0xb1b0b18ebeb8cc00,0x10bcb8b8bcb1b6b6,0xe10b0b31f0b10b0b,0xc0c1c0d0c3c3c0b0,0xc5c5c0c5c5c0c5c1,0xc25c5c1b5c1b5c0,0x7c6b1c1c4c4c0e1c,0x5c55f4c5c5c45f5c,0xc1c0e1b5c4c4c5c,0xc1c0c1c1e1b0c1c,0x1b5c25c20c1c0c1c,0xd1f5c21b6b1b1b6b,0x1e1b5c4c5c4c5c22,0x1b1e4c7c60f25f7c,0x30df5c0e1c1e4c5e,0xe1c0d1c1b0c0e1cc,0xb5c5c1c5c5c1c5c0,0xc1c1c7c5c5c6b5c6,0xfdc5c5c7c5c7cdcd,0xd2c5cdc4c5c5c03,0x2e5c2c2c5c5c0e2c,0xe2c5c5ce1f5c5ccb,0xf5c3c8b2c2c4c4c1,0xc5c5c55f4c5c5c56,0x3e2ccb2c2c5c03fd,0xb5c1d5c7d8e2c13f,0x1dc2f5c3ccb1d5cc,0x2fdc5c05f4c5ce2f,0x3c7d35f3c1e2c5cf,0xccb14fcb4cdcdc4c,0xcdcdc4c4ccbfccb3,0xe0beb0beb0b0b884,0x8eb8eb8811010cc0,0x1b6b6b1b10b883c8,0xcc4e0b5cb8b8bcb,0x50b3c59b5257c550,0x7c50b3c521e50e0b,0xb5884b14bcc1e50b,0xb1e3c1e24e0b50f0,0xc53c3c221e0b50f0,0x50e056b6b0c0c6b0,0x9b54b1151c1c6b6b,0xc1c0c1c51c50c4c5,0x6b4c52521e51e0c1,0xc51c1c0c1c1c6b1c,0x4b1151c1c6b006b1,0x1c1c51c51cdc59b5,0xe0b20b0bdc520e5,0x1210e0b00b0b2121,0x3c1e201fe0b21212,0xc1c10c1e25e0b1e,0x6b0c0c1c1c10c11c,0x106b21e1210c6b0c,0x1c1c7c11506b16b0,0xeb0b0bcc0b19b14c,0xb08080b3c0beb0b,0xb3c3c1e0b7c24f0b,0xbcb1b6b6b1beb88e,0xc1c0c1c4e1bcb8b8,0xc1c0c1c0c1c0c1c0,0x2be1b6b0e1b6b1b0,0xb4c4b4c3e0b4b24b,0xb22e0b1e4c1e0b4,0xb24b24b24b24b22e,0xe3c1e20bfe0b4b24,0x66f0c4b6b0c11e21,0xb4b0e04b0e6b0c0c,0x4b1c1c54b24f56b6,0xc11c4b0e0c4c9b9b,0xb0c0c1c1c0c5c0c1,0xcceb1eb8821e4b24,0x811011010121e188,0xb6b6b1b210e80808,0xb8b8bebcb8b8bcb1,0xcb08b8b028b8bcbe,0x1e81b6b6b1b0bcb1,0xe265f0e89bcb282,0x55ccc0b5c0b882cb,0x2525050b110b0e02,0x1e022025065f59b5,0x1024b14b10e011e8,0x100b51f23f024b,0xf1f34f007c20022,0x5c25c2028803c3c0,0x7d2002102f120288,0x2f010f10f252d502,0x14b0e06b6b06b001,0x5c25c22d9b9b214b,0x4b114b060f0525c5,0x33f0524d55c9b9b2,0x9b254f4b144f14b0,0x2f54b11502010f9b,0x53f1e043f4d59b2,0x5c9b028819b14b4e,0x9b21109b89b89b,0x75f09b563f9b502,0x4e89b4b8b8b08b0e,0xf523f50e85889b1d,0x85563f9b0e522f10,0x8b58b0e585f59b85,0x88b08bcb209b1d8b,0xb9b8bcbdc4c84d0e,0x8b9b8b8b9b9b41f9,0x1f9b88140df9b4e8,0x73f2e9b43f10f9b5,0xeb88eb8b9b8b0e9b,0x1b00814b81e00b01,0x9ccb8b8bcb1b6b6b,0x12f0011e050f4b10,0xf85f4b1075f0053f,0xc1e1b1e0c01b073,0x22e06b006b2e05e,0xc59b54b1151e1b2e,0xeb0cb19b14b5e1b4,0xb08bcb9b9bcb8eb8,0xb8b9b8b3e034f008,0xb0bcb1cbcb59bcbc,0xcb9b1cb001b6b6b1,0xd5c50cb0cb9b9bcb,0x4b114bcb9b9bcb51,0xe0f1f9e05c1d5cfc,0x4d54b115cb59bcb4,0xcb9bcb9bcb1cbfc5,0x1eb1219c14b14b9b,0x18010822e15cceb,0x1080851121176f21,0xb8bcb1b6b6b1b20e,0xb8bcb8beb520ecb8,0x88b8552cb8bebcbe,0x508b08b5cb55258b,0xb6b6b1b0bcb1cbcb,0xb000bcc50b20ecb1,0x59b525252050b110,0xe02202202080255c,0x56b26b520032f7d0,0x76f520e056b26b52,0x250e251e25252522,0xf583f58e250e256e,0xf240df4d4d54d542,0x11008b8b054d240d,0x221e093f80208b8b,0xf020100b0b155c20,0x42f200b50100b883,0xd20cb8b9b08b8bcb,0x5cb7d4d20cb25cb4,0x4b1084d02208f2cb,0x2e010e0804beb1eb,0x4b0061f4e80e00b1,0xb8b8bcb1b6b6b1b1,0x5e0c1e81e1b080c,0xe022e082e06b006b,0x9b14b5e85e1b1e82,0xbcb9bcbeb9beb081,0xb81e052f08008b08,0xb6b1b0bcb1cb88b8,0xb88019bcb88001b6,0x2000b0102020e014,0x4b152f03c022007c,0xe89b9b841f62f50f,0xe861f9b818f18f0,0xb62f9b7d9b888b8b,0xe18eb8ebcc0b9b9,0xc3c1e0b110b0b010,0xbcb1b6b6b1b08803,0xb1514b11e0bcb8b8,0xc02e0b4b19b14b14,0xba3f0050f0b110bc,0x22010b10b10b10,0x3c3c00b3f3c007c2,0xb0514b10b14b0b0,0xb4b19b14b2124b10,0xc0b5c0b02050b5c0,0x25251e05c0b9b0b5,0x29b9b29e0f0f59b5,0x5c25c202cc0b5c0b,0xb21a1f120b5295f5,0xf7f9b9b20e020b0,0x2d214b02257c586f,0xe06b6b06b00124b,0x5c55c25c27c9b9b2,0x20b40df04b114b52,0xf14b5264f55c9b9b,0xb9b207c074f4b172,0x5c3f2e04b115f7f9,0x19b14b02081f59b,0x24b527c525c5c23e,0x7c9b9b207c04b211,0x207c04b114b525c5,0xb51e04b1155c9b9b,0xe019b14b02091f59,0x55c9b02cc0b9b0b3,0x9b209b0b110b529b,0xb22025584f0e09b2,0x5eb8b8b08b0e09b4,0xb81180e052e0ebcc,0xdcb8b8bcb1b6b6b1,0x86f0a3f1e0555c00,0xb200211084f00c3f,0xf0f9b9ba4f41f00c,0xbcbdc4c89b91f81f,0xe0c1e1b5e0c01b08,0xe06b0022e021e01,0x1e1b4b1152e01b6b,0x19b14b3e1b4c59b5,0xbcbeb9beb0cb1e1b,0x8b3c07d0cb9b9bc,0xb803ccb4e0cb8b0e,0x8b18bcb59bcbcb89,0xb6b6b1bcb9b1cbcb,0x50cb0cb9b9bcb001,0xb9bcb4b114b53c5c,0x2f1e05c3c5cfccb9,0x54e03c2e0b3f2e03,0xc54d5cb59bcb4b11,0xcb14b14bcb9b1cbf,0xb5cc94fcc9bcb9b,0xccc9bcc2cc7ccc1e,0xb5c2e0b50b5c0b3,0xd40df5c0b9b0b5c,0xdf200b7c200b7bf0,0x8bf3c007c7c007e0,0xccc0b1ecc03c3c00,0xccc0b5ecc00b00bc,0x59b5ad57c51e00bc,0xc0badcc0b0cc0a4f,0xad9e0cc0bcc0bccc,0xb13e0bcc0b7c9b9b,0xb10b3c3c0b0b110,0x17c121e101010b11,0x10b13e0b19b13c,0xe0b3c19b1217c11,0xb3c5110b0b10bcc,0xccc0b5c0b1e10b11,0xb110b0e0d40df55,0x9e0df59b5257c505,0xfae0df050f51e011,0xbcc50b1e0be0d,0x9bf57c52050b110b,0xe051107bf55c59b5,0x8f0abfde0df0a3f0,0xb00a6f96f0e0bbf2,0xb5522525250b5c0,0x550050b0b51b6f15,0x22525525f7f59b52,0xb7c20b5c5c0b1e5,0x8f0020b0b21c6f12,0xad0e2f7f9b9b2553,0xc0e2a1f27c0e2525,0xf0df55c0bf7f48f7,0xc3c53c53c50b50b7,0x7c550050b110b553,0x3c559b1e53c3c525,0xc0b3c58f1e53ccd5,0xf0b110b9b9b0b5c5,0xc5527c7c268f009b,0xb59b9b1e3ca4f0e3,0xcbf3ccdf0f3c9b59,0xcc0b5c0b3c78fd6f,0xf025c0f55c25c202,0xba1f210b257c528,0x24ba1f214b0210b2,0xc0f9b9b20e021a1f,0x7c9b9b20e07c20e0,0xc25c24b114b525c5,0x55c9b9b207e0df05,0xbbf2e025c0f54b11,0xbdf0df14bcbf59b5,0xc019b14b0201a1f4,0xc7c3e0c0f9b9b207,0x17c4b57c7c57c5c5,0xc9b9b7c07c04b7c1,0x7c04b114b57c5c57,0xe04b1155c9b9b7c0,0xb14b07c0d6f59b51,0x3ccc0b9b0b3e019,0x9bf59b55c9b9b3c,0x10b10b78f59b596f,0x9b19b14b3ccd03c,0xf03c9b4e09b7c9b2,0xb53c5c5c0f9b9b88,0xbf05c9b9b3c4b114,0x54b1155c3c5c3c08,0xc0f5a6f2e098f59b,0xb0b3f019b14b48f5,0xf03c01ebf4bdbf14,0x3e09bc0f9ba8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w205,w4,w3,w28,w31,w75],[w4,w3,w28,w31,w110,w75,w87],[w4,w1,w3,w29,w28,w75,w87],[w4,w1,w3,w28,w206,w75,w87],[w32,w4,w98,w3,w28,w87],[w113,w32,w4,w3,w28,w87],[w32,w200,w4,w3,w28,w75,w87],[w32,w4,w1,w99,w3,w28,w75,w87],[w32,w100,w4,w1,w3,w28,w75,w87],[w32,w4,w3,w29,w28,w75,w87],[w32,w4,w45,w3,w28,w75,w87],[w32,w4,w3,w28,w206,w75,w87],[w32,w4,w3,w28,w50,w75,w87],[w32,w51,w4,w3,w28,w75,w87],[w32,w4,w99,w3,w28,w75,w87],[w32,w100,w4,w3,w28,w75,w87],[w4,w1,w3,w93,w28,w75,w87],[w4,w1,w207,w3,w28,w87],[w4,w1,w3,w85,w28,w75,w87],[w4,w1,w3,w28,w86,w75,w87],[w4,w1,w3,w86,w75,w87],[w102,w4,w1,w3,w75,w87],[w4,w98,w1,w3,w28,w50,w75,w87],[w4,w98,w1,w3,w85,w28,w87],[w208,w4,w98,w1,w3,w28,w87],[w4,w98,w1,w3,w28,w86,w87],[w4,w98,w1,w3,w86,w87],[w102,w4,w98,w1,w3,w28,w87],[w102,w4,w98,w1,w3,w87],[w4,w98,w1,w72,w3,w28,w87],[w4,w98,w1,w3,w28,w50,w87],[w51,w4,w98,w1,w3,w28,w87],[w68,w4,w98,w1,w3,w28,w87],[w4,w98,w1,w99,w3,w28,w87],[w100,w4,w98,w1,w3,w28,w87],[w4,w98,w1,w3,w201,w28,w87],[w202,w4,w98,w1,w3,w28,w87],[w113,w4,w1,w3,w28,w50,w87],[w113,w51,w4,w1,w3,w28,w87],[w113,w4,w1,w99,w3,w28,w87],[w113,w100,w4,w1,w3,w28,w87],[w113,w202,w4,w1,w3,w28,w87],[w4,w1,w3,w209,w28,w75,w87],[w4,w1,w3,w28,w210,w75,w87],[w4,w101,w1,w3,w28,w50,w75,w87],[w4,w101,w1,w99,w3,w28,w75],[w4,w101,w1,w3,w201,w28,w75],[w4,w1,w3,w152,w28,w75,w87],[w4,w1,w3,w28,w140,w75,w87],[w4,w211,w1,w3,w28,w87],[w4,w3,w212,w28,w75,w87],[w213,w4,w3,w28,w75,w87],[w214,w4,w1,w3,w28,w87],[w215,w4,w1,w3,w28,w50,w75,w87],[w215,w4,w1,w3,w28,w75,w87],[w109,w4,w1,w3,w28,w50,w75,w87],[w4,w1,w99,w28,w50,w75,w87],[w100,w4,w1,w3,w28,w50,w75,w87],[w100,w4,w1,w28,w50,w75,w87],[w4,w1,w3,w28,w216,w50,w75,w87],[w4,w1,w3,w28,w159,w50,w75,w87],[w4,w1,w3,w28,w159,w75,w87],[w217,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w28,w50,w110,w75,w87],[w4,w218,w1,w3,w28,w75,w87],[w4,w1,w3,w28,w160,w75,w87],[w51,w100,w4,w1,w28,w75,w87],[w4,w67,w3,w28,w75,w87],[w4,w219,w3,w28,w75,w87],[w4,w1,w3,w28,w148,w75,w87],[w4,w1,w3,w28,w149,w75,w87],[w1,w3,w95,w28,w75,w87],[w4,w1,w3,w28,w220,w75,w87],[w4,w1,w99,w3,w28,w110,w75],[w4,w1,w3,w28,w221,w75,w87],[w4,w3,w28,w222,w75,w87],[w223,w4,w3,w28,w75,w87],[w4,w1,w3,w28,w224,w75,w87],[w4,w3,w28,w225,w75,w87],[w226,w4,w3,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 2720 [0x59b3c3c53c9b5c9b,0x3c9b03c04b119b3c,0x4b114b53c5c53c9b,0xb1155c3c5c3c03c0,0x3c0f7f5c0f51e04,0xad23e013c4bcd14b,0x25c0b20bb8f25c0b,0xb223c58f25cd51e,0xa1f27c10b20bcd21,0x8f7c20cd027c7c22,0x29b9b27c29b9b3c8,0x4b224b8eb8eb0d0d,0x1e4b00b00b4b0b4b,0x221e14b24b4bc8f2,0x6b6b1b8008e8fd8f,0x8beb0ecb8b8bcb1b,0xb8bcb4b4b24b8beb,0xbcb4b4b8b0bcb0bc,0x8b08bcb87d8cb4bc,0xecb1b6b6b1bcb10,0x6b4b14b6b16b4b12,0x4b21c8f4b14b6b1,0x1214b5e24b14b10e,0xb2e24b1214b6e24b,0xdff40dfa5f4b114,0xb24b114b14bb5ff4,0xe24b1214b5e21b14,0xb14b14b6b16b4b12,0x14b1e24b14b10e04,0xe6f4b114b2e24b12,0x14bf6f050df050df,0x8b0014b8b8b0114b,0xb01050f0fbf0208b,0x84b12022007c2000,0x20bc01df8d8f814b,0xe6fa5f550f23f020,0x28e8fcb14bcb3c1d,0xfb5ff0f62f51f200,0xb22e4b12210d4bf6,0xe14b220b4b0b4b24,0x20b100b09ff8f221,0x884b3c4b0cf4b24b,0xb20b55214b14b4b,0xb4b0b010b114b24b,0x4b3c4b224b4b7c24,0xbcb07f50f22111cf,0x4b2214b11e4b24bc,0xf211df4b4b0b20b,0x4b24b1100b10b4b5,0x11010b0e18822112,0x10b3c3c0e0b16e0b,0x1e13c13c17c1210b,0x7c10b14e0b0e1880,0xb0b10e0b3c13c121,0xf4b14b18b8b3c3c0,0xdf50f3c0b5550ff8,0x10b6e3c0b3c0b311,0x3e3c50f27c7c20b1,0xb8b4b14b13c1d50f,0x3c0b3cf0f07f09f8,0xc20b110b3c3c0b3c,0x3c50f6e3c50f27c7,0xbeb0beb0b0b00b0e,0x3c50b0b1e00b4e00,0xcb1b6b6b1b0b880b,0xc1e1b01b0cb8b8b,0xe00b6e06b006b09e,0xb4c59b51e0bbe1b2,0xb228eb8eb1b1b1e0,0x1e1b21b295f06b06,0x1b0b110b4c4c1b5,0x8b2cfcb4d06b56b0,0xc0e1b2dcb8b8b4c,0xc10ceb0ceb0ceb1e,0x211a1f0e1210c1bc,0xb11b1b016b0106b1,0xc3cf8187c117c7c1,0xc14c1b2d1b13e1b7,0xfcb106b16b001b14,0xb4c1bcb8b8b18b4c,0x1e1b711df6e0c0e1,0x12202f121e0c1b0c,0xf1b22e1b121a1f0e,0x9f114d14c14c1ba1,0xb1e4c0e1b2d1b1b1,0xc4c15cf4c1b2d1e1,0x7e0b1e0c4c2e1b14,0x1b1e0b0e1b0b1b1b,0xb21e0c1e1b1e0c0e,0xc4b4c1b21e1b4b24,0x11e1b1e4c1e1b4b4,0x1b7c206cf1b11b0b,0xc6b0c6b0e1b6b6b,0xb4f1b51b50e1b21b,0x6b0e24d21b1bc4f,0xb1b264f06b26b04d,0xf4c4d4b114b4c4c1,0xc6b4c4c9b4c9b29,0x6b50e056b1b56b0c,0xc59b54b1151b1b6b,0xe1b51b50e1b0c1b4,0x1b0c1b4c52521e51,0x6b0c6b0c6b1e0c1b,0xb4f7c11bb40df10c,0x14c1b11bd4f12e1b,0x106b121172f0e12,0x11517f114d06b16b,0x4c114c14c1b1b39f,0xc1e1b14c9b1149f,0xb1e0c7cf6e0c1e1b,0x1bc4f1b1ba1f21b1,0x44f124c2e1bd4f2e,0x4c14c12172f0e122,0x19cf2e4c8cf114d1,0x1b16b0c0c6b14c4c,0xdf56b6b4b0e04b6b,0x9b9b4b1b1b54b521,0x1b4b1b1e0c1b1b4c,0xe4b24b1b1bd4f11b,0x59f4b4b24b4b74f0,0x1e0c4c4b4c4b4b4d,0x4b74f4b4b1bd4f1b,0x4c4b4d4b69f4b24b,0x1b1b5e0c4e1b4c4b,0xc4b2254f4b25e1b2,0x1c57c1e4c4b4c4b4,0x79f54d1b57c51c5c,0x5505054b4d51b51b,0x59b54b5114b0e502,0xc1c11c160f5115fc,0x89f1b11b59f117c5,0x1502110100e183f1,0x1fc1199f27f14b0e,0xb14d1b1c15c1c19b,0x9b0e1512110e0111,0x1514d117c160ffc1,0xb1c4b5c1c4d5151e,0xe04b4b1b4bc21df1,0x9b9b4b551124b4b0,0xb4b17f4b7c4b7cfc,0xc54c15154b4b42f4,0xc50c51cd21df55c1,0x4c51b4c1b50e4c54,0xf55025505051e4c5,0x54b112e5a5f0e522,0xc5c1c559b5527f4c,0xb20021b4c4c1b1c5,0xc6d4c554b114b9b9,0x43f4d9b1e4cdc2e4,0x54d99fb5f81f9b4d,0xb1c5c1c4b4c9b59b,0xb4c4b1b4c1b4b4c4,0xb04b04b4d4b4c4c4,0xb4b54d51e4b024b4,0x5c11c19b9b0e19b9,0x14c1b0c1c11e21df,0x4b0e1514d110011b,0xb2e14d14c114c14c,0x1c17c7c6b16b17c9,0xb0e150100e15c1c1,0x1131df11acfa9f14,0xc1c17c16b7c6b19b,0x19b0e15110011c15,0x4c37f5152e17cb9f,0xcdcdc5dc56bdc6b5,0x51c51c47f55c1c5f,0x6f0e50505dcdc5dc,0x55a9fdc54b112e5e,0x4c4cdc6bdc6b559b,0x20021c5c5c1cdcdc,0xfcfc554b114b9b9b,0xcff6f91f9b9b1edc,0x6bdc6b9b59b537fa,0x1c11c9f5c11c14c1,0xe151450df110011c,0xebcbcb9b3e1fc4b0,0x8b08b9b9b29b8eb8,0x5cb5cbcb9b9b29b0,0x1b6b6b1b0b110bcb,0xebcbcb08b58b009b,0x108b21e121cceb1,0x31df8189b0e1018b,0xb1bcb1cb121cbcb6,0xcb08b18b0011b6b6,0x2e8bcbd9f209bcb1,0xb8b1e2c831dfcb2c,0xc0ecb5cb0cb0cb08,0xd0e563f550cbcb04,0xb5d9f4bcb8b8b551,0xb0cb08b8b2c2c8b8,0x7d4b4c0ecb1cb0c,0x8b8b5cb1e4b0cbcb,0xe08beb8beb55c0cb,0xbcb1e0fbf08b08b0,0xb1b6b6b1b0b110bc,0xbeb4b10cbcb8b8bc,0xb0010e093f08beb8,0x8183c0e08b0b1008,0x1b6b6b1bcbcb004b,0x1b01e1bcb8b8bcb,0x6b0cb0c0ccb5e0c,0x22e021e09e1b6b0e,0xbcb59bcb4b1152e0,0x9e0b0801e8cb9b1c,0xbae00b1e09e81e0,0xc86c887c9b9b7c5e,0x5220e0b00b0b2e86,0xe89e0b1e85252522,0x1e826e1b1e25e0b9,0xb1e85e0c4e85e1b,0xb1e0b5e854c54c3e,0xbeb6c006c0b10b1e,0xb6b1beb88ebeb0b0,0xc5c0bcb8b8bcb1b6,0xc5c0e0b5c5c1e0b5,0x6b1b6b1b0b13c3c5,0x27f553e3c1e86b1b,0xc83c80b83cd9fa9f,0xb0b13cd3f8b8b883,0xf0b8bcb888bcb8bc,0x8b0b8b8b0b0b3c41,0xcf99f9b9b3e3c1e8,0xb16b8b3c8be9f88a,0xeb0ecb18be9f0b81,0x20cb0e3ccbcbeb5c,0xb8b3ccb131dffc0,0xb188b88bcb3ccb8b,0xbfc0ecb1b6b6b1bc,0xebcbcbb31df5ccbe,0x1b1cb3ccb100cbeb,0x1ecb1b1bcb0e6bcb,0xdc11bd3f0bbcf1e1,0xc5c0e0b3e88bcb1b,0xb8ebeb86c006c0b5,0xc6b1b1b5ceb0b0be,0xbcb8b8bcb1b6b6b5,0x5ceb883c85c5c0b0,0x20cb3c3ccb3ccbeb,0x8b88b83ccbb9ffc0,0x6b1bcb1cb8b18b88,0x83c3c8fccb881b6b,0xe80b0b8b8b3c889b,0xb00b037f4d1e3c1,0xc51e0b8e00b5e0de,0x7c5e0b3c59b57c57,0xb0b6c0b0b7c9b9b,0xb0b4b24b2de0b6c,0xb24b24b24b20e0b0,0x5e0b1e3c1e21e0b4,0xceb0ceb0c0c881e2,0x100e1b6f110c1b0,0xb1b2e86b86b8811b,0x8bcb1b6b6b1b14c1,0xceb0c0c1b1bcb8b,0xb0100e1c6f110ceb,0x81e1b6b86b87c111,0x2e8cb8b8bcb86b6b,0xf7f0df53c86c886c,0x21df4c5311dfc01d,0xc831df2c547fdc5d,0xcccf5c3c00fe81e2,0x31dfdc5ce31df4c5,0xdc4c1e2c13f2c5cf,0x81e2cdcf2e2c4cdc,0x110100e15ceb1eb8,0x1bcbcb0e88b88b88,0x8bcb8b8bcb1b6b6b,0xccb2e2cdcfcb2c8b,0xdccb1d58f7d1d2e2,0x6bcb7ccb8b8bdc4c,0xdd3fcb6b6bcbcb0e,0xb8b8b4cdc0ecbdc7,0x100e15ceb1ebcbc,0xb1ecb8b88b83c0e1,0xe0c88b8b81b6b6b1,0xe0b1e0c1e1b01b05,0xe04c59b51e1b1e01,0x1b7e01e0b3e1b0b2,0x4b24b21b6c1b6c3e,0x1b21e1b0e0b00b0b,0x1e1b5e0c4b4c4b4c,0x1e4c1e1b1e0b1e0c,0x1b1e0b0e1b0b1b1b,0x20b0b0ceb0ceb3e,0xc4c1e1b0b0b21b02,0xb6b1b1b0b86b86b4,0x5e0bcb8b8bcb1b6,0xbcb0b0bcb1e0b0cb,0x9bcbfc57c51e01e0,0xb0bcb2e0b2e0cb5,0xb0bcb9b9bcb9e0cb,0xb4b24b2cb6ccb6c0,0xcb4b24b20e0b00b0,0xb0b0bcb9e0bcb24b,0xcb3c3ccb1e21e0bc,0x22cbcb0b0bcb1e0b,0xcb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w4,w1,w3,w28,w227,w75,w87],[w141,w1,w3,w28,w75,w87],[w1,w3,w28,w75,w151,w87],[w8,w98,w1,w3,w28,w198,w87],[w113,w8,w1,w3,w28,w198,w87],[w137,w8,w1,w12,w28,w75,w87],[w137,w8,w1,w3,w28,w31,w75,w87],[w113,w137,w8,w1,w3,w28,w87],[w228,w8,w1,w28,w75,w87],[w229,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w230,w28,w75,w87],[w27,w1,w99,w12,w28,w75,w87],[w100,w27,w1,w12,w28,w75,w87],[w42,w27,w1,w3,w28,w75,w87],[w27,w1,w3,w167,w28,w87],[w168,w27,w1,w3,w28,w87],[w27,w1,w3,w138,w28,w75,w87],[w27,w1,w3,w138,w28,w75],[w27,w98,w1,w3,w28,w87],[w113,w27,w1,w3,w28,w87],[w27,w1,w3,w28,w50,w75,w87],[w42,w13,w8,w1,w3,w28,w75,w87],[w13,w8,w1,w3,w138,w28,w75],[w8,w1,w199,w12,w28,w75,w87],[w164,w8,w1,w3,w28,w75,w87],[w8,w30,w98,w3,w12,w28,w87],[w8,w30,w1,w99,w12,w28,w75,w87],[w100,w8,w30,w1,w12,w28,w75,w87],[w8,w30,w1,w3,w138,w28,w75],[w8,w1,w3,w165,w28,w75,w87],[w32,w8,w1,w99,w12,w28,w75,w87],[w32,w100,w8,w1,w12,w28,w75,w87],[w32,w8,w1,w3,w138,w28,w75,w87],[w32,w8,w1,w3,w138,w28,w75],[w8,w1,w3,w12,w86,w75,w87],[w102,w8,w1,w3,w12,w75,w87],[w42,w8,w98,w1,w3,w28,w75,w87],[w97,w8,w98,w1,w3,w28,w87],[w97,w8,w1,w3,w28,w87],[w8,w98,w1,w3,w12,w86,w87],[w102,w8,w98,w1,w3,w12,w87],[w8,w98,w1,w99,w12,w28,w87],[w100,w8,w98,w1,w12,w28,w87],[w42,w8,w98,w1,w3,w28,w87],[w8,w98,w1,w3,w138,w28],[w8,w1,w3,w231,w28,w87],[w113,w8,w1,w99,w12,w28,w87],[w113,w100,w8,w1,w12,w28,w87],[w113,w42,w8,w1,w3,w28,w87],[w113,w8,w1,w3,w138,w28,w87],[w113,w8,w1,w3,w138,w28],[w8,w101,w1,w99,w12,w28,w75],[w42,w8,w101,w1,w3,w28,w75,w87],[w8,w232,w3,w12,w28,w75,w87],[w42,w8,w1,w3,w50,w75,w87],[w8,w1,w3,w167,w28,w50,w87],[w8,w1,w3,w138,w28,w50,w75],[w8,w219,w3,w12,w28,w75,w87],[w42,w68,w8,w1,w3,w75,w87],[w68,w8,w1,w3,w167,w28,w87],[w68,w8,w1,w3,w138,w28,w75],[w8,w233,w3,w12,w28,w75,w87],[w42,w109,w8,w1,w3,w28,w75,w87],[w166,w8,w1,w12,w28,w75,w87],[w8,w1,w99,w41,w12,w28,w75,w87],[w8,w1,w99,w28,w119,w75,w87],[w42,w8,w1,w99,w12,w28,w75,w87],[w42,w8,w1,w99,w28,w75,w87],[w8,w1,w99,w167,w12,w28,w87],[w168,w8,w1,w99,w12,w28,w87],[w8,w1,w99,w138,w12,w28,w75],[w8,w1,w99,w12,w28,w110,w75],[w42,w100,w8,w1,w3,w28,w75,w87],[w100,w8,w1,w41,w12,w28,w75,w87],[w100,w8,w1,w28,w119,w75,w87],[w42,w100,w8,w1,w12,w28,w75,w87],[w42,w100,w8,w1,w28,w75,w87],[w100,w8,w1,w167,w12,w28,w87],[w168,w100,w8,w1,w12,w28,w87],[w100,w8,w1,w138,w12,w28,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 2083 [0x20e0beb0bebcbcb,0x8b1ecb0b0b7c4d02,0x8bcb1b6b6b1b88b8,0xc6ccbcb16c5ccb8b,0xc3c4c1e2c5c3c5c3,0x8f17d1e2c5c3cdc5,0xdf4c0b3c13c10b10,0xb1e2c1c9fdc1e21,0x1e2c4cdcdc4c0b11,0x5c25c25e2c10b10b,0xb21e1b5c22b8f5c2,0xe2c1b6c1b1b6c1b1,0xc1e1b7c7dbcf7c1,0x2c1e0c1e1b1e2c1e,0xec6b1c6b1c1100fe,0x150100e14949211,0xec1ec3baa3b11404,0x1c6b1c11ecdb1db1,0x114040150100e16b,0x77bb7bbb2b3baa3b,0x7b9b9b770e89b89b,0xbb3ab3bb7b9b9bbb,0xbadbbb3ac3b8265f,0x6b6b3bacac3b3bad,0x43b140aa02003b1c,0x23b9b9b3b0e23b3b,0x525114b1e71e853b,0x9e83e07bbbbb7b52,0xbbbbb7b14b14bbe0,0xb6c6ceb7bbbbb7b7,0x962b5b660067667e,0x225e03abab39dbdb,0x6767006ceb6ceb00,0xdbdb9677667671e0,0x9b1d3e8223abab39,0xf9f52b8581e58858,0x2b9b1d2c2c52c0e5,0x882c2b2c2c2b9b0e,0x2becf2b9b9b2e89b,0xe0eb88eb2c2b2c0e,0xc1c1c0c0082b2b81,0x50f0d1004b2c2c10,0x3e0ecff9f2b2b2e0,0xc00fe0ae0c2b2b0c,0x2b52b12b52b0c2b0,0xe1c19b14b5e0c2b5,0xb06e1c2b2b1c3e01,0x6e1c2b2b1c6b0e06,0xb2b52b52b12b59e0,0xb7d8eb8eb0019b14,0xb52b82b87e00d9b9,0x1c1c0c0b110b2b52,0x9b9b7d19b14b000c,0xb9b7d52b2b53e08c,0xd8c0d1d0d114b0d9,0x12b52b52b500fe00,0x7d9b114b2b52b52b,0xc1c14b14b9b8c9b,0xc1c6b0e06b00c1c,0xc1c0c1c0c1c0c1c,0x59e0be0c01c00c1c,0x19b14b4c59b54b11,0x6b09e1c01c01e1c,0x4b1159e09e1c6b0e,0xeb8819b14b8c59b5,0xe81102b010beb2b,0x1c2b0c882b82b82b,0xb6672b2b2c2c3c2b,0xe02b52bcb2b55b2,0xac2b52b12b32b7b3,0xb7b2b2e02b003b2b,0x79b7b557b7b557b2,0x2b2b7757b55bbbb7,0xb6c6ceb9b7b57b55,0x9600662b2b66776e,0x3d5e03abab39dbdb,0xe01154b10014b0af,0xafc5f024b1029b10,0xaf223cc5f3d00101,0xb0100cb1cbbc1af0,0x3b003bb13bb2b2bb,0xb6ceb2e01003bac1,0x67671e07676006ce,0x9dbdb96776fcf92f,0xf3c223f92f3abab3,0xbbb33abbb351f2fc,0x14bcbcb11d034f3b,0x3bb9b3bb2b2bbb0,0xe0f1f01d3b1ac3b0,0xc1102f122e011d0,0x22111b11b0c1b0c1,0xbfb2fb0e1226e121,0x19441499145b5b4f,0xfb21e13baa1a3b3b,0xc4b0c0e4b14b64b6,0x4b24b1b4b1b0c1b0,0x4b4994bfbfb4b23e,0x3baa4ba3b3b4b944,0x12f9dbdb9065b4b9,0x1c6b6b1cec4b5b,0x49dbdb90e0dbdb8d,0x25c25c23baa3b411,0x4b52fb508d0033f0,0x841df4b21741df12,0x2002008d0fb9b9b2,0xe0db025c5c8dfbfb,0xd4b114b58d8d5db0,0xb525c53e0fb9b9b8,0x5be05c9b9b24b114,0xb2affb59b5d54b11,0xc1144f10e219b14,0x12111b11b0c1b0c1,0xfb214b741df122fb,0xe1fbfb0e1224e121,0x1e13baa1a3b3b140,0x54f4b24b44b44b4b,0x1b0c1b0c4b0c4b4b,0xb841df4b24b21b4b,0x4bfbfb4b222e4b24,0xf560f3baa4ba3b3b,0xd5fb5fb9bfb3e522,0xc5f5521e59b0efb5,0xa53af59b0e59b1e5,0xbaa9b9bfb9b9baa5,0x9b43f9b060df55a9,0xbfb2af9bfb9b8c1e,0xb4af1e9b1af9b9bf,0x4b91c6b6b1ca9ba9,0x3b00414b4012e091,0xc0053f0c41df3baa,0xf3af4b10e014b10e,0xb5fc5c53e01e3b4a,0xe3b03b04b114b1e3,0x1151e3b2e03b5e0b,0x258c5c53e01e3b4b,0xb9b24b114b5c8c5c,0x56e0db00db4e05c9,0x59bfb54b1158c58c,0x9b9bfb4b114bfb8c,0xfb5fb5fb19b14b8c,0xb6e59b1d3e557f9b,0x9b8caa5a5d41df59,0x9b9b8c9b9bfb9b8c,0xe41df4e9b55a9baa,0xec1db4bdba9ba9b,0xb41e01c6b6b1c4b1,0xb11e03baa3b00414,0xdb03be41dfd41df4,0x3bacac3b3bdbac,0x3b9b9b3b6b1c6b3b,0x3b59b3b3ba9ba5e0,0xac3b9b13b0043b14,0xac8cac03b01dac5c,0x4b11ac3bacac3b5,0x3b9b9b3b58c5c53e,0x3b59b3b9e04b114b,0x9b7b9b3b13b4b115,0xbb557b7b5563f57d,0x7b9b7b0ebb2b7bbb,0x41df557b55bbbb7b,0xb75f3ab65bbb355f,0xb1772b2bf41df9b5,0x665b2b61e2b5b1e2,0xb112b002b116c600,0xb2b1b0c112b3d2b2,0xb1e2b12b02b01441,0xaa3b2b18c92b92bf,0x2b7bcb2b2b0d112b,0xb7b2b2b7b1102b01,0xb3b2bbb7b32b31e2,0x72b2b0b2b0b2bac2,0x2b51e2b660e2b4b7,0x4b4b0d4b2b2b0066,0x2b4b002b0c1b1b2b,0xbaa2b52b92b8c92b,0xcb2b10e2b440d4b3,0xb32b2b4b002b0d2b,0x3b2bac2bbb2b32b7,0x2b7b0e2b4b4b0d4b,0x92e2b8d52b8d772b,0xb944928d2b2b92b9,0x7b52b2b1e785db92,0x1df7b4e5770e8585,0xc53d9b660df7b505,0x2b5e59b760df3e53,0x5fabab5ab1e53d2b,0xf251df55aff9f9bd,0x3d3d77a0f6af351d,0x3d3d5af85fabab55,0xd41df3af555af5af,0xfa0f0e3da0ff41df,0xe59bfb3e5a0f551d,0x1df59bfb5fb2b2b7,0x7f9b5fb55aa5a525,0x2b2b5e59bf4f3e55,0xb55dc9b0e5351df5,0xebb7b57b559b0e7,0xbb051df57b2b2b55,0x1d556af59b7babbb,0x7d7b7b7d1d7b7b7d,0xbbbbb7dfb651df7b,0x7b660df7b1dfb1d7,0x7b551dfd5f7b7b2b,0x57ffbdc7b751df7b,0x735bbb3bbbbfb57f,0xb2b2ba0f3c3d2b2b,0x2b9b9b52bab2baba,0xe2ba0f9b9b2b9b2b,0x1dfecfa0fab2bab1,0xbbb9af8af7af2b85,0xf3d3dabab2b2b77b,0xdf4af9b9bc51df73,0xa2baa2b9b0e2be41,0xb0e9b2b2b9b9b52b,0xa2ba2b7af2b2b8c2,0x1e2b9b1e2b8c9b9b,0xb9b2b2b9b9b52bdc,0xe2b9b0e2b8af2b2,0xb20f1e2b7b772b9b,0xb9b9b2bbb2b2b9b9,0x2b2b9af2b2bb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w8,w1,w3,w41,w167,w28,w87],[w8,w1,w3,w41,w138,w28,w75],[w8,w1,w3,w28,w234,w75],[w8,w1,w3,w28,w119,w110,w75,w87],[w42,w8,w1,w3,w167,w28,w75,w87],[w42,w8,w1,w3,w167,w28,w87],[w168,w42,w8,w1,w3,w28,w87],[w42,w8,w1,w3,w138,w28,w75,w87],[w42,w8,w1,w3,w138,w28,w75],[w235,w42,w8,w1,w3,w28,w75],[w42,w8,w1,w3,w28,w110,w75,w87],[w8,w1,w3,w167,w138,w28],[w168,w8,w1,w3,w138,w28,w87],[w168,w8,w1,w3,w138,w28],[w235,w168,w8,w1,w3,w28],[w27,w8,w1,w3,w138,w28,w75],[w170,w8,w1,w138,w12,w28,w75],[w8,w1,w3,w28,w236,w75,w87],[w8,w1,w3,w138,w28,w236,w75],[w237,w8,w1,w3,w138,w28,w75],[w8,w1,w3,w28,w238,w75,w87],[w239,w8,w1,w3,w28,w75,w87],[w226,w8,w3,w12,w28,w75,w87],[w240,w8,w1,w3,w28,w75,w87],[w176,w1,w3,w12,w28,w75,w87],[w118,w1,w3,w12,w28,w75,w87],[w169,w8,w1,w3,w12,w28,w75,w87],[w8,w98,w1,w3,w28,w139,w87],[w113,w8,w1,w3,w28,w139,w87],[w8,w1,w3,w139,w50,w75,w87],[w68,w8,w1,w3,w139,w75,w87],[w100,w8,w1,w3,w28,w139,w75,w87],[w8,w1,w3,w28,w241,w139,w75,w87],[w8,w1,w3,w28,w242,w75,w87],[w13,w8,w1,w3,w28,w243,w75,w87],[w113,w8,w1,w3,w199,w28,w87],[w8,w1,w3,w28,w243,w75,w87],[w13,w8,w1,w3,w28,w105,w75],[w13,w33,w8,w98,w3,w28,w87],[w13,w8,w98,w1,w3,w28,w50,w87],[w13,w68,w8,w98,w1,w3,w28,w87],[w113,w202,w13,w8,w1,w3,w28,w87],[w13,w8,w1,w3,w28,w140,w75,w87],[w13,w127,w8,w3,w28,w75,w87],[w13,w8,w67,w3,w28,w75,w87],[w8,w1,w3,w28,w244,w75,w87],[w13,w8,w3,w28,w225,w75,w87],[w15,w98,w1,w3,w28,w87],[w113,w15,w1,w3,w28,w87],[w8,w98,w1,w3,w28,w142,w87],[w113,w8,w1,w3,w28,w142,w87],[w100,w8,w1,w28,w142,w75,w87],[w32,w8,w1,w143,w3,w28,w75,w87],[w113,w8,w1,w143,w3,w28,w87],[w100,w17,w8,w30,w1,w28,w75,w87],[w32,w100,w17,w8,w1,w28,w75,w87],[w113,w100,w17,w8,w1,w28,w87],[w8,w98,w1,w3,w172,w28,w87],[w8,w1,w99,w172,w28,w75,w87],[w100,w8,w1,w172,w28,w75,w87],[w8,w1,w3,w245,w172,w28,w75,w87],[w173,w8,w1,w3,w75,w87],[w100,w8,w30,w1,w3,w31,w75,w87],[w8,w30,w98,w1,w99,w3,w28,w87],[w100,w8,w30,w98,w1,w3,w28,w87],[w8,w30,w1,w3,w152,w28,w75,w87],[w8,w1,w3,w246,w28,w75,w87],[w174,w1,w146,w3,w28,w75,w87],[w84,w174,w1,w3,w28,w75,w87],[w100,w174,w1,w3,w28,w31,w75,w87],[w174,w1,w3,w28,w104,w87],[w150,w174,w1,w3,w28,w87],[w174,w1,w3,w28,w105,w75,w87],[w174,w1,w3,w28,w105,w75],[w174,w98,w1,w3,w28,w87],[w113,w174,w1,w3,w28,w87],[w174,w1,w3,w28,w50,w75,w87],[w51,w174,w1,w3,w28,w75,w87],[w32,w84,w8,w1,w3,w28,w75,w87],[w32,w8,w1,w3,w28,w105,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 1910 [0x2b55e01b0c1b0c00,0xaa3b0094b190e2b1,0xe0cb1cbbc004b13b,0x3bb130e2bbb2bbb5,0xb3e09b13bac13b00,0x3cb5b5bcbcb2b2bc,0xb3e01e35e01ecb1e,0x3b2b3b1e32b5b2b7,0x1e35b3b5b3b1e32b,0xdc09d5f67f9c6b2c,0x4b96db4b9ab3db99,0xe00c1b1b0c4b5b91,0x3b00914b952b2b11,0x251df2b2b3e03baa,0x1001db4bdb4b17af,0x2b41e01c6b6b1c4b,0x2b1e0ac19b10042b,0x6abbb38af351df2b,0x5b9af6af3d3bbbb3,0x2bbb1e04bcbcb19b,0xac3b003bb9b3bb2b,0x2be51df6af5e03b1,0xa0f7bab4bab9b12b,0xe02c8b8b2c4b1a0f,0xa14ba00bb2b2bbb1,0xdb995b4b92b2b3e0,0x551dff51df9c3ab,0x114b5e3b52b2b53e,0xb2b3b2b3b00fe00d,0xe3b2b12b52b3b2b3,0xc002eacdbacdb009,0xac9b9bac6b1c6b1,0x2b52bac2b52bac5e,0xdac19b1ac004114,0xc52b2bac3e0f4fac,0x52b2b53e04b112ea,0xe00d114bac9b9bac,0xac2b12b52b52bac9,0xd9b8c9bdc9b9b11,0xc52bdc2b51e0dc9b,0xdc0d0d8c4b119bd,0xe04b114b52b2b53e,0x5e00d114b52b2b53,0xb2b2bbb3e02b12b5,0xc3bbc11bc3bb9b3b,0x7d52b2b51e03baca,0xd1d0d114b0d9b9b,0x2b7b2b9b2b000d8c,0xb7b2b2b9b9b20f2b,0xe51df2b2b7b9b9b2,0xb6ceb6cebcb12b2b,0x2bab2bab13b0ab0a,0xb0e39dbdb935b1e3,0xbb012ecb13ab5ba,0x310e32bbb2bbb13b,0xb00bb1ecb1e3b331,0x7b2b061df2b9bbb9,0x7f3b9b3b0e317bbb,0x9b3b9b3cb9b1e3b7,0xceb6ceb003b0e313,0x2b62b2b0e0606006,0xbab39dbdb91e32b6,0xb66776eb6c6ceb3a,0x4bdb91db00db62b2,0xb1e4b3abab39dbdb,0xb4b0b7b7b7711fbf,0xb667b7b4b7b4b0b0,0xceb34b337b444b44,0xb62b2b66776eb6c6,0xab37b9dbdb9ab00a,0xb4b7b1e4b3abab4b,0xb1eb11fb7b7b17b7,0xb17b7bcb1cbebcbe,0x5b0b7b7b17b110e7,0x1c1c11c3b3b10b5b,0xe238b8b18b337b3b,0xed1beb1beb2eb7b0,0x27b220e7b27b7b1b,0xf0b7b7b651df7b7b,0x2d6b9920bf51df67,0xb8b9d8b337b96b6b,0x1dfed20098222d38,0x1176f12dc7bdc275,0x9211ec6b1c6b1c12,0x51101021e1211494,0xc1ec3baa3b110404,0xb1c1211ecdb1db1e,0x404510100e16b1c6,0x12b9c113baa3b110,0xb50e2b65b6110e2b,0xd2bec2b62b6c65b2,0x1e52bec50e2b52b0,0xbab72b2bbb35b366,0xceb6ceb5bcbcb135,0xb2b13b65b6bb5b16,0x9333b5b332b62b62,0xb655b3abab39dbdb,0xadbacac3b3bbb2ba,0xb3b6b3b553bacadb,0x3b5523b6b1c3b1c6,0xb143b50a0a53b050,0xceb6cebcb13b3b43,0xb2bab13bab5bab16,0xbab39dbdb91e32ba,0xbc0e07b5cbcb3c3a,0xcac3b37b7b355b5b,0x1e07b0032f07d3ba,0x20e011004405007b,0x41225209d2050202,0x45010450283f0104,0xb2ed8c3b53b42f20,0xe02b93fbb2b5b655,0xb0b2b0077002b5b0,0xeb55007700660e02,0x657b5567676ceb6c,0xdbdb92bab5bab060,0xb0bfb7b3abab39,0xe07700334407b660,0xb0e06b00c1c0c1c1,0xc1c0c1c0c1c0c1c6,0xe0c01c00c1c0c1c0,0x9b54b1156e021e0b,0x1c01e1c19b14b4c5,0xe1c6b0e06b09e1c0,0xbdc59b54b1159e09,0xc6b1c6b1c0019b14,0x5153e04b9194b10e,0xaa3b14b00fbfb414,0x4bdb1db4b10ec3b,0x45153e06b1c6b1c0,0xaa3b14b0087f5d41,0x9b9b861f771ebb3b,0xbbbbb7787ffb9b2b,0xb52f3bb3abbb3aba,0x3bac3bdbacdb03,0x5aa3b3e06b1c6b3b,0xcf9b3b53b0043b14,0xb2af9be5f62f0aff,0xf1e9b550e9bfb9bf,0x6b1c119b9baa9b87,0xe1412919446b1c,0xb0440aaf97f1e401,0x3c0ebca4f3c3baa3,0xc3cbc80f97f772bc,0xcabab772b2b663cb,0x66ab6abab622b3cb,0x78caaf770d3cbc2b,0xab2b6bcab2bab2b7,0xb11e60bcccc0b32b,0xb3e04b19b11e4514,0xbcc0b1e4cc0bcc0,0x4a7f59b51e4be0cc,0xf3b4142eda7f201e,0xaaf43b14c5f20597,0x1bb62b6bb2b1affb,0xe175b716ceb6ceb1,0xdbdb967766ab6ab3,0xceb9ceb003abab39,0xb5b5b0b7e09c9cc,0xbaf2c2c50c1c1c0c,0xb3e0ebcc9ceb5b5b,0xf0c1c1c0c0b5b5b0,0x1e09c9c0052c2cf5,0x3c761df00f5f5b5b,0x2ccafdc4c9b9b8b,0xe06e0c5b5b2e0c3e,0xb51e0c4b5b5b500f,0x4b5b0e0c5b0c4c59,0xe01e1c1e0c5b9b5b,0x6b02e1c5b5b2e1c3,0xe1c5b5b2e1c6b0e0,0xc59b54b5b5b59e02,0xb9ceb005b9b5b4bd,0xb57e09c9b9c3ccce,0x5b2ccaf59b5f5f59,0x1c0c5b9b5b4b5b2c,0xec9b9bb7f000c1c,0xc5b5b9c9c3c9c53e,0xcec9c3c9c9b9c3c9,0x9b54b5b5b500fe09,0xb4bb7f5ec5961df5,0xb7f5b4b5b4b5b9b5,0xb00c1c0c1c9bec9b,0x1c0c1c0c1c6b0e06,0xc00c1c0c1c0c1c0c,0xb54b1159e0be0c01,0xc01e1c19b14b4c59,0x1c6b0e06b09e1c01,0xdc59b54b1159e09e,0xbeb5beb8819b14b,0xb0b0e5b0b1105b01,0xb1c5b0c5b5b3c3c5,0xb5b0beb5b2c2c3c5,0x1c0e5b0b5b1005be,0x11883c2c2c5b0c5b,0x6762b3c55b0b5b5b,0xb3abab63a3f5b52b,0x9b5b3c35b9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w32,w8,w1,w3,w28,w105,w75],[w32,w100,w8,w1,w3,w31,w75,w87],[w8,w1,w3,w85,w28,w31,w75,w87],[w84,w8,w98,w1,w3,w28,w75,w87],[w8,w98,w1,w3,w85,w28,w31,w87],[w8,w98,w1,w3,w86,w31,w87],[w102,w8,w98,w1,w3,w31,w87],[w84,w8,w98,w1,w3,w28,w87],[w100,w8,w98,w1,w3,w28,w31,w87],[w8,w98,w1,w3,w28,w105],[w8,w1,w3,w28,w123,w87],[w113,w84,w8,w1,w3,w28,w87],[w113,w100,w8,w1,w3,w28,w31,w87],[w113,w8,w1,w3,w28,w105,w87],[w113,w8,w1,w3,w28,w105],[w84,w8,w101,w1,w3,w28,w75,w87],[w8,w232,w3,w28,w31,w75,w87],[w84,w8,w1,w28,w50,w75,w87],[w8,w1,w99,w28,w31,w50,w75,w87],[w100,w8,w1,w28,w31,w50,w75,w87],[w8,w1,w3,w28,w104,w50,w87],[w8,w1,w3,w28,w105,w50,w75],[w8,w1,w3,w28,w31,w159,w75,w87],[w8,w247,w3,w28,w31,w75,w87],[w8,w1,w3,w28,w160,w31,w75,w87],[w51,w84,w8,w1,w28,w75,w87],[w51,w100,w8,w1,w28,w31,w75,w87],[w145,w8,w1,w3,w28,w31,w75,w87],[w8,w1,w146,w3,w31,w75,w106,w87],[w107,w8,w1,w146,w3,w31,w75,w87],[w150,w8,w1,w146,w3,w28,w87],[w147,w8,w1,w3,w28,w31,w75,w87],[w84,w8,w1,w3,w31,w75,w106,w87],[w107,w84,w8,w1,w3,w31,w75,w87],[w84,w8,w1,w3,w28,w104,w75,w87],[w84,w8,w1,w3,w28,w104,w87],[w150,w84,w8,w1,w3,w28,w87],[w84,w8,w1,w3,w28,w105,w75,w87],[w84,w8,w1,w3,w28,w105,w75],[w205,w84,w8,w1,w3,w28,w75],[w202,w84,w8,w1,w3,w28,w75,w87],[w84,w8,w1,w3,w28,w110,w75,w87],[w8,w1,w3,w31,w148,w75,w87],[w248,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w149,w31,w75,w87],[w8,w1,w108,w3,w28,w31,w75,w87],[w8,w1,w108,w3,w28,w75,w87],[w109,w8,w1,w3,w28,w105,w31,w75],[w249,w1,w3,w28,w31,w75,w87],[w250,w8,w3,w28,w31,w75,w87],[w122,w8,w1,w3,w28,w75,w87],[w8,w1,w99,w3,w28,w31,w110,w75],[w8,w1,w111,w3,w28,w31,w75,w87],[w100,w8,w1,w3,w28,w104,w31,w87],[w150,w100,w8,w1,w3,w28,w31,w87],[w100,w8,w1,w3,w28,w105,w31,w75],[w176,w1,w3,w28,w31,w75,w87],[w4,w8,w3,w28,w104,w31,w87],[w8,w1,w3,w104,w86,w31,w87],[w8,w1,w3,w28,w104,w105],[w150,w8,w1,w3,w28,w105,w87],[w150,w8,w1,w3,w28,w105],[w205,w150,w8,w1,w3,w28],[w8,w1,w3,w28,w105,w31,w110,w75],[w4,w8,w3,w28,w105,w31,w75],[w16,w8,w1,w3,w28,w105,w31,w75],[w251,w8,w1,w3,w28,w105,w31,w75],[w174,w8,w1,w3,w28,w105,w75],[w147,w8,w1,w3,w28,w105,w31,w75],[w8,w1,w3,w28,w112,w105,w31,w75],[w8,w1,w3,w28,w105,w210,w75],[w205,w8,w1,w3,w31,w75,w106],[w205,w107,w8,w1,w3,w31,w75],[w118,w1,w3,w28,w31,w75,w87],[w177,w8,w3,w28,w31,w75,w87],[w8,w1,w3,w28,w31,w75,w252,w87],[w8,w1,w3,w31,w75,w253,w87],[w178,w8,w1,w3,w28,w31,w75,w87],[w32,w8,w1,w99,w29,w28,w75,w87],[w32,w100,w8,w1,w29,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 1801 [0xb4b5b05b9c5bcb5b,0xbac5b35b9b3007b5,0x2e05b00b3f09c3b5,0x95ff0fab9b5b4b5b,0x1df047042bfb1b0c,0x7449a3b8c92d9ba6,0x61df52b86f9dbdb9,0xc7f1b0c64f8c30fb,0x4004d61dffbc60df,0x2f10e2a3b9be61df,0x11b0c1b0c10c1e17,0x1a2f22e42c7f441b,0x144f61df11fb1e41,0xe4143baa1a3b3b0e,0x4b4b74f4b24b44b0,0x1b4b1b0c1b0c4b0c,0x4b071df4b4bfb5e4,0xb6b1c3baa4ba3b3b,0x3b41143e094491c6,0x8c00c3f0daf3baa,0x71dff61df5d61df,0x9d003b110370df00,0x9b9b870df6d4c81f,0x5fc5c53e01e3ba3b,0x3b03b01e3b4b114b,0xe05e3b4b1159e0be,0x5cec5c21e4525c53,0xdb00db8e05c9b9b2,0x5271df5ec51e42e0,0xdf4e490f44eaf59b,0x8cdb5dbec9b9b471,0xe01c6b6b1c58c08c,0x111e03baa3b41143,0xdc91f9d003b20eaf,0xacdb03ba3b9b9bfc,0x3b003bacac3b3bdb,0xe03b9b9b3b6b1c6b,0x3b0e70df3b2e03b2,0xb4143b59b3b3b59b,0xac5cac003b9b13b3,0xc5ace5fac03b0b7f,0x3e03bacac3b4b11a,0xb3b4b114b5b7f5c5,0x150e70df9e03b9b9,0xb9b13b3b59b3b4b1,0xb52b84f3ab72b533,0x2b2b5b1665b5b0b0,0x6c600662b2b63e5b,0x5b112b002b117b2b,0xfb75faf7583c3c2b,0x3c3c6bb2bbb7b80f,0x11bb7b8cfb72b9b8,0x405b01441b5b1b0c,0x5b445bfbfb0e45b4,0x9c115baa3bec95b9,0x1105b015b1cb5b5b,0xec1e5b0e7b0e5b7b,0x3c5bac5b3b7b35b3,0xac3b7080df03cb3c,0x5b1665b5b0b0bbb3,0xc3c1e5b2ec0e5b77,0x5bbb3ac3bbb30383,0x1e17b7b662b2b005,0xfb83c3cbb7b72b9b,0xdfbb3ab3bb7be5f,0xbb3ac3b79b8baf9e,0xbe0dffb5b24ae0df,0x58d5db8ddb00fb4b,0x5b45e06b1c6b1c00,0xbb5b5bac59bac45b,0xac3b7b2bcbf5f9bf,0xb61dfde0df4206f3,0x1df771dfabf671df,0x2b28f94497db4987,0xb1b0c771dfb61df5,0x944945b5b43e00c1,0xbbf0971df3baa3b,0xec5b5b0e0370df1e,0xdb5db771dfa71df5,0x1c6b6b1c58c008c,0xac9b5ac45b5b43e,0x39b537ab535b5b1e,0x3e05cbcb3c52b96f,0xc3b39b537b5b5b7b,0xe0a6f0b71df3baca,0x1df671df59b5b5b5,0x2c506f06fab5ab87,0xb5b5bbb3e02c8b8b,0xbb35b5b3e0aec5ab,0xb92b59c71df0d2b3,0x1b6f19cd71df0d3a,0x10e5b10e49c5b5b1,0x495b75b775b54774,0xceb665b5b3b3b5b9,0x6db00db7667eb6c6,0x39dbdb5db9565b5b,0x19c1e58c2553abab,0x440e5b15b5b11c6f,0xb665b995b92b2b41,0xb6ed238f5b5b9495,0x2fe5f8d2e71df095,0x269696ceb6ceb22a,0x7565b5b67dbdb78d,0x53abab37dbdb8ddb,0xfe5f003b4b5b28d5,0xe5f3ba70ffcb7f48,0x58eb8eb0beb51e0b,0x5757550e0b50b0b8,0x1c51c3b3b50b250b,0x538b8b58b3353b1c,0x771e566550b50b0b,0x53353b53b3b52252,0x7eb6c6c56cebeb53,0x5b6abab5005ab766,0xab5ab359dbdb965b,0x5180df180df553ab,0x6f081df0e5faf3e,0x3281df0bf8b2c58f,0x480dfbbd5f4081df,0x1f761df68facadc3,0x381df9dbb9b039b4,0xcbf9d003bbb481df,0xacaa3bac9b9b6d4c,0x20dfdcd6f381df00,0x1df3030dcac9b9bc,0xab7b9bcbcaf78f48,0xbeb5beb11e0bac3b,0xb0e5b0bcb5bcbeb5,0xc71df5b5b7b115b0,0x5b5b3b3b5b0b0e5b,0x8b5b8b335b5b1c1c,0x9c29c505c440038b,0xb1e09c29c29c119c,0x71df09c9b9c21b01,0xdf19c0e0209c29c9,0xb0c5b5b9c9c11df0,0x1411b5b1b5b1b0c5,0xdf5b5bfb2ec1e45b,0xb0e5b44ec22e4a71,0x9c53e05baa5ba3b3,0x5e3b9c5b5b9c9cfc,0x6e3b4b5b5b500fe0,0x5b3b5b3b5b0e3b5b,0x2eacdbacdb001e3b,0x9b9cac6b1c6b1c00,0x9bacac59bac5e09c,0xb9b5bac5b45b4ac5,0xc3e070f9c9cac005,0xc4b5b5bac5ace5fa,0x9c980df9c53e01ea,0x9c9b9cac9c5b5b9c,0xc59bac4b5b5b59e0,0xc9bdc9b5b9b5baca,0xcdc51e0dc9c9c9be,0xec4b5b5b9bdc59bd,0xb5ecdc53e0dc9c9c,0xcdc9c53e04b5b5b4,0xb5b55e09c5b5b9c9,0x1df9ccbb7f88f4b5,0xb70f4b5b681df058,0xac3b3781df030a,0x9c9c3c9c505c9c9c,0xb1e09c9b9c3c9c11,0xd0f09c3c9c3ccb0c,0x3c0e03c3c9c09c,0x80dffc8bcb3c3c7d,0xac3b2ccb3c3ca4f9,0xb5bcb7b3c9c7b3e0,0xbac9c3b39b9c3cb5,0xb5b9c9c3c9c51e03,0xc9c3c9c9b9c3c9c5,0x1df98f481df009ce,0xfac3b06f7b9bcb96,0xf0cbb7f881df9ca8,0x781df70f4b5b681d,0xcb5b5bcbcb1ac3ba,0xb5b7b13b05b015b1,0xb33b5b0e35b337b5,0xc5b0ecd5b3b5b3b5,0x5b11cd19c5b5bcde,0xe15b15b5b9c9c5b,0xba5ba5ba2fec0e5b,0x4b0e3c5b4ba5baa5,0x6e4b3c4b3c5b5b2e,0xeb0beb21e0ba4baa,0xb20b0b1bed1beb1b,0x71df7b67f7b220e0,0xb2d20b20b3c0bfd,0xdf96b6b7c6b9920b,0xb238b8b3c8b33581,0x9bbcbc62620b20b0,0xd22cd281df22ed22,0xd9926bf6bf222d22,0x9b9b3cd33681df92,0x2b07b8c9cd1b0ccd,0xc5b5b11cd19c4a30,0x5b9491e5b1410e49,0xb446635b35b95b99,0xed2cd0095b662cc0,0x5b5bdc781dfdc2cd,0x9f5b75b2b2f8f7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w32,w8,w1,w3,w153,w28,w75,w87],[w8,w98,w1,w3,w29,w28,w87],[w113,w8,w1,w3,w29,w28,w87],[w8,w1,w29,w28,w50,w75,w87],[w51,w8,w1,w29,w28,w75,w87],[w8,w1,w99,w29,w28,w75,w87],[w100,w8,w1,w29,w28,w75,w87],[w8,w1,w3,w153,w29,w28,w75,w87],[w202,w8,w1,w3,w29,w28,w75,w87],[w32,w154,w8,w1,w3,w28,w75,w87],[w32,w100,w8,w1,w45,w28,w75,w87],[w32,w8,w1,w3,w28,w155,w75,w87],[w113,w8,w1,w3,w28,w206,w87],[w32,w100,w33,w8,w1,w3,w75,w87],[w32,w8,w98,w1,w99,w3,w28,w87],[w32,w100,w8,w98,w1,w3,w28,w87],[w113,w32,w8,w1,w99,w3,w28,w87],[w113,w32,w100,w8,w1,w3,w28,w87],[w32,w8,w1,w3,w152,w28,w75,w87],[w32,w127,w8,w3,w28,w75,w87],[w32,w8,w1,w99,w28,w50,w75,w87],[w32,w100,w8,w1,w28,w50,w75,w87],[w32,w8,w1,w3,w28,w159,w75,w87],[w32,w8,w181,w3,w28,w75,w87],[w32,w8,w1,w3,w28,w160,w75,w87],[w32,w51,w100,w8,w1,w28,w75,w87],[w8,w1,w3,w254,w28,w75,w87],[w32,w8,w3,w255,w28,w75,w87],[w256,w98,w1,w3,w28,w87],[w8,w98,w1,w3,w93,w28,w87],[w8,w101,w1,w3,w93,w28,w75,w87],[w8,w1,w99,w93,w28,w75,w87],[w100,w8,w1,w93,w28,w75,w87],[w8,w98,w1,w3,w28,w123,w87],[w33,w8,w98,w1,w3,w85,w28,w87],[w33,w8,w98,w1,w3,w86,w87],[w100,w33,w8,w98,w1,w3,w28,w87],[w8,w1,w3,w257,w28,w75,w87],[w8,w1,w3,w28,w258,w75,w87],[w8,w1,w3,w88,w28,w75],[w125,w1,w3,w28,w86,w75,w87],[w8,w1,w3,w86,w50,w75,w87],[w89,w8,w1,w3,w28,w86,w75,w87],[w89,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w116,w86,w75],[w8,w1,w3,w28,w116,w75],[w125,w1,w3,w86,w75,w87],[w8,w1,w3,w86,w258,w75,w87],[w89,w8,w1,w3,w86,w75,w87],[w8,w1,w3,w116,w86,w75],[w156,w8,w1,w3,w28,w50,w75,w87],[w156,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w85,w28,w86,w87],[w8,w1,w3,w85,w86,w87],[w8,w98,w1,w3,w28,w258,w87],[w8,w98,w1,w3,w88,w28],[w8,w98,w1,w3,w28,w259,w87],[w125,w98,w1,w3,w28,w86,w87],[w125,w98,w1,w3,w28,w87],[w102,w8,w1,w3,w86,w87],[w8,w98,w1,w3,w86,w50,w87],[w68,w8,w98,w1,w3,w86,w87],[w89,w8,w98,w1,w3,w28,w86,w87],[w89,w8,w98,w1,w3,w28,w87],[w8,w98,w1,w3,w28,w116,w86],[w8,w98,w1,w3,w28,w116],[w125,w98,w1,w3,w86,w87],[w8,w98,w1,w3,w86,w258,w87],[w89,w8,w98,w1,w3,w86,w87],[w8,w98,w1,w3,w116,w86],[w8,w98,w1,w3,w117,w28,w87],[w102,w8,w98,w1,w3,w50,w87],[w102,w8,w98,w1,w3,w117,w87],[w8,w98,w1,w3,w28,w210,w87],[w260,w98,w1,w3,w28,w87],[w8,w98,w1,w3,w28,w140,w87],[w8,w1,w3,w157,w28,w87],[w156,w8,w98,w1,w3,w28,w50,w87],[w156,w8,w98,w1,w3,w28,w87],[w8,w98,w1,w99,w28,w50,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 2292 [0xbcc0cf34b7ab4b3,0x6b1c4b4bc8f4b220,0x2294b9224b8c6b1c,0xf1e14b4b04040e4b,0xa3b4004a81df981d,0xb4bdb8c8c4b8c3ba,0xb6b1c6b1c4b4b8cd,0x48c1bf1e104044b4,0xe2b0e13baa3b400,0x62b6c62b62b62b11,0xb16f2bec2b5b2b7b,0xec5b2b2b4b5b15b2,0x7b7b661e1d81df5b,0x221d1d3d3d5afd8f,0x3d1d1d1bf981df77,0x52b2b225b5be81df,0xb2b22b1d1dabab3d,0xb8c2b2b5bab2baba,0xca81df770de8f3d2,0xdab2bab2ba0f2b8,0xb20d32bab2b2b3d2,0xb3abbb3bb32b32b5,0x2b07f2b5b5b1cf3b,0x3b211df7b2bab77b,0x4b4b3bacadbadb3b,0x43b43b046b1c6b3b,0x3b58c3b3b4b3b3b0,0x4b3ba7f0e3b10404,0x2eda5f5981df3b1,0xffba81df3b14b3b2,0xe6f51bf3b14b3bb5,0x8c3b14b3b1d202ed,0x2b2b7bb2bf6f20fb,0xb2e02b2b05bfbfbb,0xb091df2bf00660b0,0x2b2bbb62bf3c7574,0x7bb16f091df3c667,0x7705b3c5b335b9b,0x66000b00b4b5b0,0x5bbb37d81df3bf3d,0xbf7bbb7a0f3c5b33,0x66ceb6ceb4b4b3c3,0xb2bab2bab1e4b767,0xab39dbdb960064b4,0xb3b0e01771d1d3ab,0xc1e066000b00b333,0xc6b0e06b00c1c0c1,0x1c0c1c1e40c1c0c1,0xe40c441e0c0400c,0x42e042e021e01e0c,0xb1c001e44c59b51e,0xdf95291df046b1c6,0x445e04491df59391,0x52b3baa3b1e4e4f5,0x3cbc1e5ab35532b7,0xb2b772b2b665e500,0xabab6003cbc2baba,0x9b2b0d3c52b66ab6,0x2ab2bab2b778ce4f,0x46b1c6b1c005c25c,0x490f42452691df50,0x20390df9b9b2001e,0x1df50db4db0040e0,0x4db929db791df539,0x691df0c1b3baa3b9,0xfb0391df0fb291df,0xb449b991df4024bf,0x1490f240c0c441b1,0x3b4a414fb4491df4,0xf24424bf0e41e122,0x3b9d0111e421390d,0x59bfbe4feaf4c6d0,0x56ceb5eb6c56ceb5,0x6ab6ab55bc507075,0x3abab39dbdb96776,0x2b6ceb6ceb2beb11,0xfb1e2b110db0db6c,0xdb2bdb992b2b5b2b,0xcb3abab2bab332b9,0x3e3cb2b2b2ecb2cf,0x37b2b2b7b1ea1ecb,0x1eabc1da61dfbc1e,0xa2b7b2b7b1e3a77f,0x10c0ea77faa5e31e,0x15b5b10c1b6c3e1b,0xb5b7c11b0b5b5b1c,0xeca91df5b5bfd7c5,0x5b4c1b2d1b5b3e1b,0x5b1b1b5b1e1b5b4c,0xb2c2c5b2cb91df4c,0xb1b0c5b5b11ec1b5,0xb74115b5b149c1b5,0x5b7790efb0e45b75,0x91e490e5b45b75b9,0x49749944fb5baa3b,0xf5b2b5b5b0da91df,0x6c6ceb9dfbfbc91d,0x92b62b2b8d662beb,0xabab39dbdb962b0e,0xe2b8cfb12b0d3cf3,0xb9c9c5b5b9c115b0,0xcb5bcb5b5bb91df5,0xa15b5b115b5b19ca,0xb5b5b7bfb5b5bfb1,0xb0ea70fa5b7eaecf,0x4cfcbaa5b1ea3baa,0x1ea1e3cb5b5b6ecb,0x1e315b5b11e7bacb,0x37b5b5b7ba70f1ea,0xc1e31ea3e31ea1e,0xc1b0c4e1b1e0c22e,0xe1b15b5b112121e0,0x5b5bfd14c14c1b21,0xc0e1b2d1b1bd91df,0xd7f4c1b2d1e1b1e4,0x114c2e1b5b4c4c5b,0x1b5b1b0c5b0c5b5b,0xb0e145b49c9c1b5b,0xb0efbec5bfb0e5bf,0xb3b5b9445b4994e5,0x1b0cecfb5baa5ba3,0xefb5b5b24420c1b,0xbaa3b944f91df499,0xb71fd91df71f19f3,0xbfb0a1dffb1171ff,0xfbc91df0efb5bfb5,0xc9c115cf4cfbfb9d,0xf9c1e3b9c4c9c4cf,0xafc1eafc9c5b5bd7,0x15b5b11e3b1fb1fb,0xb5bfb1e3ba70f1ea,0xf2ea3b7eafbaafb5,0xc6ceb11fb1976a70,0x6fb7667db00dbeb6,0x99fbdbdb1967fb76,0x2ffb82f6cf3abab3,0xfb113efb890dffb8,0x1b1a1df4e1bb4ffb,0x98c24bf2c7f24422,0xaa2a1df5fb51efb9,0xb4544fb440efb4fb,0xfb1ea99aa3a1dfaf,0xb4a1dfce1bc4f1ba,0x2fb22fb22fb225e1,0xe91ea4bf2c7f2fb4,0xefb3ea5a1df2efb0,0xfb3ea6a1dfafba42,0x6b1c6b0c11c111ea,0xb0db1fbfb11ec6b1,0xb0e1fbfb1fb1fb0d,0x9f4c1ea3baa1a3b3,0xd4c6d4cfc6d4c6d2,0xfaa6d4c6d4c3e3b6,0xa6a1df3a1df8ea77,0x61df1d3e3b1efb1e,0xb1efb1ea991df1de,0x1c6b1c1160ffb1e3,0xb919fb1fbfb1ec6b,0x1fbfb4949150404f,0x1b10c0c1b3baa3b1,0x2e1b1a1df11b6b3e,0x3e14c1b11b7a1df1,0x11fd8a1df11fd11c,0x114c14c1b1b9a1df,0x1b14c4c11aa1df4c,0x1c6b0c1c0c6b1c1e,0x1c0c1c3e1b0c1c0c,0x124cce1b1c1b1b0c,0x7c117c14c14c2e12,0x2e41b2e414c12e4c,0xe40e90e4ba1df442,0x7a1df6e1bd4f1ba2,0xfb1ea3e412125e1b,0xada1df2eaca1df11,0xc1b0c1e182ffb1e,0xfb911944fbfb441b,0xe151e1fbfbea1df1,0xb1e191919fbfb440,0x4fb940c41b43baa3,0xb4a4fb414241490e,0x8a1df71f17f7c7c3,0x5fbfb44fbfb4471f,0xa1df54994499dfb5,0xe1ca1df2a1df71f9,0x4491c6b6b1c9dfb1,0x4fb0e9fb41120029,0x8c8c71f39f3baa3b,0x1fca1fb1fb111efb,0x1aa1df14c6d114c1,0xdf12eafb1afc16d1,0xfb11fb6e1a3bada1,0x9f4cafcaeafb11fb,0xc6d4c6d4cfc6d114,0xea70faa1e3b6d114,0x1fb1e3b2e1fb1fbb,0xc1e1b3ea1e3bfb1,0xc0e1b1e0c22e0c1b,0xa1df1b1b21b1b1e0,0x4c2e1b7a1df2e1b4,0x11fd14c14c2e1212,0xc10b1df2e4cfa1df,0xc10c1e182ffb14c4,0xefb1ec1b11b0c1b0,0x11fbfbea1df1fb10,0xe1fbfb1fb0e1fb14,0xb1b0c3baa1a3b3b2,0x441b1dffb99fb0c1,0xbaa3bfbfb1124129,0xa1df71f8cf71ffb3,0xffbfb0a1dffb71ff,0xbfbca1df0efb5a1d,0x1ea9dfb1fb1fb11f,0x4cfc6d119cf4cafc,0xb1df4c1e3b6d4c6d,0xfbaa70faafc6d110,0xb1fbda1dfaa3b5ea,0x1fb1e3b1e11e3b1f,0x1c82f521df0eafb1,0xb919fbfb446b1c6b,0x4020244ba1df4fbf,0x4fb4994fbfb4fb1e,0x9ffb454143baa3b9,0xb9441b0c1b0c82f5,0xfbfb444b24b2fb9f,0xe4ba1dffb43baa3b,0x1b0c82f69ffb4fb0,0xfb9fb9fbfb441b0c,0xaa3bfbfb444b24b2,0xb13b6b1c6b1c113b,0x1150a0a1149493b3,0x414003b3b11e3bfb,0xc1c6b0e06b01e3b0,0xe3b0c1c0c1c0c1c0,0xb1159e0be3b03b01,0xb6b1c6b1c005e3b4,0x53e03b93b93b3b03,0x7c3b440e3b004b11,0x57cad560fad5579f,0xcad7c1e4ad7cad7c,0x2e4db44db41e5ad7,0xfb44fb5fb55fb5fb,0xe4fb44fb5fb50e4,0x1cfb0e1912e43efb,0x49db00db111c6b6b,0xbaa3b91fb199fb94,0xdffb82f89f82ffb3,0xfb1ea1df10efb890,0xfb9d0efb60f27f4e,0xfb449dfb555efb5d,0xaa55fbfbd2f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w100,w8,w98,w1,w28,w50,w87],[w8,w98,w181,w3,w28,w87],[w8,w247,w98,w3,w28,w87],[w8,w98,w1,w158,w3,w28,w87],[w249,w98,w1,w3,w28,w87],[w8,w98,w3,w255,w28,w87],[w250,w8,w98,w3,w28,w87],[w8,w98,w1,w3,w28,w220,w87],[w176,w98,w1,w3,w28,w87],[w113,w8,w1,w3,w209,w28,w87],[w113,w8,w1,w3,w28,w210,w87],[w113,w8,w101,w1,w3,w28,w50,w87],[w113,w8,w101,w1,w99,w3,w28],[w113,w260,w1,w3,w28,w87],[w113,w8,w1,w3,w152,w28,w87],[w113,w8,w1,w3,w28,w140,w87],[w113,w8,w1,w99,w28,w50,w87],[w113,w100,w8,w1,w28,w50,w87],[w113,w8,w1,w3,w28,w159,w50,w87],[w113,w8,w1,w3,w28,w159,w87],[w113,w217,w8,w1,w3,w28,w87],[w113,w8,w1,w3,w28,w160,w87],[w113,w51,w100,w8,w1,w28,w87],[w113,w249,w1,w3,w28,w87],[w113,w8,w1,w3,w28,w220,w87],[w113,w8,w1,w3,w28,w221,w87],[w113,w202,w176,w1,w3,w28,w87],[w113,w176,w1,w3,w28,w87],[w113,w8,w1,w3,w261,w28,w87],[w262,w1,w3,w28,w50,w75,w87],[w263,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w264,w75,w87],[w161,w8,w1,w3,w28,w75,w87],[w265,w8,w1,w3,w28,w50,w75,w87],[w265,w8,w1,w3,w28,w75,w87],[w8,w101,w1,w99,w28,w50,w75],[w8,w1,w266,w3,w28,w75,w87],[w260,w1,w3,w28,w140,w75,w87],[w260,w1,w3,w28,w267,w87],[w260,w211,w1,w3,w28,w87],[w260,w1,w3,w28,w50,w75,w87],[w8,w1,w3,w28,w268,w75,w87],[w8,w1,w3,w28,w140,w267,w87],[w8,w211,w1,w3,w28,w140,w87],[w269,w8,w1,w3,w28,w75,w87],[w8,w270,w211,w1,w3,w28,w87],[w8,w211,w1,w3,w28,w50,w87],[w68,w8,w211,w1,w3,w28,w87],[w8,w271,w1,w3,w28,w75,w87],[w272,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w273,w28,w75],[w8,w232,w3,w28,w119,w75,w87],[w8,w232,w1,w99,w28,w50,w75,w87],[w100,w8,w232,w1,w28,w50,w75,w87],[w8,w232,w1,w3,w28,w159,w75,w87],[w100,w8,w232,w1,w3,w28,w75,w87],[w274,w1,w3,w28,w50,w75,w87],[w8,w1,w99,w28,w50,w119,w75,w87],[w8,w1,w3,w28,w159,w119,w75,w87],[w8,w1,w3,w28,w50,w275,w87],[w8,w1,w3,w28,w50,w234,w75],[w276,w127,w8,w3,w28,w75,w87],[w276,w8,w1,w99,w28,w50,w75,w87],[w276,w8,w1,w3,w28,w159,w75,w87],[w277,w1,w3,w28,w50,w75,w87],[w8,w1,w278,w3,w28,w50,w87],[w127,w279,w8,w1,w3,w28,w75,w87],[w127,w8,w1,w99,w28,w50,w75,w87],[w100,w127,w8,w1,w28,w50,w75,w87],[w127,w8,w1,w3,w28,w216,w75,w87],[w127,w8,w1,w3,w28,w159,w75,w87],[w109,w127,w8,w1,w3,w28,w75,w87],[w127,w8,w1,w99,w28,w75,w87],[w100,w127,w8,w1,w3,w28,w75,w87],[w100,w127,w8,w1,w28,w75,w87],[w127,w8,w1,w3,w28,w110,w75,w87],[w8,w233,w1,w3,w28,w50,w75,w87],[w8,w1,w3,w149,w50,w75,w87],[w8,w1,w99,w28,w50,w110,w75],[w100,w8,w1,w28,w159,w50,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 1855 [0xffbfb44aa44fbfb4,0xb1efb8c8c990df99,0xb5cfba9da0efb9b9,0x114b5fb5c53e05cf,0xb50fb05c9b9bfb4b,0xfbfb4b1fb14b5fbf,0xb54b1159e0fb9b9b,0x1219b14bfbfb59bf,0xb13e211252252e21,0x512122e15151db2d,0x5fb1153e21212522,0xf7c7c1fb1fbfb5fb,0x46b1c6b1c71fc21d,0xfbfb0e4fb4fbfb1e,0xe9fb49fb190db0db,0x1e3bfb43baa3b440,0xc0c1c20c1c0c0c1c,0xc3e3b0c1c0c1c0c1,0x1e3b52521e5be3b1,0x5fc5c59e3b7c5fb5,0x3b05e3b4b114b3e0,0xe3b4b1151e07e3b0,0x3b5225221e3b7e01,0x2552553bdb3bdb3b,0xb1e252255e3b5252,0x15e3bfb5fb502fe3,0x3b3b13b6b1c6b1c1,0x4a4a1501013b93b9,0xc0c1c2e3b442e3b,0xc1c0c1c0c1c20c1c,0x2be3b1c3e3b0c1c0,0xb7c117c1e3b2e121,0xc9b9b8cdb9bdb7e3,0xb0a0a9b9b6b1c6b1,0x9b41143b53b53b3,0xb1db1ac3b3b0a5a0,0xa116b1c6b1c11ecd,0x13b3b8c1159b10a0,0xb13b04140013b13b,0xeaaca3b2b1df9b3,0x3b55fc3bacac3bac,0x3b53b03b03b0aa3b,0x4b3baa5503b3b03b,0x1c03b01e1c52b1df,0xe06b03b1c1c3b5e,0xe03b1c1c3b5e1c6b,0x13b3b59b3b4b1159,0xadbadb58c03b3b9b,0xb3b5e06b1c6b1c00,0xb103b3baa3b41143,0xb1c6b1c00adbadb4,0x4b115050df4e06,0xe80ffbfb3b440e3b,0xdfa30df0e5da9f1,0x44d90df2b1df55a3,0x558c8c450df450df,0x48c8c48c8cfb8caa,0x90dfacf5d8c44aa4,0xda8ca8c8cfb9b9be,0xdbacdb0e3b1a8c45,0xb3bfc131df3bac3b,0x3b0203bfc3b6b1c6,0x4143b8c4a4ad90df,0x1df3bacdb0e3b13b,0xe6b2e3bdb3bdb3b,0xb8c3b1003b1c1c3b,0xacdb3b3b113b3b13,0xb3bfcb9f3bac3bdb,0x3b0203b3bfc6b1c6,0xb13b41453ba4a49d,0x8c9b9b2efbe5f0e3,0xe1c5d37f5544aa8c,0xb1c1c3b5e1c0e3b1,0x1c1c3b5e1c22e1c3,0x3b4c53b52521e53b,0xc3b3b54c3b7c57c5,0x11ecdb1db0e3b4c4,0x4a1501016b1c6b1c,0xb1db0e3b442e3b4a,0x1016b1c6b1c11ecd,0x3b442e3ba4a48c10,0x3b6bfc1e3b1cac3b,0xb13bfb3bfb3b13b1,0x1e1c3b13b3b113b3,0x3b1c1c3b5e1c0e3b,0xb1c1c3b5e1c22e1c,0x7c3b4c13b2e12123,0xc13b3b4c4c3b7c11,0xcdb8cdb8c8c0e3b4,0xc6b1c1a0df450df8,0x3b113b3b08c026b1,0x1beb884aa44aa43b,0xb10b0b1101011beb,0x96b6b910b3c3c0e0,0xeb6c6ceb3b2c2c3b,0xbdb969962b2b6006,0x4b4b0d4b3abab39d,0xab6ceb6ceb115b2b,0x5b2b7b2b2b110ab0,0x2bab332b9dbdb92b,0xb662beb6c6ceb3ab,0x39dbdb963362b2bb,0x7b2b0d631df3abab,0xb6c6ceb35b2b8cfb,0x967767667ab00abe,0xb1e9b3abab39dbdb,0xbb7b7b7dd9f3c0e7,0x7b7bfb0e7b2b7bbb,0xc7bbc7b2b1dffb55,0xceb6ceb9b9bbbbb3,0x2b2b79b9b6ab6ab6,0xabab39dbdb963367,0xb8bebcbcb009b7b3,0xb33008b08b0e08be,0x38b8b31e3b1e31e7,0x1e39ecb6b0e06b0,0x1e31e3b1e7b1e3be,0xcb3e01ecb5e31e3b,0x1e35e3b3e01e35e,0xeb885e31e7b1e35e,0xe7b110101cbebcb,0x1c1c3b1e7b0b7b0b,0xeb6ceb1138b8b33b,0xb2b2b11ab2bab16c,0xab39dbdb92b5b2b7,0x5e06bcb6bcb003ab,0xba333b3b331e7b33,0xbcb1bcb001e3adbd,0x3e03b93b93b3b001,0x6eb6c6ceb5e31e7b,0xdbdb963362b2b600,0xb4b4b0d4b3abab39,0x3b9001bcb1bcb5b2,0xb003e31e7b1e093b,0xc1b0c113303003b3,0x101ac919fb1441b0,0xaa31e7b17b10e7b0,0xc9acac90c1b1b0c3,0x4b3aa30e7b14b00b,0xb7b7b17bbcfb444b,0x2babab0e16ceb6ce,0xb39dbdb967767667,0xceb7b7b17b113aba,0x2b2b76abab6eb6c6,0xabab39dbdb963367,0xcbbb3e04b7b1e4b3,0xe31e05ecb1e3bbcb,0xb7bbb7bbb1e37e03,0x2b1e3b5e33bbb3bb,0x5b2b2b4b1df2b12b,0xbbb39b280df52e2b,0x72bbb3bb6213bb3a,0x102b010beb2beb88,0xb5b2b3c1e2b5b2b1,0xb2c2c3c2b1c2b0c2,0xffb3d5b1df583c2,0x80df2b5cb3cbb7b8,0x2b1b0c11bb3ac3b0,0xe2b5b2b4402b011b,0xb9ec2b92b5b2bfb1,0x1cb2b2b9c112baa3,0x7b1e2b5b2b1102b0,0x2b3b37b2b32b5b2b,0xe2b4b1df12b2bac,0xb16f556b1df1e15b,0xe0beb0beb882b39,0xc0e0b10b0b110101,0x3c0c1c1c0c10b3c3,0x41b0c1b0c0e12c2c,0xe15fb919fb101014,0x3baa3b11fbfb14b0,0xc00c1ceb8eb6c8eb,0x9b57bbbfb80f3c89,0x1b7b1df2bfb8c3c8,0x3ccbec0949db490c,0xdf03bb3bac3abbb3,0xb1098d67b1df58b1,0xe5773e59db1c6b4,0xe59bd40df2e5abab,0x9b9b1df9b2e52bf0,0xbaac2b72c8b03bb6,0x2b2b9b9b55bbbb52,0xdf0e9babab9b9b77,0x90dc92c6b9b9b091,0xd9b1dfab1df5c9db,0x2b118d9fb44bdb48,0xc692b8d0e4646411,0xe7b7dd3f9492b696,0x5f3c3cbb1df7b3c1,0xffbcb1df7b9b1dfd,0x7b7b2b7b3c7b4480,0xbbbb7b7bbcbcbbbb,0xb0de9f2b2b772b2b,0xbb2bbb8cfb7b1df2,0x2b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w176,w1,w3,w28,w50,w75,w87],[w189,w8,w1,w3,w28,w50,w75,w87],[w280,w1,w3,w28,w50,w75,w87],[w8,w1,w3,w28,w281,w50,w87],[w118,w1,w3,w28,w50,w75,w87],[w177,w8,w1,w3,w28,w50,w75,w87],[w282,w8,w1,w3,w28,w50,w75,w87],[w100,w8,w1,w181,w28,w75,w87],[w100,w8,w1,w67,w3,w28,w75,w87],[w100,w8,w219,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w283,w75,w87],[w8,w1,w3,w28,w284,w75,w87],[w285,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w286,w75,w87],[w118,w1,w99,w3,w28,w75],[w177,w8,w1,w99,w3,w28,w75],[w287,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w288,w75,w87],[w8,w1,w3,w289,w28,w75,w87],[w290,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w291,w28,w75,w87],[w292,w1,w3,w28,w75,w87],[w293,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w294,w28,w75,w87],[w8,w1,w3,w191,w28,w75,w87],[w8,w1,w3,w28,w295,w75,w87],[w296,w8,w1,w3,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 791 [0x5b5b1cbeb5beb10b,0xb7b5b7b0e5b7b0e1,0x35b5b1c5b3b5b5b7,0xab72b38b8b5b8b3,0xbeb10b8b1df2bb2b,0xb2b0e12b2b1cbeb2,0xb3b2b5b2b7b1e2b5,0xc2c2b2c332b2b1c2,0xb0e11b2b1b0c1132,0x2b7b1e2b5b2b12b2,0xba332bac92b92b5b,0x1beb1beb7d0b3aa2,0x7b7cfbab1df267f2,0xb1df7b7b0b7b0b0e,0xb96b6b90b0b1e7bb,0x280b38b8b3c8b337,0xb1dffb4db1df2b2b,0x89b89b771ebb9a3c,0xb9bfbfb9b3bf9b77,0x3abab9b9ba0f2b9,0xca72b2b8b2c3cbb3,0xeb1172b3cbb3bb3a,0x7675b19c9c6ceb6c,0xbec0e5b550707116,0xabab39dbdb5bdb95,0x695b16ceb6ceb113,0x5bec0e5b47471169,0x3abab39dbdb5bdb9,0xb2b76776eb6c6ceb,0x3abab39dbdb90072,0xbeb5b9c114b5b3e0,0x5b16c5b6ceb6ceb5,0xec0e5b0707116767,0xbab5bab35b9dbdb9,0xb5e2c3e3cb2e2c3a,0xb651df7b7b1e31e8,0xf1eabc1d0bfbc0e7,0x7b7b5e30e8ba9a0d,0xa0df3ea0e7bbb1df,0xe32ccb2c2cdc0ea9,0xba7b2beb1df2bdc1,0x1dcba33cbdcabdca,0x3adc0ea1d281df7b,0xdc7bcb1df336bf3a,0x2b76336eb6c6ceba,0xabab39dbdb90072b,0xeb6ceb5beb113e03,0x71163635b16c5b6c,0xb995bec0e5b2b72b,0xb5bab35b9dbdb5bd,0x6ceb6ceb0d4b3aba,0x2b2b4b4b76762b4b,0xb2bdb92b60062bfb,0xeb4b4b3abab39dbd,0xb5b6007667eb6c6c,0xe03abab39dbdb962,0xceb6ceb0d4b7b2b3,0xe2b4b4b76762b7b6,0x960062b7b2b7b7b0,0xabab2bab32b9dbdb,0x2121e2c9ecb0eeb3,0xc21c1c20c0b110b1,0xc1c0c0b110b1e2c0,0xc0c1c1c0c1e2c0c1,0x7337eb6c6ceb5e2,0xab39dbdb962b5b60,0x6ceb2beb113e03ab,0x73732b7b6c2b6ceb,0xb62b7b2b7b2b2b11,0xdbdb2bdb992b65b2,0xd23abab2bab32b9,0x6ceb6ceb2beb7b2b,0xb8c279792b7b6c2b,0xf7b2b7b2b2b7b2b2,0x2b65b2b62b2beb1d,0xbab32b9dbdb2bdb9,0xb5beb1128c3abab2,0x19c9c6c5b6ceb6ce,0x5b2b72b71169695b,0xbdb5bdb90e5bec0e,0xeb3abab5bab35b9d,0x62b2b2002beb6c6c,0xc3abab39dbdb9699,0x5b2b8cfb7b2b0dd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 587 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w1,w3,w130,w28,w75,w87],[w194,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w28,w195,w75,w87],[w197,w4,w1,w3,w28,w75,w87],[w297,w4,w1,w3,w28,w75,w87],[w4,w24,w1,w3,w28,w75,w87],[w4,w1,w3,w12,w28,w75,w87],[w13,w4,w1,w3,w28,w75,w87],[w17,w4,w1,w3,w28,w75,w87],[w4,w30,w1,w3,w28,w75,w87],[w4,w1,w3,w28,w31,w75,w87],[w4,w3,w28,w31,w75,w87],[w32,w4,w1,w3,w28,w75,w87],[w32,w4,w3,w28,w75,w87],[w33,w4,w1,w3,w28,w75,w87],[w4,w98,w1,w3,w28,w75,w87],[w4,w98,w1,w3,w28,w87],[w113,w4,w1,w3,w28,w87],[w79,w4,w1,w3,w28,w75,w87],[w4,w101,w1,w3,w28,w75,w87],[w200,w4,w1,w3,w28,w75,w87],[w4,w1,w72,w3,w28,w75,w87],[w4,w1,w3,w28,w50,w75,w87],[w51,w4,w1,w3,w28,w75,w87],[w68,w4,w1,w3,w28,w75,w87],[w4,w1,w204,w3,w28,w75,w87],[w109,w4,w1,w3,w28,w75,w87],[w4,w1,w99,w3,w28,w75,w87],[w100,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w298,w28,w75,w87],[w299,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w201,w28,w75,w87],[w202,w4,w1,w3,w28,w75,w87],[w4,w1,w3,w28,w110,w75,w87],[w8,w1,w3,w28,w198,w75,w87],[w137,w8,w1,w3,w28,w75,w87],[w8,w24,w1,w12,w28,w75,w87],[w8,w24,w1,w3,w28,w31,w75,w87],[w33,w8,w24,w1,w3,w28,w75,w87],[w8,w24,w98,w1,w3,w28,w87],[w113,w8,w24,w1,w3,w28,w87],[w27,w1,w3,w12,w28,w75,w87],[w27,w1,w3,w28,w75,w87],[w13,w8,w1,w3,w12,w28,w75,w87],[w13,w8,w1,w12,w28,w75,w87],[w8,w30,w1,w3,w12,w28,w75,w87],[w32,w8,w1,w3,w12,w28,w75,w87],[w8,w98,w1,w3,w12,w28,w75,w87],[w8,w98,w1,w3,w12,w28,w87],[w113,w8,w1,w3,w12,w28,w87],[w8,w101,w1,w3,w12,w28,w75,w87],[w8,w1,w3,w12,w28,w50,w75,w87],[w68,w8,w1,w3,w12,w28,w75,w87],[w109,w8,w1,w3,w12,w28,w75,w87],[w8,w1,w99,w12,w28,w75,w87],[w100,w8,w1,w3,w12,w28,w75,w87],[w100,w8,w1,w12,w28,w75,w87],[w8,w1,w3,w41,w12,w28,w75,w87],[w8,w1,w3,w28,w119,w75,w87],[w42,w8,w1,w3,w12,w28,w75,w87],[w42,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w167,w12,w28,w75,w87],[w8,w1,w3,w167,w12,w28,w87],[w8,w1,w3,w167,w28,w87],[w168,w8,w1,w3,w12,w28,w87],[w8,w1,w3,w138,w12,w28,w75,w87],[w8,w1,w3,w138,w12,w28,w75],[w8,w1,w3,w138,w28,w75,w87],[w8,w1,w3,w138,w28,w75],[w235,w8,w1,w3,w12,w28,w75],[w300,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w12,w298,w28,w75,w87],[w299,w8,w1,w3,w12,w28,w75,w87],[w8,w1,w3,w12,w201,w28,w75,w87],[w202,w8,w1,w3,w12,w28,w75,w87],[w8,w1,w3,w12,w28,w110,w75,w87],[w13,w8,w1,w3,w28,w139,w75,w87],[w8,w1,w3,w28,w139,w75,w87],[w276,w8,w1,w3,w28,w75,w87],[w13,w8,w1,w3,w65,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 587) (nx := stop_x_7) (decHints stop_P 6211 [0xb8ebeb83eeb8ebeb,0x8225c280eeb2c7ee,0x5c0b086c805c6c5c,0x1cc2f0c0bd1f231f,0x80eeb1e2c0ce1f1c,0xc0c81c0c80b8e2f,0x5c0b0b2c2c82c2c8,0xf0c0b0b15f05fe0f,0x35f1c6b1c25f1bf2,0xf2c46f2c1b0c6b6b,0x2c8b8b2c2c8b2c45,0xeb5e2c0c1c1c0c2c,0xeeb6c808086c8eb8,0xb0e80b0e856f0e80,0x88b88b0e81b86b86,0xceeb80eeb8ebeb2c,0xb03f255f50b821e8,0xc0c14f1c1c13f0c0,0xc0c2c2e80c6e81e2,0xbbdebeb5e2c0c1c1,0x25eeb0bebeb0b7ee,0xb0b24f0b22e0b121,0xb6c0bbd0b00b6c0,0x7c1c1c66f0c00b6c,0xe0f0b82e0b1e2c0c,0xc0c1c1c0c0b0b80b,0xc0c1e1c0c0eeb1e2,0xc6b1c6b1c1b0c1e2,0xe2c8b2c8b0e2c1b0,0xb0b6c0beb0beb3,0x80b6c6c0b0b00bbd,0xc0eeb80e0b65f0b,0xc6b1c6b6b0b1c1b,0xb2c8b0e2c23f1b0b,0xb4eebccebeb2c2c8,0xeeb2cebeb7c5eeb0,0x1f0b22e0b4b24b20,0xc7c1c1c34f0c0b5,0xc1c1c0c1e0b1e2c,0x5e2c0c1e1c0c1e2c,0x6c2e6b6c6beb6beb,0xe1b80e1b1c1b81b,0xe2c0eeb1c0e1b1c,0x6bebeb2c2c8b2c8b,0x4eeb6b0eeb7c6eeb,0xb227c5c0b5c25c2,0x7c0b1e2c1e6b1b6b,0x1e6b1e2c1e6b0b7c,0xb86c8eb81e6b1e2c,0x889e20e822e86c8e,0x80b0e8f1f0e80e02,0x88b0e81b86b86b0e,0xf02000e80002f88b,0x8020202202202212,0x27d41f41f7d1e29e,0x4b8080825c80801e,0xc9b9b25c25c24b11,0x44f0e033f8e08005,0x18022e022f3e054f,0xf89b43f8282d84b8,0xe075f0e00b063f53,0x6b6b006b085f1b1,0xb8b008b076f73f1e,0x219b14b14b14b008,0x86c86c5eb22d9b9b,0x232f50b20e00e8eb,0x1b56b26b51b20b52,0x21e883f58b28b522,0x2f0281e088ae280e,0xe2022093f0e20224,0x852f861f808f0200,0x1e262f8340df8282,0xb3f340df340dfa3f,0x82e001f01f001e2,0xb6b1e00b0e0f0f0e,0x8b0e095f1b006b06,0x14b1e808086f08b0,0x5c9b9b25c25c24b1,0xae88e064f1e083e0,0x219b14b14b14b72f,0xb6c0beb0b2d9b9b,0xfe0bcc0b0b6c0beb,0xb74f0b80b5bf202,0xb6b0b1b0b0e080e,0x8b0b8b0e0b1b0b6b,0xe0b0e02023c0b,0xe21e0b0202022022,0xbd01e25e0b1e3c1,0x40df01e0b50b5c0b,0xb5c0b5c0b740df07,0x2f0e012f05c0b9b0,0xe081fc3f000b1e04,0x94f7c1e084f91f4,0x110b003c0e07bf0e,0x57c57e0df2e0800b,0x2d10b0208bf59b52,0xf1b0010b10b12d0b,0x1e06b6b006b09e0d,0xb008b0be0dfae0df,0x1f0b7c9b9b2008b8,0xdf9bf1e0b55f0b3,0xb7c0b7c0bde0df74,0xb28fabf0b3c0b3c0,0x7c7ca6f96f00bbf0,0xc3f38f3c3cc6fb6f,0xf0ba1f7c0b81f5bf,0xf48f3c0b3c0b7ca1,0xbf68f058f7c07f0d,0xc3c7c78f0d6f3c0c,0xeb0b6c16c4beb0b7,0xb21df0df4b810e0b,0xb6b16b4b1b10e084,0x8f4b8b18b4b211b4,0xb20b0b20b20b0e28,0x20b20b20b20b20b0,0xb0b64f02233f00e,0xf0e20b0081fc3f00,0x3c00e20dbf1e2098,0xf1e20b110bebf022,0xb10b10bb8f3c3ca8,0x6c26c20b1e210b10,0x81fc3fd8f2c8f20b,0xd1f0be8f23c2e2bd,0xb0b24f0b0b03f0b,0xc0b3c0b20b20b51f,0x7c7c20bb5fa5f0b3,0xb7c0bf6f3c3ce6f2,0x7c27c23c0b3c0b20,0xbf0e0bd0e0bd0b00,0x6b6b1e00b0080e0f,0xb0e0c01df1b006b0,0xde0b00b03c08b08,0x257c51e0b7e00b7e,0x4e0b7c0b0b3c59b5,0xb6c6beb6b7c9b9b2,0xc0c1c0e6b6c6beb6,0xb1b6b0c1c0c1c0c1,0xe6b0c1c0c1c1b2e6,0x1b80e1bf8f1b81b0,0xcf0b1e1b0cf09f1e,0x8b1b8b0e1b6b06b1,0x1f0202244f024c1b,0xc04c04c05e6b0229,0x2e6b1b6b7c4d07f7,0x1b2e6b1b6b1e4c1b,0x6b1b0e6b1b6b1e4c,0xcc2f0c2e6b0c1b6b,0xc34f0c66f0c13f0,0x11df1b0e6b4c0c4c,0x3cf2cf1b311df1b2,0x1b4c1b711df4cf1b,0x4f02093f254f024c,0xcf19f04c02098f28,0x9f4c4cc4fb4f6cf5,0xf3e6b17f4c4cd4f2,0x14f1ce1f1cce6bb2,0xdc1cdc1c7c1c7c1c,0x20dbf294f020202,0xc7cf7c49f39f7c02,0xb9cfdcdc7c8cfdcd,0xd0e080e02d0e04e6,0xe0b2f6b06b0b0e02,0xc1c0e6b4c08b08b0,0xe6b0c1c0c1c0c1c0,0x2e021e00c1c0c1c1,0xb1151e02e6b06b02,0xb1e6b4c59b51e6b4,0xc8beb8b1e6b19b14,0xe2c0e8b6c8beb8b6,0x9b8cb0e8b2c2e8b9,0xb0bcb89b2cb521df,0xb1bcb0b9b2cb59f9,0x8b08b1b9b6bcb6b9,0x227bf0202222f02,0x9f3c03e8b022024c,0x79f8b4c224c3c7d6,0xb89f8b4c224c1e8b,0xe080e027f0e0ce8,0x6b6b1e00b0e099f,0x8b08bc21df1b006b,0x8f1e01e8b9e2c1e,0x2e8b08b4e0ebf2e0,0xb1e8b4c5dc54b115,0xb8eb1e85e8b14b14,0x800e89e0b3e8eb80,0x808e21df828d21df,0x7c7c519f7c3e0b1e,0xb1e80b2e853c53c5,0xe8a9f1b886b86b6,0xb9e80b883c88b88b,0x80be2f1e81e7c5e0,0xcfeb0be0f1eb2e0b,0xb7c0b7c0b131dfa,0xf10b861f183c0b3c,0x12101210ba5f1ab,0x69f139f7c15cf07f,0xc82e0b880b8813c1,0xf47f83c37f8b9f87,0xb10b10b10b0e8c9,0x16b7c6b11b631df1,0xb3c8b1831dfd9f1b,0xb87c3c7ce9fd3f18,0xe8eb0e8b31df8e,0x86b0e8b1f2e82808,0xcf88b88b0e81b86b,0xb7c0b7c2e0b4e8b,0x128f10b1e83c0b3c,0x49f7c16cf4d0bb5f,0xf6e80b3e813c17d1,0x7d10b10b10b10bcc,0xeb2e0beb0b7c3c7c,0xb0b00be31df01e0b,0xe8b1f0b0bf31df20,0xb0b6b0b6b0b1b0b0,0x83c0b8b0b8b0e0b1,0x2f4b89e0b80b0b1e,0xc7c4bb4f7c3e0b85,0xb0b884b3c4b3c4b7,0xc83c87c87c80b880,0xeb80e6b1e7c5e0b3,0x1c0e80c1e8eb80c8,0x1c1e6b1b6b0c1c0c,0xe8082800e80c1c0c,0xe6b1b6b522a6f521,0xcf0e80e6b54c54c1,0x8b0e86b86b0b0e8d,0x2e83e6b1e84c88b8,0xeb1b1e6b1e4c1e6b,0xb00e1beb0e1b0c1b,0xf9f0e1b0e6b21b01,0xb0e1b6b86b0b0e1b,0xc80e6b4c1b8b1b8,0xb0c1c0c1c0c81c0c,0x282280c1c0c1c1e6,0xc1e6b1b6b0e2b6f2,0xe6b86b7c8b9f81e4,0xe4c1b2e6b4c84c82,0x82c8eb80e8b1e6b1,0xe82c1e8eb8eb8ecf,0xe81e8b2c8b5e2c0,0x53c0e843f8808280,0x5c4f4c5e6fa8fc6f,0x84e8b79f8b57cfdc,0x86b0e80b0e80af0e,0x837f888b88b1b86b,0xb4cdcdc4c83e8b4e,0x2ceb2c1e8bc5f2e8,0x1f0cb041f2cbeb2e,0x1af41f0bcb0e8b24,0xbfc1bcb0b3cd3fcb,0x1e8b88b1b4c6bcb6,0x2c2e8b6e2c80e2c8,0x3c72f862f63f53f8,0x4c3cf6fb8f38f8bf,0x1e8b4c8cfdcdc29f,0xdc83cccf8c9f47f8,0xdcdc4c2e8b88b4c8,0x1c0c1c0e6b5e8b4c,0x1beb1b0c1beb1b0c,0x1c1e6b0c1c0c1c1b,0xe1b4b24b20c1c0c,0x741df1b21bfcf1b0,0xc1e6b1b6b3e0b01b,0x41df1b81b4b4c4b4,0x1e6b1e0b1b1b81b8,0xe1b6b1b1e6b1e4c,0x1b3e6b4c1b8b1b8b,0xc1beb1b1e6b1e0b,0x1b01b00e1beb0e1b,0xe6b80e1b7c1b81b2,0xb8b1b8b0e1b6b1b1,0xc0c1c0c1c0e6b4c1,0xc1e6b1b6b0c1c0c1,0x7c10b12120c1c0c1,0xc14c1e6b1b6b0b21,0x4c1b2e6b0b110b14,0x10b10b2e6b1b6b1e,0x2e2c0e8b1e6b1b6b,0x1e8b7e2ceb0e2ceb,0xb0bcb4ba3f4b7d,0xcb3af0b20b2af0b,0xb7cdc4bd4f4c3e0b,0xf0b8cb1e8b89f8b4,0xcdc4c2e0bcb80b4a,0xb6b0b1bcb4e8b4cd,0xe0b8b0b8b1b0b6bc,0xc1e8b7c8b0b3e8b1,0x2cc41df2c3c2ceb2,0x210cb012cbebeb1e,0xb83cd3fcb3c3c8cb,0xc6bcb6bfc1bcb0e8,0xb9e2c1e8b0b8b1b4,0x13c10b1b3f17d1e8,0x19cfdc117f4c0b3c,0xdcdc4c0b110b1e8b,0xb8b10b10b1e8b4c,0x2ceb6e2c0e6b6e8b,0xb2ceb2cd41df1b2c,0xe8b1e6b2c6b2c2ce,0xe1b0e278f3e22c2,0xb1e6b1b6b01b21b0,0xb81b7c7de9f7c1e8,0x8b1e6b1b1b81bdc1,0xb1bdc0e1b1e8bc5f,0xb7c8b1b2e6b1b1b0,0xb6b8b5e6b8b6b1e8,0xeb2e81e71e8f1f86,0x11e75e86c8eb86c8,0x125b65b21125b5b2,0x1f41dfec1e41df26,0x60e766e77bbbbb7b,0xb5b2dec2d5bec8e7,0xecdb5b9ec5bbb5b7,0xabbbab5b37b95bdb,0xc3eb37bbbbb7b35b,0x3ab3ab0e3eb36c36,0xb36377ab7ab0e7bb,0x793db3db39360e3b,0x35e81e71e802f80e,0xc0e7051df770e383,0x251df1e3bbc2d5fb,0x31e3bbe73bb1e33b,0x770779e89e01e75e,0xe7051dfae7351df0,0xbb7b14b14b0cfe00,0xcc0b7bbbbb7b7bbb,0x2020012f02cc0b,0xf0565b5b60e05808,0x500d5f59b524456a,0x20220257073e0200,0xb007b7b002d8d002,0xdf502200880e0bbb,0xd8d0020705700551,0xbcc0b7b0bb022002,0x44561160e0500cc0,0x21e0500bc59b52,0xe26b50c26b20c522,0xb2955e2522522003,0xf2450e022592db5d,0x2a5a23b54225e41d,0xb008e250e250e23b,0xfb5020202020025f,0x8d28d2efb5fb5fb5,0xe295db8d28ddb52,0x8d28d28d258d28d5,0x6b51c26b21c528d2,0x2255e25225220022,0x54225f41df2450e0,0x55d00251df2a5a22,0xd55d502020202002,0xfb9d9dfbfb5fb55,0x14b6c08082b2b83e,0xd9b9b20d8c0d20d1,0xb82b80204fe08000,0x82b651df82b82b82,0x1df0e00b0751df2b,0xf1c1e07af0c1e085,0x1e0c51df9af1e08a,0xb14b14b14b002c2c,0xeeb6ceb8c9b9b219,0x200b0208deeb6c0,0x2c0e51df1c067f0c,0x1c80b8f51df802c0,0xc1c1c0c2c82c80c8,0x2b12b0e71e85e2c0,0x7b2bbb2b52b52b5,0x6e78080020878870,0xb72b72b72b72b700,0xc00061df030f2b72,0x87f7b002d8c0028,0xc3e75882b026fbb0,0x22b52b52b52b12b6,0x28184b9e097f52b5,0xcfe00e789b8288c8,0x9b219b14b14b14b0,0xb00b008184b8c9b,0x172b2b701cc0cc00,0xbb7b14b14b00aaf0,0xa7f20013e0207bbb,0x206106f5fbaf0200,0x761dfbc0044002,0xb2b7014b88103c3c,0xb4b14b100caf0172,0xb0033f027bbbbb7,0x11e020ed0cc0020,0x6a61df961df0223e,0x1df00440022065b0,0x2820b0f3c00c7fb6,0x6b0c01c0044f028,0xb708c5c25c26b06b,0xf124be50df0272b2,0xb00e61df4b21d61d,0x1e021e0207bbbbb7,0xb25fb50220040f8c,0xb09900f61df04fbf,0x3b3b0990dbdb0dbd,0x9b9b214b14b0aa00,0xf0c30df05c25c2fb,0x7f00c0525c52e054,0x114b6b06b0e06b06,0xb5040f05c9b9b24b,0x14bdaf0071df052f,0x9b9b2eaf4b1271df,0xd5e0a7f5e0fb00fb,0x471df54b11502009,0x1df0e040faffb59b,0xa1e0771df3b1e067,0x25c5c8c19b14b00a,0x40f058c8c5040f0,0xb9b8c4b114b871df,0x1c058c5c53e040f9,0xb06b0e06b0e51df0,0x5c9b9b24b114b6,0x1df54b11502de05d,0xe040a71df8c59b97,0xdfc71df1e0b71df0,0xb14b0011fa1e0d71,0xc0022f0289b87b19,0xb0bb8b08b08b2c02,0xbb0bb722b7b2b777,0x9b7b9b7b9b7b17b,0xb7b07b0bb5e0bb0e,0x1df0bc7b7be71df7,0x33002dac00aa00f7,0xb8819b7b3abab0ab,0xe72b776e8f51df2,0x102b02b0081df2b1,0xb2b72b72b0e72b71,0x62b60bf5b2b2b662,0xc2b66022b2b02b06,0xb2b2b442b4281df8,0xb00fbb2b2b381df7,0xb2b7b2b8c2b8c772,0xb2b0e02b2b1e82bb,0x2b62b672b481df4,0xb77560df2b2b6060,0xb7b2bbb2b8c2b8c2,0xe72b772e80b2b884,0x2b0e72b72b74b4b0,0x1df4b2b2b662b2b7,0x42b4681df8c2b658,0x2b2b781df7b2b2b4,0xe02b2b1e82b3cbb,0xb92b972b881df22b,0x12bdb2bdb909db0d,0x827b2bbb2b774b2b,0x76b86b86b0c2b878,0x72b72b78c20e72b7,0x4981df2b42b0e72b,0xb2b9dbdb2bdb992b,0x3f828c2baa2ba3b3,0xfe8651df83e71e84,0x1df5baf1e721e700,0xdf57f5471dffb596,0xfbbbbe71df7b5971,0x8f7e7a81df777b20,0x1dfd81df16f51bf1,0x91df57f52bffb5e8,0x20fbbabbb3bf7b50,0xfb57f57ffb7babab,0xb291df7b7bbbbb7b,0x2b2b1e87b20fbbb,0xb32b372bbbbb2b0e,0xb2bab2bab303ab0a,0xf77bb2bbb2bbb2bb,0xb88b2c2b87887853,0x78cfb2e72b778b88,0xe72b72b72b72b72b,0x2b391df2bbc772b0,0x2bac1fac2b2baa2b,0xb882b3abab2bab33,0xb2bbbb2bbbbb22bb,0xb20fab2b2bab2b22,0xb2bbb2bbb2bbb2ba,0x89b863f140df0e7b,0x8f82b8751df0d18f,0x8fb8140df8140df1,0xbf5f0e78bb87b88c,0xc9bfaffb9ba61df9,0x7bbbbb7b9ba71df8,0xf691dfe4f2b491df,0xf8c2b4bf8c2b791d,0xb2ba91df7b2b991d,0x8c8cfb2bab20fbba,0xbbbb7b7bbbbb7bfb,0xb00b8184b007b,0x7070e092f0cc0cc,0x2b2b030f2b72b73e,0xb00e3f01491df1bf,0xe07bbbbb7b14b14,0xb91dfc60df06601,0x3c00c91dfbc00440,0x5b9c9c2b2b54e03c,0xeb06c0eb0eb09c5b,0xcec9cd60df6c06c0,0x3fe09c9b9cd60df9,0x2b5021f02b5b2b50,0xe4f2b52b16f52b5,0x5b4b5b4b5b4b0e3f,0xbdb00db099005b9b,0xab0d91df30090d,0x1ec9b9bd7f30abab,0x172b2b707704b88,0xbbbbb7b4b14b1006,0x9c00851df0e3f007,0x61df5e03d0e3f0,0x1691dfd81df2b2b,0xec000a1dff91df4e,0xa1df2a1df001a1df,0xeb5b04a1dfa0f003,0x65beb9c6c5b6c9c,0xb560df4b65b61707,0xbdb4b95b0e064b25,0xb5bab4b35b94bdb5,0x3f9c0075fe3f34ba,0x5b5b9c9c5af9c3de,0x9ce3f9cec9ce3f9c,0x10061df03d9ca0f,0x671dff61df005b0,0xf0f71df0b71dfec,0x1df4b5b0bf5b4b0a,0xf3d981dfecec3d58,0xdf391df3da0fe81d,0xb5b4b5b4b5b4b791,0xeca0fec5a1df5b4,0x1b000c00c88c820,0x70e08c00d8c0d21b,0xb508c2b72b73e070,0x14bdb08c8cfb2b52,0xdf7bbbbb7b004b1,0x40f8c2e0f91df0c6,0x14b0aa003b3b0990,0x2b53e08c9b9b214b,0xaf00c00d8c0d252b,0x20d114b1b01b2e07,0x503fe0fb000d9b9b,0xf52b12b50202b52b,0xb040f04bf2b52b2b,0xf08c9b9b24b114bd,0xb1e00a1df0e0b91d,0x14b00aa1e06a1df3,0xe93e1b0085f1b19b,0xdb99db902025e1b1,0xdffb1e90a0a02029,0x5e91ea681dffb281,0xb53e02d0d0d8c1ea,0x4b114b9040f052b2,0xb2b53e040f9b9b8c,0xb0e06b08af01c052,0x9b9b2d0d114b6b06,0x12b502dde05d000d,0x1df2b52b091df52b,0xf1e01a1df0e04099,0xdfdc1e08a1df7a1d,0x87b0019b14b009a1,0xcb0cb009af07d89b,0x70e0bb07b9b9b7b,0x27b2b72b77b75e07,0x2b7b2b3bf7b7b07b,0xb17bab0bba91df7b,0xbc009b7b9b7b9b7,0xfac003b3b002a1df,0xb33020fbb2e07a1d,0xe07b9b9b7b7b9b17,0xb9b9b7b7b2b2b7b3,0xcb2e0c51df0f3f07,0x8c0dfb0d114bf3f0,0x3bf7b03fe07b000d,0x87f0ba1df2b7b2b,0x2b7b2b7b2b7b2b7b,0x7b9b7b17bab020f0,0xf0e0c91df09b7b9b,0xe06a1df3b1e03a1d,0x4b14b008a1df77f1,0xcbbbcbcb0073fcb1,0x6c3eb36c3eb3bbcb,0xbb33cb3cb0e35ecb,0xbc73ab373ab307b0,0xdf3b03b3b0b61df0,0xb0e320f300e30c71,0xbbb7bbb33ab37b3a,0xb37b0e33bbb3bbb7,0x360e3ca1df360e37,0x1e3b0e393db3db39,0x33b2e320f320f0e3,0x3fcb0076ff3f333b,0xf3cbcb3cb7dcb7bf,0xbfccb3bcbf3fcbf3,0xdf320f03087f07bc,0x771df3b0c7f0761,0xb37b7b30d71df77f,0xb3b781df7b381df7,0xa1df3da1df33b7bf,0xb77f77f3b3b33b3e,0xbbb1e041fbb0dbb3,0x20f020fbb2b20f2,0xbb8cbb4bbb1bbf3f,0x2c0bb2b2bbb3e09d,0x4b8b08b0e08b02c0,0xbb000d8c0d9d0d11,0xbbb2bbb026f00fe0,0xf0e03c02bbb2bbb2,0xdfdc1e0aa1e04a1d,0x33eb314b14b009a1,0x33ebeb336c36c6c,0x60e3fa1df3637b33,0x39933db3dbdb3393,0xbb2b2bbb3e0f3f0e,0xbbb1e3be01e35ecb,0x1e32bbb2bbb2bbb2,0xc4b1c4b4b5e31e3b,0x8284b6b4b6b1c6b0,0x24b4b04b02e4b24b,0x664bfbfb2b72b74b,0xe600b1df4b4b04b0,0xdb4bdb994b64b4b0,0x3baa4ba3b3b4b9db,0xc17bbbbb7b114b4b,0xb2b71001288114b8,0xe141490900491972,0x11c117bbbbb7b4b0,0x121226b16b1c6b0c,0x5b5b6fbfb2fb123e,0xb3b19dbdb1db9916,0xbfb28c0e13baa1a3,0xb8b2c8b2c4b2c4b4,0xbb4bbb7b8287b8b4,0xb1df7b4b07b07b0e,0xb74b7b4b7b4b4b01,0x4b07b0660e7b2b72,0x64b4b0e602b1df7b,0xab337ba444b4aa4b,0xb8c7bbbbb3abab4b,0xb7b7bbbbb17b7b27,0x3b1df27b0e87b7bf,0xb37b372b2b71007b,0xbbbbb3c17b303007,0xc12c117b7b27b8c7,0xb1bb7b8b18b2c8b2,0xb5b67b7b17b110eb,0xab337ba4414aa165,0xc22bb1bb7b3abab1,0x7b6bed6b2c6b2c22,0xb2284b1df7b287b8,0xb220207b0ebb2bb7,0x91df7b7b2b72b727,0xb45a1dfd7f47b7b2,0xdc7b5b1df07b0997,0x9dbdb40fdb992990,0x17b3abab9dab337b,0xbbbb9d7b240f7b4b,0xc9c27bbbbb8c7b7b,0x525b2b222b110e59,0xe20e52525ec5260e,0x5507070e51158580,0x28c8c0e2b7072b2b,0x32f27bbbbb7b58c5,0xc9c29c5170df9c11,0xc5beb9c9c25b5b29,0x9cec9c26c9ceb5b6,0x5b5b2115159c29c2,0x1df26175b65b7112,0x5121217b1dfec16b,0xb1df30f5b8b1df5b,0xec521f565b05b659,0x5bab1df5270df525,0xf5b2dec2d5bec22,0xcdb5b9ec5b30f5b3,0xab5b3bb1df95bdbe,0xec2ec235bab270df,0xeb9c6c2b6c9ceb2b,0xdf25b560df22b221,0xecdb2bdbec92b170,0x12232ab2bab232b9,0x5b9c9c2b2b0d29c1,0xc29c29cec9c29c5b,0x12215b5b112b2b29,0xb5b2b30f121212ec,0xb3d2b3d2bec2b8c2,0xf5b30f5bec5bec2,0xbcccc0bec2ec25b3,0x2b5662b170df3e50,0x8281e525bc5440e2,0x72b71e507071e522,0xb22552d8c551e2b0,0x8c8c7bbbbb7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w170,w8,w1,w3,w28,w75,w87],[w13,w8,w1,w3,w199,w28,w75,w87],[w8,w1,w3,w199,w28,w75,w87],[w13,w17,w8,w1,w28,w75,w87],[w13,w8,w1,w3,w28,w31,w75,w87],[w13,w33,w8,w1,w3,w28,w75,w87],[w13,w8,w98,w1,w3,w28,w87],[w113,w13,w8,w1,w3,w28,w87],[w13,w200,w8,w1,w3,w28,w75,w87],[w13,w8,w1,w3,w28,w50,w75,w87],[w13,w68,w8,w1,w3,w28,w75,w87],[w13,w100,w8,w1,w3,w28,w75,w87],[w13,w8,w1,w3,w201,w28,w75,w87],[w202,w13,w8,w1,w3,w28,w75,w87],[w15,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w142,w75,w87],[w8,w1,w203,w3,w28,w87],[w8,w1,w143,w3,w28,w75,w87],[w17,w8,w30,w1,w3,w28,w75,w87],[w32,w17,w8,w1,w3,w28,w75,w87],[w17,w8,w98,w1,w3,w28,w87],[w113,w17,w8,w1,w3,w28,w87],[w100,w17,w8,w1,w28,w75,w87],[w8,w1,w3,w172,w28,w75,w87],[w301,w8,w1,w3,w28,w75,w87],[w8,w30,w1,w3,w31,w75,w87],[w8,w30,w98,w1,w3,w28,w87],[w200,w8,w30,w1,w3,w28,w75,w87],[w8,w30,w1,w99,w3,w28,w75,w87],[w100,w8,w30,w1,w3,w28,w75,w87],[w174,w1,w3,w28,w31,w75,w87],[w174,w1,w3,w28,w75,w87],[w32,w8,w1,w3,w28,w31,w75,w87],[w32,w8,w1,w3,w31,w75,w87],[w8,w98,w1,w3,w28,w31,w75,w87],[w8,w98,w1,w3,w28,w31,w87],[w113,w8,w1,w3,w28,w31,w87],[w8,w101,w1,w3,w28,w31,w75,w87],[w8,w1,w3,w28,w31,w50,w75,w87],[w51,w8,w1,w3,w28,w31,w75,w87],[w8,w1,w146,w3,w28,w31,w75,w87],[w84,w8,w1,w3,w28,w31,w75,w87],[w84,w8,w1,w3,w28,w75,w87],[w8,w1,w204,w3,w28,w31,w75,w87],[w109,w8,w1,w3,w28,w31,w75,w87],[w8,w1,w99,w3,w28,w31,w75,w87],[w100,w8,w1,w3,w28,w31,w75,w87],[w202,w8,w1,w3,w28,w31,w75,w87],[w8,w1,w3,w28,w104,w31,w75,w87],[w8,w1,w3,w28,w104,w31,w87],[w8,w1,w3,w28,w104,w87],[w150,w8,w1,w3,w28,w31,w87],[w8,w1,w3,w28,w105,w31,w75,w87],[w8,w1,w3,w28,w105,w31,w75],[w8,w1,w3,w28,w105,w75,w87],[w8,w1,w3,w28,w105,w75],[w205,w8,w1,w3,w28,w31,w75],[w302,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w31,w110,w75,w87],[w32,w8,w1,w3,w29,w28,w75,w87],[w8,w1,w3,w29,w28,w75,w87],[w32,w8,w1,w45,w3,w28,w75,w87],[w303,w8,w1,w3,w28,w75,w87],[w32,w8,w1,w3,w28,w206,w75,w87],[w8,w1,w3,w28,w206,w75,w87],[w32,w33,w8,w1,w3,w75,w87],[w32,w8,w98,w1,w3,w28,w87],[w113,w32,w8,w1,w3,w28,w87],[w32,w200,w8,w1,w3,w28,w75,w87],[w32,w8,w1,w3,w28,w50,w75,w87],[w32,w51,w8,w1,w3,w28,w75,w87],[w32,w8,w1,w99,w3,w28,w75,w87],[w32,w100,w8,w1,w3,w28,w75,w87],[w32,w202,w8,w1,w3,w28,w75,w87],[w256,w1,w3,w28,w75,w87],[w8,w1,w3,w93,w28,w75,w87],[w8,w1,w207,w3,w28,w87],[w8,w1,w304,w3,w28,w75,w87],[w33,w8,w98,w1,w3,w28,w87],[w33,w8,w101,w1,w3,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 587) (nx := stop_x_7) (decHints stop_P 5813 [0xbb33eb36c36c3eb3,0x60e3cb1df3637b33,0x2cb0e393db3db393,0x5ecbbb2b2bbb1ecb,0xbc7bbb2b22bbb1e3,0xbb1e33b21e3bbc22,0xe32bbb2bbb2bbb2b,0xcbcb25e31e3b37b1,0xbbbbb97f7b5bbbb5,0x2b3bacac3b525bca,0x7b87b552bb2bbb33,0xbb7b5bb27b827b28,0x2b072b757b550707,0x7b30f7bdb1df7b2b,0x3fcb27b2b2b27b8c,0xeb3bbcbcbbb1ecb8,0xb6c3eb3eb36c36c3,0x97f7bbb3cb1e35ec,0xab373ab3737bbb7b,0x3beb1df1e3b525bc,0x33ab37b3ab3321e3,0x3bbb3bbb7bbb7bbb,0xe3fb1df361e37b33,0xb0e393db3db39360,0x51df72733b5e31e3,0x52525114b0e71e83,0x5e77b7bbbbb7b7b,0xb14bbe09e83e0be7,0xbbbb7b7bbbbb7b14,0xb60e050bcccc0b7b,0x25442551df0565b5,0x2020042f0259b5,0xb70724e021e05808,0x2d8c0022022022,0x5026fbb000c1df7b,0xe050bcccc0b6af0,0x59b5bc54426116,0x20702b700220088,0x7b0bb022002d8c0,0x2001c1df2023e050,0x5920c56b26b50c0e,0x5420e022595db2db,0xa2a53b245226b1df,0x250e20093f4e23b5,0x258e250e258e252,0x21c1df02022fb1e,0xc1df52c1df50229d,0xcfb9d9dfbfb5fb53,0x8c28c98cdb525db8,0x8c28c258c28c51e2,0x8c6b51c8c28c28c2,0xf548c0e02251c56b,0x8ca528c4528c7b1d,0x8c5220022eb1df5a,0x2025d1e0255e258c,0xc58c58c58c502020,0x370df470df370df8,0x8b8b2cbb0bb4c1df,0xcaca511bc0e0bb2c,0x220088003abab3aa,0xf05c1df0702b700,0x27b022002d8c003,0x71e8bb5e0bb0008f,0x2b8b1df5b2b672b7,0x2b2b02b0662b662b,0xbbb2b8c442b662b2,0xb2772b72e861f7b2,0x1df6c1df2b02b022,0x72b72b72b1e78c2c,0xbbb2b7b2b8c2b8c7,0x2b2b21f2b2b662b2,0xf2b672b771e86602,0x42b662b2b9b1df30,0x2b1e87b2bbb2b8c4,0x72b222b07c1df02b,0x2bbb2b8c2b8c2b0e,0x3c1df772b7852f7b,0xbab2b332b772b78c,0x88b8b8330abab2ba,0xbab1df2b18f72b77,0xeab2b3a2bacabc2,0xb0bb02b2b1e8332b,0xbb2bbb2b72bbbbb2,0xb7862f77bb2bbb2b,0xc772b772b8cfb772,0xb7b4bbbbb2c8b8b2,0x27b2b8c1df7b5662,0xa44a630f30f0e67b,0x8287b7da3f3abab3,0x1df7b07bbb7b4bbb,0x7b370dffb027b29c,0xc7bbbbb2b72b726f,0xbbbbb30f7b7b27b8,0xb33c57b32b3fb7b7,0x7b0e87b7b22b7b37,0xbbb72b2b72007b22,0x8b2c7b7b27b8c7bb,0x5b5b67b1bbbb2c8b,0x7db3f3abab3a44a6,0x7b4c1dffbbb7b1bb,0xc0eeb6cebbb30fbb,0x200b1e79eeb1e76,0xbc1df1c0ac1df0c,0xc1c1c0c9e702c02c,0x1e78800f0f85e2c0,0xe86c8eb86c8eb2e8,0xb0061005b0011e75,0xdfec0cc1dffb0065,0xe766e70bb07b0dc1,0xb4b0e7ec1df6e760,0xb5bbb5b7b7b5b4b5,0xb95bdb4bdb5b94b7,0xb7b35babbbab5b37,0x1e9880095f87bbbb,0xe79db99db95e81e7,0x75e91e70a0a02021,0xeb3880086f81ea5e,0x35e81e76c3eb36c3,0xbc1e733ab303ab2e,0xdf3b03b3b0fc1df0,0x7ab0e70e303300d1,0x39360e3bb36377ab,0xe31e3bee793db3db,0xb00cccc002e3bb1,0x601620e0caf100b,0x84bbc03c02200440,0x14b0074b17010081,0x20e07bbbbb7b14b,0xf011d1df92f0e010,0x714b7014b881aa,0x7bbbbb7b4b14b1,0x5b620e020b00edcc,0xdf03c02200440060,0x2e0122e064f02fc1,0xb06b6b1e02d1df3d,0xdffb00ac1df0c006,0xcc1df0e022e0871,0x25c23b0e0a0e040e,0x4b114b525c53e05c,0x52fb50fb05c9b9b2,0xb9b9b2fb4b1fb14b,0xb54b1155e0fb3e0f,0xf019b14bfbfb59bf,0x25c5c8ddaf0e50d,0xd4b114b58d8d50fb,0xb06b6b1e0fb9b9b8,0xe022e0bc1df1c006,0xe0a0e040e0dc1df0,0x4b525c53e00d1df0,0x5d3e05c9b9b24b11,0xfb59b5d54b1155e0,0x87bb719b14b3d1df,0x18f8e79ebb7bbb1e,0x7ab7ab8e7ec1df77,0xdf9b1d1dfde872f8,0x1dffb9bfbfb9b2d1,0x5ebb1efb1ebb9b3d,0x670dfcc0bcc74f0b,0x6c2beb0bcc2b2b0b,0xb1e41e66ccceb2b,0x21122b2b22cc0bcc,0xd1df41e67122b72b,0x2f1e46e612121e44,0xd1df2b3c2b5d1df9,0xdf94db4db4945e66,0x632bab3cab2b37d1,0xc36c6c33eb31e45e,0x3ab3ab0e3ebeb336,0x6ab0e670e37b3732,0xe693db3db39366ab,0x31e41e65ecb3ccb0,0x31e43b41e61e7b1e,0x7e61e31e41e6321e,0xc0bcc0b3e01e61e3,0x6cc0bcc0b1e43e0c,0xe64668d1df03e606,0x9b51e4be00e61e04,0xc46b4e49e09d1df5,0x21e43e2003e26b40,0x424494db4db4941e,0x40e0fb0e44d1df0e,0x441e20e43b0e4a0e,0xe022a7f02e20e42,0xd1df1e40202000e4,0x1e4bd1dfd2fd2fa,0xb0f100b0b00cccc0,0x601692f0cd1df0e0,0xc8b2cbc022004400,0xbbbc1bb01008b2,0xe01003abab3aac1a,0xa4f3c8b2c8b2cbc3,0xcc0bbc0bccbccc0b,0xdfbc16763dbc3cbc,0x92fbc0e716bc6dd1,0xaca5577bcbc5d1df,0xaf020bc3abab3aac,0xfad1df5bcbc592fb,0xbc61163cbc3cbc80,0xb3c1ebc3c1ebc244,0x3bb1bb6630bcccc0,0x63cbc200bc66bb31,0x8b2cbcbc244bc611,0xc7b0fbca4f3c8b2c,0xbc77bc2b6d1df2bb,0x5f3abab3aacacabc,0xf0ebc9d1df1d1dff,0xc3c1ebc870dfbd1d,0xb9c0b2e0bd00b0b,0x6c0bd00b5b5b0b9c,0x9c0b9c0b9c0b9c0b,0xb5b5b0bee00b3e0,0xc5fd1df2e0ed1df0,0xb0200e1df59b525e,0xb5b0b5b2d0b2d5b0,0xc1e01e1df0c005b0,0xdf3e1df1e02e1df1,0xb9b2002c2c1e04e1,0xeeb6c0eeb6cebec9,0xe1df0c0200b0202d,0x2c02c06e1df1c05,0xc0b8e1df7e1df0b,0x1c1c0c1e2c0c1c1c,0xe60b5bcc5b5e2c0c,0xb9b5b1e455b4b5b0,0x5b5b600c3f00b4b5,0x6e6ed0cc00200b6,0x9e1df003d65b5b60,0x4002405b65b64646,0xc00be1dfae1df004,0xe69c5b9c5b0b0f3,0xe45b6c0e655b4b5b,0x1f0204b5b9b5b4b1,0x4423e09c29c52e08,0xe61e09c9b9c29c,0xce1df59b52445be,0x2cc0bcc0b49b429e,0x6b06b0c01c0091f0,0xde1df5045c4426b0,0x404664490f42652,0x444e040a2f9b9b20,0x42445ee1df00fb0,0xdb099042d442d0e4,0x3b3b0990dbdb0db,0x5c25c249b420aa0,0x25c52e084f0c70df,0xb05e1df00c041145,0x5c9b9b26b06b0e06,0x1df1452fe1df5040,0x9b240401f1df410f,0x41148e043e0a2f9b,0xf59b52f1df2e0fb0,0xf3b0014140203f1d,0x401e400aa1e04f1d,0x1e45f1df0407e40,0xe4525c52e094f07c,0xe06b06e1df01c01,0x43e05c9b9b26b06b,0x5d01e40e70df8e0,0x7f1df59b56f1df2e,0x1df8f1df001e4040,0xbcc0b0011fa1e09f,0xb2c02c007bf02cc0,0x6529b509b8b08b08,0x9b4423c09b65b5b,0xdf00bb09b5e0bc0e,0xaa09b4b220255af1,0xbab0ab33002dac00,0xf5b0b10babf10b3a,0xb5b0b85b85b87e1d,0x1df5b10e65b66cc5,0x65b664105b05b0bf,0xcf1df5b2b72b75b7,0x65b6ef1dfdf1df66,0x2b5b02b0775b645b,0xb2e4ff1df45b7702,0xfbb5b5b002df7b5,0xb9b5b102df1e45b0,0xe05b5b0b5bcc5b5,0x5b765b66202df15b,0x70df5b5b707005b7,0xb302df5b9b5b1e41,0xf5b0b5b610b28f10,0x65b6685b85b88e1d,0x75b75b7665b6410e,0xb6502df5402df5b5,0xb7b5b2e4fb45b645,0x180df5bbbbb5b5b7,0xdfcc0bcc0b00bbf0,0x6080800ed1df0180,0x5b65e0280df0e060,0x59b5244521f0565b,0x57070e05b5b602df,0xfb0802df702df03d,0xb7b00902df8d00fb,0xbcccc0b0bbbb007,0x270565b5b60e0660,0x21f59b5a02df544,0xfd1df021f0096f,0xb3e030f0e021f00d,0x2df09e1df3e055b5,0x2dfd02df0c02dfb0,0x2df00f02df8c00e0,0x12df06f00112df01,0xeb56c2b6c5eb2b02,0x562b0e075606072b,0xdb592b6522b170df,0xab2bab532b95db2b,0x1f0d007e0df21f35,0xd21f0d30f52b2b52,0xf0d21f0d8c0d21f0,0xf030f002b0050d21,0x2f1dfee1df09e1d,0x6f0af1df06f1df8c,0x402df5cf1df2b500,0xf2b52b52b52b52b,0x6f30f370df8c8c3,0xf8c412df312df30f,0xbcc0b55a6f528c06,0xb56b1c6b0c51ccc0,0xe450e45440505426,0x7576644512df4560,0x545612df55707005,0x5450e45757a2f59b,0x3b59dbdb4db99544,0xbcccc0b3baa5a3b,0x44712df426442002,0xdf8d909008d92966,0xf9b9b245912df812,0x6b0c21c22b6f22a2,0x420e42446bed6b1c,0x90f4421e452b72b7,0x2df9dbdb4db99244,0x3c3baaa2fa3b3ba1,0x50bbd5cc0b55c6f5,0x2c8b2c52cccb12df,0x505dd180df8b58b,0x7e5bc0e50c12df55,0x570700575765b5b6,0x1dfdd52445d12df5,0x9b5575716f5575df,0x5480df480df53d55,0xab335a04fac5acaa,0xc0bdde12df3abab5,0x5b69b9b20020bccc,0x300bb3a02df365b,0x552442bbf12dfbb3,0xc680df3c38f8bf3c,0xdf8b2c8b2c0e1df2,0xbc9d1df9b9b8b680,0xdf3f1df0ebcce1df,0x2b7502dfef1df7f1,0xb59b52b79b7e4f9b,0xdf780dfce1dfb0f9,0x22dfacaa022df780,0xab33222dfac1fac1,0xbbdcc5b5b3ababdd,0xe05b5b322df0b5b5,0x65b55b3c5b3c15b0,0x5bab303ab0ab35b3,0x610b3c10b661e4ab,0x5b8b2c8b2c5b2c5b,0xb5bbb410e65b668b,0x665b6645b6312df5,0xb5bab335b2e4a45b,0xbcc0b0048f023aba,0x21b01b000c00ccc0,0x53e06060e0409c44,0x445d02df00fb25ec,0xe404464690fec462,0xdb04490f4490f0,0x990441e0ec9b9b2,0xf049b420aa003b3b,0x9c52e07f0df0422d,0x9cec9c245b5b49c2,0xb01b2e01e1df00c0,0x4ee043e09c9b9c21,0x2e0fb025ec545b5b,0xb4022df59b5e02df,0x40205b90f4522df5,0xc9b9b2db0405b45b,0xaa1e0622df3b00e,0xb43e1b009e0df1b0,0x402021e1b1e941b1,0x40a0a9db99db9020,0xe91ea1e94fbff1df,0xe43e01e41e9a4a43,0x58f07c01e490407,0x1c01e49c7c9c52e,0x6b06b0e06b02e1df,0x48e043e09c9b9c7c,0xf02df2e0902df01e,0x1e4040122df59b5,0xdc1e0822df722df0,0xb0068f03c00922df,0x3e1df03ccc0bcc0,0xc9b9ca80dfcb0cb0,0x9b55e06060e0bc09,0x5012df007ba02df5,0xdf5b65b6222df59b,0x9b5b4b70f70f0ae1,0xb0e09b442ab09b5b,0xb2e0722dfac003b3,0xc9b9ba22df330dd9,0xf9c52e0cbf0d0f0e,0xcd0f9c5b5b9c9cd0,0x4e1df0d0f09c9b9,0xcec9cd0fd0f0cb2e,0xb5b5b5ee0e7f3e09,0x2e07b0f22df59b54,0x4ba12df5ec5112df,0xb4b0be1df05b9b5b,0xb0dd05b70f4b70f5,0x3b009bec9b032dfa,0x822df70f1e0622df,0x37ecb00ae0dfcb00,0x31ecb6c3eb36c3eb,0xc07b07b33cb3cb0e,0xab363ab30ae1df0b,0x308f1df3b03b3b63,0xb3731e7b33dd300e,0xb37b0e31e3b33737,0x3b33ab3dd3ab0e37,0xb390e3dd3dd0e31e,0x333b33b3e393db3d,0xbd0fcb00be0dfd0f,0xbd0fcbd0fcb7dcb7,0xbcbfccb3b3cbcb3c,0xe1df0e7f00c1df07,0xf04f1df3b3dd030b,0xb002df7b09f1df70,0x7bfb3b37b7b3e7f7,0x70f3b3dd132df33b,0xc9c9b3b33b33b70f,0xdd59bdddd51e03c9,0xbd0f0dd04b5b5b9b,0xd6f03c0a2f9bec9,0xc5b5b9c9c3c9c52e,0x8b0e08b02c02c09,0x3c3e09cec9c3c8b,0xf2e0bb04b5b5b5ae,0xb0f0a2f5ec5212d,0x332df4b232df5b4b,0x922dfdc1e0aa005b,0x336c36c6c33eb300,0x70e37b373033ebeb,0xdb3dbdb3393b0f33,0xecb3e0d0f0e39933,0x3be01e32ecb5b5b2,0xe31e3b7b5b5b7b1e,0x8f225e35b3b5b3b1,0xed6b2c6b2c22c227,0x32df20bbd2cc0b6b,0x202020e420e42cc4,0xbbd7fbb420532df2,0x2df25632df5412df,0x6732df24624a2fe1,0x209921e490f0e464,0xb992990dc2832df0,0xab33a22df9dbdb4d,0x49b2e49b3ababa2f,0xb5b225b0e4b0d0d2,0x8c4b24b4b70e4b22,0x4bc8f4b24b24b24b,0x64b4bcc0bcc0b4b,0x32df221e5b3e4b06,0x4b44265b06a32df9,0xf0df24b3c4bb32df,0x2b0d560df0d4b0dd,0xeb2b6c2beb0d0d2b,0x8c0d20d20d4b6c0d,0xb22b2b220d20d20d,0xe4b74b62b72b64b4,0xd32df8c4bc32df21,0x2b4b222b4b24b24b,0x8c2bf32df3de32df,0xb042df3d22b8c2b2,0x2b64b142df2b3d2,0xcdb2b98c62be3f4b,0xab2b3242df92bdb8,0x4b8c4b32babe80df,0x2342df4be80df4b2,0x60df2e4b8828c28c,0x4b255225b4b775b5,0xf4b27bbbbb7b4b8d,0x6cc0bcc0b4b4bd8,0x5b5b0e4b550e4b06,0x224b0e44b4b605b6,0x25b5b442df4b3c4b,0xc6c33eb3542df3d2,0x373233ebeb336c36,0x3db393dd3370e37b,0x5b6ecb2cb0e393db,0x5b11e7b1e32ecb5b,0xb7b1e33b21e3b15b,0x5b3b1e31e3b7b5b5,0xcb22e3b0f1e35b3b,0xb7b24b7bbcbc4bcb,0x35b3bacac3bab1e4,0xb4be8f4b0e25b4b3,0xc4b4bbccc0bcc0b4,0x3d642df2e4b0606b,0x2444b5b5b065b64b,0x39ecb88fcb225b5b,0x31ecb6c3eb36c3eb,0x63bc4b4bbc1e7b1e,0x42df1e3bab363ab3,0xb3731e7b321e33b7,0xf3ab2e31e3b33737,0xb0f331e3b33ab3b0,0xb4e393db3db391e3,0xcccc0b8d1df62633,0x9b13e4514b10e60b,0xc0b3e0be605e64b1,0xcc0bcc0b1e4cc0bc,0x4842df59b51e4be0,0xc4b6b16b4b0c11e,0x210e494db4db4b91,0xe0fb4b21c32df4b,0xf4e23b4ba1a4b3b1,0xe41e241144e20098,0x40203e2412141e20,0x2df4114020241e04,0x42dff80dff80df94,0x494db0e4db41414a,0x6b16b4b1c1be423e,0xd32df4b210e41c4b,0xa1a4b210e05d4b21,0x200dbf0e2742df4b,0x1e0440202e21e44e,0xdf1e4022090df024,0x2df090df090dfb42,0xc8b8b2c3c011e4c4,0x1aca00bb14bbb012,0xb00edcc003abab3a,0x5b63d0d42df0e020,0xbf02202200440060,0x660b885b25e0100e,0x775b2be32df2b5b7,0x22b5b02b0775b65b,0xb7b5bbb5b1e4775b,0xcc5b5b0b10ba5f10,0xf5b05b025b1665b6,0xdf0e65b0e641e42d,0xe45b65b6052dff42,0x775b5b3c5b152df1,0xb77025b5be3f5b5b,0x32df3d5b7660b885,0xb5b1e465b775b5bf,0xb5b0b5bcc5b7b5bb,0x5b66215b0252df05,0xb352df5b3c5b1e46,0x641665b610bb5f10,0xb8b2c452df3d665b,0xf3d4b775bbcbc2c8,0xdf0e74b23d5b552d,0x773d3d042df3d932,0x3c3abab3aacaca55,0xdcc0b5af3ce6fa8f,0x21d1dcc23d0bed3,0x61df023d2652df3d,0xdf942dfbc55bc3d9,0x5b5b63c3c1d1db42,0xdf42dfb0f3d24426,0x35b1d1d3d3c3c3d3,0x34bbbbb5bbbbb4b3,0xdf7bcbc2c8b8b2c3,0x42df2b142df2ba32,0xaacacaddce1df775,0x20bcccc0b3abab3,0x244265b5b63c3c20,0xdf3cf6fb8f3c3d3d,0xfbc2d1dfa61df190,0xa42dfbc842dfce1d,0xd452df052dfc42df,0xbab5b335b3c3d3c3,0x8b8b2c330abab5ba,0xbbb5b342df5b662c,0x335b0eab5b31e465,0xb20b5b5bedcc5b5b,0xb3c5b215b03c05b5,0x3c10b661e465b3c5,0x5b665b41665b610b,0x1eeb6c0eeb6ceb66,0xf43e602025eeb1e6,0xe602c02c0440752d,0xb1e45e61e2c1e41,0x2b0b290dfcc00fbf,0xeb2b6c2beb0bcc2b,0xbcc0b1e41e66ccc,0x72b0075002b005cc,0xf0440852df41e600,0xf51e46e603c0952d,0xe6b52df2b52ba52d,0xb2b3594db4db4945,0xf1b1e45e632bab5a,0xe1b1e91b1b00c01d,0x9db99db91e1b1e61,0x661e90a0a1e60202,0x1e61ea1e61e90e69,0x6c3eb3cbcb003ccb,0x1e41e61ecb6c3eb3,0xb07b33ab303ab2e3,0x303304403b41e607,0x6ab0e670e37b371e,0xe693db3db39366ab,0x1e37e637b1e31e44,0xdf0c006b06b6b1e0,0x5f1dfc52df00752,0x400fb0e0852df3e,0xe05c25c23b0e0a0e,0x5c9b9b21e4525c53,0x2df4452d52df5040,0x390df9b9b20e4e5,0xe41e044e01c1df1e,0xb001e4f52df59b51,0xe0dd9b02c2c00e8,0xdac00bc0bb0952df,0x3abab0ab330aa002,0x9b509b00cc0bcc0b,0x2e09b44bc61165bc,0xbbcbc25509b1e0bc,0x9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w33,w8,w1,w99,w3,w28,w75,w87],[w100,w33,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w85,w28,w75,w87],[w8,w1,w3,w28,w86,w75,w87],[w8,w1,w3,w86,w75,w87],[w102,w8,w1,w3,w75,w87],[w8,w98,w1,w3,w28,w50,w75,w87],[w8,w98,w1,w3,w85,w28,w87],[w208,w8,w98,w1,w3,w28,w87],[w8,w98,w1,w3,w28,w86,w87],[w8,w98,w1,w3,w86,w87],[w102,w8,w98,w1,w3,w28,w87],[w102,w8,w98,w1,w3,w87],[w8,w98,w101,w1,w3,w28,w87],[w200,w8,w98,w1,w3,w28,w87],[w8,w98,w1,w72,w3,w28,w87],[w8,w98,w1,w3,w28,w50,w87],[w51,w8,w98,w1,w3,w28,w87],[w68,w8,w98,w1,w3,w28,w87],[w8,w98,w1,w99,w3,w28,w87],[w100,w8,w98,w1,w3,w28,w87],[w8,w98,w1,w3,w201,w28,w87],[w202,w8,w98,w1,w3,w28,w87],[w113,w8,w101,w1,w3,w28,w87],[w113,w200,w8,w1,w3,w28,w87],[w113,w8,w1,w3,w28,w50,w87],[w113,w51,w8,w1,w3,w28,w87],[w113,w8,w1,w99,w3,w28,w87],[w113,w100,w8,w1,w3,w28,w87],[w113,w202,w8,w1,w3,w28,w87],[w262,w1,w3,w28,w75,w87],[w8,w1,w3,w305,w28,w75,w87],[w8,w1,w3,w28,w306,w75,w87],[w79,w8,w1,w3,w28,w50,w75,w87],[w8,w1,w3,w209,w28,w75,w87],[w8,w101,w1,w3,w28,w210,w75,w87],[w8,w1,w3,w28,w210,w75,w87],[w307,w8,w101,w1,w3,w28,w75,w87],[w200,w8,w101,w1,w3,w28,w75],[w8,w101,w1,w3,w28,w50,w75,w87],[w68,w8,w101,w1,w3,w28,w75,w87],[w8,w101,w1,w99,w3,w28,w75],[w8,w101,w1,w3,w201,w28,w75],[w200,w260,w1,w3,w28,w75,w87],[w260,w1,w3,w28,w75,w87],[w8,w1,w3,w152,w28,w75,w87],[w200,w8,w1,w3,w28,w140,w75,w87],[w8,w1,w3,w28,w140,w75,w87],[w200,w8,w270,w1,w3,w28,w75,w87],[w200,w8,w1,w3,w28,w267,w87],[w200,w8,w211,w1,w3,w28,w87],[w8,w211,w1,w3,w28,w87],[w200,w8,w1,w3,w28,w50,w75,w87],[w68,w200,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w212,w28,w75,w87],[w213,w8,w1,w3,w28,w75,w87],[w214,w8,w1,w3,w28,w87],[w308,w8,w1,w3,w28,w75,w87],[w8,w232,w1,w3,w28,w50,w75,w87],[w8,w232,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w50,w119,w75,w87],[w276,w8,w1,w3,w28,w50,w75,w87],[w127,w8,w1,w3,w28,w50,w75,w87],[w127,w8,w1,w3,w28,w75,w87],[w109,w8,w1,w3,w28,w50,w75,w87],[w8,w1,w99,w28,w50,w75,w87],[w100,w8,w1,w3,w28,w50,w75,w87],[w100,w8,w1,w28,w50,w75,w87],[w202,w8,w1,w3,w28,w50,w75,w87],[w8,w1,w3,w28,w216,w50,w75,w87],[w309,w8,w1,w3,w28,w50,w75,w87],[w8,w1,w3,w28,w159,w50,w75,w87],[w8,w1,w3,w28,w159,w75,w87],[w217,w8,w1,w3,w28,w50,w75,w87],[w217,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w50,w110,w75,w87],[w8,w1,w181,w3,w28,w75,w87],[w8,w247,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w160,w75,w87],[w51,w100,w8,w1,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 587) (nx := stop_x_7) (decHints stop_P 5819 [0x76552c2c50e8b52c,0x50e75656062df556,0xc5abc57755a52df5,0x50eab53aa5ac04fa,0xb50bcc5cc0b5533,0x5bc2e505053cbccc,0x5bcbc5244561163e,0x633cbcbc80f559b5,0xb66bb3bc3bbbcbb6,0x9b9b200bc0bcccc0,0xbbc2c55244bc6116,0xbc7ddbc2c2cbc0e8,0xcbc77bc2bb52df2b,0x3aabcacc1facbcab,0xbc9b9ba4f3c3abab,0xdff52dfbc842dfbc,0xdf9b59b5bcbc870,0xbeb6e1bf8f1bbc87,0x91e1b6c1beb1b6c1,0x2fb22b2b221e1b1e,0x1df27fbdb2b72bdb,0xa940f1e9c60df2de,0x2e92bfb2bfb0e91e,0x62df2b6fb3ea99fb,0xfb9db2e962bfbfb1,0xaba262df3fba99db,0xe940f993aababaa,0x45e1b09f1b1e91ea,0x2dfeb1b441b41b0e,0x6c1beb1b6c1beb36,0x2121e1b941e96c1b,0x64db0e42490f0e41,0xe41ea941e964db4,0xf5b7fb44fb4462df,0x62df562df75b162d,0xf946e91ea0e94996,0xb2e9a0e4a0e49990,0xdf3762dfa99db49d,0xe93aababaaaba862,0x962df6e1b0cf1b42,0xf21e1b91b1e91e1b,0x1e94490f2fb2d61d,0xfba62dffb1ea990f,0x1ea0e990f99b62df,0x1eac62dfa990f1e9,0x1b1cf1b04fe6a2e9,0x2e61df21e1b1e95e,0x1ea1e91ea941e9fb,0xc36f07f80b80b1e9,0x744fb44fb6b1c6b1,0x44462df4fb672b2b,0x9162df2bfb9fb966,0x1e62dfd62dffb92b,0x2e402027bbbbb7b4,0xefb44fb0e4fb441,0x4dbdb499fb1e4fb4,0x4fb3baa3b991dbdb,0xe1b211df1b1e94fb,0xf995e1b6b0e1b6b8,0xdf0e9fb99fb3e940,0x2fb225e9072dff62,0x20fbdb20fbdb2fb2,0xe91ead52df2fe1df,0x2dffb4fb3ea1efb0,0x272dfafba40efb17,0xb1b6b1b6b0e1b9ea,0x9db50505db59fb91,0xfbfb5372dffb450e,0x11df1b91b1e95ea4,0xe9fb0e95d99de1b3,0xb51ea5252525525a,0xf1b91b1e97eafb5f,0xe1b42e1b45e1b2c,0x1b6b1b572df472df,0x94991e1b6b1b6b0e,0x9672df47e9f62df9,0x1df1241212a2e949,0x401db1e52df4210f,0x772df1fb41ea04db,0xdf1fbfb872df4fb1,0xa72df972dffb1172,0xdf1ea40ea40e91ea,0xb1e95eac72dfab72,0xd72df6e1b3cf1b91,0x72df9990f995e1b,0x1df2a2e9672df2e9,0x52df20f1df2fb227,0x2dffbe72dffb1eae,0xe41ea082df2eaf7,0x4db49491b46b46b,0xe4182df0e4db404,0x1e9a0e4a0e40e9fb,0xb41b0e45e1b4cf1b,0xdf45e94991e1b441,0xf0e44b24b24e9672,0xdf0e41ea44241f1d,0x4a0e41ea44fb4282,0x9672df91b41b4a0e,0xb4382df4241f1df4,0xb711df1b1e9a4a4f,0xfb2eaf25e94999e1,0xb3b0c3b6b0e3b9ea,0xd4c6d4c26d0024c6,0xdba92ea6d4c6d4c6,0xe3b01fea2aadba9a,0xdf3b43bfb0e3bfb0,0x202020e040e3b482,0xba1efb000ea0e020,0x6b6b1e01ea3b2ea3,0xfa00582df0c006b0,0xf0e0fb0e0fb3e011,0x3e02ea0040e0682d,0x1ea4b114b54c5c5,0xea4b115abe0bea0a,0x5519f7cad7cad7c5,0x6b40c46b0e460fad,0xd7cad7c1e457cad5,0x94782df4fb491e4a,0xe4fb445fbfb54494,0x1e5042400e41efb0,0x3e4fb445fb5fb1e4,0x5fb52e4fb43b0e4a,0xffb36f60ffb1e4fb,0xffb36f60f115cf36,0xc36f4114fb60f60,0xd9dfb6b60f0c16b1,0x72df141efb0e4fb9,0x72df19fb282df417,0xefb982df882df911,0x121411412c1df12,0xb14fb419d1fb0121,0xf0efba82dffb2e4f,0xbfb1414fbfb1b82d,0x6bfb0c13b1a9da13,0xfb1fbfb910cfb6b1,0x1c82df0fb1219fb,0xffb10e4d82df2fb1,0xfb3bfba1afb3b136,0x60f60f116cf60f1e,0xe41efb41145fbfb5,0xefb41fb145fbfb50,0x41fb1fb411415152,0xfb5fbfb54fb4fb14,0xc46b46b0e41414fb,0xe490e4e82df4940,0xe4a3e436f4424040,0xb4f7cad7cad7c3b0,0xcad7ca90dfad4b4b,0xe4ad7cad7c1e4ad7,0xb0e4872df441efb0,0xb1e44b3c1df4b2ef,0xefb4fb2e44b9d4bf,0x6d55c4f4c1ea1e41,0xc3b6b3b6b0e3bfc,0x4c6d56b3bf82df3b,0xd3ea3ba6d4c6d4c5,0xe3b02fea90ea9a5,0x2df3b23b092df3b0,0xfb55471df5503b19,0xa3ba5942df5ad1df,0xe3b292df3b43b4e,0xfb5a82dffb5a3ba4,0x6b0e3b1ea3b3eafb,0x3b92ea9a0c3b6b3b,0xb43b0ea23b03b00e,0x4c2ea3ba40e3b9d3,0xc6d4cfc6d4c6d29f,0x1f3ea6d4c6d4c6d4,0xf0efbfaffbfbdea1,0xdfa42df3f1dfbd1d,0xbb82dffbfb1eaf52,0x4bd4f4caea3ba0ef,0xe46d4c6d4cfc6d4b,0x41ea1e46b40c46b0,0x4a1e494a4941ea0e,0xe44bfb4bfb3ea0e,0xe41ea3ba1e404240,0xa2e41ea3e4fb4fb0,0x3b6b6b1e3b1e4a44,0xa9a392df0c3b3b6b,0x3b23b03b00e3b92e,0xe40eafb0e3bfb0e,0x4cfc6d1117f4c1ea,0xe41ea41146d4c6d,0xfb1fb2ea40ea41ea,0x41ea41141ea41141,0xdb3b2ac2aca44aa4,0xac2ac0ea9adba2ac,0xb23ba2a3b2ac2ac2,0x26b3b1c9b6b9b1c3,0xb0ea3baa3b7e2002,0x5d9b23b492df9b23,0x49b23b592df9b43b,0xea0e020202020e0,0xb90dffb692dffb00,0x3b3b11faa792df3b,0xa0a03b11faab90df,0xce5fac0a02ac5cac,0xe03baa3b4b11ac5a,0x92df1c006b06b6b1,0xe05d0e0992df3e08,0x3e020040e0a92df0,0xbaa3b4b114b525c5,0x3baa3b4b115abe03,0xb6e436f3e43baa3b,0x1139f7c3e4db0e4d,0x4ad8c8c7cc90dfad,0x6bad1c16b11c7c1e,0xe418c15dad7cad7c,0xf1692df012101211,0xf5d2e45d1e41d90d,0x4c92df8c5d8cb92d,0xe92dfd92df1e45d4,0xb4f92df1ad90dfa1,0xc19e4fb5e4db0e4d,0x1211c7c6b16bad1,0xafb5d145d1e42101,0x1149f7c0a2dffba1,0xd7c1e457cad55dad,0xd1fb1e41515ad7ca,0x5fb5d50e45d0e419,0xacfcac1e41a2dffb,0xac04facdb3b0eadc,0x5ac04f8dac5d3bdb,0xfa3b80fac80fac5d,0xc557cfdc04f3ba11,0xc6b5d6bfc1c3b5df,0xc56b3b2a2df5d1cf,0x5d3bfcdcfcdc5dcf,0x3b250523b3b5daa,0xf580f5d55971df55,0x1faa792df3b5b42d,0x3a2df5d43b0ea3b1,0xd511f5d3b45d5d3b,0xea5da5d5d5b92df5,0xcdb3b3baa3b5d3b0,0xcacc1f3bdbacc1fa,0xcc1f8cac0eadcacf,0xc1facc1facc1f8ca,0x3b6bfc1c3b3baa3b,0xd03b09d23b1cfc6b,0xb4a2df9d43b0ea29,0xc5d5d3b49df92df3,0xcf90dffcdcfc8cfd,0xbfcdcfcdcfc8c8cd,0x8ca71df8cfb3baa3,0xf1df870df3d1dffb,0xbaa3b870dfc42df7,0xa2dffbc92df8cfb3,0xa3ba5d0ea5d3b8c1,0x4a5e4db0e4db43ba,0xb6b0a0dffc1c3b9e,0xdf1c5a2dffc6b3b6,0xd3b2103b0123b6a2,0xbf92df3b7a2dffb5,0xc119cfdc1e4a45df,0xe4fcdcfcdc0a0dff,0x14c1df1fb3baa3b1,0xaa3b1e43baa3b1e4,0xeeb6ceb0e4a0e43b,0x200b0202deeb6c0,0xdf0b02c02c96b1e9,0xe91e2c1e90bfb8a2,0x1b002d1b1e91e2c1,0x6c1beb1b6c1beb4e,0x2b0051e1b1e91e1b,0x202db072bdb07500,0xb50e90a0a92d1e90,0x2d2b651ea3e92b52,0x99db9db0e962bfb5,0x1ea1e93aabaaba3a,0x1e43e1b002d1b1e9,0x6c1beb1b6c1beb1b,0x400402021e1b1e9,0x941e9db064db0640,0x5b2d5b74b1e40a0a,0xe91ea1e99a2df4b7,0x3a99db9db0e91e46,0xe810b1e93aabaaba,0x2b2b7448a2df0b10,0x2b92d2b191964467,0xbbbb7b36f412d119,0x1016b1c6b1c117b,0xb914fbfb0e412e41,0x521df23baa3b9dbd,0xbb2b2bbb7dcb9bcb,0x6ccbeb2b6c2beb7b,0xb3cb8ccb3bcb2cb2,0xbbb22b2b7bbb3bbb,0x9b27bbab2b72bab7,0x492df8c9bfb3b9b2,0xbb2bbb1e3bbbb33b,0x2b37b32bbb2bbb2b,0xaa2df2b67b337bbb,0x7bdb2b93b62b7b7b,0xab2bf3f37b392bdb,0x3b8c8c3b33ab7bbb,0xbcb33bbbb33bbbb3,0xb38b2c8b2ccb9b3c,0x69b39b3e37b37b39,0xb0ab9b9b333b33b3,0xbb7bbb0e319b3b0a,0x9b0e33b3b337b37b,0xab9bab0e3a3b3ba3,0x80dfcb1cb59f23ab,0xcb5b5b9ccb2cb7ba,0x6ccbeb5b6c5beb9c,0x7b3cbcb3cbeccb3b,0xbab1125b5b217b21,0x1482df3b61ab5b65,0x7b39b133b592dfec,0xaa2df5b77bbc5b5b,0x7bec3bba2dfbc75b,0x2d5b3b1e37b7b33b,0xd9b5b3e7f35b2dbc,0x5bdbbcdb5b93b33d,0xbab5bd0f3132df39,0xb2c33b3b0e3abdd9,0xab00abdd39b2c8b8,0xd3b9ba33bb7b7bbb,0xab9bab0e3aa3b3b2,0x9b3cb9b3cbcb33ab,0x341e39b6637b37b3,0xe39b9b3b9b9b333b,0xe8b39b0e33b3b7b1,0xb2e30eab6c0eab32,0xb02e8b3e3e7f2e37,0xe7bbe09e30eabde8,0x87ba3b3baa3b3ba1,0x8b2c8b2c7d69f80b,0x65b5b672b2b7bbbb,0x2b3aa2df2b7b37b3,0x47bda2dfca2df7b3,0x2dffb02027b7bfb4,0xcbb7bbb7bbbbb169,0x7bea2df7b7bbc7bb,0xacaca00f7bbbbb7b,0xc3abab00fab337ba,0xdf7bbc6362c8b8b2,0x200bc337b67b6fa2,0xc3aacacabbbb7bbc,0xc80b87b337b0eabb,0xc672b2b7bbbba4f3,0xfb7b7bfb447b67bb,0xcbb7bbbbb4bb90df,0x79f4e8bbc1e7bbbb,0x1e30eabae8b35e8b,0x3033aae37b4e3f3f,0xbbb7be71df7bbb2e,0x92df0e3ba51d5bc7,0xb1e3e7f2e30eaba7,0xba7b7bbbea2df7bb,0x9f2e8ba3b3baabb3,0xf5e30eab02fe8b8,0x31e7ba6e3e7f4e3d,0x3babc4b4bbc2e303,0x7b37b1e3ab90df0e,0xa1e30eaba3b3ba1e,0x30e8b6c0e8ba3b3b,0xb2df0e37b0e37b0e,0x1b2df3b1e30b0e30,0xe8b38b2b2df3b1e3,0xb38bbe01e8b9e2c4,0xb1e8b1e3b1e7b2e8,0xc0eeb6ceb5e8b1e3,0xb0200b0207bdeeb6,0xb0892df1c0582df3,0x3b0b7b3b2df7b1e8,0x1c1c3b1e8b3b1c1c,0xdcb0027f7d5e8b3b,0xc2beb7bbb2b2bbb7,0xb7dcb7d6ccbeb2b6,0xb3bbbb3cb8ccb3bc,0x72bab07bb002b00b,0xb0d42df0cd1dfab0,0xbb030992df8c0fb3,0xb2bbb2bbb2bbb1e3,0x2b67b33bb2b332bb,0xb93b62b7b7b4b2df,0xab2b3392bdb7bdb2,0xb33b8c8c3b33abbb,0xdfcb0e3bbbb33bbb,0xb3030b2dfcb332a0,0xf3b3361313e37b37,0x336b2df3b335b2d,0xb0ab0e08b2c8b2c0,0x37bbb7bbb303300a,0x3c3abab3a3b3ba1e,0xcb7b2a0dfcb0099f,0xeb9ccb5b5b9ccb3c,0xcb3b6ccbeb5b6c5b,0x1df07b3cbcb3cbec,0xbab061005b00105c,0xfec0682df3bab065,0x5b5b7b33c030a92d,0xc75b4b2df5b77bbc,0xb33b7bec3b7b2dfb,0x335bbc5b3b1e37b7,0xbbcdb5b93b33bc5b,0xe3abbcab5b3395bd,0xcb33cccb0e33b3b0,0x37b37b303b0f130b,0xb2df3b33442e3166,0xe08b2c8b2ce7f338,0x33bb7b7bbb0abab0,0x31e03abab3a3b3ba,0xcb336b36b6b4e303,0xe37b0e30331b2df,0x3340e35b2df0e37b,0x1e39ecb3e00e39a,0x31e3b1e7b302e3be,0x1e31b1b9e31e3b1e,0x3033dba332b2dfcb,0xb2df0e37b0e37b0e,0x1ea0e38b2df0e36,0x35ea3e01e35ecb3e,0xe31e7b302e35e01e,0xe1b00c21df1b1e95,0x9db0e9db931b1b37,0xb3a0302020207b9e,0xaa3ab2df7b9b2df7,0xb7b0e87b7b3aa33,0x672b2b7bbbb3b2df,0x2df2b7b37b365b5b,0x7bbb2df17b32b34b,0x7b9b2dffb7b0e47b,0x1018b2c8b2c117b,0x1bb7bbbbb1bb7b11,0xaac1abbbb7b7b17b,0x2df7bbc6363abab3,0x8b8b2c337b67b6cb,0xabbbb7b14b00bc2c,0x87b7b3abab3aacac,0xb2b7bbbb0b0b7b0e,0xb0e47b7b67bbc672,0x1e4b7b7bab2dffb7,0x7bbb1bbbb4bbb7b,0xeb01e72e0d21df08,0x66c06c0eb06c0eb0,0xbb7e06e63e75e81e,0x9005e65e71e65e70,0xf30090dbdb00db09,0x630abab00ab0db2d,0xb86c86c8eb81e45e,0xb499245e65e70e6e,0xabbb37b94dbdb44d,0x8e21df28837babbb,0xe63e75e81e61e72e,0xe67b1ebb7b1e4243,0xe746e91e45e65e71,0xe71e8a9f81e91e61,0x1ea1e61e71e81e61,0x36c3eb31e61e71e6,0xe7bb0e300e3eb36c,0xab6ab0e677ab7ab0,0x80e693db3db39366,0xe31e81e61e71e83c,0x1e31e43b41e61e71,0xb80b1e37e67e73e6,0x6672b2bed1121180,0xb7b144fb01167767,0x2b15b5b2b2b7bbbb,0x192f0e122b1eb2df,0x2dffb2df1280df0e,0xf11c2df12d12110c,0xc2eb16c1eb214a0d,0xe216e2114e211226,0x6171716171626170,0x2ab13291db2db192,0xe122081df1231ab,0x12122122121bf1df,0xf1e2280df1192f12,0x22c2df92f4a0df92,0x21280df1280df121,0x2b0b9c2b2b9c111e,0xf2b182b82b83c2df,0xb112b102b02beb2d,0xc2dfcf1df3e2b5b2,0x2b0bf2b5b2b5b2b4,0x5c2df2bec2bec22b,0x46c2dfec2b2b9b2b,0xb7c2df7b2b2b442b,0xb882b2b00fbb2b2,0x5b2be32df2b2b12b,0xec442b02b2b8b1df,0x2b2b9c117b2bbb2b,0x8c2df2b12b22b19c,0xb9c2df1e2b5b2b11,0x2df2bec2bec2b5b2,0xe810b2b080df2bac,0x6672b2bbc2df0b10,0xfb10e41121167767,0xf117bbbbb7bcc2df,0x5b5b2b2b5c115a0d,0x5118c2df2b102b01,0xfc2dfec2df14b0e1,0xdf1890df10d2df11,0x6c6c00eb019b11d2,0x6071e0ebeb006c0,0xb009060707060706,0xab0309900db0dbd,0x5d40df5c53e030ab,0xdf5c5a0df4b114b,0x5c9b9b5a0df5c89,0xe42df2e06c1df1e,0xdf5890df54b1158e,0xd2df59b3d2df52d2,0xb14b14b14b5d2df4,0x890df9b9b6d2df19,0x6747d2df2b12b1e8,0xb66966448d2df42b,0x2b77db6db949db4d,0x6b86b88b9f7b2bbb,0xe74fb2d2df2b2b2,0x2b44772b0e747474,0x2baa3b9dbdb4db99,0x700fe83e71e837f8,0xbcf42dfdf1dfbc1e,0x2df16f4c2dffb2df,0xdffb3d2dfec2df9c,0xfbb92df80f80fa82,0x7b00fbbbbea2df7b,0xf3e73c7760e767,0xbb7bfbbc80fbc0e7,0x7bfb80f80ffb7bbb,0xd2df7b7babbbabbb,0xb2b1e87b00fbbbb9,0xbbb5b2b672bbb2bb,0xb3ab2bab663662b2,0xf77bb442bab6ab32,0x2b78b88b87887847,0xd2df2b2b2c2df72b,0x2b72b72b2e78cfb4,0xac2ba1e72b0e72b7,0x2b3abab2bab332ba,0xb62bbb2bbb2bbb88,0xb2b62b6bbbb2bbbb,0x2bbb2bab6ab2b2ba,0xdf83c8c9f3c0e7bb,0xc82b80d83c8bc6a0,0x1dfbc8bb87b88c83,0x2b0c2dfbc052dfef,0xb5d2dffc2df2be4f,0xbc92df8c8cb82dff,0x8cbc0e77bbbbb7bf,0x2b8c7bbbbb7bfbbc,0xbab2bad2df7b2b8c,0x7bbbbb7b2bab00fb,0xbd2df0b5b0e85b5b,0xb2b3c2b5b715b15b,0x3ab2bab77365b775,0x611661e4ab7ab32b,0x5b15b68b2c8b2c5b,0x7b7b0e65b664115b,0x35b1e4665b6645b6,0xf631df3abab5bab3,0x1b0c1b0c80b80b82,0xdfecec21ec1fb4fb,0x467674ec0e4fb0d2,0x4ec476768cfb2b0e,0x47bbbbb7b42bdb1e,0xbfb43baa3b992b1e,0x2b0e412b12b0b882,0xb2b42bdb448d2df4,0x11b2b1b0c117b2bb,0xfb0e42b0e4112b2b,0xaa3b1e4992b2b42b,0xb3c80b87b7dd9f2b,0xd2df17b7d7bcb3cc,0x2df5c2df1c2df7bc,0x7bd92dffb1d2dfac,0x677b7bcbb7bbb00f,0xb2b2b7bbc7b67b67,0x5bbbbb7676ad2df7,0x2bfb447babbbbb5b,0xfbb2b3bacac3b2b,0x1dfcbfb7b332bbb0,0xcbbbcbcbbb1ecb83,0xcb6c3eb36c3eb31e,0xbb7b7bbb3cb1e31e,0xe3bc152df102dfbc,0xbe92df1e3b332300,0x7bbb7bbb300f1e33,0xbb3bbb63ab363ab3,0xab373ab1e37b333b,0x391e300f331e3b73,0xb2b33b4e393db3db,0x12bdd2df0b2b0e82,0xbbb5b2b3c2b2b12b,0xec2b0e42b2bab2b2,0xb2b9c117b2bed2df,0xb5b2b0e12b2b1cb2,0xc2b3b2b5b2b7b1e2,0xfbb2b2b332b2ba,0xeb336c36c6c33eb3,0x337b3320e300e3eb,0x933db3dbdb3393bb,0xbbb1ecbd3fcb0e39,0x32ecb5b5bcbbb2b2,0x15b5b1bb2b2bbb1e,0xbb1e33bf92df1e3b,0xe32bbb2bbb2b5b2b,0xde9f5e35b3b5b3b1,0xb87b87b6b2c6b2c7,0xd7f243c8fd2df7b0,0x7b0e2df17b6d2df2,0x2b72b70e4bb0e4fb,0xbb47b7b9d2df7b7b,0xdc7b2b997b2e4646,0xdb0e92bdc7b1e2df,0x3abab9dab337b9db,0xeb0eb4e04bb2e4bb,0x81e76c06c0eb06c0,0xe0252df1e06e79e,0x62e7676e0c82dffb,0xb0990060e3f0e060,0xb0ab03090dbdb00d,0x4b14b2e2dfae730a,0xbbbbb7b7bbbbb7b1,0x8286c8eb86c8eb87,0x62e761e79e81e71e,0xb1926121170df161,0xbbbabbb37b91db2d,0x21202df113e737ba,0x7b21221d82df0e21,0xb7b12129e77bbbbb,0xcf87bbbbb7b7bbbb,0x6c3eb31e81e71e8b,0x70e38331e86c3eb3,0xbc352df302dfbc1e,0x2df1e3b33bb300e3,0xb762e73bb1e33b0a,0x3bb3ab37e7ab767a,0x91e3bb331e3b33ab,0xbb1e30e793db3db3,0x2e72e2df3e7bb773,0xb1e87ab7ab3e700f,0xe71ebb60ebb62eb,0xdf502dfbcde8ccf8,0xfb1a2df1efbbc452,0x5ebbfbbcfbbc1ebb]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w8,w1,w67,w3,w28,w75,w87],[w8,w219,w1,w3,w28,w75,w87],[w8,w1,w3,w310,w28,w75,w87],[w68,w100,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w311,w28,w75,w87],[w312,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w148,w75,w87],[w8,w1,w313,w3,w28,w75,w87],[w8,w233,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w149,w75,w87],[w249,w1,w3,w28,w75,w87],[w8,w1,w3,w255,w28,w75,w87],[w250,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w220,w75,w87],[w8,w1,w99,w3,w28,w110,w75],[w8,w1,w314,w3,w28,w75,w87],[w8,w315,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w221,w75,w87],[w8,w1,w3,w28,w222,w75,w87],[w223,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w224,w75,w87],[w8,w1,w3,w28,w225,w75,w87],[w226,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w227,w75,w87],[w202,w176,w1,w3,w28,w75,w87],[w176,w1,w3,w28,w75,w87],[w8,w1,w316,w3,w28,w75,w87],[w8,w317,w1,w3,w28,w75,w87],[w8,w1,w3,w261,w28,w75,w87],[w118,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w75,w318,w87],[w177,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w75,w252,w87],[w8,w1,w3,w28,w75,w253,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 587) (nx := stop_x_7) (decHints stop_P 2790 [0xb0eb3e0e31df00b0,0xc0b6c06c0eb06c0e,0xbcc0b1e41e6cc0bc,0x607c1df1e00e6cc0,0xe67021f0e078e03e,0x90dbdb00db099005,0x1e41e630ab0ab030,0xb1e45e63e2df59b5,0xb6ccceb0b6ccceb0,0xc0b0bccf31df20b0,0x1e41e6cc0bcc0b2c,0xf4b720e6cc0bcc0b,0xb4945e674b22560d,0xbab2ab4b3294db4d,0xe64b22481df4b234,0x41e64b24b21e4243,0x5e64e2df3c3c3d1e,0xbcbbb1ecb3ccb1e4,0x3eb36c36c3eb3bbc,0xcb1e31e41e66c3eb,0x32300e3bb7b7bbb3,0x33c1e31e43b41e63,0xe43e633ab37b3ab3,0xab6ab0e60e37b331,0x3ae693db3db39366,0xab6abab2b636341e,0xdf2b88b8b8332bab,0xf72b4e2df2b3e2,0xb0eab2b3a2baca77,0x2bbb2bbb2b1e8332,0x2b662b2bbbbb2b67,0x8cfb72b83c77bb44,0x1e73e0772b0e72b7,0x6c0eb06c0eb0eb0,0xe06e71e81e91e86c,0xe7db71e09902e91,0x2e96020e060be7db,0xab03099dbdb09db,0xeb81e91ea1e930ab,0xe7db1e7eb86c86c8,0x528c5e2df568cdb2,0x3a99dbdb29db1e96,0x1e71e8283aabaaba,0x523e71e8981e91e8,0xe9be71ea9923e952,0xe71e8dcf81e91ea1,0x96c8eb86c8eb2e81,0x12df441e71e8981e,0xe90125b05b210e45,0xdb767db4e71ea941,0xb0e9a2e43e9ae767,0x3aabaaba3a99db9d,0xb06c0eb0eb4e01e9,0x1b1e95e1b6c06c0e,0x2e92e021e00e91e,0x6070db0db072e099,0xb09db977996020e0,0x530ab0ab03079dbd,0x1ea1e91ea1e94b11,0xbeb1b6c1beb1b1e9,0xe1b1e99e1b21b6c1,0xddb8ddb8d78d0e91,0x6228d6e2df268d78,0x3a79dbdb29db9799,0x881df28d3aabaaba,0x1ea9923e91e28d22,0xe98a0df8d7d2df8d,0xea0e92d991ea92d1,0x1e45e1bf9f1b1e91,0x6c1beb1b6c1beb1b,0xdf441218d1e1b1e9,0x125b05b210e4712,0x48d2df441ea941e9,0xea1e9db464db461e,0x9db9db9791e46e91,0xeb1e93aabaaba3a7,0xf0b1e79eeb1e782e,0x1cf82df3b0b2b12d,0x9e71e8b3b2a2df1c,0x73e05e8b3b1c1c3b,0xc0eb06c0eb0eb01e,0xe06e738835e86c06,0x92df3b0e0652df1,0xe7ab7330e03032e0,0x7e2df0e060be7ab0,0xdbdb00db0990060,0x33ab00ab0f3f3039,0xbb33bbbb33b4b13b,0x6c886c8ebeb283bb,0xb2e727ab1e7eb86c,0xb65228e2df562aba,0xbbb3393bdb2db593,0x81e71e82833abbba,0xf521e720e738835e,0x92df3b23b522c12d,0x33bbbb333b3b2251,0x33bbbb33b223b9e7,0x81e71e80af83bbbb,0x1e86c8eb86c8eb2e,0xb2115b5b11e73883,0xc1292df3b0125b05,0xe73bbbb33b3a2dfe,0xb3b8e767ab767ab4,0x93b33bb5b335bbc5,0xb5b3395bdbbcdb5b,0xf8b3bbbb0e3abbba,0xe2df3ce8b35e8bc5,0x91df7bbb1e34e8b9,0x1de12dfbc7bbb7b2,0x4f1ea3ae2df1e3bc,0xbdb0e342e30eaba0,0xbb33db3db2e3db3d,0xb337b7bbb9d2df7b,0xa04faa1e31ea2e37,0xc0eb0eb4e00eab0e,0x4b1ebb6c06c0eb06,0xbb3cbfccb3bcb1cb,0x338e0bb1e01e3bb,0x6070ab0ab070330,0xdb0990060be2df0e,0xab0ab07390dbdb00,0xb13b3bbbb35ebb73,0xb3bbbb33bbbb33b4,0x26cbbebbb6cbbebb,0xb2cb21ebb2cb2cb2,0x1e3bbbb3cb2cb3bc,0xbabbbababbbbb7bb,0xbbce2dfbb6bb7bbb,0xbbdbbbdbbb9bb60e,0xbbb73abbbabbb739,0x3b1e23b1e22ebb2b,0xebb35ebb33bbbb33,0xb33bbbb33b223b31,0x1fcb1cb1af3c3bbb,0xbbbcb5b5b9c1ebb4,0xb3b6cbbeb5b6c5be,0x11ebb3bbbb3cbecc,0xbbb5b05b2bb15b5b,0x3b4a2dfec19d3b0b,0xbb5bbb5bbb3bbbb3,0xbbabbb65bab5b60e,0xbc5b3b1e3bbbb31e,0xb5b9bb33bb5b335b,0xbbab5b7395bdbbbd,0xcf01b03bbbb373ab,0xb0eb01e61e1b2e0f,0x1e96c06c0eb06c0e,0x9902e96e61e01e1b,0x2070e0701e60a1e0,0xe6db0e6db61ea1e9,0xdbdb09db2e94e691,0xb1e930ab0ab03099,0x6eb1b6c1b6c1beb1,0xb2ecde2df4b7ec0e,0x9db1e9db2e6db674,0xaabaaba3a99dbdb4,0x66e1b741df21b1b3,0x64b24b21e1b1e91e,0xe91e63ea9943e93e,0x41df1b1e97e61ea1,0x6c1beb1b1e65e1b8,0x21e1b1e96c1beb1b,0x2b02b221e6fb2b2b,0x96e61ea941e90fb2,0x9e6db0e6db63ea3e,0xaaba3a99db9db0e9,0xe02af00b01e93aab,0xeb01e6cb0bcb7b2,0xe46c06c0eb06c0eb,0x9c1df1e03cbcb31,0x30e03030443e06e6,0xee2df070e0701e63,0xb0e6ab637b7b31e4,0xbdb00db099007e6a,0xab00ab0d0f30390d,0xcb6ccbeb0b3440e3,0xdf4b77b0e6eb0b6c,0xab2e6ab677b22fe2,0xab4b3394db4db494,0xbcb3af20b0b33ab2,0xe6cb0bcb7b2cb0b0,0xdf4b7b3cbcb31e41,0x34e4243e67b221b1,0xb7b31e41e63324b3,0xcb4af0b34435e637,0xe6bb2b2bbb7dcb0b,0xccbeb2b6c2beb7b1,0x2b2bbb3bbbb31e46,0xb22b02b7b7b1e6bb,0xe63bbbb31e4fb407,0x6ab633bb2b331e46,0x4db4db4947e6ab0e,0x440e3abbbab2b339,0x20e33c0e36c0e8b3,0xe30e8b7b0e37b0e3,0xe2c8b38b3b0e33b0,0xb1e2c1e8b1e2ccb2,0xb0b5b5b0b1e7b1e8,0x7b1e8b3b5a2df1e3,0x3b1e8b1e3b7b5b5b,0xeeb6e8b38b5b3b5b,0xb1df7bdeeb0f2df2,0x3b0b2322df0b7b23,0x3b6a2df1c1c392df,0xb0b7bbd2df7b1e8b,0xc1c3b1e8b3b1c1c3,0xeb0eb4e05e8b3b1,0xccb7b6c06c0eb06c,0xfccb3bcb1cb4bcb3,0x3c5e01e3cbcb3cb,0x2df0e0703300334e,0x60ab0ab060701f,0x6390dbdb00db099,0x3b4b7b17b63ab0ab,0xb13b37b7b33b7bfb,0xb233b3b339b133b4,0x26ccbeb16ccbeb2e,0xb2cb7b2cb1cb226c,0xb3cb2cb3bcb1cb2c,0x22f2df177b1e3cbc,0x3b61ab1ab16177b2,0x2ab16393bdb2db19,0x213c117b217b63ab,0xb3321333b22123b1,0x7b33b7b23b3c7b17,0xc3c13c33b213b37b,0x3ccb3c3c33b3b333,0xb7bbb2b2bbba4fcb,0xb3c6ccbeb2b6c2be,0xbb3cb8ccb3bcb3cc,0xb7b7bbb2b2bbb3bb,0xfb3b1e3c07b22b02,0xbbbb33b7a2df8c8c,0xb2b7bbb3c2bbb1e3,0xb33bb2b332bbb2bb,0x93b62bab7bab2b6b,0xb2b6392bdb7bdb2b,0x33b8c8c3b63abbba,0xb2eeb3bbbb33bbbb,0xb7b24b1df7bdeeb1,0xb96b1e90b2432df0,0xe90b7bfd2df7b1e8,0x6b991e8b9e2df8b1,0xe1b3e01e91e8b0e9,0xeb06c0eb0eb01e95,0x25e031b1b36c06c0,0x7b3300332e902e90,0x2070e0701e94b7b1,0x32060e0601e93aa3,0x9ab9db9ab9ab93aa,0xb0ab0db31e9db0db,0xb6c1bebeb21bdb3a,0x7b0e9eb1b6c6c1b1,0xf26277b223f2df27,0x9db9ab9960e24f2d,0xbaabadb3ab9dbdb2,0x1b1e99e1b21bdb3a,0xf227b227b31b1b39,0xa339923e90e2532d,0x70df7b0e2df7b33a,0x9930eaae2df31e9d,0x930ead70df30e9dc,0x1e99e1bdc1b0e9a9,0x6c1beb1b6c1beb1b,0xf2bb2b2bbb31b1b3,0x9dc1e9aa0df2632d,0xaa307b22b02b7b7b,0x37b36e92bbb2bbb3,0xb67b0e9dc99330ea,0xb93aa37b7b62bdc2,0x7b31e9db9ab9db9a,0x1bdb3abaaabadbdb,0x1b941e91e45e1bdc,0xb36c1beb1b6c1beb,0x32df447b217b31b1,0x5b05b21941e90e47,0x77b1e91e43aa3012,0xa35f2dfbc75bdc5b,0xab9330e43436e93a,0xdb431e9db9ab9db9,0xdb3ab44ab4db]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 274 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w4,w1,w3,w28,w75,w87],[w8,w24,w1,w3,w28,w75,w87],[w8,w1,w3,w12,w28,w75,w87],[w13,w8,w1,w3,w28,w75,w87],[w17,w8,w1,w3,w28,w75,w87],[w8,w30,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w31,w75,w87],[w32,w8,w1,w3,w28,w75,w87],[w33,w8,w1,w3,w28,w75,w87],[w8,w98,w1,w3,w28,w75,w87],[w8,w98,w1,w3,w28,w87],[w113,w8,w1,w3,w28,w87],[w79,w8,w1,w3,w28,w75,w87],[w8,w101,w1,w3,w28,w75,w87],[w200,w8,w1,w3,w28,w75,w87],[w8,w1,w72,w3,w28,w75,w87],[w8,w1,w3,w28,w50,w75,w87],[w51,w8,w1,w3,w28,w75,w87],[w68,w8,w1,w3,w28,w75,w87],[w8,w1,w204,w3,w28,w75,w87],[w109,w8,w1,w3,w28,w75,w87],[w8,w1,w99,w3,w28,w75,w87],[w100,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w298,w28,w75,w87],[w299,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w201,w28,w75,w87],[w202,w8,w1,w3,w28,w75,w87],[w8,w1,w3,w28,w110,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 274) (nx := stop_x_8) (decHints stop_P 2272 [0xebd1feb31feb0e6c,0x2feb6bebe1febc2f,0xf05fe0f2ceb8bebe,0x5f46f35f25ff2f15,0xb6b13f03f55f56f4,0x5f8b8b66f24f14f6,0x2ff1f34f51f23f6,0x4f8b8b33f12f6b6b,0x8b43f22f6b6b54f4,0xe76b8b6b63f53f8b,0x1e8e0f86c7eb76c0,0x1e7850df779e81e7,0xb7db0e760e775f76,0x785f7ab7ab0e797d,0xf232f276f22e773f,0x7bbbbb7b242f2283,0xbbbbb7b22d2d29e7,0x5f01f7bbbbb7b7,0x3feb01f788701f80,0x1f6c8eb06c008f9,0x1f801f801f801f6c,0xf773f7801f801f80,0xa3f062f2e752f61,0x6f095f40f0f0fb3f,0x2f850df61f020f08,0x4f740f772f764f75,0xf91f81f720fc3f77,0x7e0df7bf94f0684,0xae0df99e0df8bf6,0x90dbdbbe0df40fdb,0xb028fabfde0df9bf,0xf96f0ababbbf20fa,0xfc6fb6f40f40fa6,0x20f40f48f38f20f2,0x7eb26c86c8eb240f,0xdf6201f52f61f0e,0x2926cbf68f258f7f,0xab26fd6f292db2db,0x815f2df0df78fab2,0x282827887850df82,0x752f61f778282828,0xebf2dbf298f2788f,0xf7b8f226f22a8f22,0x726f7272d7d8f7c8,0xf26fa5f22d2d2e8f,0x6c1e72d22d2b5f26,0x1f77e6feb776c76c,0x1e760e7f6f761e70,0xe7fbf977db7dbdb,0xf2f8c01df7ab7ab,0x788f2e79e81e7880,0xdf00cffb009f0f8f,0xae70bb07b01cfe50,0xbe50dfe50dffb07f,0xbbbbb7b7bbbbb7bf,0x5f0b6c6eb66c0e67,0xcc0b570dfcc0bcc2,0xbcc0b1e41e6cc0b,0x6211df0e65bf66cc,0xe696db6db3e670e,0x262f2311df6ab6ab,0xe43cf42e62cf6f8f,0xdf1e41e64cf23c21,0x1e45e619f3c3c711,0x4ebd0046f35fbdbd,0x6cf5cfebbd6bdbd6,0xbd6cbd6cbdeb06c0,0xf6098f076f2ebd44,0xf29f2e6c4fb4f62c,0x60dd039f017f40d4,0x94f078cf67cf49f,0x9f4459f521df9cf7,0xbfb4f89fdddd79f6,0xd6490f690f46c4f5,0xdf9c21df99f27f6d,0xdbdbe21df4db0d21,0xb9f131dfacfa9f90,0x47f0abab37fddab0,0x6c26c2eb24dd4c9f,0xd9f631df720e6eb2,0xc4fb4f7831df68f2,0xd3f292db4db492bd,0xb31dfe9fab2abb0f,0x25bf2256f45f5bf2,0x4262ed6ed2ed25bf,0x9f2a3f2ed2ed224,0xcf26bcf6c4fb4f66,0xdf2b0f22e31df44c,0xf24426f9fdcf6f31,0x646460afb0fb0fec,0x6c1e64242c5f6b0f,0xbd661afeb666c66c,0xbdb4e670e6fcf0e6,0xb0e6741df966db6d,0x55f0b841df6ab6a,0xcc0bcc0b740dfcc0,0x2fcc0bcc0b1e41e6,0xaf46bcf2e60dbf03,0x41e603c03af04402,0x66c41df3c3c4af1e,0xeb96c9eb91e44e64,0xb9db9e6b03f6b6c9,0xf9790edb1e6b92ed,0x41df996970e9d41d,0xb051df61e9f41dfe,0xf2a9ab9ab0e9db9d,0x95edb4229f4fb2b3,0xedb9db4fbd5f41ea,0x4a492edb9db1ea92,0x6b9dbdb90edb9dba,0x6bb2f6b13fb2f91b,0xb2f6bb2f6bb2fb2f,0xb6ba6bb2f6bb2f6b,0x9351df9251df90ed,0xdf651df9551df6af,0xebff0f83fa9a9751,0xf2afccfd4f3cf0cf,0xf9af8af7afaa851d,0xdfaae51df67fc51d,0xedb87faa061dff51,0xe6b14f6b9edbb2f3,0x7f41cfa8f95f42fd,0x11f11f97f4e31df1,0x1ff5f4bafa7f4aaf,0xaf411f4761df11f1,0xb996c96c6c99eb9c,0x1df9790edb961dfe,0xe9b61df96970e9a6,0x9ab0e9b2fdb9db60,0xedb9e6b24f6ba9ab,0x9db020402021e6b1,0xb4fbc7f40a0a2edb,0xdba4a41edb1ea1ed,0x8beb8b6c8beb8b1e,0x34eabde8b66f8b6c,0x377bd6f3d61df7b7,0xfd3f3f61dfe61df6,0x9adb3db3b936071d,0x27b286f7babdafab,0xf22851dfa3af239f,0x71df7bdaf3eaba97,0xdfaba7bfbaeaf7b2,0xfaba2d2da1eab471,0x6c8b8beb8b5eabfa,0xfeb671df8b6c8b6c,0x71df7b730eab771d,0xf971df6377b96f38,0x936b71df47f3a71d,0xfadb3dbdbc71df3b,0xbdafabe71df9d71d,0x7b1eabde8b65f8ba,0xa0f31df04cf0b8f0,0xfab0aaf3a0df07af,0xf7bf71df7b2eabda,0xfa1eaba7bfba081d,0xf85eaba3a0df3a0d,0x6c6eb66c0e61e823,0x60bf0e65e81e61e7,0xaf41e61e766281df,0x67667bbbbb7b1e48,0x81df966db6dbdb4e,0x6481df6ab6ab0e63,0xb1f1e45e65e72e67,0x67887b1f8b1f851f,0xb1f6c8ebb1f6b1f8,0xf8b1f848b1f6c8eb,0xf49f67c8f64f78b1,0x1df681df581df6dc,0x1df68f881df94f78,0xf449afd5fa81df98,0xf00f271dfc7fa7,0x7472e677676f71df,0xd81df700f16f71bf,0xf646460e7e81df,0xdb4db49091df2bf6,0xf391df291df93bf,0xe4f491dfab00fab0,0x76c0e7400f4691df,0xe7791df0e7eb76c,0xdb0e7b1f770e64bf,0xdf7ab7ab0e797db7,0x8861e71e834f8991,0xb6f9f7cf61e75e86,0xb7bfbbaf44c51dff,0xf6e767677667bbbb,0x7b7b6bb64646a91d,0x6eb66c66c0e64bb4,0x6c91df0e6b91df0e,0xe696db6db3e6b1f6,0x1f0bd91df6ab6ab0,0xe678877a0df80b8f,0xf72f780b80b84841,0xeaf1e467f41e67d8,0x47672e6081df3c3c,0xb1e45e6d7f73c747,0xeb76c0e71e6b02f6,0xedb9db1e6b1e76c7,0xdf7f91df0e71e6b1,0xb9db4259f43e70a1,0x1df7670edb1ea1ed,0xab0e7db7db60e71a,0xb2e73edb1e7a7ab7,0xc9eb91edba4a41ed,0x92a1df0e9eb96c96,0xdf9690edb3a1df0e,0xb0e9db7db60e94a1,0x71e6b12f6ba9ab9a,0xe6b1edb1e6b76b6b,0x9db4269f47274f71,0x7db471bf71ea1edb,0x4a492edba7a72edb,0xe71e8b33f8b1edba,0x75a1df7eb76c76c0,0xeab8bab5e8b1e76c,0x77a1df76a1df0e71,0x79f711df0e7c3f1e,0xf04fe51dfa4afecf,0xeab471dfabaf5f04,0xe760e78a1df7674,0x6f77ab7ab97db7db,0x4f04fa73eab4e71,0x8b1eab9a1df2eaba,0xf3eb8b6c8b6c8beb,0xfbb96f3aa1dfbbd6,0xa1dfbb630eabba1d,0xb3dbbb936bbe4f3c,0xe8b44f8bab7ab9ad,0x71eab5e8b78b8b71,0x19f07f7e8f91f81f,0x51dfac41df0af89f,0xeaba761dfc1fc1ff,0x1df7e81dfd81df71,0xeab7aba7fb7d7fa9,0xf6b5eabac1fc1fa2,0xc6eb66c0e65e6b54,0xa6f21e6b1edb1e66,0xa1df6da1df0e6fb2,0xe61ea1edb9db3e6e,0xa1edb3e676fa1df0,0xb6ab0e6db61edb1e,0xb91edb2e63edba6a,0xe940e9eb96c96c9e,0xb61edb70e9497940,0x22f6b49ab9ab0e9d,0xedb9db66b6b65e6b,0x6446fb2b6f21e6b1,0xdb64461ea1edb9db,0x6462edb6db1ea92e,0xe8b43f8b1edb9db4,0xb1e66c6eb66c0e65,0xba5fc6f7b1eab1e8,0x61b1df60b1df0e67,0xfafab1e4061df43e,0xe6762b1df0e61eab,0xdb6db0e64eab1e43,0xb63eab1e6ab6ab96,0x6c8b8beb8b1eab4a,0xfeb3b1df8b6c8b6c,0x35b1df3cd3f34b1d,0xdf7b736b1df3c47f,0x930eab77be4f37b1,0xf8bab6ab9adb3db4,0x1e8b68b8b65e8b53,0xf67bb5f38f7b1eab,0xacaf4487fa6c5f27,0xba44a67b2bf61eab,0x6b6eab6ab46461ea,0x6c96c9eb99e6b63f,0xb9db6c98b1df9eb9,0x47b248f7b1eab1ed,0xdf99b1df0e942c9f,0x1eab1edb9db99ab1,0xb1df97947b691df4,0x9a1dfab1edb9979b,0x9969cb1df9691eab,0xabdb1eab4ab92edb,0xdbdbab5edb]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w8,w1,w3,w28,w75,w87]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 46 [0x2fd1f02fe6c31f6c,0x15f05fe0fe2fe1fc,0x46fdbdb35f25ff2f,0x3f55fabab56f45f,0xdbdb66f24f14f13f,0x34f51fabab23f65f,0x2fabab02ff1fdbdb,0xdbabdb33f1]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xf0c3f803888b8803
def wit : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 11) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127486__k13

theorem PEqualNP.Outside.V_meta_127486__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348982883620718595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348982883620718595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127486__k13.upper, PEqualNP.Outside.V_meta_127486__k13.lower⟩
